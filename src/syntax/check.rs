//! Lowers the surface syntax to `history_syntax` rules, typechecked against a record schema.

// shortcut: nesting depth is bounded only by the stack, add a depth cap if policy text ever comes from untrusted callers

use std::collections::HashMap;

use history_syntax::{AtomPattern, Head, Pattern, RegexExpr, Rule, TestExpr, Ty, Value};

use super::parse::{Item, Name, Regex, Term, Test};

type Error = (usize, String);
type Constants = Option<&'static [&'static str]>;

struct Schema<'a> {
    fields: &'a [(&'static str, Ty)],
    constants: &'a [Constants],
}

impl Schema<'_> {
    fn names(&self) -> String {
        join(self.fields.iter().map(|(name, _)| *name))
    }

    fn field(&self, name: Name<'_>) -> Result<usize, Error> {
        self.fields
            .iter()
            .position(|(field, _)| *field == name.text)
            .ok_or_else(|| {
                (
                    name.at,
                    format!("unknown field {}; fields are {}", name.text, self.names()),
                )
            })
    }

    /// A string, an integer, or an identifier naming one of the field's constants.
    fn constant(&self, field: usize, term: &Term<'_>) -> Result<Option<Value>, Error> {
        let (name, ty) = self.fields[field];
        let constants = self.constants[field];
        match term {
            Term::Str(text, at) => {
                if ty != Ty::Str {
                    return Err((*at, format!("field {name} holds {ty} values, got string")));
                }
                if let Some(constants) = constants
                    && !constants.contains(&text.as_str())
                {
                    return Err((
                        *at,
                        format!(
                            "{text:?} is not a constant of field {name}; expected one of {}",
                            join(constants.iter().copied())
                        ),
                    ));
                }
                Ok(Some(Value::Str(text.clone())))
            }
            Term::Int(digits, at) => {
                if ty != Ty::Int {
                    return Err((*at, format!("field {name} holds {ty} values, got int")));
                }
                let value = digits
                    .parse()
                    .map_err(|_| (*at, format!("integer {digits} does not fit 64 bits")))?;
                Ok(Some(Value::Int(value)))
            }
            Term::Ident(ident) => Ok(constants
                .filter(|constants| constants.contains(&ident.text))
                .map(|_| Value::str(ident.text))),
        }
    }
}

fn join<'a>(names: impl Iterator<Item = &'a str>) -> String {
    names.collect::<Vec<_>>().join(", ")
}

/// A head variable: the field it is bound at, and whether the tail used it.
struct Binding {
    field: usize,
    at: usize,
    used: bool,
}

struct Lowering<'a, 'src> {
    schema: &'a Schema<'a>,
    lets: &'a HashMap<&'src str, (usize, &'a Regex<'src>)>,
    used_lets: &'a mut Vec<bool>,
    bindings: Vec<(&'src str, Binding)>,
}

impl<'src> Lowering<'_, 'src> {
    fn regex(&mut self, regex: &Regex<'src>) -> Result<RegexExpr, Error> {
        Ok(match regex {
            Regex::All => RegexExpr::All,
            Regex::Empty => RegexExpr::Empty,
            Regex::Epsilon => RegexExpr::Epsilon,
            Regex::Test(test) => RegexExpr::Test(self.test(test, false)?),
            Regex::Ref(name) => {
                // Names were resolved against earlier definitions before lowering.
                let (index, body) = self.lets[name.text];
                self.used_lets[index] = true;
                self.regex(body)?
            }
            Regex::Union(items) => RegexExpr::Union(self.regexes(items)?),
            Regex::Intersect(items) => RegexExpr::Intersect(self.regexes(items)?),
            Regex::Concat(items) => RegexExpr::Concat(self.regexes(items)?),
            Regex::Not(item) => RegexExpr::complement(self.regex(item)?),
            Regex::Star(item) => RegexExpr::star(self.regex(item)?),
        })
    }

    fn regexes(&mut self, items: &[Regex<'src>]) -> Result<Vec<RegexExpr>, Error> {
        items.iter().map(|item| self.regex(item)).collect()
    }

    /// `negate` pushes a `!` to the atoms: the dual is the complement on every stored record.
    fn test(&mut self, test: &Test<'src>, negate: bool) -> Result<TestExpr, Error> {
        Ok(match test {
            Test::True if negate => TestExpr::False,
            Test::True => TestExpr::True,
            Test::False if negate => TestExpr::True,
            Test::False => TestExpr::False,
            Test::And(items) if negate => TestExpr::Or(self.tests(items, negate)?),
            Test::And(items) => TestExpr::And(self.tests(items, negate)?),
            Test::Or(items) if negate => TestExpr::And(self.tests(items, negate)?),
            Test::Or(items) => TestExpr::Or(self.tests(items, negate)?),
            Test::Not(item) => self.test(item, !negate)?,
            Test::Atom {
                field,
                comparison,
                term,
            } => {
                let index = self.schema.field(*field)?;
                let pattern = self.pattern(index, field.text, term)?;
                let comparison = if negate { !*comparison } else { *comparison };
                TestExpr::atom(comparison, AtomPattern::new(field.text, pattern))
            }
        })
    }

    fn tests(&mut self, items: &[Test<'src>], negate: bool) -> Result<Vec<TestExpr>, Error> {
        items.iter().map(|item| self.test(item, negate)).collect()
    }

    fn pattern(&mut self, field: usize, name: &str, term: &Term<'src>) -> Result<Pattern, Error> {
        if let Some(value) = self.schema.constant(field, term)? {
            return Ok(Pattern::Constant(value));
        }
        let Term::Ident(ident) = term else {
            unreachable!("strings and integers are constants")
        };
        let Some((_, binding)) = self.bindings.iter_mut().find(|(x, _)| *x == ident.text) else {
            let mut message = format!("unknown name {}: not a head variable", ident.text);
            if let Some(constants) = self.schema.constants[field] {
                message += &format!(
                    " or a constant of field {name} ({})",
                    join(constants.iter().copied())
                );
            }
            return Err((ident.at, message));
        };
        if binding.field != field {
            return Err((
                ident.at,
                format!(
                    "variable {} is bound at field {} and cannot be compared with field {name}",
                    ident.text, self.schema.fields[binding.field].0
                ),
            ));
        }
        binding.used = true;
        Ok(Pattern::variable(ident.text))
    }
}

/// Every name a definition body refers to must be an earlier definition.
fn resolve<'src>(
    regex: &Regex<'src>,
    known: &HashMap<&'src str, (usize, &Regex<'src>)>,
) -> Result<(), Error> {
    match regex {
        Regex::Ref(name) if !known.contains_key(name.text) => {
            Err((name.at, format!("unknown definition {}", name.text)))
        }
        Regex::Union(items) | Regex::Intersect(items) | Regex::Concat(items) => {
            items.iter().try_for_each(|item| resolve(item, known))
        }
        Regex::Not(item) | Regex::Star(item) => resolve(item, known),
        _ => Ok(()),
    }
}

/// Lowers `items` in source order against the record schema `fields`/`constants`.
pub(super) fn lower(
    items: &[Item<'_>],
    fields: &[(&'static str, Ty)],
    constants: &[Constants],
) -> Result<Vec<Rule>, Error> {
    let schema = Schema { fields, constants };
    let mut lets = HashMap::new();
    let mut let_names = Vec::new();
    let mut used_lets = Vec::new();
    let mut rules = Vec::new();
    for item in items {
        match item {
            Item::Let { name, body } => {
                if lets.contains_key(name.text) {
                    return Err((name.at, format!("{} is defined twice", name.text)));
                }
                resolve(body, &lets)?;
                lets.insert(name.text, (let_names.len(), body));
                let_names.push(*name);
                used_lets.push(false);
            }
            Item::Rule {
                mode,
                at,
                head,
                tail,
            } => {
                resolve(tail, &lets)?;
                if head.len() != fields.len() {
                    return Err((
                        *at,
                        format!(
                            "head has {} components but the record has {} fields ({})",
                            head.len(),
                            fields.len(),
                            schema.names()
                        ),
                    ));
                }
                let mut pairs = Vec::new();
                let mut bindings: Vec<(&str, Binding)> = Vec::new();
                for (field, term) in head.iter().enumerate() {
                    let Some(term) = term else { continue };
                    let pattern = match (schema.constant(field, term)?, term) {
                        (Some(value), _) => Pattern::Constant(value),
                        (None, Term::Ident(ident)) => {
                            if bindings.iter().any(|(x, _)| *x == ident.text) {
                                return Err((
                                    ident.at,
                                    format!("variable {} is bound twice in the head", ident.text),
                                ));
                            }
                            bindings.push((
                                ident.text,
                                Binding {
                                    field,
                                    at: ident.at,
                                    used: false,
                                },
                            ));
                            Pattern::variable(ident.text)
                        }
                        (None, _) => unreachable!("strings and integers are constants"),
                    };
                    pairs.push((fields[field].0, pattern));
                }
                let mut lowering = Lowering {
                    schema: &schema,
                    lets: &lets,
                    used_lets: &mut used_lets,
                    bindings,
                };
                let tail = lowering.regex(tail)?;
                if let Some((x, binding)) = lowering
                    .bindings
                    .iter()
                    .find(|(x, binding)| !binding.used && !x.starts_with('_'))
                {
                    return Err((
                        binding.at,
                        format!("variable {x} is never used; write _ or _{x}"),
                    ));
                }
                rules.push(Rule::new(*mode, Head::new(pairs), tail));
            }
        }
    }
    if let Some(name) = let_names
        .iter()
        .zip(&used_lets)
        .find_map(|(name, used)| (!used).then_some(name))
    {
        return Err((name.at, format!("definition {} is never used", name.text)));
    }
    Ok(rules)
}
