//! Lowers the surface syntax to `history_syntax` rules, typechecked against a record schema.

// shortcut: nesting depth is bounded only by the stack, add a depth cap if policy text ever comes from untrusted callers

use std::collections::HashMap;

use history_syntax::{AtomPattern, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr, Ty, Value};

use super::Junco;
use super::parse::{Error, Item, Name, Regex, Term, Test};

/// The record type a policy is checked against.
pub(super) struct Schema {
    fields: &'static [(&'static str, Ty)],
    constants: &'static [Option<&'static [&'static str]>],
}

/// What a term denotes at one field.
enum Operand<'src> {
    Constant(Value),
    /// An identifier that is not one of the field's constants.
    Variable(Name<'src>),
}

impl Schema {
    pub(super) fn of<T: Junco>() -> Self {
        Self {
            fields: T::FIELDS,
            constants: T::CONSTANTS,
        }
    }

    /// Lowers `items` in source order.
    pub(super) fn lower(&self, items: &[Item<'_>]) -> Result<Vec<Rule>, Error> {
        let mut checker = Checker {
            schema: self,
            definitions: HashMap::new(),
            bindings: Vec::new(),
        };
        let mut rules = Vec::new();
        for item in items {
            match item {
                Item::Let { name, body } => checker.define(*name, body)?,
                Item::Rule {
                    mode,
                    at,
                    head,
                    tail,
                } => rules.push(checker.rule(*mode, *at, head, tail)?),
            }
        }
        let unused = checker
            .definitions
            .iter()
            .filter(|(_, definition)| !definition.used);
        match unused.min_by_key(|(_, definition)| definition.at) {
            Some((name, definition)) => {
                Err((definition.at, format!("definition {name} is never used")))
            }
            None => Ok(rules),
        }
    }

    fn names(&self) -> String {
        let names: Vec<_> = self.fields.iter().map(|(name, _)| *name).collect();
        names.join(", ")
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

    /// A string, an integer, or an identifier naming one of the field's constants is a constant;
    /// any other identifier is a variable.
    fn operand<'src>(&self, field: usize, term: &Term<'src>) -> Result<Operand<'src>, Error> {
        let (name, ty) = self.fields[field];
        let constants = self.constants[field];
        Ok(Operand::Constant(match term {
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
                            constants.join(", ")
                        ),
                    ));
                }
                Value::Str(text.clone())
            }
            Term::Int(digits, at) => {
                if ty != Ty::Int {
                    return Err((*at, format!("field {name} holds {ty} values, got int")));
                }
                Value::Int(
                    digits
                        .parse()
                        .map_err(|_| (*at, format!("integer {digits} does not fit 64 bits")))?,
                )
            }
            Term::Ident(ident) => match constants {
                Some(constants) if constants.contains(&ident.text) => Value::str(ident.text),
                _ => return Ok(Operand::Variable(*ident)),
            },
        }))
    }
}

/// A `let`: where it is named, its body, and whether a rule reached it.
struct Definition<'a, 'src> {
    at: usize,
    body: &'a Regex<'src>,
    used: bool,
}

/// A head variable: the field it is bound at, and whether the tail used it.
struct Binding<'src> {
    name: Name<'src>,
    field: usize,
    used: bool,
}

struct Checker<'a, 'src> {
    schema: &'a Schema,
    definitions: HashMap<&'src str, Definition<'a, 'src>>,
    /// Head variables of the rule being lowered.
    bindings: Vec<Binding<'src>>,
}

impl<'a, 'src> Checker<'a, 'src> {
    fn define(&mut self, name: Name<'src>, body: &'a Regex<'src>) -> Result<(), Error> {
        if self.definitions.contains_key(name.text) {
            return Err((name.at, format!("{} is defined twice", name.text)));
        }
        self.resolve(body)?;
        let definition = Definition {
            at: name.at,
            body,
            used: false,
        };
        self.definitions.insert(name.text, definition);
        Ok(())
    }

    /// Every name a regex refers to must be an earlier definition.
    fn resolve(&self, regex: &Regex<'src>) -> Result<(), Error> {
        match regex {
            Regex::Ref(name) if !self.definitions.contains_key(name.text) => {
                Err((name.at, format!("unknown definition {}", name.text)))
            }
            Regex::Union(items) | Regex::Intersect(items) | Regex::Concat(items) => {
                items.iter().try_for_each(|item| self.resolve(item))
            }
            Regex::Not(item) | Regex::Star(item) => self.resolve(item),
            _ => Ok(()),
        }
    }

    fn rule(
        &mut self,
        mode: RuleMode,
        at: usize,
        head: &[Option<Term<'src>>],
        tail: &Regex<'src>,
    ) -> Result<Rule, Error> {
        self.resolve(tail)?;
        let head = self.head(at, head)?;
        let tail = self.regex(tail)?;
        let unused = |binding: &&Binding<'_>| !binding.used && !binding.name.text.starts_with('_');
        match self.bindings.iter().find(unused) {
            Some(Binding { name, .. }) => Err((
                name.at,
                format!("variable {x} is never used; write _ or _{x}", x = name.text),
            )),
            None => Ok(Rule::new(mode, head, tail)),
        }
    }

    /// Lowers a head written at `at`, binding its variables for the tail.
    fn head(&mut self, at: usize, head: &[Option<Term<'src>>]) -> Result<Head, Error> {
        let fields = self.schema.fields;
        if head.len() != fields.len() {
            return Err((
                at,
                format!(
                    "head has {} components but the record has {} fields ({})",
                    head.len(),
                    fields.len(),
                    self.schema.names()
                ),
            ));
        }
        self.bindings.clear();
        let mut pairs = Vec::new();
        for (field, term) in head.iter().enumerate() {
            let Some(term) = term else { continue };
            let pattern = match self.schema.operand(field, term)? {
                Operand::Constant(value) => Pattern::Constant(value),
                Operand::Variable(name) => {
                    if self
                        .bindings
                        .iter()
                        .any(|bound| bound.name.text == name.text)
                    {
                        return Err((
                            name.at,
                            format!("variable {} is bound twice in the head", name.text),
                        ));
                    }
                    self.bindings.push(Binding {
                        name,
                        field,
                        used: false,
                    });
                    Pattern::variable(name.text)
                }
            };
            pairs.push((fields[field].0, pattern));
        }
        Ok(Head::new(pairs))
    }

    fn regex(&mut self, regex: &Regex<'src>) -> Result<RegexExpr, Error> {
        Ok(match regex {
            Regex::All => RegexExpr::All,
            Regex::Empty => RegexExpr::Empty,
            Regex::Epsilon => RegexExpr::Epsilon,
            Regex::Test(test) => RegexExpr::Test(self.test(test, false)?),
            Regex::Ref(name) => {
                let definition = self
                    .definitions
                    .get_mut(name.text)
                    .expect("resolve checked every reference");
                definition.used = true;
                let body = definition.body;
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
        Ok(match (test, negate) {
            (Test::True, false) | (Test::False, true) => TestExpr::True,
            (Test::True, true) | (Test::False, false) => TestExpr::False,
            (Test::And(items), false) | (Test::Or(items), true) => {
                TestExpr::And(self.tests(items, negate)?)
            }
            (Test::And(items), true) | (Test::Or(items), false) => {
                TestExpr::Or(self.tests(items, negate)?)
            }
            (Test::Not(item), _) => self.test(item, !negate)?,
            (
                Test::Atom {
                    field,
                    comparison,
                    term,
                },
                _,
            ) => {
                let index = self.schema.field(*field)?;
                let pattern = self.pattern(index, term)?;
                let comparison = if negate { !*comparison } else { *comparison };
                TestExpr::atom(comparison, AtomPattern::new(field.text, pattern))
            }
        })
    }

    fn tests(&mut self, items: &[Test<'src>], negate: bool) -> Result<Vec<TestExpr>, Error> {
        items.iter().map(|item| self.test(item, negate)).collect()
    }

    /// The pattern `term` compares field `field` with: a constant or a head variable bound there.
    fn pattern(&mut self, field: usize, term: &Term<'src>) -> Result<Pattern, Error> {
        let name = match self.schema.operand(field, term)? {
            Operand::Constant(value) => return Ok(Pattern::Constant(value)),
            Operand::Variable(name) => name,
        };
        let (field_name, _) = self.schema.fields[field];
        let Some(binding) = self
            .bindings
            .iter_mut()
            .find(|bound| bound.name.text == name.text)
        else {
            let mut message = format!("unknown name {}: not a head variable", name.text);
            if let Some(constants) = self.schema.constants[field] {
                message += &format!(
                    " or a constant of field {field_name} ({})",
                    constants.join(", ")
                );
            }
            return Err((name.at, message));
        };
        if binding.field != field {
            return Err((
                name.at,
                format!(
                    "variable {} is bound at field {} and cannot be compared with field {field_name}",
                    name.text, self.schema.fields[binding.field].0
                ),
            ));
        }
        binding.used = true;
        Ok(Pattern::variable(name.text))
    }
}
