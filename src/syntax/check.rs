//! Lowers the surface syntax to `history_syntax` rules, typechecked against a record schema.

// shortcut: nesting depth is bounded only by the stack, add a depth cap if policy text ever comes from untrusted callers

use std::collections::HashMap;

use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr, Ty, Value,
};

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
            owner: None,
        };
        let mut rules = Vec::new();
        for item in items {
            match item {
                Item::Let { name, params, body } => checker.define(*name, params, body)?,
                Item::Rule {
                    mode,
                    at,
                    head,
                    last,
                    tail,
                } => rules.push(checker.rule(*mode, *at, head, *last, tail)?),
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

/// A `let`: where it is named, each parameter with the field it is compared with, its lowered
/// body (whose only variables are the parameters), and whether anything called it.
struct Definition<'src> {
    at: usize,
    params: Vec<(&'src str, usize)>,
    body: RegexExpr,
    used: bool,
}

/// A head variable or a definition parameter.
struct Binding<'src> {
    name: Name<'src>,
    /// A head variable is bound at its field; a parameter takes the field of its first use.
    field: Option<usize>,
    used: bool,
}

/// Seconds of a `last` clause.
fn window(last: Option<(&str, usize)>) -> Result<Option<u32>, Error> {
    let Some((text, at)) = last else {
        return Ok(None);
    };
    let duration = humantime::parse_duration(text)
        .map_err(|error| (at, format!("invalid duration {:?}: {error}", text.trim())))?;
    match u32::try_from(duration.as_secs()) {
        Ok(seconds) if duration.subsec_nanos() == 0 => Ok(Some(seconds)),
        _ => Err((
            at,
            "a `last` window is a whole number of seconds, at most 4294967295".to_owned(),
        )),
    }
}

struct Checker<'a, 'src> {
    schema: &'a Schema,
    definitions: HashMap<&'src str, Definition<'src>>,
    /// Variables in scope: the head variables of a rule, or the parameters of a definition.
    bindings: Vec<Binding<'src>>,
    /// The definition whose body is being lowered; `None` in a rule.
    owner: Option<&'src str>,
}

impl<'a, 'src> Checker<'a, 'src> {
    fn define(
        &mut self,
        name: Name<'src>,
        params: &[Name<'src>],
        body: &Regex<'src>,
    ) -> Result<(), Error> {
        if self.definitions.contains_key(name.text) {
            return Err((name.at, format!("{} is defined twice", name.text)));
        }
        self.bindings.clear();
        for param in params {
            if self
                .bindings
                .iter()
                .any(|bound| bound.name.text == param.text)
            {
                return Err((
                    param.at,
                    format!("parameter {} is listed twice", param.text),
                ));
            }
            self.bindings.push(Binding {
                name: *param,
                field: None,
                used: false,
            });
        }
        self.owner = Some(name.text);
        let body = self.regex(body)?;
        let params = self
            .bindings
            .iter()
            .map(|binding| match binding.field {
                Some(field) => Ok((binding.name.text, field)),
                None => Err((
                    binding.name.at,
                    format!("parameter {} is never used", binding.name.text),
                )),
            })
            .collect::<Result<_, _>>()?;
        let definition = Definition {
            at: name.at,
            params,
            body,
            used: false,
        };
        self.definitions.insert(name.text, definition);
        Ok(())
    }

    fn rule(
        &mut self,
        mode: RuleMode,
        at: usize,
        head: &[Option<Term<'src>>],
        last: Option<(&'src str, usize)>,
        tail: &Regex<'src>,
    ) -> Result<Rule, Error> {
        self.owner = None;
        let head = self.head(at, head)?;
        let seconds = window(last)?;
        let tail = self.regex(tail)?;
        let unused = |binding: &&Binding<'_>| !binding.used && !binding.name.text.starts_with('_');
        match self.bindings.iter().find(unused) {
            Some(Binding { name, .. }) => Err((
                name.at,
                format!("variable {x} is never used; write _ or _{x}", x = name.text),
            )),
            None => {
                let rule = Rule::new(mode, head, tail);
                Ok(match seconds {
                    Some(seconds) => rule.within(seconds),
                    None => rule,
                })
            }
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
                        field: Some(field),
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
            Regex::Call { name, args } => {
                let Some(definition) = self.definitions.get_mut(name.text) else {
                    return Err((name.at, format!("unknown definition {}", name.text)));
                };
                definition.used = true;
                let expected = definition.params.len();
                if args.len() != expected {
                    return Err((
                        name.at,
                        format!(
                            "wrong argument count for {}: expected {expected}, got {}",
                            name.text,
                            args.len()
                        ),
                    ));
                }
                let mut arguments = Vec::with_capacity(expected);
                for (index, arg) in args.iter().enumerate() {
                    let (param, field) = self.definitions[name.text].params[index];
                    arguments.push((param, self.pattern(field, arg)?));
                }
                substitute(&self.definitions[name.text].body, &arguments)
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
                let ty = self.schema.fields[index].1;
                if *comparison == Comparison::Gt && ty != Ty::Int {
                    return Err((
                        field.at,
                        format!(
                            "field {} holds {ty} values; <, <=, > and >= compare int fields",
                            field.text
                        ),
                    ));
                }
                let pattern = self.pattern(index, term)?;
                let atom =
                    |comparison| TestExpr::atom(comparison, AtomPattern::new(field.text, pattern));
                match (*comparison, negate) {
                    (Comparison::Gt, true) => TestExpr::not(atom(Comparison::Gt)),
                    (Comparison::Eq, true) => atom(Comparison::Neq),
                    (Comparison::Neq, true) => atom(Comparison::Eq),
                    (comparison, false) => atom(comparison),
                }
            }
        })
    }

    fn tests(&mut self, items: &[Test<'src>], negate: bool) -> Result<Vec<TestExpr>, Error> {
        items.iter().map(|item| self.test(item, negate)).collect()
    }

    /// The pattern `term` compares field `field` with: a constant or a variable in scope, which
    /// a parameter's first use binds to `field`.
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
            let mut message = match self.owner {
                None => format!("unknown name {}: not a head variable", name.text),
                Some(owner) => format!("unknown name {}: not a parameter of {owner}", name.text),
            };
            if let Some(constants) = self.schema.constants[field] {
                message += &format!(
                    " or a constant of field {field_name} ({})",
                    constants.join(", ")
                );
            }
            return Err((name.at, message));
        };
        let bound = *binding.field.get_or_insert(field);
        if bound != field {
            let bound = self.schema.fields[bound].0;
            let (kind, verb) = match self.owner {
                None => ("variable", "is bound at"),
                Some(_) => ("parameter", "is compared with"),
            };
            return Err((
                name.at,
                format!(
                    "{kind} {} {verb} field {bound} and cannot be compared with field {field_name}",
                    name.text
                ),
            ));
        }
        binding.used = true;
        Ok(Pattern::variable(name.text))
    }
}

/// `regex` with each variable named in `arguments` replaced by its pattern. Each variable is
/// looked up once, in the original, so all parameters are replaced at the same time.
pub(super) fn substitute(regex: &RegexExpr, arguments: &[(&str, Pattern)]) -> RegexExpr {
    let each = |items: &[RegexExpr]| {
        items
            .iter()
            .map(|item| substitute(item, arguments))
            .collect()
    };
    match regex {
        RegexExpr::Empty | RegexExpr::All | RegexExpr::Epsilon => regex.clone(),
        RegexExpr::Test(test) => RegexExpr::Test(substitute_test(test, arguments)),
        RegexExpr::Union(items) => RegexExpr::Union(each(items)),
        RegexExpr::Concat(items) => RegexExpr::Concat(each(items)),
        RegexExpr::Intersect(items) => RegexExpr::Intersect(each(items)),
        RegexExpr::Star(item) => RegexExpr::star(substitute(item, arguments)),
        RegexExpr::Not(item) => RegexExpr::complement(substitute(item, arguments)),
    }
}

fn substitute_test(test: &TestExpr, arguments: &[(&str, Pattern)]) -> TestExpr {
    let each = |items: &[TestExpr]| {
        items
            .iter()
            .map(|item| substitute_test(item, arguments))
            .collect()
    };
    match test {
        TestExpr::True | TestExpr::False => test.clone(),
        TestExpr::Atom {
            comparison,
            pattern: AtomPattern { field, pattern },
        } => {
            let argument = match pattern {
                Pattern::Variable(name) => arguments
                    .iter()
                    .find(|(param, _)| *param == name.as_str())
                    .map(|(_, argument)| argument),
                Pattern::Constant(_) => None,
            };
            TestExpr::atom(
                *comparison,
                AtomPattern::new(field.clone(), argument.unwrap_or(pattern).clone()),
            )
        }
        TestExpr::And(items) => TestExpr::And(each(items)),
        TestExpr::Or(items) => TestExpr::Or(each(items)),
        TestExpr::Not(item) => TestExpr::not(substitute_test(item, arguments)),
    }
}
