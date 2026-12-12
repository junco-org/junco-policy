//! Surface syntax of `.junco` policies; [`super::check`] lowers it to rules.

use chumsky::prelude::*;
use history_syntax::{Comparison, RuleMode};

/// A byte offset into the policy text and what is wrong there.
pub(super) type Error = (usize, String);

type Extra<'src> = extra::Err<Rich<'src, char>>;

/// Reserved everywhere; never a field, variable, constant or definition name.
const KEYWORDS: [&str; 9] = [
    "let", "forbid", "require", "last", "any", "none", "nil", "true", "false",
];

/// A parser of `T` over policy text, with the operator forms the grammar repeats.
trait Syntax<'src, T>: Parser<'src, &'src str, T, Extra<'src>> + Clone {
    /// Any number of `operator` before `self`, each wrapping it in `node`.
    fn prefixed(self, operator: &'static str, node: fn(Box<T>) -> T) -> impl Syntax<'src, T> {
        tok(operator)
            .repeated()
            .count()
            .then(self)
            .map(move |(count, item)| (0..count).fold(item, |item, _| node(Box::new(item))))
    }

    /// Any number of `operator` after `self`, each wrapping it in `node`.
    fn suffixed(self, operator: &'static str, node: fn(Box<T>) -> T) -> impl Syntax<'src, T> {
        self.then(tok(operator).repeated().count())
            .map(move |(item, count)| (0..count).fold(item, |item, _| node(Box::new(item))))
    }

    /// `self (operator self)*`: one operand yields itself; more yield one n-ary `node`, so
    /// nesting is never flattened.
    fn chain(self, operator: &'static str, node: fn(Vec<T>) -> T) -> impl Syntax<'src, T> {
        self.separated_by(tok(operator))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(move |mut items| {
                if items.len() == 1 {
                    items.swap_remove(0)
                } else {
                    node(items)
                }
            })
    }

    /// `"(" self ("," self)* ")"`, or nothing.
    fn listed(self) -> impl Syntax<'src, Vec<T>> {
        self.separated_by(tok(","))
            .at_least(1)
            .collect::<Vec<_>>()
            .delimited_by(tok("("), tok(")"))
            .or_not()
            .map(Option::unwrap_or_default)
    }
}

impl<'src, T, P> Syntax<'src, T> for P where P: Parser<'src, &'src str, T, Extra<'src>> + Clone {}

/// Whitespace and `//` line comments.
fn ws<'src>() -> impl Syntax<'src, ()> {
    let comment = just("//").then(none_of('\n').repeated()).ignored();
    text::whitespace()
        .at_least(1)
        .or(comment)
        .repeated()
        .ignored()
}

fn tok<'src>(token: &'static str) -> impl Syntax<'src, ()> {
    just(token).ignored().then_ignore(ws())
}

fn kw<'src>(keyword: &'static str) -> impl Syntax<'src, ()> {
    text::ascii::keyword(keyword).ignored().then_ignore(ws())
}

/// An identifier and the byte offset of its first character.
#[derive(Clone, Copy, Debug)]
pub(super) struct Name<'src> {
    pub text: &'src str,
    pub at: usize,
}

impl<'src> Name<'src> {
    fn parser() -> impl Syntax<'src, Self> {
        text::ascii::ident()
            .filter(|text: &&str| *text != "_" && !KEYWORDS.contains(text))
            .spanned()
            .map(|name: Spanned<&str>| Name {
                text: name.inner,
                at: name.span.start,
            })
            .labelled("identifier")
            .then_ignore(ws())
    }
}

/// A constant or variable written after a comparison or in a head.
#[derive(Clone, Debug)]
pub(super) enum Term<'src> {
    Ident(Name<'src>),
    Str(String, usize),
    /// The literal digits with their sign; range-checked by lowering.
    Int(&'src str, usize),
}

impl<'src> Term<'src> {
    fn parser() -> impl Syntax<'src, Self> {
        let string = choice((just('\\').ignore_then(one_of("\"\\")), none_of("\\\"")))
            .repeated()
            .collect::<String>()
            .delimited_by(just('"'), just('"'))
            .spanned()
            .map(|text: Spanned<String>| Term::Str(text.inner, text.span.start));
        let int = just('-')
            .or_not()
            .then(text::int(10))
            .to_slice()
            .spanned()
            .map(|digits: Spanned<&str>| Term::Int(digits.inner, digits.span.start));
        choice((
            string.then_ignore(ws()),
            int.then_ignore(ws()),
            Name::parser().map(Term::Ident),
        ))
    }
}

#[derive(Clone, Debug)]
pub(super) enum Test<'src> {
    True,
    False,
    Atom {
        field: Name<'src>,
        comparison: Comparison,
        term: Term<'src>,
    },
    And(Vec<Test<'src>>),
    Or(Vec<Test<'src>>),
    Not(Box<Test<'src>>),
}

impl<'src> Test<'src> {
    fn parser() -> impl Syntax<'src, Self> {
        recursive(|test| {
            // The AST has one ordering comparison: `x < t` is `!(x > t) && x != t`, `x >= t` is
            // `x > t || x == t` and `x <= t` is `x < t || x == t`.
            #[derive(Clone, Copy)]
            enum Op {
                Is(Comparison),
                Lt,
                Ge,
                Le,
            }
            // `>=` and `<=` come first so `>` and `<` do not take their first character.
            let comparison = choice((
                tok("==").to(Op::Is(Comparison::Eq)),
                tok("!=").to(Op::Is(Comparison::Neq)),
                tok(">=").to(Op::Ge),
                tok("<=").to(Op::Le),
                tok(">").to(Op::Is(Comparison::Gt)),
                tok("<").to(Op::Lt),
            ));
            let atom =
                Name::parser()
                    .then(comparison)
                    .then(Term::parser())
                    .map(|((field, op), term)| {
                        let is = |comparison, term| Test::Atom {
                            field,
                            comparison,
                            term,
                        };
                        let lt = |term: Term<'src>| {
                            Test::And(vec![
                                Test::Not(Box::new(is(Comparison::Gt, term.clone()))),
                                is(Comparison::Neq, term),
                            ])
                        };
                        match op {
                            Op::Is(comparison) => is(comparison, term),
                            Op::Lt => lt(term),
                            Op::Ge => Test::Or(vec![
                                is(Comparison::Gt, term.clone()),
                                is(Comparison::Eq, term),
                            ]),
                            Op::Le => Test::Or(vec![lt(term.clone()), is(Comparison::Eq, term)]),
                        }
                    });
            choice((
                kw("true").to(Test::True),
                kw("false").to(Test::False),
                atom,
                test.delimited_by(tok("("), tok(")")),
            ))
            .prefixed("!", Test::Not)
            .chain("&&", Test::And)
            .chain("||", Test::Or)
        })
        .boxed()
    }
}

#[derive(Clone, Debug)]
pub(super) enum Regex<'src> {
    All,
    Empty,
    Epsilon,
    Test(Test<'src>),
    /// A definition applied to its arguments; none for a definition without parameters.
    Call {
        name: Name<'src>,
        args: Vec<Term<'src>>,
    },
    Union(Vec<Regex<'src>>),
    Intersect(Vec<Regex<'src>>),
    Concat(Vec<Regex<'src>>),
    Not(Box<Regex<'src>>),
    Star(Box<Regex<'src>>),
}

impl<'src> Regex<'src> {
    fn parser() -> impl Syntax<'src, Self> {
        recursive(|regex| {
            // A comparison outside brackets: report it at the field instead of at the operator.
            let bare_test = Name::parser()
                .then_ignore(choice((tok("=="), tok("!="), tok(">"), tok("<"))))
                .validate(|field, _, emitter| {
                    emitter.emit(Rich::custom(
                        SimpleSpan::from(field.at..field.at + field.text.len()),
                        "a test is legal only inside [...]",
                    ));
                    Regex::Empty
                });
            choice((
                kw("any").to(Regex::All),
                kw("none").to(Regex::Empty),
                kw("nil").to(Regex::Epsilon),
                Test::parser()
                    .delimited_by(tok("["), tok("]"))
                    .map(Regex::Test),
                bare_test,
                Name::parser()
                    .then(Term::parser().listed())
                    .map(|(name, args)| Regex::Call { name, args }),
                regex.delimited_by(tok("("), tok(")")),
            ))
            .suffixed("*", Regex::Star)
            .prefixed("!", Regex::Not)
            .chain(",", Regex::Concat)
            .chain("&&", Regex::Intersect)
            .chain("||", Regex::Union)
        })
        .boxed()
    }
}

#[derive(Clone, Debug)]
pub(super) enum Item<'src> {
    Let {
        name: Name<'src>,
        params: Vec<Name<'src>>,
        body: Regex<'src>,
    },
    Rule {
        mode: RuleMode,
        at: usize,
        /// `None` is the wildcard `_`.
        head: Vec<Option<Term<'src>>>,
        /// The text between `last` and `=>`, and its byte offset.
        last: Option<(&'src str, usize)>,
        tail: Regex<'src>,
    },
}

impl<'src> Item<'src> {
    /// Parses a whole policy, reporting its first error.
    pub(super) fn parse_all(source: &'src str) -> Result<Vec<Self>, Error> {
        let regex = Regex::parser();
        let definition = kw("let")
            .ignore_then(Name::parser())
            .then(Name::parser().listed())
            .then_ignore(tok("="))
            .then(regex.clone())
            .map(|((name, params), body)| Item::Let { name, params, body });
        let wildcard = text::ascii::ident()
            .filter(|text: &&str| *text == "_")
            .then_ignore(ws())
            .to(None);
        let head = choice((wildcard, Term::parser().map(Some)))
            .separated_by(tok(","))
            .at_least(1)
            .collect::<Vec<_>>()
            .delimited_by(tok("("), tok(")"));
        let mode = choice((
            kw("forbid").to(RuleMode::Forbid),
            kw("require").to(RuleMode::Require),
        ))
        .spanned();
        let last = kw("last")
            .ignore_then(
                any()
                    .and_is(just("=>").not())
                    .repeated()
                    .to_slice()
                    .spanned(),
            )
            .map(|text: Spanned<&str>| (text.inner, text.span.start))
            .or_not();
        let rule = mode
            .then(head)
            .then(last)
            .then_ignore(tok("=>"))
            .then(regex)
            .map(|(((mode, head), last), tail)| Item::Rule {
                mode: mode.inner,
                at: mode.span.start,
                head,
                last,
                tail,
            });
        ws().ignore_then(choice((definition, rule)).repeated().collect())
            .then_ignore(end())
            .parse(source)
            .into_result()
            .map_err(|errors| {
                let error = &errors[0];
                (error.span().start, error.to_string())
            })
    }
}
