//! Surface syntax of `.junco` policies; [`super::check`] lowers it to rules.

use chumsky::prelude::*;
use history_syntax::{Comparison, RuleMode};

type Extra<'src> = extra::Err<Rich<'src, char>>;

/// Reserved everywhere; never a field, variable, constant or definition name.
pub(super) const KEYWORDS: [&str; 8] = [
    "let", "forbid", "require", "any", "none", "nil", "true", "false",
];

/// An identifier and the byte offset of its first character.
#[derive(Clone, Copy, Debug)]
pub(super) struct Name<'src> {
    pub text: &'src str,
    pub at: usize,
}

/// A constant or variable written after a comparison or in a head.
#[derive(Clone, Debug)]
pub(super) enum Term<'src> {
    Ident(Name<'src>),
    Str(String, usize),
    /// The literal digits with their sign; range-checked by lowering.
    Int(&'src str, usize),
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

#[derive(Clone, Debug)]
pub(super) enum Regex<'src> {
    All,
    Empty,
    Epsilon,
    Test(Test<'src>),
    Ref(Name<'src>),
    Union(Vec<Regex<'src>>),
    Intersect(Vec<Regex<'src>>),
    Concat(Vec<Regex<'src>>),
    Not(Box<Regex<'src>>),
    Star(Box<Regex<'src>>),
}

#[derive(Clone, Debug)]
pub(super) enum Item<'src> {
    Let {
        name: Name<'src>,
        body: Regex<'src>,
    },
    Rule {
        mode: RuleMode,
        at: usize,
        /// `None` is the wildcard `_`.
        head: Vec<Option<Term<'src>>>,
        tail: Regex<'src>,
    },
}

/// Parses a whole policy, reporting the first error as `(byte offset, message)`.
pub(super) fn policy(source: &str) -> Result<Vec<Item<'_>>, (usize, String)> {
    parser().parse(source).into_result().map_err(|errors| {
        let error = &errors[0];
        (error.span().start, error.to_string())
    })
}

/// One element yields itself; more yield one n-ary node, so nesting is never flattened.
fn chain<T>(mut items: Vec<T>, node: fn(Vec<T>) -> T) -> T {
    if items.len() == 1 {
        items.pop().unwrap()
    } else {
        node(items)
    }
}

/// Whitespace and `//` line comments.
fn ws<'src>() -> impl Parser<'src, &'src str, (), Extra<'src>> + Clone {
    let comment = just("//").then(none_of('\n').repeated()).ignored();
    text::whitespace()
        .at_least(1)
        .or(comment)
        .repeated()
        .ignored()
}

fn tok<'src>(token: &'static str) -> impl Parser<'src, &'src str, (), Extra<'src>> + Clone {
    just(token).ignored().then_ignore(ws())
}

fn kw<'src>(keyword: &'static str) -> impl Parser<'src, &'src str, (), Extra<'src>> + Clone {
    text::ascii::keyword(keyword).ignored().then_ignore(ws())
}

fn name<'src>() -> impl Parser<'src, &'src str, Name<'src>, Extra<'src>> + Clone {
    text::ascii::ident()
        .filter(|text: &&str| *text != "_" && !KEYWORDS.contains(text))
        .map_with(|text, e| {
            let span: SimpleSpan = e.span();
            Name {
                text,
                at: span.start,
            }
        })
        .labelled("identifier")
        .then_ignore(ws())
}

fn term<'src>() -> impl Parser<'src, &'src str, Term<'src>, Extra<'src>> + Clone {
    let string = choice((just('\\').ignore_then(one_of("\"\\")), none_of("\\\"")))
        .repeated()
        .collect::<String>()
        .delimited_by(just('"'), just('"'))
        .map_with(|text, e| {
            let span: SimpleSpan = e.span();
            Term::Str(text, span.start)
        });
    let int = just('-')
        .or_not()
        .then(text::int(10))
        .to_slice()
        .map_with(|digits, e| {
            let span: SimpleSpan = e.span();
            Term::Int(digits, span.start)
        });
    choice((
        string.then_ignore(ws()),
        int.then_ignore(ws()),
        name().map(Term::Ident),
    ))
}

fn test<'src>() -> impl Parser<'src, &'src str, Test<'src>, Extra<'src>> + Clone {
    recursive(|test| {
        let comparison = choice((tok("==").to(Comparison::Eq), tok("!=").to(Comparison::Neq)));
        let atom = name()
            .then(comparison)
            .then(term())
            .map(|((field, comparison), term)| Test::Atom {
                field,
                comparison,
                term,
            });
        let tprim = choice((
            kw("true").to(Test::True),
            kw("false").to(Test::False),
            atom,
            test.delimited_by(tok("("), tok(")")),
        ));
        let tnot = recursive(|tnot| {
            tok("!")
                .ignore_then(tnot)
                .map(|t| Test::Not(Box::new(t)))
                .or(tprim)
        });
        let tand = tnot
            .separated_by(tok("&&"))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(|tests| chain(tests, Test::And));
        tand.separated_by(tok("||"))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(|tests| chain(tests, Test::Or))
    })
    .boxed()
}

fn regex<'src>() -> impl Parser<'src, &'src str, Regex<'src>, Extra<'src>> + Clone {
    recursive(|regex| {
        // A comparison outside brackets: report it at the field instead of at the operator.
        let bare_test =
            name()
                .then_ignore(choice((tok("=="), tok("!="))))
                .validate(|field, _, emitter| {
                    emitter.emit(Rich::custom(
                        SimpleSpan::from(field.at..field.at + field.text.len()),
                        "a test is legal only inside [...]",
                    ));
                    Regex::Empty
                });
        let prim = choice((
            kw("any").to(Regex::All),
            kw("none").to(Regex::Empty),
            kw("nil").to(Regex::Epsilon),
            test().delimited_by(tok("["), tok("]")).map(Regex::Test),
            bare_test,
            name().map(Regex::Ref),
            regex.delimited_by(tok("("), tok(")")),
        ));
        let post = prim
            .then(tok("*").repeated().count())
            .map(|(regex, stars)| (0..stars).fold(regex, |r, _| Regex::Star(Box::new(r))));
        let unary = recursive(|unary| {
            tok("!")
                .ignore_then(unary)
                .map(|r| Regex::Not(Box::new(r)))
                .or(post)
        });
        let cat = unary
            .separated_by(tok("."))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(|regexes| chain(regexes, Regex::Concat));
        let inter = cat
            .separated_by(tok("&&"))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(|regexes| chain(regexes, Regex::Intersect));
        inter
            .separated_by(tok("||"))
            .at_least(1)
            .collect::<Vec<_>>()
            .map(|regexes| chain(regexes, Regex::Union))
    })
    .boxed()
}

fn parser<'src>() -> impl Parser<'src, &'src str, Vec<Item<'src>>, Extra<'src>> {
    let definition = kw("let")
        .ignore_then(name())
        .then_ignore(tok("="))
        .then(regex())
        .map(|(name, body)| Item::Let { name, body });
    let wildcard = text::ascii::ident()
        .filter(|text: &&str| *text == "_")
        .then_ignore(ws())
        .to(None);
    let head = choice((wildcard, term().map(Some)))
        .separated_by(tok(","))
        .at_least(1)
        .collect::<Vec<_>>()
        .delimited_by(tok("("), tok(")"));
    let mode = choice((
        kw("forbid").to(RuleMode::Forbid),
        kw("require").to(RuleMode::Require),
    ))
    .map_with(|mode, e| (mode, e.span().start));
    let rule =
        mode.then(head)
            .then_ignore(tok("=>"))
            .then(regex())
            .map(|(((mode, at), head), tail)| Item::Rule {
                mode,
                at,
                head,
                tail,
            });
    ws().ignore_then(choice((definition, rule)).repeated().collect())
        .then_ignore(end())
}
