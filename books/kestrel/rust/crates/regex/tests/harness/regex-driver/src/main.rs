// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random patterns of the crate regex, as the abstract syntax of
//! the ACL2 books of kestrel/rust/crates/regex has them, with what the
//! crate finds for each in random texts: see ../README.md.
//!
//! Usage: regex-driver VERSION SEED COUNT > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode of the tables of
//! the crate, which is taken to be the newest value of the Age property
//! that the crate accepts in a pattern; the program stops if it is not.
//! SEED is a number that starts the pseudorandom choices, and COUNT is
//! the number of patterns.
//!
//! For each pattern the output has a comment line with its number and
//! the pattern as it is given to the crate, and one ACL2 object:
//!
//!   (number tree :rejected)
//!
//! if Regex::new rejects the pattern, and otherwise
//!
//!   (number tree groups (text matches captures) ...)
//!
//! where tree is the pattern in the notation that the book ../driver.lisp
//! reads (see the functions tree_of_set and tree_of_pattern); groups is
//! the number of capture groups, which is captures_len() less one; each
//! text is a list of scalar values; matches is the list of the (start
//! end) of the matches that find_iter returns; and captures is nil if
//! Regex::captures finds no match and otherwise a list with, for each
//! group in the order of their numbers, nil if the group did not match
//! and (start end) if it did.  Each start and each end counts scalar
//! values and not bytes.
//!
//! The pattern is written from the same value as the tree, so the
//! comparison also checks how this program writes each form.  A pattern
//! is written without white space; a character is written as itself if
//! it is an ASCII letter or digit and as \x{...} otherwise.
//!
//! The patterns have the flags m, s, R, U and x, in groups and in items
//! that change flags, and no Unicode class.  About one pattern in forty
//! has a range of a bracketed class or a repetition whose two bounds are
//! in the wrong order.  To bound the work of the comparison, a pattern
//! is inside at most three repetitions, of which at most two have
//! numbers; a repetition with numbers has at most three repetitions; and
//! a repetition of a part that can match an empty stretch is not inside
//! another such repetition.

use regex::Regex;
use std::env;
use std::io::{self, Write};

/// The newest value of the Age property that the crate accepts.
fn tables_version() -> String {
    for age in ["18.0", "17.0", "16.0", "15.1", "15.0"] {
        if Regex::new(&format!("\\p{{age={age}}}")).is_ok() {
            return format!("{age}.0");
        }
    }
    String::from("an age before 15.0")
}

/// A pseudorandom number generator (xorshift64*), so that a seed gives
/// the same cases on every run and no other crate is needed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 33) % (n as u64)) as usize
    }

    fn chance(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
}

/// The scalar values of the literals and of the texts.  The first eight
/// are chosen three times in four: two letters, a digit, a connector, a
/// space, the two line terminators of the flags, and a letter with a
/// mark.  The others are a capital letter, a hyphen, two line terminators
/// that the flags do not have, a combining mark and an emoji.
const ALPHABET: [u32; 14] = [
    0x61, 0x62, 0x31, 0x5F, 0x20, 0x0A, 0x0D, 0xE9, 0x41, 0x2D, 0x85, 0x2028,
    0x301, 0x1F600,
];

const ASCII_CLASSES: [&str; 14] = [
    "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower",
    "print", "punct", "space", "upper", "word", "xdigit",
];

/// The assertions: the name of the abstract syntax, and the two ways of
/// writing each in a pattern (the same twice if there is one).
const ASSERTIONS: [(&str, &str, &str); 10] = [
    ("start", "^", "^"),
    ("end", "$", "$"),
    ("start-of-haystack", "\\A", "\\A"),
    ("end-of-haystack", "\\z", "\\z"),
    ("word-boundary", "\\b", "\\b"),
    ("not-word-boundary", "\\B", "\\B"),
    ("word-start", "\\b{start}", "\\<"),
    ("word-end", "\\b{end}", "\\>"),
    ("word-start-half", "\\b{start-half}", "\\b{start-half}"),
    ("word-end-half", "\\b{end-half}", "\\b{end-half}"),
];

/// The flags that the patterns have: the letter and the name of the
/// abstract syntax.
const FLAGS: [(char, &str); 5] = [
    ('m', "multi-line"),
    ('s', "dot-matches-new-line"),
    ('R', "crlf"),
    ('U', "swap-greed"),
    ('x', "ignore-whitespace"),
];

/// A change of flags: indices in FLAGS, set and cleared.
struct Change {
    set: Vec<usize>,
    clear: Vec<usize>,
}

#[derive(Clone, Copy)]
enum SetOp {
    Intersection,
    Difference,
    SymmetricDifference,
}

enum Set {
    Literal(u32),
    Range(u32, u32),
    Ascii(&'static str, bool),
    Perl(char, bool),
    Bracketed(bool, Box<Set>),
    Union(Vec<Set>),
    Binary(SetOp, Box<Set>, Box<Set>),
}

enum Operator {
    ZeroOrMore,
    OneOrMore,
    ZeroOrOne,
    Exactly(u32),
    AtLeast(u32),
    Between(u32, u32),
}

enum Pattern {
    Empty,
    Literal(u32),
    Dot,
    Perl(char, bool),
    Bracketed(bool, Set),
    /// An index in ASSERTIONS, and whether it is written the second way.
    Assertion(usize, bool),
    Concatenation(Vec<Pattern>),
    Alternation(Vec<Pattern>),
    Repetition(Box<Pattern>, Operator, bool),
    Capture(Box<Pattern>),
    /// The name, whether it is written with (?P<, and the pattern.
    NamedCapture(String, bool, Box<Pattern>),
    Group(Change, Box<Pattern>),
    SetFlags(Change),
}

/// Whether a pattern can match an empty stretch, as far as its form says.
fn nullable(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Empty | Pattern::Assertion(..) | Pattern::SetFlags(_) => true,
        Pattern::Literal(_)
        | Pattern::Dot
        | Pattern::Perl(..)
        | Pattern::Bracketed(..) => false,
        Pattern::Concatenation(items) => items.iter().all(nullable),
        Pattern::Alternation(items) => items.iter().any(nullable),
        Pattern::Repetition(sub, op, _) => match op {
            Operator::ZeroOrMore | Operator::ZeroOrOne => true,
            Operator::Exactly(0)
            | Operator::AtLeast(0)
            | Operator::Between(0, _) => true,
            _ => nullable(sub),
        },
        Pattern::Capture(sub)
        | Pattern::NamedCapture(_, _, sub)
        | Pattern::Group(_, sub) => nullable(sub),
    }
}

/// Whether a pattern has a repetition of a part that can match an empty
/// stretch.
fn repeats_nullable(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Concatenation(items) | Pattern::Alternation(items) => {
            items.iter().any(repeats_nullable)
        }
        Pattern::Repetition(sub, _, _) => {
            nullable(sub) || repeats_nullable(sub)
        }
        Pattern::Capture(sub)
        | Pattern::NamedCapture(_, _, sub)
        | Pattern::Group(_, sub) => repeats_nullable(sub),
        _ => false,
    }
}

/// What the generator keeps from one choice to the next.
struct Generator {
    rng: Rng,
    /// The number of named groups so far, for names that differ.
    names: u32,
    /// Whether the pattern may still get bounds in the wrong order.
    wrong_order: bool,
}

impl Generator {
    fn scalar(&mut self) -> u32 {
        if self.rng.chance(4) {
            ALPHABET[self.rng.below(ALPHABET.len())]
        } else {
            ALPHABET[self.rng.below(8)]
        }
    }

    /// A change of flags, with at least one flag if `some` is true.
    fn change(&mut self, some: bool) -> Change {
        let mut set = Vec::new();
        let mut clear = Vec::new();
        for flag in 0..FLAGS.len() {
            match self.rng.below(6) {
                0 | 1 => set.push(flag),
                2 => clear.push(flag),
                _ => (),
            }
        }
        if some && set.is_empty() && clear.is_empty() {
            set.push(self.rng.below(FLAGS.len()));
        }
        Change { set, clear }
    }

    /// An item of a union: not a union and not a set operation.
    fn set_item(&mut self, depth: usize) -> Set {
        match self.rng.below(if depth == 0 { 7 } else { 9 }) {
            0 | 1 | 2 => Set::Literal(self.scalar()),
            3 | 4 => {
                let low = self.scalar();
                let high = low + self.rng.below(40) as u32;
                if self.wrong_order && low < high && self.rng.chance(2) {
                    self.wrong_order = false;
                    Set::Range(high, low)
                } else {
                    Set::Range(low, high)
                }
            }
            5 => Set::Ascii(
                ASCII_CLASSES[self.rng.below(ASCII_CLASSES.len())],
                self.rng.chance(3),
            ),
            6 => Set::Perl(
                ['d', 's', 'w'][self.rng.below(3)],
                self.rng.chance(3),
            ),
            _ => Set::Bracketed(
                self.rng.chance(3),
                Box::new(self.set(depth - 1)),
            ),
        }
    }

    /// An operand of a set operation that is not itself one: an item or
    /// a union of two or more items.
    fn set_operand(&mut self, depth: usize) -> Set {
        if self.rng.chance(3) {
            let mut items = Vec::new();
            for _ in 0..2 + self.rng.below(2) {
                items.push(self.set_item(depth));
            }
            Set::Union(items)
        } else {
            self.set_item(depth)
        }
    }

    /// What is between the brackets of a class.  A set operation has
    /// another one on its left only, as the crate reads them from left to
    /// right; its right operand, and with && its left one, can be empty.
    fn set(&mut self, depth: usize) -> Set {
        let mut operations = if self.rng.chance(3) {
            1 + self.rng.below(2)
        } else {
            0
        };
        if operations > 0 && self.rng.chance(12) {
            let right = self.set_operand(depth);
            return Set::Binary(
                SetOp::Intersection,
                Box::new(Set::Union(Vec::new())),
                Box::new(right),
            );
        }
        let mut set = self.set_operand(depth);
        while operations > 0 {
            let op = [
                SetOp::Intersection,
                SetOp::Difference,
                SetOp::SymmetricDifference,
            ][self.rng.below(3)];
            let right = if self.rng.chance(12) {
                Set::Union(Vec::new())
            } else {
                self.set_operand(depth)
            };
            set = Set::Binary(op, Box::new(set), Box::new(right));
            operations -= 1;
        }
        set
    }

    /// A pattern that can have a repetition operator after it, or be an
    /// item of a concatenation, as it is.
    fn atom(&mut self, depth: usize, reps: usize, nest: usize) -> Pattern {
        match self.rng.below(if depth == 0 { 12 } else { 18 }) {
            0 | 1 | 2 | 3 => Pattern::Literal(self.scalar()),
            4 | 5 => Pattern::Dot,
            6 => Pattern::Perl(
                ['d', 's', 'w'][self.rng.below(3)],
                self.rng.chance(3),
            ),
            7 | 8 => {
                let negated = self.rng.chance(3);
                let set = self.set(1);
                Pattern::Bracketed(negated, set)
            }
            9 | 10 | 11 => Pattern::Assertion(
                self.rng.below(ASSERTIONS.len()),
                self.rng.chance(2),
            ),
            12 | 13 => Pattern::Capture(Box::new(self.alternation(
                depth - 1,
                reps,
                nest,
            ))),
            14 => {
                self.names += 1;
                let name = format!("n{}", self.names);
                let with_p = self.rng.chance(2);
                let sub = self.alternation(depth - 1, reps, nest);
                Pattern::NamedCapture(name, with_p, Box::new(sub))
            }
            _ => {
                let change = self.change(false);
                let sub = self.alternation(depth - 1, reps, nest);
                Pattern::Group(change, Box::new(sub))
            }
        }
    }

    fn operator(&mut self) -> Operator {
        match self.rng.below(3) {
            0 => Operator::Exactly(self.rng.below(4) as u32),
            1 => Operator::AtLeast(self.rng.below(3) as u32),
            _ => {
                let min = self.rng.below(3) as u32;
                let max = (min + self.rng.below(3) as u32).min(3);
                if self.wrong_order && min < max && self.rng.chance(2) {
                    self.wrong_order = false;
                    Operator::Between(max, min)
                } else {
                    Operator::Between(min, max)
                }
            }
        }
    }

    /// An atom, or a repetition of one.  A repetition is right after
    /// another one only if the two are not read in another way: X*??
    /// is not written for the lazy X? of the greedy X*.  `reps` is how
    /// many repetitions with numbers the item can still be inside, and
    /// `nest` how many repetitions of any kind.  A repetition of a part
    /// that can match an empty stretch is not put around another such
    /// repetition.
    fn item(&mut self, depth: usize, reps: usize, nest: usize) -> Pattern {
        let mut reps = reps;
        let mut nest = nest;
        let mut operators = Vec::new();
        for _ in 0..2 {
            if nest == 0 || !self.rng.chance(3) {
                break;
            }
            nest -= 1;
            let lazy = self.rng.chance(3);
            if reps > 0 && self.rng.chance(3) {
                reps -= 1;
                operators.push((self.operator(), lazy));
            } else {
                let op = match self.rng.below(3) {
                    0 => Operator::ZeroOrMore,
                    1 => Operator::OneOrMore,
                    _ => Operator::ZeroOrOne,
                };
                if let Some((_, false)) = operators.last() {
                    if let Operator::ZeroOrOne = op {
                        break;
                    }
                }
                operators.push((op, lazy));
            }
        }
        let mut pattern = self.atom(depth, reps, nest);
        for (op, lazy) in operators {
            if nullable(&pattern) && repeats_nullable(&pattern) {
                break;
            }
            pattern = Pattern::Repetition(Box::new(pattern), op, lazy);
        }
        pattern
    }

    /// An alternative: empty, one item, an item that changes flags, or a
    /// concatenation of two or more of the last two.
    fn alternative(
        &mut self,
        depth: usize,
        reps: usize,
        nest: usize,
    ) -> Pattern {
        match self.rng.below(12) {
            0 => Pattern::Empty,
            1 => Pattern::SetFlags(self.change(true)),
            2 | 3 | 4 | 5 => self.item(depth, reps, nest),
            _ => {
                let mut items = Vec::new();
                for _ in 0..2 + self.rng.below(3) {
                    if self.rng.chance(6) {
                        items.push(Pattern::SetFlags(self.change(true)));
                    } else {
                        items.push(self.item(depth, reps, nest));
                    }
                }
                Pattern::Concatenation(items)
            }
        }
    }

    fn alternation(
        &mut self,
        depth: usize,
        reps: usize,
        nest: usize,
    ) -> Pattern {
        if self.rng.chance(3) {
            let mut items = Vec::new();
            for _ in 0..2 + self.rng.below(2) {
                items.push(self.alternative(depth, reps, nest));
            }
            Pattern::Alternation(items)
        } else {
            self.alternative(depth, reps, nest)
        }
    }
}

fn written_scalar(cp: u32) -> String {
    match char::from_u32(cp) {
        Some(c) if c.is_ascii_alphanumeric() => c.to_string(),
        _ => format!("\\x{{{cp:X}}}"),
    }
}

fn written_perl(letter: char, negated: bool) -> String {
    let letter = if negated {
        letter.to_ascii_uppercase()
    } else {
        letter
    };
    format!("\\{letter}")
}

fn written_change(change: &Change) -> String {
    let mut s = String::new();
    for &flag in &change.set {
        s.push(FLAGS[flag].0);
    }
    if !change.clear.is_empty() {
        s.push('-');
        for &flag in &change.clear {
            s.push(FLAGS[flag].0);
        }
    }
    s
}

fn written_set(set: &Set) -> String {
    match set {
        Set::Literal(cp) => written_scalar(*cp),
        Set::Range(low, high) => {
            format!("{}-{}", written_scalar(*low), written_scalar(*high))
        }
        Set::Ascii(name, negated) => {
            format!("[:{}{name}:]", if *negated { "^" } else { "" })
        }
        Set::Perl(letter, negated) => written_perl(*letter, *negated),
        Set::Bracketed(negated, set) => {
            format!("[{}{}]", if *negated { "^" } else { "" }, written_set(set))
        }
        Set::Union(items) => items.iter().map(written_set).collect(),
        Set::Binary(op, left, right) => {
            let op = match op {
                SetOp::Intersection => "&&",
                SetOp::Difference => "--",
                SetOp::SymmetricDifference => "~~",
            };
            format!("{}{op}{}", written_set(left), written_set(right))
        }
    }
}

fn written_operator(op: &Operator) -> String {
    match op {
        Operator::ZeroOrMore => String::from("*"),
        Operator::OneOrMore => String::from("+"),
        Operator::ZeroOrOne => String::from("?"),
        Operator::Exactly(n) => format!("{{{n}}}"),
        Operator::AtLeast(n) => format!("{{{n},}}"),
        Operator::Between(n, m) => format!("{{{n},{m}}}"),
    }
}

fn written_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Empty => String::new(),
        Pattern::Literal(cp) => written_scalar(*cp),
        Pattern::Dot => String::from("."),
        Pattern::Perl(letter, negated) => written_perl(*letter, *negated),
        Pattern::Bracketed(negated, set) => {
            format!("[{}{}]", if *negated { "^" } else { "" }, written_set(set))
        }
        Pattern::Assertion(kind, second) => {
            let (_, first_way, second_way) = ASSERTIONS[*kind];
            String::from(if *second { second_way } else { first_way })
        }
        Pattern::Concatenation(items) => {
            items.iter().map(written_pattern).collect()
        }
        Pattern::Alternation(items) => {
            let items: Vec<String> =
                items.iter().map(written_pattern).collect();
            items.join("|")
        }
        Pattern::Repetition(sub, op, lazy) => format!(
            "{}{}{}",
            written_pattern(sub),
            written_operator(op),
            if *lazy { "?" } else { "" }
        ),
        Pattern::Capture(sub) => format!("({})", written_pattern(sub)),
        Pattern::NamedCapture(name, with_p, sub) => format!(
            "(?{}<{name}>{})",
            if *with_p { "P" } else { "" },
            written_pattern(sub)
        ),
        Pattern::Group(change, sub) => {
            format!("(?{}:{})", written_change(change), written_pattern(sub))
        }
        Pattern::SetFlags(change) => format!("(?{})", written_change(change)),
    }
}

fn tree_of_bool(b: bool) -> &'static str {
    if b {
        "t"
    } else {
        "nil"
    }
}

fn tree_of_perl(letter: char) -> &'static str {
    match letter {
        'd' => ":digit",
        's' => ":space",
        _ => ":word",
    }
}

fn tree_of_flags(flags: &[usize]) -> String {
    let names: Vec<String> =
        flags.iter().map(|&flag| format!(":{}", FLAGS[flag].1)).collect();
    format!("({})", names.join(" "))
}

fn tree_of_change(change: &Change) -> String {
    format!(
        "{} {}",
        tree_of_flags(&change.set),
        tree_of_flags(&change.clear)
    )
}

fn tree_of_sets(sets: &[Set]) -> String {
    let trees: Vec<String> = sets.iter().map(tree_of_set).collect();
    trees.join(" ")
}

fn tree_of_set(set: &Set) -> String {
    match set {
        Set::Literal(cp) => format!("(:literal {cp})"),
        Set::Range(low, high) => format!("(:range {low} {high})"),
        Set::Ascii(name, negated) => {
            format!("(:ascii :{name} {})", tree_of_bool(*negated))
        }
        Set::Perl(letter, negated) => format!(
            "(:perl {} {})",
            tree_of_perl(*letter),
            tree_of_bool(*negated)
        ),
        Set::Bracketed(negated, set) => format!(
            "(:bracketed {} {})",
            tree_of_bool(*negated),
            tree_of_set(set)
        ),
        Set::Union(items) => format!("(:union {})", tree_of_sets(items)),
        Set::Binary(op, left, right) => {
            let op = match op {
                SetOp::Intersection => ":intersection",
                SetOp::Difference => ":difference",
                SetOp::SymmetricDifference => ":symmetric-difference",
            };
            format!("({op} {} {})", tree_of_set(left), tree_of_set(right))
        }
    }
}

fn tree_of_operator(op: &Operator) -> String {
    match op {
        Operator::ZeroOrMore => String::from("(:zero-or-more)"),
        Operator::OneOrMore => String::from("(:one-or-more)"),
        Operator::ZeroOrOne => String::from("(:zero-or-one)"),
        Operator::Exactly(n) => format!("(:exactly {n})"),
        Operator::AtLeast(n) => format!("(:at-least {n})"),
        Operator::Between(n, m) => format!("(:between {n} {m})"),
    }
}

fn tree_of_patterns(patterns: &[Pattern]) -> String {
    let trees: Vec<String> = patterns.iter().map(tree_of_pattern).collect();
    trees.join(" ")
}

fn tree_of_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Empty => String::from("(:empty)"),
        Pattern::Literal(cp) => format!("(:literal {cp})"),
        Pattern::Dot => String::from("(:dot)"),
        Pattern::Perl(letter, negated) => format!(
            "(:perl-class {} {})",
            tree_of_perl(*letter),
            tree_of_bool(*negated)
        ),
        Pattern::Bracketed(negated, set) => format!(
            "(:bracketed-class {} {})",
            tree_of_bool(*negated),
            tree_of_set(set)
        ),
        Pattern::Assertion(kind, _) => {
            format!("(:assertion :{})", ASSERTIONS[*kind].0)
        }
        Pattern::Concatenation(items) => {
            format!("(:concatenation {})", tree_of_patterns(items))
        }
        Pattern::Alternation(items) => {
            format!("(:alternation {})", tree_of_patterns(items))
        }
        Pattern::Repetition(sub, op, lazy) => format!(
            "(:repetition {} {} {})",
            tree_of_pattern(sub),
            tree_of_operator(op),
            tree_of_bool(*lazy)
        ),
        Pattern::Capture(sub) => format!("(:capture {})", tree_of_pattern(sub)),
        Pattern::NamedCapture(name, _, sub) => {
            format!("(:named-capture \"{name}\" {})", tree_of_pattern(sub))
        }
        Pattern::Group(change, sub) => format!(
            "(:group {} {})",
            tree_of_change(change),
            tree_of_pattern(sub)
        ),
        Pattern::SetFlags(change) => {
            format!("(:set-flags {})", tree_of_change(change))
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: regex-driver VERSION SEED COUNT > FILE");
        std::process::exit(2);
    }
    let version = tables_version();
    if version != args[1] {
        eprintln!("regex-driver: the crate has the tables of {version}");
        std::process::exit(1);
    }
    let seed: u64 = args[2].parse().expect("SEED is a number");
    let count: usize = args[3].parse().expect("COUNT is a number");
    let rng = Rng(seed.wrapping_mul(2).wrapping_add(0x9E3779B97F4A7C15));
    let mut generator = Generator {
        rng,
        names: 0,
        wrong_order: false,
    };
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut rejected = 0;
    for number in 0..count {
        generator.names = 0;
        generator.wrong_order = generator.rng.chance(8);
        let depth = 1 + generator.rng.below(3);
        let pattern = generator.alternation(depth, 2, 3);
        let written = written_pattern(&pattern);
        let tree = tree_of_pattern(&pattern);
        writeln!(out, "; {number} {written}").unwrap();
        let compiled = match Regex::new(&written) {
            Ok(compiled) => compiled,
            Err(_) => {
                rejected += 1;
                writeln!(out, "({number} {tree} :rejected)").unwrap();
                continue;
            }
        };
        let groups = compiled.captures_len() - 1;
        write!(out, "({number} {tree} {groups}").unwrap();
        for _ in 0..8 {
            let mut text = String::new();
            let mut scalars = Vec::new();
            for _ in 0..generator.rng.below(9) {
                let cp = generator.scalar();
                scalars.push(cp);
                text.push(char::from_u32(cp).unwrap());
            }
            let scalars: Vec<String> =
                scalars.iter().map(|cp| cp.to_string()).collect();
            write!(out, "\n (({}) (", scalars.join(" ")).unwrap();
            let span = |m: regex::Match| {
                let start = text[..m.start()].chars().count();
                let end = text[..m.end()].chars().count();
                format!("({start} {end})")
            };
            let matches: Vec<String> =
                compiled.find_iter(&text).map(span).collect();
            write!(out, "{}) ", matches.join(" ")).unwrap();
            match compiled.captures(&text) {
                None => write!(out, "nil)").unwrap(),
                Some(captures) => {
                    let captures: Vec<String> = (1..=groups)
                        .map(|group| match captures.get(group) {
                            Some(m) => span(m),
                            None => String::from("nil"),
                        })
                        .collect();
                    write!(out, "({}))", captures.join(" ")).unwrap();
                }
            }
        }
        writeln!(out, ")").unwrap();
    }
    out.flush().unwrap();
    eprintln!("{count} patterns, {rejected} rejected, Unicode {version}");
}
