// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write patterns of the crate regex, as the abstract syntax of the ACL2
//! books of kestrel/rust/crates/regex has them, with what the crate does
//! with each: see ../README.md.  The program has two uses.
//!
//! Usage: regex-driver VERSION SEED COUNT > FILE
//!        regex-driver VERSION names < NAMES > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode of the tables of
//! the crate, which is taken to be the newest value of the Age property
//! that the crate accepts in a pattern; the program stops if it is not.
//!
//! Random patterns
//!
//! SEED is a number that starts the pseudorandom choices, and COUNT is
//! the number of patterns.  For each pattern the output has a comment
//! line with its number and the pattern as it is given to the crate, and
//! one ACL2 object:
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
//! values and not bytes.  On the standard error the program writes how
//! many patterns the crate rejected, how many patterns clear the flag u
//! in some change of flags and how many of those the crate rejected, how
//! many patterns set the flag i, and how many patterns have a Unicode
//! class and how many of those the crate rejected.
//!
//! The pattern is written from the same value as the tree, so the
//! comparison also checks how this program writes each form.  A pattern
//! is written without white space; a character is written as itself if
//! it is an ASCII letter or digit, and otherwise as \x{...} or, for
//! some of the characters below 0x100, as \x with two digits.  The tree
//! of a literal outside a bracketed class says which; inside a class the
//! tree does not say, since there it makes no difference.
//!
//! The patterns have the seven flags, in groups and in items that change
//! flags.  The flag u is changed less often than the others, since the
//! crate rejects most patterns in which it is cleared.  The Unicode
//! classes have names from two short lists, some of which the crate does
//! not accept, written with other letter cases, with underscores and
//! hyphens, and with is at the start; they have no white space, which
//! the flag x would take out of a name.  About one pattern in forty has
//! a range of a bracketed class or a repetition whose two bounds are in
//! the wrong order.  To bound the work of the comparison, a pattern is
//! inside at most three repetitions, of which at most two have numbers;
//! a repetition with numbers has at most three repetitions; and a
//! repetition of a part that can match an empty stretch is not inside
//! another such repetition.
//!
//! Names of Unicode classes
//!
//! NAMES is a file of names, such as the one that the function
//! unicode::write-regex-property-names of the book
//! kestrel/unicode/validation/compare-regex-properties writes: each line
//! has a name, or the name of a property, a tab and the name of a value.
//! For each line the program makes three Unicode classes: the names as
//! they are, and two of the ten variants of the function variant, chosen
//! by the number of the line.  It adds the classes of the names of
//! EXTRA_NAMES.  For each class the output has a comment line as above,
//! and one ACL2 object:
//!
//!   (number tree :rejected)
//!   (number tree :set (first . last) ... (first . last))
//!
//! The second form has the scalar values that the class matches, as
//! ranges in increasing order: they are the matches of one or more
//! repetitions of the class in the text of every scalar value in
//! increasing order, where a match that goes across the surrogates is
//! written as two ranges.

use regex::Regex;
use std::env;
use std::io::{self, BufRead, Write};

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

/// The scalar values of the literals and of the texts.  The first ten
/// are chosen three times in four: three small letters and a capital
/// one, a digit, a connector, a space, the two line terminators of the
/// flags, and a letter with a mark.  The others are two capital letters,
/// one of them with a mark, the small letter s, the two characters that
/// are not ASCII and match k and s without regard to case, a hyphen, two
/// line terminators that the flags do not have, a combining mark and an
/// emoji.
const COMMON: usize = 10;
const ALPHABET: [u32; 20] = [
    0x61, 0x62, 0x6B, 0x4B, 0x31, 0x5F, 0x20, 0x0A, 0x0D, 0xE9, 0x41, 0xC9,
    0x73, 0x212A, 0x17F, 0x2D, 0x85, 0x2028, 0x301, 0x1F600,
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

/// The flags: the letter and the name of the abstract syntax.
const FLAGS: [(char, &str); 7] = [
    ('i', "case-insensitive"),
    ('m', "multi-line"),
    ('s', "dot-matches-new-line"),
    ('R', "crlf"),
    ('U', "swap-greed"),
    ('u', "unicode"),
    ('x', "ignore-whitespace"),
];

/// The index of the flag u in FLAGS.
const UNICODE: usize = 5;

/// Names for the Unicode classes of the random patterns: alone, and
/// the name of a property with the name of a value.  The crate does not
/// accept all of them.
const SINGLE_NAMES: [&str; 30] = [
    "L", "Lu", "Ll", "N", "Nd", "P", "Z", "C", "Greek", "Latin", "Common",
    "Alphabetic", "alpha", "Lower", "Upper", "White_Space", "Dash", "Hex",
    "Any", "ASCII", "Assigned", "cf", "sc", "lc", "Bidi_M", "Cs", "Zzzz",
    "CWKCF", "gc", "L&",
];

const VALUED_NAMES: [(&str, &str); 18] = [
    ("gc", "Lu"),
    ("gc", "L"),
    ("General_Category", "Nd"),
    ("gc", "Any"),
    ("sc", "Greek"),
    ("Script", "Latin"),
    ("scx", "Greek"),
    ("age", "3.2"),
    ("age", "V1_1"),
    ("GCB", "Extend"),
    ("WB", "ALetter"),
    ("SB", "Sp"),
    ("gc", "Cs"),
    ("scx", "Zzzz"),
    ("age", "17.0"),
    ("GCB", "XX"),
    ("blk", "Greek"),
    ("Alphabetic", "Yes"),
];

/// Names that are added to those of the file of names: alone, or with a
/// tab between the name of a property and the name of a value.
const EXTRA_NAMES: [&str; 40] = [
    "Any", "ASCII", "Assigned", "gc\tAny", "gc\tASCII", "gc\tAssigned",
    "sc\tAny", "age\tAny", "Any\tY", "L&", "gc\tL&", "is", "isc", "is_c",
    "isC", "i sc", "is c", "iscc", "", "sc\t", "\tGreek", " ", "gc\t ",
    "age\tv32", "age\t3_2", "age\t32", "age\t17.0", "age\tis3.2",
    "age\t1.10", "Is_Is_L", "is\tLu", "isgc\tisLu", "scf", "L.", "l u",
    "Greek\tYes", "L\tYes", "Identifier_Status", "isany", "gcb\tis_extend",
];

/// A Unicode class: one name, or the name of a property and the name of
/// a value, with the way in which the class is written.
struct UnicodeClass {
    name: String,
    value: Option<String>,
    /// Whether the two names are joined by != and not by = or by a colon.
    not_equal: bool,
    /// Whether the two names are joined by a colon.
    colon: bool,
    /// Whether a name of one letter is written without braces.
    bare: bool,
}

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
    /// A character, and whether it is written as \x with two digits.
    Literal(u32, bool),
    Range(u32, u32),
    Ascii(&'static str, bool),
    Perl(char, bool),
    Unicode(UnicodeClass, bool),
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
    /// A character, and whether it is written as \x with two digits.
    Literal(u32, bool),
    Dot,
    Perl(char, bool),
    Unicode(UnicodeClass, bool),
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
        Pattern::Literal(..)
        | Pattern::Dot
        | Pattern::Perl(..)
        | Pattern::Unicode(..)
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

/// Whether a pattern has a change of flags that a test accepts.
fn changes(pattern: &Pattern, test: &dyn Fn(&Change) -> bool) -> bool {
    match pattern {
        Pattern::Concatenation(items) | Pattern::Alternation(items) => {
            items.iter().any(|item| changes(item, test))
        }
        Pattern::Repetition(sub, _, _)
        | Pattern::Capture(sub)
        | Pattern::NamedCapture(_, _, sub) => changes(sub, test),
        Pattern::Group(change, sub) => test(change) || changes(sub, test),
        Pattern::SetFlags(change) => test(change),
        _ => false,
    }
}

/// Whether a set of a bracketed class has a Unicode class.
fn set_has_unicode(set: &Set) -> bool {
    match set {
        Set::Unicode(..) => true,
        Set::Bracketed(_, set) => set_has_unicode(set),
        Set::Union(items) => items.iter().any(set_has_unicode),
        Set::Binary(_, left, right) => {
            set_has_unicode(left) || set_has_unicode(right)
        }
        _ => false,
    }
}

/// Whether a pattern has a Unicode class.
fn has_unicode(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Unicode(..) => true,
        Pattern::Bracketed(_, set) => set_has_unicode(set),
        Pattern::Concatenation(items) | Pattern::Alternation(items) => {
            items.iter().any(has_unicode)
        }
        Pattern::Repetition(sub, _, _)
        | Pattern::Capture(sub)
        | Pattern::NamedCapture(_, _, sub)
        | Pattern::Group(_, sub) => has_unicode(sub),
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
            ALPHABET[self.rng.below(COMMON)]
        }
    }

    /// A change of flags, with at least one flag if `some` is true.
    fn change(&mut self, some: bool) -> Change {
        let mut set = Vec::new();
        let mut clear = Vec::new();
        for flag in 0..FLAGS.len() {
            let choice = if flag == UNICODE {
                match self.rng.below(24) {
                    0 | 1 => 0,
                    2 | 3 | 4 => 2,
                    _ => 3,
                }
            } else {
                self.rng.below(6)
            };
            match choice {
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

    /// A name with other letter cases, underscores, hyphens or is at the
    /// start, and without white space.
    fn respelled(&mut self, name: &str) -> String {
        let mut name = match self.rng.below(6) {
            0 => name.to_ascii_lowercase(),
            1 => name.to_ascii_uppercase(),
            _ => String::from(name),
        };
        if self.rng.chance(6) && name.len() > 1 {
            name.insert(1, ['_', '-'][self.rng.below(2)]);
        }
        if self.rng.chance(8) {
            name.push('_');
        }
        match self.rng.below(16) {
            0 => format!("is{name}"),
            1 => format!("Is_{name}"),
            2 => format!("isis{name}"),
            _ => name,
        }
    }

    fn unicode_class(&mut self) -> UnicodeClass {
        if self.rng.chance(2) {
            let name = SINGLE_NAMES[self.rng.below(SINGLE_NAMES.len())];
            let bare = name.len() == 1 && self.rng.chance(2);
            UnicodeClass {
                name: if bare {
                    String::from(name)
                } else {
                    self.respelled(name)
                },
                value: None,
                not_equal: false,
                colon: false,
                bare,
            }
        } else {
            let (name, value) =
                VALUED_NAMES[self.rng.below(VALUED_NAMES.len())];
            UnicodeClass {
                name: self.respelled(name),
                value: Some(self.respelled(value)),
                not_equal: self.rng.chance(4),
                colon: self.rng.chance(3),
                bare: false,
            }
        }
    }

    /// An item of a union: not a union and not a set operation.
    fn set_item(&mut self, depth: usize) -> Set {
        match self.rng.below(if depth == 0 { 8 } else { 10 }) {
            7 => Set::Unicode(self.unicode_class(), self.rng.chance(3)),
            0 | 1 | 2 => {
                let cp = self.scalar();
                Set::Literal(cp, cp < 0x100 && self.rng.chance(5))
            }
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
        match self.rng.below(if depth == 0 { 14 } else { 20 }) {
            12 | 13 => {
                Pattern::Unicode(self.unicode_class(), self.rng.chance(3))
            }
            0 | 1 | 2 | 3 => {
                let cp = self.scalar();
                Pattern::Literal(cp, cp < 0x100 && self.rng.chance(5))
            }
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
            14 | 15 => Pattern::Capture(Box::new(self.alternation(
                depth - 1,
                reps,
                nest,
            ))),
            16 => {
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

fn written_literal(cp: u32, fixed_hex: bool) -> String {
    if fixed_hex {
        format!("\\x{cp:02X}")
    } else {
        written_scalar(cp)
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

fn written_unicode(class: &UnicodeClass, negated: bool) -> String {
    let p = if negated { 'P' } else { 'p' };
    match &class.value {
        None if class.bare => format!("\\{p}{}", class.name),
        None => format!("\\{p}{{{}}}", class.name),
        Some(value) => {
            let op = if class.not_equal {
                "!="
            } else if class.colon {
                ":"
            } else {
                "="
            };
            format!("\\{p}{{{}{op}{value}}}", class.name)
        }
    }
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
        Set::Literal(cp, fixed_hex) => written_literal(*cp, *fixed_hex),
        Set::Range(low, high) => {
            format!("{}-{}", written_scalar(*low), written_scalar(*high))
        }
        Set::Ascii(name, negated) => {
            format!("[:{}{name}:]", if *negated { "^" } else { "" })
        }
        Set::Perl(letter, negated) => written_perl(*letter, *negated),
        Set::Unicode(class, negated) => written_unicode(class, *negated),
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
        Pattern::Literal(cp, fixed_hex) => written_literal(*cp, *fixed_hex),
        Pattern::Dot => String::from("."),
        Pattern::Perl(letter, negated) => written_perl(*letter, *negated),
        Pattern::Unicode(class, negated) => written_unicode(class, *negated),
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

/// A string as ACL2 reads it.
fn lisp_string(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

fn tree_of_unicode(class: &UnicodeClass) -> String {
    match &class.value {
        None => format!("(:property {})", lisp_string(&class.name)),
        Some(value) => format!(
            "(:property-value {} {} {})",
            lisp_string(&class.name),
            lisp_string(value),
            tree_of_bool(class.not_equal)
        ),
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
        Set::Literal(cp, _) => format!("(:literal {cp})"),
        Set::Range(low, high) => format!("(:range {low} {high})"),
        Set::Ascii(name, negated) => {
            format!("(:ascii :{name} {})", tree_of_bool(*negated))
        }
        Set::Perl(letter, negated) => format!(
            "(:perl {} {})",
            tree_of_perl(*letter),
            tree_of_bool(*negated)
        ),
        Set::Unicode(class, negated) => format!(
            "(:unicode {} {})",
            tree_of_unicode(class),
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
        Pattern::Literal(cp, fixed_hex) => {
            format!("(:literal {cp} {})", tree_of_bool(*fixed_hex))
        }
        Pattern::Dot => String::from("(:dot)"),
        Pattern::Perl(letter, negated) => format!(
            "(:perl-class {} {})",
            tree_of_perl(*letter),
            tree_of_bool(*negated)
        ),
        Pattern::Unicode(class, negated) => format!(
            "(:unicode-class {} {})",
            tree_of_unicode(class),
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

/// A variant of the names of a line: the pattern to write and its tree.
/// `kind` is from 0 to 9, and `odd` chooses between two ways of 8.
fn variant(name: &str, value: Option<&str>, kind: usize, odd: bool) -> Pattern {
    let middle = |s: &str, c: char| {
        let at = s.len() / 2;
        format!("{}{c}{}", &s[..at], &s[at..])
    };
    let both = |f: &dyn Fn(&str) -> String| (f(name), value.map(f));
    let (name, value) = match kind {
        0 => both(&|s| s.to_ascii_lowercase()),
        1 => both(&|s| s.to_ascii_uppercase()),
        2 => both(&|s| {
            let s = middle(s, ' ');
            let first = s.chars().next().map_or(0, |c| c.len_utf8());
            format!("{}_{}-", &s[..first], &s[first..])
        }),
        3 => (format!("is{name}"), value.map(String::from)),
        4 => match value {
            None => (format!("IS{name}"), None),
            Some(value) => (String::from(name), Some(format!("Is_{value}"))),
        },
        5 => match value {
            None => (format!("isis{name}"), None),
            Some(value) => (String::from(name), Some(format!("isis{value}"))),
        },
        6 => (format!(" is{name}"), value.map(String::from)),
        7 => match value {
            None => (middle(name, '\t'), None),
            Some(value) => (String::from(name), Some(middle(value, '\t'))),
        },
        _ => (String::from(name), value.map(String::from)),
    };
    let class = UnicodeClass {
        not_equal: kind == 8 && value.is_some() && odd,
        colon: kind == 8 && value.is_some() && !odd,
        bare: false,
        name,
        value,
    };
    let pattern = Pattern::Unicode(class, kind == 8);
    if kind == 9 {
        let change = Change {
            set: vec![0],
            clear: Vec::new(),
        };
        Pattern::Group(change, Box::new(pattern))
    } else {
        pattern
    }
}

/// Write the comment line and the object of a class: see the comment at
/// the start of this file.
fn write_set(
    out: &mut impl Write,
    number: usize,
    pattern: &Pattern,
    text: &str,
) -> bool {
    let written = written_pattern(pattern);
    let tree = tree_of_pattern(pattern);
    let shown = written.replace('\t', "<tab>");
    writeln!(out, "; {number} {shown}").unwrap();
    let compiled = match Regex::new(&format!("(?:{written})+")) {
        Ok(compiled) => compiled,
        Err(_) => {
            writeln!(out, "({number} {tree} :rejected)").unwrap();
            return false;
        }
    };
    write!(out, "({number} {tree} :set").unwrap();
    for m in compiled.find_iter(text) {
        let first = m.as_str().chars().next().unwrap() as u32;
        let last = m.as_str().chars().next_back().unwrap() as u32;
        if first < 0xD800 && last > 0xDFFF {
            write!(out, " ({first} . 55295) (57344 . {last})").unwrap();
        } else {
            write!(out, " ({first} . {last})").unwrap();
        }
    }
    writeln!(out, ")").unwrap();
    true
}

fn names(version: &str) {
    let text: String = (0..=0x10FFFF).filter_map(char::from_u32).collect();
    let mut lines: Vec<String> =
        io::stdin().lock().lines().map(|line| line.unwrap()).collect();
    let from_file = lines.len();
    lines.extend(EXTRA_NAMES.iter().map(|s| String::from(*s)));
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut number = 0;
    let mut accepted = 0;
    for (index, line) in lines.iter().enumerate() {
        let (name, value) = match line.split_once('\t') {
            Some((name, value)) => (name, Some(value)),
            None => (line.as_str(), None),
        };
        let first = index % 10;
        let second = (first + 1 + (index / 10) % 9) % 10;
        for kind in [10, first, second] {
            let pattern = variant(name, value, kind, index % 2 == 1);
            if write_set(&mut out, number, &pattern, &text) {
                accepted += 1;
            }
            number += 1;
        }
    }
    out.flush().unwrap();
    eprintln!(
        "{from_file} lines and {} more: {number} classes, {accepted} accepted",
        EXTRA_NAMES.len()
    );
    eprintln!("Unicode {version}");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 && !(args.len() == 3 && args[2] == "names") {
        eprintln!("usage: regex-driver VERSION SEED COUNT > FILE");
        eprintln!("       regex-driver VERSION names < NAMES > FILE");
        std::process::exit(2);
    }
    let version = tables_version();
    if version != args[1] {
        eprintln!("regex-driver: the crate has the tables of {version}");
        std::process::exit(1);
    }
    if args.len() == 3 {
        names(&version);
        return;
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
    let mut ascii = 0;
    let mut ascii_rejected = 0;
    let mut caseless = 0;
    let mut unicode = 0;
    let mut unicode_rejected = 0;
    for number in 0..count {
        generator.names = 0;
        generator.wrong_order = generator.rng.chance(8);
        let depth = 1 + generator.rng.below(3);
        let pattern = generator.alternation(depth, 2, 3);
        let written = written_pattern(&pattern);
        let tree = tree_of_pattern(&pattern);
        writeln!(out, "; {number} {written}").unwrap();
        let clears_u = changes(&pattern, &|c| c.clear.contains(&UNICODE));
        if clears_u {
            ascii += 1;
        }
        if changes(&pattern, &|c| c.set.contains(&0)) {
            caseless += 1;
        }
        let with_class = has_unicode(&pattern);
        if with_class {
            unicode += 1;
        }
        let compiled = match Regex::new(&written) {
            Ok(compiled) => compiled,
            Err(_) => {
                rejected += 1;
                if clears_u {
                    ascii_rejected += 1;
                }
                if with_class {
                    unicode_rejected += 1;
                }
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
    eprintln!(
        "{ascii} patterns clear the flag u, {ascii_rejected} of them rejected"
    );
    eprintln!("{caseless} patterns set the flag i");
    eprintln!(
        "{unicode} patterns have a Unicode class, {unicode_rejected} of \
         them rejected"
    );
}
