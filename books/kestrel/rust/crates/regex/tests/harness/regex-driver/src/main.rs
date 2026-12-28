// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write patterns of the crate regex, as the abstract syntax of the ACL2
//! books of kestrel/rust/crates/regex has them, with what the crate does
//! with each: see ../README.md.  The program has these uses.
//!
//! Usage: regex-driver VERSION SEED COUNT > FILE
//!        regex-driver VERSION cases CASES > FILE
//!        regex-driver VERSION names < NAMES > FILE
//!        regex-driver VERSION keys NAMES-RS VALUES-RS > NAMES
//!        regex-driver VERSION tables > FILE
//!        regex-driver VERSION texts SEED COUNT [trees] > FILE
//!        regex-driver VERSION verdicts TEXTS [trees] > FILE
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
//!   (number tree parsed :rejected)
//!   (number tree parsed :too-big)
//!
//! if Regex::new rejects the pattern, with a syntax error or because the
//! compiled pattern is too big, and otherwise
//!
//!   (number tree parsed names (text is-match find matches captures) ...)
//!
//! where tree is the pattern in the notation that the book ../driver.lisp
//! reads (see the functions tree_of_set and tree_of_pattern); parsed is
//! nil if the parser of the crate regex-syntax rejects the pattern as it
//! is written, and otherwise the syntax tree that it makes, with the
//! comments of the pattern, in the notation of the module tree; names is
//! the list of what capture_names gives, a string or nil for each group
//! from the group 0, so that its length is captures_len(); each text is
//! a list of scalar values; is-match is t or nil, the result of
//! is_match; find is nil or the (start end) of the match that find
//! returns; matches is the list of the (start end) of the matches that
//! find_iter returns; and captures is nil if Regex::captures finds no
//! match and otherwise a list with, for each group from the group 0, nil
//! if the group did not match and (start end) if it did.  Each start and
//! each end is an offset in the bytes of the text, as the crate returns
//! it.  On the standard error the program writes how
//! many patterns the crate rejected, how many patterns clear the flag u
//! in some change of flags and how many of those the crate rejected, how
//! many patterns set the flag i, how many patterns have a Unicode
//! class and how many of those the crate rejected, and how many patterns
//! were given each fault and how many of those the crate rejected.  Then
//! it writes how many patterns the parser of regex-syntax rejected and
//! how many its translator rejected, by the kind of the error; how many
//! patterns Regex::new rejected with a syntax error without the parser or
//! the translator rejecting them, or the other way round; and which
//! variants of the enums of the syntax tree were in no tree.
//!
//! The pattern is written from the same value as the tree, and the
//! syntax tree is what the crate reads in the pattern, so the comparison
//! of the two checks how this program writes each form.  A pattern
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
//! the wrong order.  About one pattern in eight is given one of the
//! other things for which the parser of the crate rejects a pattern (see
//! Fault), where the pattern has a place for it.  To bound the work of
//! the comparison, a pattern is
//! inside at most three repetitions, of which at most two have numbers;
//! a repetition with numbers has at most three repetitions; and a
//! repetition of a part that can match an empty stretch is not inside
//! another such repetition.
//!
//! Patterns from a file
//!
//! CASES is a file with a line for each pattern: the pattern and texts,
//! with a tab between two of them, each as its scalar values in
//! hexadecimal digits with a space between two of them.  The script
//! ../toml-cases.py writes such a file.  The output is as for the random
//! patterns, with the texts of the file, and with
//!
//!   (:text scalar ...)
//!
//! as the tree: the pattern as it was given, since the program has no
//! tree of its own for it.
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
//!   (number tree parsed :rejected)
//!   (number tree parsed :set (first . last) ... (first . last))
//!
//! The second form has the scalar values that the class matches, as
//! ranges in increasing order: they are the matches of one or more
//! repetitions of the class in the text of every scalar value in
//! increasing order, where a match that goes across the surrogates is
//! written as two ranges.
//!
//! Keys of the tables of names of the crate
//!
//! NAMES-RS and VALUES-RS are the files property_names.rs and
//! property_values.rs of the directory src/unicode_tables of the source
//! of the crate regex-syntax, which cargo keeps under its registry.  The
//! output is a file of names for the use above: every key of a property,
//! alone and with the value yes; every key of a value of
//! General_Category and of Script, alone; and every key of a value with
//! every key of its property, and with one key of each of the other
//! properties that have values.
//!
//! Tables
//!
//! The output has, in the second form above, the classes \d, \s and \w,
//! and the literal of each scalar value that matches other scalar values
//! under the flag i; and before those literals one object
//!
//!   (number :case-variants scalar ...)
//!
//! with all the scalar values that have such others, in increasing order,
//! by the simple case folding of the crate regex-syntax (the method
//! try_case_fold_simple of its type ClassUnicode).
//!
//! Texts for the grammar
//!
//! The last two uses are for the comparison of the grammar of the
//! patterns with the parser of the crate: the output has, for each of
//! COUNT random texts, or for each text of the file TEXTS, whether the
//! parser accepts it, and if not the kind of its error.  With the word
//! trees, it also has the syntax tree of each text that the parser
//! accepts, and what Regex::new does with that text.  See the module
//! texts.

mod texts;
mod tree;

use regex::Regex;
use regex_syntax::ast::parse::{Parser, ParserBuilder};
use regex_syntax::hir::translate::Translator;
use regex_syntax::hir::{ClassUnicode, ClassUnicodeRange};
use std::collections::BTreeMap;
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
    Exactly(u64),
    AtLeast(u64),
    Between(u64, u64),
}

/// Something for which the parser of the crate rejects a pattern, or the
/// crate finds the compiled pattern too big, that a pattern can be given.
#[derive(Clone, Copy, PartialEq)]
enum Fault {
    /// A repetition of an item that changes flags, or of nothing.
    RepeatedFlags,
    /// A change of flags with a flag twice.
    FlagTwice,
    /// An item that changes no flag.
    NoFlag,
    /// Two capture groups with the same name, or with names that differ
    /// in the case of a letter and are two names for the crate.
    SameName,
    /// A number of a repetition near 4,294,967,296: that number or more
    /// is a syntax error, and the one before it makes the pattern too big.
    BigNumber,
    /// Parts nested about as deep as the limit of 250.
    Deep,
}

const FAULTS: [(Fault, &str); 6] = [
    (Fault::RepeatedFlags, "a repetition of a change of flags or nothing"),
    (Fault::FlagTwice, "a flag twice in a change of flags"),
    (Fault::NoFlag, "an item that changes no flag"),
    (Fault::SameName, "two groups with the same name"),
    (Fault::BigNumber, "a number of a repetition near 4294967296"),
    (Fault::Deep, "nesting near the limit"),
];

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

/// How deep the parts of a set are nested, as the parser counts it.
fn set_nesting(set: &Set) -> usize {
    match set {
        Set::Bracketed(_, set) => 1 + set_nesting(set),
        Set::Union(items) => {
            let deepest = items.iter().map(set_nesting).max().unwrap_or(0);
            deepest + if items.len() > 1 { 1 } else { 0 }
        }
        Set::Binary(_, left, right) => {
            1 + set_nesting(left).max(set_nesting(right))
        }
        _ => 0,
    }
}

/// How deep the parts of a pattern are nested, as the parser counts it.
/// The program uses this only to choose how much to put around a
/// pattern; whether the pattern is too deep is for the crate to say.
fn nesting(pattern: &Pattern) -> usize {
    match pattern {
        Pattern::Bracketed(_, set) => 1 + set_nesting(set),
        Pattern::Concatenation(items) | Pattern::Alternation(items) => {
            let deepest = items.iter().map(nesting).max().unwrap_or(0);
            deepest + if items.len() > 1 { 1 } else { 0 }
        }
        Pattern::Repetition(sub, _, _)
        | Pattern::Capture(sub)
        | Pattern::NamedCapture(_, _, sub)
        | Pattern::Group(_, sub) => 1 + nesting(sub),
        _ => 0,
    }
}

/// What the generator keeps from one choice to the next.
struct Generator {
    rng: Rng,
    /// The number of named groups so far, for names that differ.
    names: u32,
    /// Whether the pattern may still get bounds in the wrong order.
    wrong_order: bool,
    /// The fault that the pattern may still get.
    fault: Option<Fault>,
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
        if self.fault == Some(Fault::FlagTwice)
            && !(set.is_empty() && clear.is_empty())
        {
            self.fault = None;
            let all: Vec<usize> =
                set.iter().chain(clear.iter()).copied().collect();
            let flag = all[self.rng.below(all.len())];
            if self.rng.chance(2) {
                set.push(flag);
            } else {
                clear.push(flag);
            }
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
                let mut name = format!("n{}", self.names);
                if self.fault == Some(Fault::SameName) && self.names > 1 {
                    self.fault = None;
                    name = String::from("n1");
                }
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
            0 => Operator::Exactly(self.rng.below(4) as u64),
            1 => Operator::AtLeast(self.rng.below(3) as u64),
            _ => {
                let min = self.rng.below(3) as u64;
                let max = (min + self.rng.below(3) as u64).min(3);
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
        if self.fault == Some(Fault::BigNumber) && !nullable(&pattern) {
            self.fault = None;
            let big = 1u64 << 32;
            let op = match self.rng.below(5) {
                0 => Operator::Exactly(big),
                1 => Operator::AtLeast(big + self.rng.below(9) as u64),
                2 => Operator::Between(self.rng.below(3) as u64, big),
                3 => Operator::Between(big, big + 1),
                _ => Operator::Exactly(big - 1),
            };
            let lazy = self.rng.chance(3);
            return Pattern::Repetition(Box::new(pattern), op, lazy);
        }
        for (op, lazy) in operators {
            if nullable(&pattern) && repeats_nullable(&pattern) {
                break;
            }
            pattern = Pattern::Repetition(Box::new(pattern), op, lazy);
        }
        pattern
    }

    /// An item that changes flags, with the faults that it can have: no
    /// flag, or a repetition operator after it.
    fn set_flags(&mut self) -> Pattern {
        if self.fault == Some(Fault::NoFlag) {
            self.fault = None;
            return Pattern::SetFlags(Change {
                set: Vec::new(),
                clear: Vec::new(),
            });
        }
        let item = Pattern::SetFlags(self.change(true));
        if self.fault == Some(Fault::RepeatedFlags) {
            self.fault = None;
            let op = self.operator();
            return Pattern::Repetition(Box::new(item), op, false);
        }
        item
    }

    /// A set nested `levels` bracketed classes deep, each of them an item
    /// of a union or an operand of a set operation.
    fn deep_set(&mut self, levels: usize) -> Set {
        let mut set = Set::Literal(self.scalar(), false);
        for _ in 0..levels {
            let inner = Set::Bracketed(false, Box::new(set));
            let other = Set::Literal(self.scalar(), false);
            set = match self.rng.below(3) {
                0 => inner,
                1 => Set::Union(vec![other, inner]),
                _ => Set::Binary(
                    SetOp::SymmetricDifference,
                    Box::new(other),
                    Box::new(inner),
                ),
            };
        }
        set
    }

    /// A pattern around `pattern` that is nested `target` deep, or one
    /// more: groups, some of them an item of a concatenation or of an
    /// alternation, and at most one of them repeated.
    fn deepened(&mut self, pattern: Pattern, target: usize) -> Pattern {
        let mut pattern = pattern;
        let mut repeated = nullable(&pattern) && repeats_nullable(&pattern);
        while nesting(&pattern) < target {
            let group = match self.rng.below(4) {
                0 => Pattern::Capture(Box::new(pattern)),
                1 => {
                    self.names += 1;
                    let name = format!("n{}", self.names);
                    Pattern::NamedCapture(name, false, Box::new(pattern))
                }
                _ => Pattern::Group(
                    Change {
                        set: Vec::new(),
                        clear: Vec::new(),
                    },
                    Box::new(pattern),
                ),
            };
            let literal = Pattern::Literal(self.scalar(), false);
            pattern = match self.rng.below(8) {
                0 => Pattern::Concatenation(vec![group, literal]),
                1 => Pattern::Concatenation(vec![literal, group]),
                2 => Pattern::Alternation(vec![group, literal]),
                3 if !repeated => {
                    repeated = true;
                    let op = if self.rng.chance(2) {
                        Operator::ZeroOrOne
                    } else {
                        Operator::Exactly(1)
                    };
                    Pattern::Repetition(Box::new(group), op, false)
                }
                _ => group,
            };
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
            0 if self.fault == Some(Fault::RepeatedFlags) => {
                self.fault = None;
                let op = self.operator();
                Pattern::Repetition(Box::new(Pattern::Empty), op, false)
            }
            0 => Pattern::Empty,
            1 => self.set_flags(),
            2 | 3 | 4 | 5 => self.item(depth, reps, nest),
            _ => {
                let mut items = Vec::new();
                for _ in 0..2 + self.rng.below(3) {
                    if self.rng.chance(6) {
                        items.push(self.set_flags());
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

/// The name of a variant, from the text that its Debug gives.
fn variant_name(kind: &dyn std::fmt::Debug) -> String {
    let text = format!("{kind:?}");
    text.chars().take_while(|c| c.is_ascii_alphanumeric()).collect()
}

/// The parser and the translator of the crate regex-syntax, with the
/// options that Regex::new gives them, which are their default ones; the
/// writer of the trees; and what is counted for the standard error.
struct Parses {
    parser: Parser,
    writer: tree::Writer,
    /// The patterns that the parser rejected, by the kind of the error.
    parse_errors: BTreeMap<String, usize>,
    /// The patterns that the parser accepted and the translator
    /// rejected, by the kind of the error.
    translate_errors: BTreeMap<String, usize>,
    /// The patterns for which Regex::new and regex-syntax disagreed.
    disagreements: usize,
}

impl Parses {
    fn new() -> Parses {
        Parses {
            parser: ParserBuilder::new().build(),
            writer: tree::Writer::new(),
            parse_errors: BTreeMap::new(),
            translate_errors: BTreeMap::new(),
            disagreements: 0,
        }
    }

    /// The tree that the parser makes of a pattern, with its comments, in
    /// the notation of the module tree; or nil if the parser rejects the
    /// pattern.  `syntax_error` says whether Regex::new rejected the
    /// pattern with a syntax error, which it should do exactly when the
    /// parser or the translator rejects it.
    fn parsed(&mut self, pattern: &str, syntax_error: bool) -> String {
        let (text, rejected) = match self.parser.parse_with_comments(pattern) {
            Err(error) => {
                let kind = variant_name(error.kind());
                *self.parse_errors.entry(kind).or_insert(0) += 1;
                (String::from("nil"), true)
            }
            Ok(parsed) => {
                let translated =
                    Translator::new().translate(pattern, &parsed.ast);
                if let Err(error) = &translated {
                    let kind = variant_name(error.kind());
                    *self.translate_errors.entry(kind).or_insert(0) += 1;
                }
                let text = tree::tree_of(&parsed, &mut self.writer);
                (text, translated.is_err())
            }
        };
        if rejected != syntax_error {
            self.disagreements += 1;
            eprintln!("regex-driver: Regex::new and regex-syntax: {pattern}");
        }
        text
    }

    /// Write the counts.  `variants` says whether to write which variants
    /// of the trees were written, for the uses in which the patterns
    /// have every form.
    fn report(&self, variants: bool) {
        let list = |errors: &BTreeMap<String, usize>| {
            let parts: Vec<String> = errors
                .iter()
                .map(|(kind, count)| format!("{kind} {count}"))
                .collect();
            format!("{}: {}", errors.values().sum::<usize>(), parts.join(", "))
        };
        eprintln!("rejected by the parser: {}", list(&self.parse_errors));
        eprintln!(
            "rejected by the translator: {}",
            list(&self.translate_errors)
        );
        eprintln!(
            "{} patterns on which Regex::new and regex-syntax disagree",
            self.disagreements
        );
        if !variants {
            return;
        }
        let unseen: Vec<String> = tree::VARIANTS
            .iter()
            .filter(|variant| !self.writer.seen.contains_key(*variant))
            .map(|(name, keyword)| format!("{name} {keyword}"))
            .collect();
        eprintln!(
            "{} of the {} variants of the trees were written; not written: {}",
            tree::VARIANTS.len() - unseen.len(),
            tree::VARIANTS.len(),
            unseen.join(", ")
        );
    }
}

/// Whether an error of Regex::new is a syntax error.
fn is_syntax_error(error: &regex::Error) -> bool {
    !matches!(error, regex::Error::CompiledTooBig(_))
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
    parses: &mut Parses,
    number: usize,
    pattern: &Pattern,
    text: &str,
) -> bool {
    let written = written_pattern(pattern);
    let tree = tree_of_pattern(pattern);
    let shown = written.replace('\t', "<tab>");
    writeln!(out, "; {number} {shown}").unwrap();
    let compiled = Regex::new(&format!("(?:{written})+"));
    let parsed = parses.parsed(&written, compiled.is_err());
    let compiled = match compiled {
        Ok(compiled) => compiled,
        Err(_) => {
            writeln!(out, "({number} {tree} {parsed} :rejected)").unwrap();
            return false;
        }
    };
    write!(out, "({number} {tree} {parsed} :set").unwrap();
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
    let mut parses = Parses::new();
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
            if write_set(&mut out, &mut parses, number, &pattern, &text) {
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
    parses.report(false);
    eprintln!("Unicode {version}");
}

/// The pairs ("key", "name") of the lines of a table of names of the
/// crate regex-syntax, each with the name of the property whose values
/// the table has, if the line is in such a table.
fn table_pairs(file: &str) -> Vec<(Option<String>, String, String)> {
    let text = std::fs::read_to_string(file)
        .unwrap_or_else(|e| panic!("cannot read {file}: {e}"));
    let property = Regex::new(r#"^\s*"([A-Za-z_]+)",$"#).unwrap();
    let pair = Regex::new(r#"^\s*\("([^"]*)", "([^"]*)"\),$"#).unwrap();
    let mut current = None;
    let mut pairs = Vec::new();
    for line in text.lines() {
        if let Some(found) = property.captures(line) {
            current = Some(String::from(&found[1]));
        } else if let Some(found) = pair.captures(line) {
            pairs.push((
                current.clone(),
                String::from(&found[1]),
                String::from(&found[2]),
            ));
        }
    }
    pairs
}

fn keys(names_file: &str, values_file: &str) {
    let properties = table_pairs(names_file);
    let values = table_pairs(values_file);
    let keys_of = |property: &str| -> Vec<&str> {
        properties
            .iter()
            .filter(|(_, _, name)| name == property)
            .map(|(_, key, _)| key.as_str())
            .collect()
    };
    let mut with_values: Vec<&str> = Vec::new();
    for (property, _, _) in &values {
        let property = property.as_deref().expect("a property of values");
        if !with_values.contains(&property) {
            with_values.push(property);
        }
    }
    let mut lines = Vec::new();
    for (_, key, _) in &properties {
        lines.push(key.clone());
        lines.push(format!("{key}\tyes"));
    }
    for (property, value, _) in &values {
        let property = property.as_deref().unwrap();
        if property == "General_Category" || property == "Script" {
            lines.push(value.clone());
        }
        for key in keys_of(property) {
            lines.push(format!("{key}\t{value}"));
        }
        for other in &with_values {
            lines.push(format!("{}\t{value}", keys_of(other)[0]));
        }
    }
    let mut seen = std::collections::HashSet::new();
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut count = 0;
    for line in &lines {
        if seen.insert(line) {
            writeln!(out, "{line}").unwrap();
            count += 1;
        }
    }
    out.flush().unwrap();
    eprintln!(
        "{} keys of properties, {} keys of values of {} properties, \
         {count} lines",
        properties.len(),
        values.len(),
        with_values.len()
    );
}

fn tables(version: &str) {
    let text: String = (0..=0x10FFFF).filter_map(char::from_u32).collect();
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut parses = Parses::new();
    let mut number = 0;
    for letter in ['d', 's', 'w'] {
        let class = Pattern::Perl(letter, false);
        assert!(write_set(&mut out, &mut parses, number, &class, &text));
        number += 1;
    }
    let mut variants = Vec::new();
    for c in text.chars() {
        let mut class = ClassUnicode::new([ClassUnicodeRange::new(c, c)]);
        class.try_case_fold_simple().expect("the feature unicode-case");
        let ranges = class.ranges();
        if !(ranges.len() == 1 && ranges[0].start() == ranges[0].end()) {
            variants.push(c as u32);
        }
    }
    let list: Vec<String> = variants.iter().map(|cp| cp.to_string()).collect();
    writeln!(out, "({number} :case-variants {})", list.join(" ")).unwrap();
    number += 1;
    for &cp in &variants {
        let change = Change {
            set: vec![0],
            clear: Vec::new(),
        };
        let literal = Pattern::Literal(cp, false);
        let pattern = Pattern::Group(change, Box::new(literal));
        assert!(write_set(&mut out, &mut parses, number, &pattern, &text));
        number += 1;
    }
    out.flush().unwrap();
    eprintln!(
        "{} scalar values match others under the flag i; {number} objects",
        variants.len()
    );
    parses.report(false);
    eprintln!("Unicode {version}");
}

/// The list of what capture_names gives: a string or nil for each group.
fn names_of(compiled: &Regex) -> String {
    let names: Vec<String> = compiled
        .capture_names()
        .map(|name| name.map_or(String::from("nil"), lisp_string))
        .collect();
    assert_eq!(names.len(), compiled.captures_len());
    format!("({})", names.join(" "))
}

/// Write what four methods of a compiled pattern return for a text: see
/// the comment at the start of this file.
fn write_text(out: &mut impl Write, compiled: &Regex, text: &str) {
    let scalars: Vec<String> =
        text.chars().map(|c| (c as u32).to_string()).collect();
    let span = |m: regex::Match| format!("({} {})", m.start(), m.end());
    let option =
        |m: Option<regex::Match>| m.map_or(String::from("nil"), span);
    write!(
        out,
        "\n (({}) {} {} (",
        scalars.join(" "),
        tree_of_bool(compiled.is_match(text)),
        option(compiled.find(text))
    )
    .unwrap();
    let matches: Vec<String> = compiled.find_iter(text).map(span).collect();
    write!(out, "{}) ", matches.join(" ")).unwrap();
    match compiled.captures(text) {
        None => write!(out, "nil)").unwrap(),
        Some(captures) => {
            assert_eq!(captures.len(), compiled.captures_len());
            let captures: Vec<String> = (0..captures.len())
                .map(|group| option(captures.get(group)))
                .collect();
            write!(out, "({}))", captures.join(" ")).unwrap();
        }
    }
}

/// The string of a field of a file of cases: the scalar values, in
/// hexadecimal digits, with a space between two of them.
fn decoded(field: &str) -> String {
    field
        .split(' ')
        .filter(|digits| !digits.is_empty())
        .map(|digits| {
            let cp = u32::from_str_radix(digits, 16).expect("hex digits");
            char::from_u32(cp).expect("a scalar value")
        })
        .collect()
}

fn cases(file: &str, version: &str) {
    let lines = std::fs::read_to_string(file)
        .unwrap_or_else(|e| panic!("cannot read {file}: {e}"));
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut parses = Parses::new();
    let mut count = 0;
    let mut rejected = 0;
    let mut too_big = 0;
    let mut texts = 0;
    for (number, line) in lines.lines().enumerate() {
        let mut fields = line.split('\t');
        let pattern = decoded(fields.next().unwrap());
        count += 1;
        writeln!(out, "; {number} {}", pattern.escape_default()).unwrap();
        let scalars: Vec<String> =
            pattern.chars().map(|c| (c as u32).to_string()).collect();
        let tree = format!("(:text {})", scalars.join(" "));
        let compiled = Regex::new(&pattern);
        let syntax_error = compiled.as_ref().is_err_and(is_syntax_error);
        let parsed = parses.parsed(&pattern, syntax_error);
        let compiled = match compiled {
            Ok(compiled) => compiled,
            Err(error) => {
                rejected += 1;
                let how = if is_syntax_error(&error) {
                    ":rejected"
                } else {
                    too_big += 1;
                    ":too-big"
                };
                writeln!(out, "({number} {tree} {parsed} {how})").unwrap();
                continue;
            }
        };
        write!(out, "({number} {tree} {parsed} {}", names_of(&compiled))
            .unwrap();
        for field in fields {
            texts += 1;
            write_text(&mut out, &compiled, &decoded(field));
        }
        writeln!(out, ")").unwrap();
    }
    out.flush().unwrap();
    eprintln!(
        "{count} patterns, {rejected} rejected, {too_big} of them as too \
         big; {texts} texts of the others; Unicode {version}"
    );
    parses.report(true);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(2).map(String::as_str);
    let ok = match (args.len(), mode) {
        (3, Some("names")) | (3, Some("tables")) => true,
        (5, Some("keys")) => true,
        (4, Some("cases")) | (4, Some("verdicts")) => true,
        (5, Some("verdicts")) => args[4] == "trees",
        (5, Some("texts")) | (6, Some("texts")) => {
            args[3].parse::<u64>().is_ok()
                && args[4].parse::<usize>().is_ok()
                && (args.len() == 5 || args[5] == "trees")
        }
        (4, Some(seed)) => seed.parse::<u64>().is_ok(),
        _ => false,
    };
    if !ok {
        eprintln!("usage: regex-driver VERSION SEED COUNT > FILE");
        eprintln!("       regex-driver VERSION cases CASES > FILE");
        eprintln!("       regex-driver VERSION names < NAMES > FILE");
        eprintln!(
            "       regex-driver VERSION keys NAMES-RS VALUES-RS > NAMES"
        );
        eprintln!("       regex-driver VERSION tables > FILE");
        eprintln!(
            "       regex-driver VERSION texts SEED COUNT [trees] > FILE"
        );
        eprintln!("       regex-driver VERSION verdicts TEXTS [trees] > FILE");
        std::process::exit(2);
    }
    let version = tables_version();
    if version != args[1] {
        eprintln!("regex-driver: the crate has the tables of {version}");
        std::process::exit(1);
    }
    match mode {
        Some("names") => return names(&version),
        Some("tables") => return tables(&version),
        Some("keys") => return keys(&args[3], &args[4]),
        Some("cases") => return cases(&args[3], &version),
        Some("verdicts") => {
            return texts::verdicts(&args[3], args.len() == 5)
        }
        Some("texts") => {
            let seed = args[3].parse().expect("SEED is a number");
            let count = args[4].parse().expect("COUNT is a number");
            return texts::texts(seed, count, args.len() == 6);
        }
        _ => (),
    }
    let seed: u64 = args[2].parse().expect("SEED is a number");
    let count: usize = args[3].parse().expect("COUNT is a number");
    let rng = Rng(seed.wrapping_mul(2).wrapping_add(0x9E3779B97F4A7C15));
    let mut generator = Generator {
        rng,
        names: 0,
        wrong_order: false,
        fault: None,
    };
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut parses = Parses::new();
    let mut rejected = 0;
    let mut ascii = 0;
    let mut ascii_rejected = 0;
    let mut caseless = 0;
    let mut unicode = 0;
    let mut unicode_rejected = 0;
    let mut too_big = 0;
    let mut faulty = [0; FAULTS.len()];
    let mut faulty_rejected = [0; FAULTS.len()];
    for number in 0..count {
        generator.names = 0;
        generator.wrong_order = generator.rng.chance(8);
        let chosen = if generator.rng.chance(8) {
            Some(generator.rng.below(FAULTS.len()))
        } else {
            None
        };
        generator.fault = match chosen {
            Some(index) if FAULTS[index].0 != Fault::Deep => {
                Some(FAULTS[index].0)
            }
            _ => None,
        };
        let depth = 1 + generator.rng.below(3);
        let mut pattern = generator.alternation(depth, 2, 3);
        let mut given = chosen;
        if generator.fault == Some(Fault::SameName) {
            // Two groups around the pattern, with the same name or, one
            // time in three, with names that differ in the case of a
            // letter, which are two names for the crate.
            let first = String::from("n1");
            let second = if generator.rng.chance(3) {
                String::from("N1")
            } else {
                String::from("n1")
            };
            let inner = Pattern::NamedCapture(first, false, Box::new(pattern));
            let literal = Pattern::Literal(generator.scalar(), false);
            let outer = Pattern::Concatenation(vec![inner, literal]);
            pattern = Pattern::NamedCapture(second, true, Box::new(outer));
        } else if generator.fault.is_some() {
            // The pattern had no place for the fault.
            given = None;
        }
        if let Some(index) = chosen {
            if FAULTS[index].0 == Fault::Deep {
                let target = 246 + generator.rng.below(8);
                if generator.rng.chance(2) {
                    let levels = 2 + generator.rng.below(40);
                    let set = generator.deep_set(levels);
                    let class = Pattern::Bracketed(false, set);
                    // One more alternative, as the pattern is written.
                    pattern = match pattern {
                        Pattern::Alternation(mut items) => {
                            items.push(class);
                            Pattern::Alternation(items)
                        }
                        other => Pattern::Alternation(vec![other, class]),
                    };
                }
                pattern = generator.deepened(pattern, target);
            }
        }
        if let Some(index) = given {
            faulty[index] += 1;
        }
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
        let compiled = Regex::new(&written);
        let syntax_error = compiled.as_ref().is_err_and(is_syntax_error);
        let parsed = parses.parsed(&written, syntax_error);
        let compiled = match compiled {
            Ok(compiled) => compiled,
            Err(error) => {
                rejected += 1;
                if clears_u {
                    ascii_rejected += 1;
                }
                if with_class {
                    unicode_rejected += 1;
                }
                if let Some(index) = given {
                    faulty_rejected[index] += 1;
                }
                let how = match error {
                    regex::Error::CompiledTooBig(_) => {
                        too_big += 1;
                        ":too-big"
                    }
                    _ => ":rejected",
                };
                writeln!(out, "({number} {tree} {parsed} {how})").unwrap();
                continue;
            }
        };
        write!(out, "({number} {tree} {parsed} {}", names_of(&compiled))
            .unwrap();
        for _ in 0..8 {
            let mut text = String::new();
            for _ in 0..generator.rng.below(9) {
                text.push(char::from_u32(generator.scalar()).unwrap());
            }
            write_text(&mut out, &compiled, &text);
        }
        writeln!(out, ")").unwrap();
    }
    out.flush().unwrap();
    eprintln!(
        "{count} patterns, {rejected} rejected, {too_big} of them as too \
         big, Unicode {version}"
    );
    eprintln!(
        "{ascii} patterns clear the flag u, {ascii_rejected} of them rejected"
    );
    eprintln!("{caseless} patterns set the flag i");
    eprintln!(
        "{unicode} patterns have a Unicode class, {unicode_rejected} of \
         them rejected"
    );
    for (index, (_, what)) in FAULTS.iter().enumerate() {
        eprintln!(
            "{} patterns were given {what}, {} of them rejected",
            faulty[index], faulty_rejected[index]
        );
    }
    parses.report(true);
}
