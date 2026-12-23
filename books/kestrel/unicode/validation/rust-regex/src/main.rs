// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the first matches of random regular expressions in random texts,
//! with the crate regex, for comparison with the ACL2 library: see the
//! book compare-regex-matches in the directory above, and the section
//! "Validation" of ../../README.md.
//!
//! Usage: regex-matches VERSION SEED COUNT > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode of the tables of
//! the crate, which is taken to be the newest value of the Age property
//! that the crate accepts in a pattern; the program stops if it is not.
//! SEED is a number that starts the pseudorandom choices, and COUNT is
//! the number of regular expressions.
//!
//! For each regular expression the output has a comment line with its
//! number and its pattern, and one ACL2 object of the form
//!
//!   (number regex (text result groups) ... (text result groups))
//!
//! where regex is the regular expression as a tree (see the functions
//! tree_of_class and tree_of_regex for its forms), each text is a list of
//! scalar values, each result is nil if Regex::captures finds no match in
//! the text and (start end) if it does, and groups is a list with, for
//! each group of the regular expression in the order of their numbers,
//! nil if the group did not match and (start end) if it did.  Each start
//! and each end counts scalar values and not bytes.  The pattern is
//! written from the same tree, so the comparison also checks how this
//! program writes each form.
//!
//! The patterns have greedy and lazy repetitions, with and without
//! numbers; a repetition with numbers has at most three repetitions and
//! is inside at most one other, to bound the work of the comparison.
//! The groups are numbered by their opening parentheses, from 1.  Inside
//! (?i:...) the patterns have no (?-u:...), where the crate matches
//! without regard to case among the ASCII characters only.  The program
//! says, on the standard error, how many patterns the crate rejected;
//! such patterns are not in the output.

use regex::Regex;
use std::env;
use std::io::{self, Write};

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
}

/// The scalar values of the literals and of the texts: letters with their
/// case variants, among them the three that match k, the three sigmas,
/// the two sharp s, the long s, the dotted and dotless i, and a titlecase
/// letter; a digit, a connector, a combining mark, a letter with a mark,
/// the white space and the line terminators, and an emoji.
const ALPHABET: [u32; 30] = [
    0x61, 0x62, 0x41, 0x42, 0x6B, 0x4B, 0x212A, 0x3C3, 0x3C2, 0x3A3, 0xDF,
    0x1E9E, 0x73, 0x53, 0x17F, 0x69, 0x49, 0x130, 0x131, 0x1C5, 0x31, 0x5F,
    0x301, 0xE9, 0x20, 0x0A, 0x0D, 0x85, 0x2028, 0x1F600,
];

const PROPERTIES: [&str; 16] = [
    "L",
    "Lu",
    "Ll",
    "Letter",
    "M",
    "Nd",
    "P",
    "Z",
    "Greek",
    "Latin",
    "Alphabetic",
    "Uppercase",
    "Lowercase",
    "White_Space",
    "ASCII",
    "Any",
];

const PROPERTY_VALUES: [(&str, &str); 6] = [
    ("gc", "Lt"),
    ("sc", "Grek"),
    ("scx", "Latn"),
    ("Script_Extensions", "Common"),
    ("General_Category", "Cased_Letter"),
    ("sc", "Zinh"),
];

const POSIX: [&str; 14] = [
    "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower",
    "print", "punct", "space", "upper", "word", "xdigit",
];

const ASSERTIONS: [(&str, &str); 15] = [
    ("\\A", ":bot"),
    ("\\z", ":eot"),
    ("^", ":bot"),
    ("$", ":eot"),
    ("(?m:^)", ":bol"),
    ("(?m:$)", ":eol"),
    ("(?mR:^)", ":bolr"),
    ("(?mR:$)", ":eolr"),
    ("\\b", ":wb"),
    ("\\B", ":nwb"),
    ("\\b{start}", ":wbs"),
    ("\\b{end}", ":wbe"),
    ("\\b{start-half}", ":wbsh"),
    ("\\b{end-half}", ":wbeh"),
    ("(?-u:\\b)", ":awb"),
];

enum Class {
    Ranges(Vec<(u32, u32)>),
    Prop(&'static str),
    PropVal(&'static str, &'static str),
    Perl(char),
    Posix(&'static str),
    Not(Box<Class>),
    Or(Box<Class>, Box<Class>),
    And(Box<Class>, Box<Class>),
    Diff(Box<Class>, Box<Class>),
    Sym(Box<Class>, Box<Class>),
}

enum Re {
    Empty,
    Lit(u32),
    Class(Class),
    AsciiPerl(char),
    Dot(&'static str, &'static str),
    Assertion(&'static str, &'static str),
    Cat(Box<Re>, Box<Re>),
    Alt(Box<Re>, Box<Re>),
    Star(Box<Re>),
    Plus(Box<Re>),
    Opt(Box<Re>),
    LazyStar(Box<Re>),
    LazyPlus(Box<Re>),
    LazyOpt(Box<Re>),
    Rep(Box<Re>, u32, Option<u32>, bool),
    Group(u32, Box<Re>),
    Ci(Box<Re>),
}

fn random_class(rng: &mut Rng, depth: usize) -> Class {
    let kinds = if depth == 0 { 5 } else { 10 };
    match rng.below(kinds) {
        0 | 1 => {
            let mut ranges = Vec::new();
            for _ in 0..1 + rng.below(3) {
                let a = ALPHABET[rng.below(ALPHABET.len())];
                let b = if rng.below(3) == 0 {
                    a + rng.below(40) as u32
                } else {
                    a
                };
                ranges.push((a, b));
            }
            Class::Ranges(ranges)
        }
        2 => Class::Prop(PROPERTIES[rng.below(PROPERTIES.len())]),
        3 => {
            if rng.below(2) == 0 {
                let (name, value) =
                    PROPERTY_VALUES[rng.below(PROPERTY_VALUES.len())];
                Class::PropVal(name, value)
            } else {
                Class::Perl(['w', 'd', 's', 'W', 'D', 'S'][rng.below(6)])
            }
        }
        4 => Class::Posix(POSIX[rng.below(POSIX.len())]),
        5 => Class::Not(Box::new(random_class(rng, depth - 1))),
        6 => Class::Or(
            Box::new(random_class(rng, depth - 1)),
            Box::new(random_class(rng, depth - 1)),
        ),
        7 => Class::And(
            Box::new(random_class(rng, depth - 1)),
            Box::new(random_class(rng, depth - 1)),
        ),
        8 => Class::Diff(
            Box::new(random_class(rng, depth - 1)),
            Box::new(random_class(rng, depth - 1)),
        ),
        _ => Class::Sym(
            Box::new(random_class(rng, depth - 1)),
            Box::new(random_class(rng, depth - 1)),
        ),
    }
}

fn random_regex(rng: &mut Rng, depth: usize, ci: bool, reps: usize) -> Re {
    let kinds = if depth == 0 { 9 } else { 27 };
    match rng.below(kinds) {
        0 | 1 | 2 | 3 => Re::Lit(ALPHABET[rng.below(ALPHABET.len())]),
        4 | 5 => Re::Class(random_class(rng, 2)),
        6 => {
            if !ci && rng.below(2) == 0 {
                Re::AsciiPerl(['w', 'd', 's'][rng.below(3)])
            } else {
                let dots =
                    [(".", ":dot"), ("(?s:.)", ":dots"), ("(?R:.)", ":dotr")];
                let (pattern, tree) = dots[rng.below(3)];
                Re::Dot(pattern, tree)
            }
        }
        7 => {
            // The last assertion is the one with (?-u:...).
            let n = if ci {
                ASSERTIONS.len() - 1
            } else {
                ASSERTIONS.len()
            };
            let (pattern, tree) = ASSERTIONS[rng.below(n)];
            Re::Assertion(pattern, tree)
        }
        8 => Re::Empty,
        9 | 10 | 11 => Re::Cat(
            Box::new(random_regex(rng, depth - 1, ci, reps)),
            Box::new(random_regex(rng, depth - 1, ci, reps)),
        ),
        12 | 13 => Re::Alt(
            Box::new(random_regex(rng, depth - 1, ci, reps)),
            Box::new(random_regex(rng, depth - 1, ci, reps)),
        ),
        14 => Re::Star(Box::new(random_regex(rng, depth - 1, ci, reps))),
        15 => Re::Plus(Box::new(random_regex(rng, depth - 1, ci, reps))),
        16 => Re::Opt(Box::new(random_regex(rng, depth - 1, ci, reps))),
        17 => Re::LazyStar(Box::new(random_regex(rng, depth - 1, ci, reps))),
        18 => Re::LazyPlus(Box::new(random_regex(rng, depth - 1, ci, reps))),
        19 => Re::LazyOpt(Box::new(random_regex(rng, depth - 1, ci, reps))),
        20 | 21 | 22 if reps > 0 => {
            let min = rng.below(3) as u32;
            let max = match rng.below(3) {
                0 => Some(min),
                1 => None,
                _ => Some((min + 1 + rng.below(2) as u32).min(3)),
            };
            let greedy = rng.below(2) == 0;
            let sub = random_regex(rng, depth - 1, ci, reps - 1);
            Re::Rep(Box::new(sub), min, max, greedy)
        }
        20 | 21 | 22 => Re::Lit(ALPHABET[rng.below(ALPHABET.len())]),
        23 | 24 | 25 => {
            Re::Group(0, Box::new(random_regex(rng, depth - 1, ci, reps)))
        }
        _ => Re::Ci(Box::new(random_regex(rng, depth - 1, true, reps))),
    }
}

/// Number the groups in the order of their opening parentheses in the
/// pattern, which is the order in which this function meets them.
fn number_groups(re: &mut Re, count: &mut u32) {
    match re {
        Re::Group(n, a) => {
            *count += 1;
            *n = *count;
            number_groups(a, count);
        }
        Re::Cat(a, b) | Re::Alt(a, b) => {
            number_groups(a, count);
            number_groups(b, count);
        }
        Re::Star(a)
        | Re::Plus(a)
        | Re::Opt(a)
        | Re::LazyStar(a)
        | Re::LazyPlus(a)
        | Re::LazyOpt(a)
        | Re::Rep(a, _, _, _)
        | Re::Ci(a) => number_groups(a, count),
        _ => {}
    }
}

/// A class as it is written between the brackets of another class.
fn pattern_of_class(class: &Class) -> String {
    match class {
        Class::Ranges(ranges) => {
            let mut s = String::from("[");
            for (a, b) in ranges {
                s.push_str(&format!("\\x{{{a:X}}}-\\x{{{b:X}}}"));
            }
            s.push(']');
            s
        }
        Class::Prop(name) => format!("\\p{{{name}}}"),
        Class::PropVal(name, value) => format!("\\p{{{name}={value}}}"),
        Class::Perl(letter) => format!("\\{letter}"),
        Class::Posix(name) => format!("[[:{name}:]]"),
        Class::Not(c) => format!("[^{}]", pattern_of_class(c)),
        Class::Or(a, b) => {
            format!("[{}{}]", pattern_of_class(a), pattern_of_class(b))
        }
        Class::And(a, b) => {
            format!("[{}&&{}]", pattern_of_class(a), pattern_of_class(b))
        }
        Class::Diff(a, b) => {
            format!("[{}--{}]", pattern_of_class(a), pattern_of_class(b))
        }
        Class::Sym(a, b) => {
            format!("[{}~~{}]", pattern_of_class(a), pattern_of_class(b))
        }
    }
}

fn pattern_of_regex(re: &Re) -> String {
    match re {
        Re::Empty => String::from("(?:)"),
        Re::Lit(cp) => format!("\\x{{{cp:X}}}"),
        Re::Class(class) => pattern_of_class(class),
        Re::AsciiPerl(letter) => format!("(?-u:\\{letter})"),
        Re::Dot(pattern, _) => pattern.to_string(),
        Re::Assertion(pattern, _) => pattern.to_string(),
        Re::Cat(a, b) => {
            format!("(?:{})(?:{})", pattern_of_regex(a), pattern_of_regex(b))
        }
        Re::Alt(a, b) => {
            format!("(?:{})|(?:{})", pattern_of_regex(a), pattern_of_regex(b))
        }
        Re::Star(a) => format!("(?:{})*", pattern_of_regex(a)),
        Re::Plus(a) => format!("(?:{})+", pattern_of_regex(a)),
        Re::Opt(a) => format!("(?:{})?", pattern_of_regex(a)),
        Re::LazyStar(a) => format!("(?:{})*?", pattern_of_regex(a)),
        Re::LazyPlus(a) => format!("(?:{})+?", pattern_of_regex(a)),
        Re::LazyOpt(a) => format!("(?:{})??", pattern_of_regex(a)),
        Re::Rep(a, min, max, greedy) => {
            let numbers = match max {
                Some(max) if max == min => format!("{{{min}}}"),
                Some(max) => format!("{{{min},{max}}}"),
                None => format!("{{{min},}}"),
            };
            let lazy = if *greedy { "" } else { "?" };
            format!("(?:{}){numbers}{lazy}", pattern_of_regex(a))
        }
        Re::Group(_, a) => format!("({})", pattern_of_regex(a)),
        Re::Ci(a) => format!("(?i:{})", pattern_of_regex(a)),
    }
}

fn tree_of_class(class: &Class) -> String {
    match class {
        Class::Ranges(ranges) => {
            let mut s = String::from("(:ranges");
            for (a, b) in ranges {
                s.push_str(&format!(" ({a} {b})"));
            }
            s.push(')');
            s
        }
        Class::Prop(name) => format!("(:prop \"{name}\")"),
        Class::PropVal(name, value) => {
            format!("(:propval \"{name}\" \"{value}\")")
        }
        Class::Perl(letter) => {
            let inner = format!("(:perl :{})", letter.to_ascii_lowercase());
            if letter.is_ascii_uppercase() {
                format!("(:not {inner})")
            } else {
                inner
            }
        }
        Class::Posix(name) => format!("(:posix :{name})"),
        Class::Not(c) => format!("(:not {})", tree_of_class(c)),
        Class::Or(a, b) => {
            format!("(:or {} {})", tree_of_class(a), tree_of_class(b))
        }
        Class::And(a, b) => {
            format!("(:and {} {})", tree_of_class(a), tree_of_class(b))
        }
        Class::Diff(a, b) => {
            format!("(:diff {} {})", tree_of_class(a), tree_of_class(b))
        }
        Class::Sym(a, b) => {
            format!("(:sym {} {})", tree_of_class(a), tree_of_class(b))
        }
    }
}

fn tree_of_regex(re: &Re) -> String {
    match re {
        Re::Empty => String::from("(:empty)"),
        Re::Lit(cp) => format!("(:lit {cp})"),
        Re::Class(class) => format!("(:class {})", tree_of_class(class)),
        Re::AsciiPerl(letter) => format!("(:aperl :{letter})"),
        Re::Dot(_, tree) => format!("({tree})"),
        Re::Assertion(_, tree) => format!("({tree})"),
        Re::Cat(a, b) => {
            format!("(:cat {} {})", tree_of_regex(a), tree_of_regex(b))
        }
        Re::Alt(a, b) => {
            format!("(:alt {} {})", tree_of_regex(a), tree_of_regex(b))
        }
        Re::Star(a) => format!("(:star {})", tree_of_regex(a)),
        Re::Plus(a) => format!("(:plus {})", tree_of_regex(a)),
        Re::Opt(a) => format!("(:opt {})", tree_of_regex(a)),
        Re::LazyStar(a) => format!("(:lstar {})", tree_of_regex(a)),
        Re::LazyPlus(a) => format!("(:lplus {})", tree_of_regex(a)),
        Re::LazyOpt(a) => format!("(:lopt {})", tree_of_regex(a)),
        Re::Rep(a, min, max, greedy) => {
            let max = match max {
                Some(max) => max.to_string(),
                None => String::from("nil"),
            };
            let greedy = if *greedy { "t" } else { "nil" };
            format!("(:rep {} {min} {max} {greedy})", tree_of_regex(a))
        }
        Re::Group(n, a) => format!("(:group {n} {})", tree_of_regex(a)),
        Re::Ci(a) => format!("(:ci {})", tree_of_regex(a)),
    }
}

/// The newest value of the Age property that the crate accepts.
fn tables_version() -> String {
    for age in ["18.0", "17.0", "16.0", "15.1", "15.0"] {
        if Regex::new(&format!("\\p{{age={age}}}")).is_ok() {
            return format!("{age}.0");
        }
    }
    String::from("an age before 15.0")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: regex-matches VERSION SEED COUNT > FILE");
        std::process::exit(2);
    }
    let version = tables_version();
    if version != args[1] {
        eprintln!(
            "regex-matches: the tables of the crate have Unicode {version}"
        );
        std::process::exit(1);
    }
    let seed: u64 = args[2].parse().expect("SEED is a number");
    let count: usize = args[3].parse().expect("COUNT is a number");
    let mut rng = Rng(seed.wrapping_mul(2).wrapping_add(0x9E3779B97F4A7C15));
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut rejected = 0;
    let mut number = 0;
    while number < count {
        let depth = 1 + rng.below(4);
        let mut re = random_regex(&mut rng, depth, false, 2);
        let mut groups = 0;
        number_groups(&mut re, &mut groups);
        let pattern = pattern_of_regex(&re);
        let compiled = match Regex::new(&pattern) {
            Ok(compiled) => compiled,
            Err(e) => {
                rejected += 1;
                if rejected <= 5 {
                    eprintln!("rejected: {pattern}: {e}");
                }
                continue;
            }
        };
        writeln!(out, "; {number} {pattern}").unwrap();
        write!(out, "({number} {}", tree_of_regex(&re)).unwrap();
        for _ in 0..8 {
            let mut text = String::new();
            let mut scalars = Vec::new();
            for _ in 0..rng.below(9) {
                let cp = ALPHABET[rng.below(ALPHABET.len())];
                scalars.push(cp);
                text.push(char::from_u32(cp).unwrap());
            }
            write!(out, "\n ((").unwrap();
            for (i, cp) in scalars.iter().enumerate() {
                write!(out, "{}{cp}", if i == 0 { "" } else { " " }).unwrap();
            }
            let span = |m: regex::Match| {
                let start = text[..m.start()].chars().count();
                let end = text[..m.end()].chars().count();
                format!("({start} {end})")
            };
            match compiled.captures(&text) {
                None => write!(out, ") nil nil)").unwrap(),
                Some(captures) => {
                    let whole = span(captures.get(0).unwrap());
                    write!(out, ") {whole} (").unwrap();
                    for group in 1..=groups as usize {
                        let capture = match captures.get(group) {
                            Some(m) => span(m),
                            None => String::from("nil"),
                        };
                        let space = if group == 1 { "" } else { " " };
                        write!(out, "{space}{capture}").unwrap();
                    }
                    write!(out, "))").unwrap();
                }
            }
        }
        writeln!(out, ")").unwrap();
        number += 1;
    }
    out.flush().unwrap();
    eprintln!("{count} patterns, {rejected} rejected, Unicode {version}");
}
