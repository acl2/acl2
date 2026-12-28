// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Texts with what the parser of the crate regex-syntax says of each,
//! for the comparison of the grammar of the patterns with that parser:
//! see ../README.md and the book ../grammar-recognizer.lisp.
//!
//! For each text the output has a comment line with its number and the
//! text, and one ACL2 object:
//!
//!   (number (scalar ...) verdict)
//!
//! with the scalar values of the text, and as verdict :accepted if the
//! parser accepts the text, with the options that Regex::new gives it,
//! and otherwise the name of the kind of its error, as a string.  The
//! translator of the crate is not asked: what it rejects is not of the
//! syntax.  On the standard error the program writes how many texts the
//! parser accepted and how many it rejected, by the kind of the error.
//!
//! With the word trees after the other arguments, the output is for the
//! comparison of the patterns of the trees of the grammar with those of
//! the trees of the crate (the book ../abstraction-comparison.lisp).  It
//! starts with one more object,
//!
//!   (:standard-library-unicode version)
//!
//! where version is a string, such as "17.0.0": the version of Unicode
//! of the Rust standard library that the program is built with, which
//! says which characters the name of a group can have.  And the object
//! of a text that the parser accepts has two more elements,
//!
//!   (number (scalar ...) :accepted parsed new)
//!
//! the syntax tree that the parser makes of the text, with its comments,
//! in the notation of the module tree; and what Regex::new does with the
//! text: :ok if it accepts it, :syntax if it rejects it with a syntax
//! error, which is then an error of the translator of the crate, and
//! :too-big if it rejects it because the compiled pattern is too big.
//! The program stops if Regex::new accepts a text that the parser
//! rejects, or rejects it otherwise than with a syntax error.
//!
//! The texts are those of a file, or random ones.  A random text is of
//! one of four kinds, each as likely as the others:
//!
//!   0  parts of patterns one after the other, without the letter x, so
//!      that the flag x is off;
//!   1  the same after (?x), so that the flag x is on, with more white
//!      space and comments, also inside the parts;
//!   2  the same with parts that have the letter x: the flag x in
//!      changes of flags and in groups, and hexadecimal escapes;
//!   3  a pattern as the random patterns of the program are written,
//!      with up to three of its characters deleted, doubled, exchanged
//!      with the next one, or replaced.
//!
//! The parts are single characters, the forms of the syntax, and pieces
//! that the parser rejects or that are at the edge of what it accepts
//! (see the lists below).  Three texts in four of the first three kinds
//! get the brackets and the parentheses that close what is open at the
//! end, by a count that does not look at where a bracket is a character
//! of a class.  One in a hundred of them is then put inside 246 to 253
//! groups, which is about the nesting that the parser allows.

use crate::{
    decoded, is_syntax_error, tree, variant_name, written_pattern, Generator,
    Rng,
};
use regex::Regex;
use regex_syntax::ast::parse::{Parser, ParserBuilder};
use std::collections::BTreeMap;
use std::io::{self, Write};

/// Single characters that stand for themselves somewhere.
const PLAIN: [&str; 33] = [
    "a", "b", "z", "A", "0", "7", "_", "-", ",", ":", "=", "!", "<", ">",
    "&", "~", "P", "p", "u", "U", "s", "i", "]", "}", "/", "@", "%", ";",
    "'", "\u{e9}", "\u{3b1}", "\u{300}", "\u{1F600}",
];

/// The characters that do not stand for themselves outside a class.
const META: [&str; 13] =
    [".", "^", "$", "|", "(", ")", "[", "[^", "*", "+", "?", "{", r"\"];

/// Forms that the parser accepts, alone or after an atom, and openings
/// of groups.
const FORMS: [&str; 110] = [
    r"\.", r"\\", r"\[", r"\]", r"\-", r"\ ", r"\#", r"\&", r"\~", r"\{",
    r"\_", r"\n", r"\t", r"\a", r"\f", r"\v", r"\r", r"\d", r"\D", r"\s",
    r"\S", r"\w", r"\W", r"\A", r"\z", r"\b", r"\B", r"\<", r"\>",
    r"\b{start}", r"\b{end}", r"\b{start-half}", r"\b{end-half}", r"\pL",
    r"\PN", r"\p{Greek}", r"\p{^Lu}", r"\p{sc=Latin}", r"\P{gc!=L}",
    r"\p{a:b}", r"\p{}", r"\u0041", r"\u00e9", r"\U0001F600", r"\u{41}",
    r"\u{1F600}", r"\U{0}", r"\u{0041}",
    "(?:", "(?i)", "(?i:", "(?-i)", "(?s-m:", "(?im-sU)", "(?P<n>",
    "(?<m1>", "(?P<n.[0]>", "(?<_>", "(?<\u{e9}>", "(?R)",
    "*?", "+?", "??", "{2}", "{2,}", "{2,3}", "{2}?", "{2,3}?",
    "{ 2 , 3 }", "{2 }", "{ 2}", "{02}", "{0}", "{4294967295}",
    "[a-z]", "[^a]", "[]]", "[]a]", "[^]a]", "[-a]", "[a-]", "[--a]",
    "[a&&b]", "[a--b]", "[a~~b]", "[&&]", "[a&&]", "[[:alpha:]]",
    "[[:^digit:]]", "[^[:word:]0-9]", "[[a]b]", r"[\d]", r"[\pL]",
    r"[\]]", "[.]", "[*+?{}()|^$]", "[a-b-c]", "[!-[]", "[a^]",
    "[[:foo:]]", "[[:a]]", "[a&]", "[a&&&b]", "[a---]", "[!-&&b]",
    "[^-]", "[^--]", "[]-a]", "[^]-a]", "[a-]]",
];

/// Pieces that the parser rejects, or that are not a form alone.
const ODD: [&str; 81] = [
    r"\b{", r"\b{foo}", r"\b{-}", r"\b{start", r"\b{st}", r"\B{start}",
    r"\p{", r"\p", r"\p\", r"\u", r"\U", r"\u004", r"\u00zz", r"\u{}",
    r"\u{D800}", r"\u{110000}", r"\u{ 41 }", r"\u{41", r"\1", r"\8",
    r"\q", r"\e", r"\Q", r"\Z", "\\\u{e9}",
    "(?=", "(?!", "(?<=", "(?<!", "(?", "(?i", "(?ii)", "(?i-i)", "(?i-)",
    "(?-)", "(?i-s-m)", "(?P=n)", "(?#", "(?<1>", "(?<>", "(?P<n", "(?P>",
    "(?<a\u{300}>", "(?<a-b>", "(?z)", "(?)",
    "{}", "{,3}", "{3,2}", "{2, }", "{2 ,}", "{2,3", "{4294967296}",
    "{1 2}", "{a}", "{2,a}", "{-1}",
    "[]", "[^]", "[z-a]", r"[a-\d]", r"[\d-z]", r"[\pL-z]",
    "[[:alpha:]-z]", r"[\b]", r"[\A]", r"[\B]", r"[\<]", "[a", "[[a]",
    "&&", "--", "~~", "[:", ":]", "-]", "[--[]", "[:alpha:]",
    "[[:alpha:]", "[a-&&b]", "[a-[b]]",
];

/// White space, a character that looks like it and is not, and comments.
const SPACE: [&str; 20] = [
    " ", "  ", "\t", "\n", "\r", "\u{b}", "\u{85}", "\u{a0}", "\u{1680}",
    "\u{2003}", "\u{2028}", "\u{3000}", "\u{200b}", "#", "# c\n", "#]\n",
    "#-\n", "#a", "#\n", "\n#",
];

/// Parts with the letter x.
const WITH_X: [&str; 18] = [
    "x", "(?x)", "(?x:", "(?-x)", "(?x-i)", "(?ix)", "(?i-x:", r"\x41",
    r"\x4", r"\x{41}", r"\x{ 4 1 }", r"\xZZ", r"\x", r"\x{}", r"\x{D800}",
    r"\x 4 1", "[x]", "(?<x>",
];

fn pick(rng: &mut Rng, parts: &[&'static str]) -> &'static str {
    parts[rng.below(parts.len())]
}

/// Parts one after the other.  `spaces` is how often, in sixteenths, a
/// part is white space or a comment, and `with_x` says whether the parts
/// with the letter x are among them.
fn parts(rng: &mut Rng, spaces: usize, with_x: bool) -> String {
    let mut text = String::new();
    for _ in 0..1 + rng.below(10) {
        let part = if rng.below(16) < spaces {
            pick(rng, &SPACE)
        } else if with_x && rng.chance(5) {
            pick(rng, &WITH_X)
        } else {
            match rng.below(15) {
                0..=5 => pick(rng, &PLAIN),
                6..=7 => pick(rng, &META),
                8..=12 => pick(rng, &FORMS),
                _ => pick(rng, &ODD),
            }
        };
        text.push_str(part);
    }
    text
}

/// The text with what closes the classes and the groups that a count of
/// its brackets and parentheses finds open at its end.
fn closed(text: &str) -> String {
    let mut classes = 0;
    let mut groups = 0;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '[' => classes += 1,
            ']' if classes > 0 => classes -= 1,
            '(' if classes == 0 => groups += 1,
            ')' if classes == 0 && groups > 0 => groups -= 1,
            _ => (),
        }
    }
    let mut text = String::from(text);
    text.push_str(&"]".repeat(classes));
    text.push_str(&")".repeat(groups));
    text
}

/// The text with white space or a comment before some of its
/// characters, one in `rate`.
fn spaced(rng: &mut Rng, text: &str, rate: usize) -> String {
    let mut spaced = String::new();
    for c in text.chars() {
        if rng.chance(rate) {
            spaced.push_str(pick(rng, &SPACE));
        }
        spaced.push(c);
    }
    spaced
}

/// The text with up to three small changes.
fn changed(rng: &mut Rng, text: &str) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    for _ in 0..rng.below(4) {
        if chars.is_empty() {
            break;
        }
        let index = rng.below(chars.len());
        match rng.below(4) {
            0 => {
                chars.remove(index);
            }
            1 => chars.insert(index, chars[index]),
            2 => {
                if index + 1 < chars.len() {
                    chars.swap(index, index + 1);
                }
            }
            _ => {
                let part = match rng.below(3) {
                    0 => pick(rng, &PLAIN),
                    1 => pick(rng, &META),
                    _ => pick(rng, &SPACE),
                };
                chars[index] = part.chars().next().unwrap();
            }
        }
    }
    chars.into_iter().collect()
}

/// The parser, with the options that Regex::new gives it, which are
/// its default ones; the writer of the trees, if they are asked for;
/// and the counts for the standard error: the texts that the parser
/// accepts, those that it rejects by the kind of the error, and, where
/// the trees are asked for, those that Regex::new rejects with a syntax
/// error and as too big among the texts that the parser accepts.
struct Verdicts {
    parser: Parser,
    writer: Option<tree::Writer>,
    accepted: usize,
    rejected: BTreeMap<String, usize>,
    untranslated: usize,
    too_big: usize,
}

impl Verdicts {
    fn new(trees: bool) -> Verdicts {
        Verdicts {
            parser: ParserBuilder::new().build(),
            writer: if trees { Some(tree::Writer::new()) } else { None },
            accepted: 0,
            rejected: BTreeMap::new(),
            untranslated: 0,
            too_big: 0,
        }
    }

    /// What comes before the texts: where the trees are asked for, the
    /// version of Unicode of the standard library.
    fn start(&self, out: &mut impl Write) {
        if self.writer.is_some() {
            let (major, minor, update) = char::UNICODE_VERSION;
            writeln!(
                out,
                "(:standard-library-unicode \"{major}.{minor}.{update}\")"
            )
            .unwrap();
        }
    }

    fn write(&mut self, out: &mut impl Write, number: usize, text: &str) {
        let verdict = match self.parser.parse_with_comments(text) {
            Ok(parsed) => {
                self.accepted += 1;
                match &mut self.writer {
                    Some(writer) => {
                        let new = match Regex::new(text) {
                            Ok(_) => ":ok",
                            Err(error) if is_syntax_error(&error) => {
                                self.untranslated += 1;
                                ":syntax"
                            }
                            Err(_) => {
                                self.too_big += 1;
                                ":too-big"
                            }
                        };
                        let tree = tree::tree_of(&parsed, writer);
                        format!(":accepted {tree} {new}")
                    }
                    None => String::from(":accepted"),
                }
            }
            Err(error) => {
                if self.writer.is_some() {
                    let syntax_error =
                        Regex::new(text).is_err_and(|e| is_syntax_error(&e));
                    assert!(syntax_error, "Regex::new and the parser: {text}");
                }
                let kind = variant_name(error.kind());
                *self.rejected.entry(kind.clone()).or_insert(0) += 1;
                format!("\"{kind}\"")
            }
        };
        let scalars: Vec<String> =
            text.chars().map(|c| (c as u32).to_string()).collect();
        writeln!(out, "; {number} {}", text.escape_default()).unwrap();
        writeln!(out, "({number} ({}) {verdict})", scalars.join(" "))
            .unwrap();
    }

    fn report(&self) {
        let parts: Vec<String> = self
            .rejected
            .iter()
            .map(|(kind, count)| format!("{kind} {count}"))
            .collect();
        eprintln!(
            "the parser accepted {} and rejected {}: {}",
            self.accepted,
            self.rejected.values().sum::<usize>(),
            parts.join(", ")
        );
        if self.writer.is_some() {
            eprintln!(
                "of the texts that the parser accepted, Regex::new rejected \
                 {} with a syntax error and {} as too big",
                self.untranslated, self.too_big
            );
        }
    }
}

/// Random texts.  `trees` says whether to write the trees.
pub fn texts(seed: u64, count: usize, trees: bool) {
    let rng = Rng(seed.wrapping_mul(2).wrapping_add(0x9E3779B97F4A7C15));
    let mut generator = Generator {
        rng,
        names: 0,
        wrong_order: false,
        fault: None,
    };
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut verdicts = Verdicts::new(trees);
    verdicts.start(&mut out);
    let mut kinds = [0; 4];
    for number in 0..count {
        let kind = generator.rng.below(4);
        kinds[kind] += 1;
        let text = if kind == 3 {
            generator.names = 0;
            generator.wrong_order = generator.rng.chance(8);
            let depth = 1 + generator.rng.below(2);
            let pattern = generator.alternation(depth, 2, 3);
            changed(&mut generator.rng, &written_pattern(&pattern))
        } else {
            let rng = &mut generator.rng;
            let spaces = if kind == 1 { 4 } else { 1 };
            let text = parts(rng, spaces, kind == 2);
            let text = if rng.chance(4) { text } else { closed(&text) };
            let rate = if kind == 1 { 12 } else { 40 };
            let text = spaced(rng, &text, rate);
            let text = if rng.chance(100) {
                let groups = 246 + rng.below(8);
                format!("{}{text}{}", "(".repeat(groups), ")".repeat(groups))
            } else {
                text
            };
            if kind == 1 {
                format!("(?x){text}")
            } else {
                text
            }
        };
        verdicts.write(&mut out, number, &text);
    }
    out.flush().unwrap();
    eprintln!(
        "{count} texts: {} of parts, {} of parts after (?x), {} of parts \
         with the letter x, {} changed patterns",
        kinds[0], kinds[1], kinds[2], kinds[3]
    );
    verdicts.report();
}

/// The texts of a file: of each line, what is before the first tab, as
/// scalar values in hexadecimal digits with a space between two of them.
/// `trees` says whether to write the trees.
pub fn verdicts(file: &str, trees: bool) {
    let lines = std::fs::read_to_string(file)
        .unwrap_or_else(|e| panic!("cannot read {file}: {e}"));
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut verdicts = Verdicts::new(trees);
    verdicts.start(&mut out);
    let mut count = 0;
    for (number, line) in lines.lines().enumerate() {
        let text = decoded(line.split('\t').next().unwrap());
        count += 1;
        verdicts.write(&mut out, number, &text);
    }
    out.flush().unwrap();
    eprintln!("{count} texts");
    verdicts.report();
}
