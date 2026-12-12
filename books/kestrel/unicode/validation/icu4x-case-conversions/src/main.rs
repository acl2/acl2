// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write strings and code points with what the crate icu_casemap of ICU4X
//! makes of them, for comparison with the ACL2 library: see the book
//! compare-icu-case-conversions in the directory above, and the section
//! "Validation" of ../../README.md.
//!
//! This one source file is built by one Cargo package for each version of
//! Unicode (v16.0.0, v17.0.0 and v18.0.0, in this directory), which pins the
//! version of the crate whose data are for that version of Unicode.  Usage:
//!
//!     case-conversions VERSION COUNT SEED > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode of the data of the
//! crate.  The crate does not say which version its data are for, so the
//! program checks two simple case mappings: of U+A7CE, to which Unicode
//! 17.0.0 assigns a character, and of U+0277, to which Unicode 18.0.0 gives
//! an uppercase.  It stops if they are not those of VERSION.
//!
//! The output is one ACL2 object, a list of cases.  A string is a list of
//! code points, and LANGUAGE is one of :root, :lt, :tr, :az, :el, :nl, :hy.
//!
//!   (:upper LANGUAGE in out)     uppercase
//!   (:lower LANGUAGE in out)     lowercase
//!   (:title LANGUAGE ADJUSTMENT TRAILING in out)
//!                                titlecase_segment, where ADJUSTMENT is
//!                                :none, :auto or :to-cased and TRAILING is
//!                                :lower or :unchanged
//!   (:fold in out)               fold
//!   (:fold-turkic in out)        fold_turkic
//!   (:simple c lower upper title fold fold-turkic)
//!                                the five simple mappings of a code point
//!   (:single LANGUAGE c upper lower title)
//!                                the uppercase, the lowercase, and the
//!                                titlecase with the default options, of
//!                                the string that has one code point
//!   (:closure c code-points strings)
//!                                add_case_closure_to
//!   (:string-closure in found code-points strings)
//!                                add_string_case_closure_to, where found
//!                                is t or nil
//!
//! The cases :simple, :single and :closure are written for every code
//! point except the surrogates, which cannot be in a string of Rust, but
//! only where they say something: where a simple mapping is not the code
//! point, where a string is not the code point alone, and where the closure
//! is not empty.  The other cases are for these strings:
//!
//! - every string of one to four of the 19 code points of GREEK, for the
//!   uppercase of Greek;
//! - every string of one to four of the 11 code points of DUTCH, for the
//!   titlecase of Dutch, with every combination of the options;
//! - every string of one to three of the 7 code points of ARMENIAN, and of
//!   the 15 code points of TURKIC, for every operation, in Armenian and in
//!   the root language for the former, in Lithuanian, Turkish and
//!   Azerbaijani for the latter;
//! - COUNT strings of one to eight code points of all those and of OTHERS,
//!   drawn with a pseudo-random generator seeded with SEED, each for every
//!   operation in one language, taken in turn;
//! - for add_string_case_closure_to: the result of fold for every code
//!   point where it has more than one code point; that result with its
//!   last code point removed, and with `a` added; its uppercase; and the
//!   strings of one and two code points among the random strings.
//!
//! The program also checks, for every string that it converts to
//! titlecase, that titlecase_segment_with_only_case_data gives what
//! titlecase_segment gives, with the adjustment :to-cased in place of
//! :auto; it stops if it does not.

use icu_casemap::options::{LeadingAdjustment, TitlecaseOptions, TrailingCase};
use icu_casemap::{CaseMapCloser, CaseMapper, ClosureSink, TitlecaseMapper};
use icu_locale_core::{langid, LanguageIdentifier};
use std::collections::BTreeSet;
use std::io::{self, BufWriter, Write};

const MAX_CP: u32 = 0x10FFFF;

// Greek vowels and other letters, without and with diacritics, the
// diacritics themselves, and three other code points: a cased letter, a
// space and an apostrophe, which is case-ignorable.
const GREEK: &[u32] = &[
    0x03B1, 0x03AC, 0x03B9, 0x03AF, 0x03CA, 0x0390, 0x03C5, 0x03B7, 0x03AE,
    0x03C1, 0x03C3, 0x0301, 0x0308, 0x0344, 0x0345, 0x0313, 0x0061, 0x0020,
    0x0027,
];

// The letters I and J, without and with an acute accent, the acute and
// the grave accent, another letter, a space and a parenthesis.
const DUTCH: &[u32] = &[
    0x0069, 0x0049, 0x00ED, 0x00CD, 0x006A, 0x004A, 0x0301, 0x0300, 0x0061,
    0x0020, 0x0028,
];

// The ligature ech yiwn and its letters.
const ARMENIAN: &[u32] =
    &[0x0587, 0x0565, 0x0582, 0x0535, 0x054E, 0x0061, 0x0020];

// The code points of the conditions of SpecialCasing.txt for Lithuanian,
// Turkish and Azerbaijani.
const TURKIC: &[u32] = &[
    0x0069, 0x0049, 0x0130, 0x0131, 0x0307, 0x0300, 0x0303, 0x0328, 0x006A,
    0x004A, 0x012F, 0x00CC, 0x0061, 0x0020, 0x0027,
];

// More code points for the random strings: Greek letters of every kind
// (with a ypogegrammeni, with breathings, titlecase, symbols, small
// capitals, the letters that are not in the script Greek), the other
// diacritics of the Greek uppercase, sigmas, code points with full case
// mappings and foldings, a titlecase digraph, the Dutch ligature, digits,
// punctuation, a symbol, a private use code point, an unassigned one, and
// code points of the supplementary planes.
const OTHERS: &[u32] = &[
    0x0391, 0x0386, 0x0397, 0x0389, 0x0399, 0x03AA, 0x03A5, 0x03AB, 0x03B0,
    0x03CB, 0x03CD, 0x03C9, 0x03CE, 0x03A9, 0x03BF, 0x03CC, 0x03B5, 0x03AD,
    0x03D2, 0x03D3, 0x03D4, 0x03A1, 0x03A3, 0x03C2, 0x03B2, 0x03D0, 0x03F4,
    0x03F1, 0x037A, 0x037F, 0x03F3, 0x0370, 0x0371, 0x03DC, 0x03E2, 0x00B5,
    0x2126, 0x1FBE, 0x1FB3, 0x1FB4, 0x1FBC, 0x1FC3, 0x1FC4, 0x1FCC, 0x1FF3,
    0x1F00, 0x1F01, 0x1F08, 0x1F21, 0x1F22, 0x1F80, 0x1F88, 0x1FB6, 0x1FB7,
    0x1FD2, 0x1FD3, 0x1FE2, 0x1FE5, 0x1FEC, 0x1F70, 0x1F74, 0x1D26, 0x1D5D,
    0x1D66, 0xAB65, 0x0342, 0x0302, 0x0303, 0x0311, 0x0304, 0x0306, 0x0314,
    0x0343, 0x0041, 0x005A, 0x007A, 0x00DF, 0x1E9E, 0x0149, 0x01C4, 0x01C5,
    0x01C6, 0x01F0, 0xFB00, 0xFB03, 0xFB13, 0x0132, 0x0133, 0x017F, 0x212A,
    0x00AA, 0x02B0, 0x00AD, 0x003A, 0x002E, 0x002D, 0x0031, 0x00B2, 0x2460,
    0x002B, 0x20AC, 0x00A9, 0xE000, 0x0378, 0x200D, 0x0591, 0x05D0, 0x4E00,
    0x10400, 0x10428, 0x1D6FC, 0x1E900, 0x1E922, 0x1F600, 0x10140, 0x1D200,
    0xA7CE, 0xA7CF, 0x0277, 0xA7DD, 0x1DF95,
];

const LANGUAGES: &[(&str, LanguageIdentifier)] = &[
    (":root", LanguageIdentifier::UNKNOWN),
    (":lt", langid!("lt")),
    (":tr", langid!("tr")),
    (":az", langid!("az")),
    (":el", langid!("el")),
    (":nl", langid!("nl")),
    (":hy", langid!("hy")),
];

const ADJUSTMENTS: &[(&str, LeadingAdjustment)] = &[
    (":none", LeadingAdjustment::None),
    (":auto", LeadingAdjustment::Auto),
    (":to-cased", LeadingAdjustment::ToCased),
];

const TRAILINGS: &[(&str, TrailingCase)] = &[
    (":lower", TrailingCase::Lower),
    (":unchanged", TrailingCase::Unchanged),
];

fn die(message: &str) -> ! {
    eprintln!("case-conversions: error: {message}");
    std::process::exit(2)
}

/// A string as a list of code points of ACL2.
fn lisp(text: &str) -> String {
    let cps: Vec<String> =
        text.chars().map(|c| (c as u32).to_string()).collect();
    format!("({})", cps.join(" "))
}

fn text_of(cps: &[u32]) -> String {
    cps.iter()
        .map(|&c| char::from_u32(c).unwrap_or_else(|| die("surrogate")))
        .collect()
}

/// A set that keeps the code points and the strings of a case closure.
#[derive(Default)]
struct Closure {
    chars: BTreeSet<char>,
    strings: BTreeSet<String>,
}

impl ClosureSink for Closure {
    fn add_char(&mut self, c: char) {
        self.chars.insert(c);
    }
    fn add_string(&mut self, string: &str) {
        self.strings.insert(string.to_string());
    }
}

impl Closure {
    fn lisp(&self) -> String {
        let chars: String = self.chars.iter().collect();
        let strings: Vec<String> =
            self.strings.iter().map(|s| lisp(s)).collect();
        format!("{} ({})", lisp(&chars), strings.join(" "))
    }
}

/// Every string of 1 to `longest` code points of `alphabet`.
fn all_strings(alphabet: &[u32], longest: usize) -> Vec<String> {
    let mut result = Vec::new();
    let mut level: Vec<Vec<u32>> = vec![Vec::new()];
    for _ in 0..longest {
        let mut next = Vec::new();
        for prefix in &level {
            for &c in alphabet {
                let mut cps = prefix.clone();
                cps.push(c);
                result.push(text_of(&cps));
                next.push(cps);
            }
        }
        level = next;
    }
    result
}

struct Mappers {
    cm: icu_casemap::CaseMapperBorrowed<'static>,
    tm: icu_casemap::TitlecaseMapperBorrowed<'static>,
}

impl Mappers {
    fn title(
        &self,
        text: &str,
        language: &LanguageIdentifier,
        adjustment: LeadingAdjustment,
        trailing: TrailingCase,
    ) -> String {
        let mut options = TitlecaseOptions::default();
        options.leading_adjustment = Some(adjustment);
        options.trailing_case = Some(trailing);
        let result = self
            .tm
            .titlecase_segment_to_string(text, language, options)
            .into_owned();
        // The same without the data of General_Category.
        let mut options = TitlecaseOptions::default();
        options.leading_adjustment = Some(match adjustment {
            LeadingAdjustment::None => LeadingAdjustment::None,
            _ => LeadingAdjustment::ToCased,
        });
        options.trailing_case = Some(trailing);
        let to_cased = self
            .tm
            .titlecase_segment_to_string(text, language, options)
            .into_owned();
        let mut options = TitlecaseOptions::default();
        options.leading_adjustment = Some(adjustment);
        options.trailing_case = Some(trailing);
        let only_case_data = self
            .cm
            .titlecase_segment_with_only_case_data_to_string(
                text, language, options,
            )
            .into_owned();
        if only_case_data != to_cased {
            die(&format!(
                "titlecase_segment_with_only_case_data on {}",
                lisp(text)
            ));
        }
        result
    }

    fn write_upper<W: Write>(&self, out: &mut W, text: &str, language: usize) {
        let (name, id) = &LANGUAGES[language];
        let result = self.cm.uppercase_to_string(text, id);
        writeln!(out, " (:upper {name} {} {})", lisp(text), lisp(&result))
            .unwrap();
    }

    fn write_lower<W: Write>(&self, out: &mut W, text: &str, language: usize) {
        let (name, id) = &LANGUAGES[language];
        let result = self.cm.lowercase_to_string(text, id);
        writeln!(out, " (:lower {name} {} {})", lisp(text), lisp(&result))
            .unwrap();
    }

    fn write_titles<W: Write>(&self, out: &mut W, text: &str, language: usize) {
        let (name, id) = &LANGUAGES[language];
        for (adjustment_name, adjustment) in ADJUSTMENTS {
            for (trailing_name, trailing) in TRAILINGS {
                let result = self.title(text, id, *adjustment, *trailing);
                writeln!(
                    out,
                    " (:title {name} {adjustment_name} {trailing_name} {} {})",
                    lisp(text),
                    lisp(&result)
                )
                .unwrap();
            }
        }
    }

    fn write_folds<W: Write>(&self, out: &mut W, text: &str) {
        let result = self.cm.fold_string(text);
        writeln!(out, " (:fold {} {})", lisp(text), lisp(&result)).unwrap();
        let result = self.cm.fold_turkic_string(text);
        writeln!(out, " (:fold-turkic {} {})", lisp(text), lisp(&result))
            .unwrap();
    }

    fn write_all<W: Write>(&self, out: &mut W, text: &str, language: usize) {
        self.write_upper(out, text, language);
        self.write_lower(out, text, language);
        self.write_titles(out, text, language);
        self.write_folds(out, text);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        die("usage: case-conversions VERSION COUNT SEED > FILE");
    }
    let count: usize = args[2].parse().unwrap_or_else(|_| die("COUNT"));
    let seed: u64 = args[3].parse().unwrap_or_else(|_| die("SEED"));
    let mut state: u64 = seed | 1;
    // xorshift64*
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545F4914F6CDD1D)
    };
    let mappers = Mappers {
        cm: CaseMapper::new(),
        tm: TitlecaseMapper::new(),
    };
    let cm = mappers.cm;
    let closer = CaseMapCloser::new();

    // Which version of Unicode the data are for.
    let has_17 = cm.simple_lowercase('\u{A7CE}') == '\u{A7CF}';
    let has_18 = cm.simple_uppercase('\u{0277}') == '\u{A7DD}';
    let data_version = match (has_17, has_18) {
        (false, false) => "16.0.0",
        (true, false) => "17.0.0",
        (true, true) => "18.0.0",
        (false, true) => die("the data are of no supported version"),
    };
    if args[1] != data_version {
        die(&format!(
            "the data of the crate are for Unicode {data_version}, not {}",
            args[1]
        ));
    }
    eprintln!("case-conversions: icu_casemap with data for {data_version}");

    let out = io::stdout();
    let mut out = BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();

    // Every code point.
    let mut folded: Vec<String> = Vec::new();
    for cp in 0..=MAX_CP {
        let Some(c) = char::from_u32(cp) else { continue };
        let simple = [
            cm.simple_lowercase(c),
            cm.simple_uppercase(c),
            cm.simple_titlecase(c),
            cm.simple_fold(c),
            cm.simple_fold_turkic(c),
        ];
        if simple.iter().any(|&d| d != c) {
            let simple: Vec<String> =
                simple.iter().map(|&d| (d as u32).to_string()).collect();
            writeln!(out, " (:simple {cp} {})", simple.join(" ")).unwrap();
        }
        let text = c.to_string();
        for (name, id) in LANGUAGES {
            let upper = cm.uppercase_to_string(&text, id);
            let lower = cm.lowercase_to_string(&text, id);
            let title = mappers.title(
                &text,
                id,
                LeadingAdjustment::default(),
                TrailingCase::default(),
            );
            if upper != text || lower != text || title != text {
                writeln!(
                    out,
                    " (:single {name} {cp} {} {} {})",
                    lisp(&upper),
                    lisp(&lower),
                    lisp(&title)
                )
                .unwrap();
            }
        }
        let mut closure = Closure::default();
        closer.add_case_closure_to(c, &mut closure);
        if !closure.chars.is_empty() || !closure.strings.is_empty() {
            writeln!(out, " (:closure {cp} {})", closure.lisp()).unwrap();
        }
        let fold = cm.fold_string(&text);
        if fold.chars().count() > 1 {
            folded.push(fold.into_owned());
        }
    }

    // The strings of the small alphabets.
    let greek = LANGUAGES.iter().position(|l| l.0 == ":el").unwrap();
    for text in all_strings(GREEK, 4) {
        mappers.write_upper(&mut out, &text, greek);
    }
    let dutch = LANGUAGES.iter().position(|l| l.0 == ":nl").unwrap();
    for text in all_strings(DUTCH, 4) {
        mappers.write_titles(&mut out, &text, dutch);
    }
    let armenian = LANGUAGES.iter().position(|l| l.0 == ":hy").unwrap();
    for text in all_strings(ARMENIAN, 3) {
        mappers.write_all(&mut out, &text, armenian);
        mappers.write_all(&mut out, &text, 0);
    }
    for text in all_strings(TURKIC, 3) {
        for name in [":lt", ":tr", ":az"] {
            let language = LANGUAGES.iter().position(|l| l.0 == name).unwrap();
            mappers.write_all(&mut out, &text, language);
        }
    }

    // The random strings.
    let mut pool: Vec<u32> = Vec::new();
    for alphabet in [GREEK, DUTCH, ARMENIAN, TURKIC, OTHERS] {
        pool.extend_from_slice(alphabet);
    }
    let mut short: BTreeSet<String> = BTreeSet::new();
    for number in 0..count {
        let length = 1 + (next() % 8) as usize;
        let cps: Vec<u32> = (0..length)
            .map(|_| pool[(next() % pool.len() as u64) as usize])
            .collect();
        let text = text_of(&cps);
        mappers.write_all(&mut out, &text, number % LANGUAGES.len());
        if length <= 2 {
            short.insert(text);
        }
    }

    // The case closure of strings.
    let mut candidates: BTreeSet<String> = short;
    for fold in &folded {
        candidates.insert(fold.clone());
        let mut shorter: Vec<char> = fold.chars().collect();
        shorter.pop();
        candidates.insert(shorter.iter().collect());
        candidates.insert(format!("{fold}a"));
        candidates
            .insert(cm.uppercase_to_string(fold, &LANGUAGES[0].1).into_owned());
    }
    for text in &candidates {
        let mut closure = Closure::default();
        let found = closer.add_string_case_closure_to(text, &mut closure);
        writeln!(
            out,
            " (:string-closure {} {} {})",
            lisp(text),
            if found { "t" } else { "nil" },
            closure.lisp()
        )
        .unwrap();
    }

    writeln!(out, ")").unwrap();
}
