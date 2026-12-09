// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their restriction levels, as the crate
//! unicode-security gives them, for comparison with the ACL2 library: see
//! the book compare-restriction-levels in the directory above, and the
//! section "Validation" of ../../README.md.
//!
//! Usage: restriction-levels VERSION COUNT SEED > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode that the crate
//! implements; the program stops if the crate says otherwise.
//!
//! The output is one ACL2 object, a list of COUNT cases, each of the form
//! (code-points level): a string of one to six code points and its level,
//! from 1 (ASCII-Only) to 6 (Unrestricted), which detect_restriction_level
//! gives.  The crate uses the General Security Profile as the identifier
//! profile.  The strings are those that ../icu-restriction-levels.py draws
//! with the same COUNT and SEED, from the same ALPHABET with the same
//! pseudo-random generator.

use std::env;
use std::io::{self, Write};
use unicode_security::{RestrictionLevel, RestrictionLevelDetection};

const ALPHABET: &[u32] = &[
    0x0061, 0x0062, 0x0041, 0x0031, 0x002D, 0x005F, 0x0020, // ASCII
    0x00E9, // Latin
    0x0430, 0x03B1, 0x03A9, // Cyrillic, Greek
    0x05E9, 0x0627, 0x0780, // Hebrew, Arabic, Thaana
    0x064B, // ARABIC FATHATAN: Arabic and Syriac
    0x0640, // ARABIC TATWEEL: Arabic and eight other scripts
    0x0561, 0x10D0, 0x1200, 0x1780, 0x0E81, 0x0D85, 0x0E01, 0x0F40,
    0x1000, // Armenian, Georgian, Ethiopic, Khmer, Lao, Sinhala, Thai,
    // Tibetan, Myanmar
    0x0938, 0x094D, 0x0995, 0x0A15, 0x0A95, 0x0B15, 0x0B95, 0x0C15, 0x0C95,
    0x0D15, // Indic scripts
    0x0951, // DEVANAGARI STRESS SIGN UDATTA: Latin and Indic scripts
    0x0965, // DEVANAGARI DOUBLE DANDA: many Indic scripts
    0x3042, 0x30AB, 0x6F22, 0x5207, 0xD55C, 0x3105, // Hiragana, Katakana,
    // Han, Hangul, Bopomofo
    0x30FC, // KATAKANA-HIRAGANA PROLONGED SOUND MARK: Hiragana, Katakana
    0x3006, // IDEOGRAPHIC CLOSING MARK: Han, Hiragana, Katakana
    0x3001, 0x30FB, // CJK punctuation of several scripts
    0x1100, // HANGUL CHOSEONG KIYEOK
    0x0300, 0x0301, 0x0342, 0x0345, 0x0483, 0x3099, 0x1CD0, // marks
    0x0485, // COMBINING CYRILLIC DASIA PNEUMATA: Cyrillic and Latin
    0x1DF8, // COMBINING DOT ABOVE LEFT: Cyrillic and Syriac
    0x00B7, 0x10FB, 0x202F, 0x20F0, 0xA92E, 0xA700, 0x3030, // several scripts
    0x13A0, 0x1401, 0x15AF, 0x0710, 0x1820, 0x2D30, 0x2C80, 0x2C00, 0x16A0,
    0xA000, 0x1950, 0x07C0, // scripts that are not Recommended
    0x1D5C2, 0x2135, // mathematical letters
    0x200C, 0x200D, // joining controls
];

fn level_number(level: RestrictionLevel) -> u32 {
    match level {
        RestrictionLevel::ASCIIOnly => 1,
        RestrictionLevel::SingleScript => 2,
        RestrictionLevel::HighlyRestrictive => 3,
        RestrictionLevel::ModeratelyRestrictive => 4,
        RestrictionLevel::MinimallyRestrictive => 5,
        RestrictionLevel::Unrestricted => 6,
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: restriction-levels VERSION COUNT SEED > FILE");
        std::process::exit(2);
    }
    let (major, minor, update) = unicode_security::UNICODE_VERSION;
    let version = format!("{}.{}.{}", major, minor, update);
    if version != args[1] {
        eprintln!(
            "restriction-levels: unicode-security has Unicode {}, not {}",
            version, args[1]
        );
        std::process::exit(1);
    }
    let count: usize = args[2].parse().expect("COUNT");
    let mut state: u64 = args[3].parse::<u64>().expect("SEED") | 1;
    // xorshift64*
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545F4914F6CDD1D)
    };
    eprintln!("restriction-levels: unicode-security for Unicode {}", version);
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();
    for _ in 0..count {
        let length = 1 + (next() % 6) as usize;
        let cps: Vec<u32> = (0..length)
            .map(|_| ALPHABET[(next() % ALPHABET.len() as u64) as usize])
            .collect();
        let text: String = cps
            .iter()
            .map(|&c| char::from_u32(c).unwrap())
            .collect();
        let level = level_number(text.as_str().detect_restriction_level());
        let cps: Vec<String> = cps.iter().map(|c| c.to_string()).collect();
        writeln!(out, " (({}) {})", cps.join(" "), level).unwrap();
    }
    writeln!(out, ")").unwrap();
}
