// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their sentences, as the crate
//! unicode-segmentation gives them, for comparison with the ACL2 library:
//! see the book compare-sentences in the directory above, and the section
//! "Validation" of ../../README.md.
//!
//! Usage: sentences COUNT SEED > FILE
//!
//! The output is one ACL2 object, a list of cases, each of the form
//! (code-points lengths): a string, and the numbers of code points of its
//! sentences, in order.  The first six strings are TEXTS, the texts of the
//! theorem sentence-boundaries-and-other-segments-examples of the library,
//! which have a sentence boundary inside a grapheme cluster or inside a
//! word.  The others are COUNT strings of one to sixteen code points,
//! drawn, with a pseudo-random generator seeded with SEED, from ALPHABET,
//! which has code points of every value of Sentence_Break, and ten whose
//! value is not the same in all of Unicode 16.0.0, 17.0.0 and 18.0.0; the
//! full stop, the space and the letters a and A are there several times,
//! so that the contexts of the rules SB6 to SB11 come up often.  The
//! sentences are the pieces between the sentence boundaries of UAX #29,
//! Section 5.1.1, which split_sentence_bounds gives.

use std::env;
use std::io::{self, Write};
use unicode_segmentation::UnicodeSegmentation;

const ALPHABET: &[u32] = &[
    0x000D, 0x000A, // CR, LF
    0x0085, 0x2028, 0x2029, // Sep
    0x0300, 0x0308, 0x0903, 0x200D, 0xE0020, // Extend
    0x00AD, 0x200E, 0x2060, 0x070F, // Format
    0x0020, 0x0020, 0x0020, 0x0009, 0x00A0, 0x3000, // Sp
    0x0061, 0x0061, 0x0062, 0x03B1, // Lower
    0x0041, 0x0041, 0x0042, 0x01C5, // Upper
    0x05D0, 0x4E00, 0x0E33, 0x0915, 0x05F3, 0xAC00, 0x01BB, // OLetter
    0x0031, 0x0661, 0x0600, 0xFF11, // Numeric
    0x002E, 0x002E, 0x002E, 0x2024, 0xFF0E, // ATerm
    0x002C, 0x003A, 0x2014, // SContinue
    0x0021, 0x003F, 0x3002, 0x203C, // STerm
    0x0022, 0x0028, 0x0029, 0x2019, 0x00BB, // Close
    0x0001, 0x0023, 0x00A9, 0x1F600, 0x1F3FB, 0x1F1E6, // Other
    // Sentence_Break is not the same in 16.0.0 and in 17.0.0
    0x0295, 0x1ACF, 0xA7CE, 0xA7CF, 0x11DE0,
    // Sentence_Break is not the same in 17.0.0 and in 18.0.0
    0x0558, 0x05C8, 0x2E60, 0x2E62, 0xA7DD,
];

const TEXTS: &[&[u32]] = &[
    &[0x0021, 0x1F3FB],
    &[0x0021, 0x0E33],
    &[0x0021, 0x070F, 0x0061],
    &[0x0021, 0x094D, 0x0915],
    &[0x203C, 0x200D, 0x1F600],
    &[0x05D0, 0x002E, 0x05D0],
];

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: sentences COUNT SEED > FILE");
        std::process::exit(2);
    }
    let count: usize = args[1].parse().expect("COUNT");
    let mut state: u64 = args[2].parse::<u64>().expect("SEED") | 1;
    // xorshift64*
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545F4914F6CDD1D)
    };
    eprintln!(
        "sentences: unicode-segmentation for Unicode {:?}",
        unicode_segmentation::UNICODE_VERSION
    );
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();
    for number in 0..TEXTS.len() + count {
        let cps: Vec<u32> = if number < TEXTS.len() {
            TEXTS[number].to_vec()
        } else {
            let length = 1 + (next() % 16) as usize;
            (0..length)
                .map(|_| ALPHABET[(next() % ALPHABET.len() as u64) as usize])
                .collect()
        };
        let text: String = cps
            .iter()
            .map(|&c| char::from_u32(c).unwrap())
            .collect();
        let lengths: Vec<String> = text
            .split_sentence_bounds()
            .map(|s| s.chars().count().to_string())
            .collect();
        let cps: Vec<String> = cps.iter().map(|c| c.to_string()).collect();
        writeln!(out, " (({}) ({}))", cps.join(" "), lengths.join(" "))
            .unwrap();
    }
    writeln!(out, ")").unwrap();
}
