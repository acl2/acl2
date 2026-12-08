// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their words, as the crate unicode-segmentation
//! gives them, for comparison with the ACL2 library: see the book
//! compare-words in the directory above, and the section "Validation" of
//! ../../README.md.
//!
//! Usage: words COUNT SEED > FILE
//!
//! The output is one ACL2 object, a list of COUNT cases, each of the form
//! (code-points lengths): a string of one to twelve code points, and the
//! numbers of code points of its words, in order.  The code points are
//! drawn, with a pseudo-random generator seeded with SEED, from ALPHABET,
//! which has code points of every value of Word_Break, and some with
//! Extended_Pictographic.  The words are the pieces between the word
//! boundaries of UAX #29, Section 4.1.1, which split_word_bounds gives.

use std::env;
use std::io::{self, Write};
use unicode_segmentation::UnicodeSegmentation;

const ALPHABET: &[u32] = &[
    0x000D, 0x000A, 0x000B, 0x0085, 0x2028, // CR, LF, Newline
    0x0300, 0x0308, 0x0903, 0x094D, 0x1F3FB, 0xFE0F, 0xE0020, 0x200C, // Extend
    0x200D, // ZWJ
    0x1F1E6, 0x1F1E7, 0x1F1E8, // Regional_Indicator
    0x00AD, 0x200E, 0x2060, // Format
    0x3031, 0xFF70, // Katakana
    0x05D0, 0x05D1, // Hebrew_Letter
    0x0061, 0x0062, 0x00B8, 0x05F3, 0x24C2, 0x0D4E, 0x0915, 0x1100, 0x1161,
    0xAC00, // ALetter, U+00B8 from Unicode 17.0.0 on
    0x0027, // Single_Quote
    0x0022, // Double_Quote
    0x002E, 0x2019, // MidNumLet
    0x003A, 0x00B7, // MidLetter
    0x002C, 0x003B, // MidNum
    0x0031, 0x0661, 0x0600, // Numeric
    0x005F, 0x202F, // ExtendNumLet
    0x0020, 0x3000, // WSegSpace
    0x0021, 0x00A9, 0x2764, 0x1F466, 0x0001, 0x0E01, 0x0E33, 0x4E00, // Other
];

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: words COUNT SEED > FILE");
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
        "words: unicode-segmentation for Unicode {:?}",
        unicode_segmentation::UNICODE_VERSION
    );
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();
    for _ in 0..count {
        let length = 1 + (next() % 12) as usize;
        let cps: Vec<u32> = (0..length)
            .map(|_| ALPHABET[(next() % ALPHABET.len() as u64) as usize])
            .collect();
        let text: String = cps
            .iter()
            .map(|&c| char::from_u32(c).unwrap())
            .collect();
        let lengths: Vec<String> = text
            .split_word_bounds()
            .map(|w| w.chars().count().to_string())
            .collect();
        let cps: Vec<String> = cps.iter().map(|c| c.to_string()).collect();
        writeln!(out, " (({}) ({}))", cps.join(" "), lengths.join(" "))
            .unwrap();
    }
    writeln!(out, ")").unwrap();
}
