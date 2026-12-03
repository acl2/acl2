// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their extended grapheme clusters, as the
//! crate unicode-segmentation gives them, for comparison with the ACL2
//! library: see the book compare-graphemes in the directory above, and the
//! section "Validation" of ../../README.md.
//!
//! Usage: graphemes COUNT SEED > FILE
//!
//! The output is one ACL2 object, a list of COUNT cases, each of the form
//! (code-points lengths): a string of one to twelve code points, and the
//! numbers of code points of its clusters, in order.  The code points are
//! drawn, with a pseudo-random generator seeded with SEED, from ALPHABET,
//! which has code points of every value of Grapheme_Cluster_Break and of
//! Indic_Conjunct_Break, and with Extended_Pictographic.

use std::env;
use std::io::{self, Write};
use unicode_segmentation::UnicodeSegmentation;

const ALPHABET: &[u32] = &[
    0x000D, 0x000A, 0x0000, 0x0007, 0x200B, 0x2028, // CR, LF, Control
    0x0300, 0x0308, 0x093C, 0x094D, 0x09CD, 0x1039, // Extend
    0x17D2, 0x1F3FB, 0xFE0F, 0xE0020, 0xE007F, 0x200C, 0x0951, 0x0D3B,
    0x200D, // ZWJ
    0x1F1E6, 0x1F1E7, 0x1F1E8, // Regional_Indicator
    0x0600, 0x0605, 0x110BD, 0x0D4E, // Prepend
    0x0903, 0x093E, 0x0E33, // SpacingMark
    0x1100, 0xA960, 0x1160, 0x11A2, 0xD7B0, 0x16D63, // L, V
    0x11A8, 0xD7CB, 0xAC00, 0xAC1C, 0xAC01, 0xAC02, // T, LV, LVT
    0x0061, 0x0020, 0x05D0, 0x00A9, 0x0E01, // Other
    0x0915, 0x0924, 0x0930, 0x0995, 0x0A95, 0x0B15, 0x0C15, 0x0D15, // Consonant
    0x1000, 0x1780, 0x1CF5, // Consonant or Linker in some versions
    0x2764, 0x1F466, 0x1F469, 0x1F468, // Extended_Pictographic
];

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: graphemes COUNT SEED > FILE");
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
        "graphemes: unicode-segmentation for Unicode {:?}",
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
            .graphemes(true)
            .map(|g| g.chars().count().to_string())
            .collect();
        let cps: Vec<String> = cps.iter().map(|c| c.to_string()).collect();
        writeln!(out, " (({}) ({}))", cps.join(" "), lengths.join(" "))
            .unwrap();
    }
    writeln!(out, ")").unwrap();
}
