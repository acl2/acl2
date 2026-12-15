// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write strings with their widths, as the crate unicode-width gives them,
//! for comparison with the ACL2 library: see the book compare-string-widths
//! in the directory above, and the section "Validation" of ../../README.md.
//!
//! Usage: string-widths COUNT SEED > FILE
//!
//! The output is one ACL2 object, a list of cases, each of the form
//! (code-points width width-east-asian): a string, the number of columns
//! that the method width gives it, and the number that width_cjk gives it.
//! The first strings are SEQUENCES, one for each kind of sequence whose
//! width is not the sum of the widths of its characters, by the rules of
//! the crate.  Then come SOLIDUS, seven strings on which the ACL2 library
//! follows the rule of the documentation of the crate and the crate does
//! not: a less-than sign, one of seven code points that the tables of the
//! crate let pass, and U+0338.  The others are COUNT strings of one to six
//! pieces, drawn with a pseudo-random generator seeded with SEED; a piece
//! is one of SEQUENCES or one of the code points of SINGLES, so that the
//! strings have the sequences whole, cut, and next to each other.

use std::env;
use std::io::{self, Write};
use unicode_width::UnicodeWidthStr;

const SEQUENCES: &[&[u32]] = &[
    // CR LF
    &[0x000D, 0x000A],
    // an emoji presentation sequence
    &[0x2764, 0xFE0F],
    // a text presentation sequence
    &[0x231A, 0xFE0E],
    // a text presentation sequence of the block Enclosed Ideographic
    // Supplement
    &[0x1F21A, 0xFE0E],
    // an emoji modifier sequence
    &[0x1F44D, 0x1F3FB],
    // a flag sequence
    &[0x1F1E6, 0x1F1FF],
    // three regional indicators
    &[0x1F1E6, 0x1F1E6, 0x1F1E6],
    // a keycap sequence
    &[0x0023, 0xFE0F, 0x20E3],
    // an emoji ZWJ sequence
    &[0x1F468, 0x200D, 0x1F469, 0x200D, 0x1F9D1],
    // an emoji ZWJ sequence with an emoji presentation sequence
    &[0x1F469, 0x200D, 0x2764, 0xFE0F, 0x200D, 0x1F468],
    // an emoji ZWJ sequence with a modifier
    &[0x1F9D1, 0x1F3FB, 0x200D, 0x1F9D1, 0x1F3FF],
    // an emoji ZWJ sequence that ends with a flag
    &[0x1F600, 0x200D, 0x1F1E6, 0x1F1FF],
    // an emoji ZWJ sequence that ends with a keycap sequence
    &[0x1F600, 0x200D, 0x0030, 0xFE0F, 0x20E3],
    // the tag sequence of the flag of England
    &[0x1F3F4, 0xE0067, 0xE0062, 0xE0065, 0xE006E, 0xE0067, 0xE007F],
    // an emoji ZWJ sequence that ends with a tag sequence
    &[
        0x1F600, 0x200D, 0x1F3F4, 0xE0067, 0xE0062, 0xE0065, 0xE006E, 0xE0067,
        0xE007F,
    ],
    // a quotation mark and VS1
    &[0x2018, 0xFE00],
    // a quotation mark and VS2
    &[0x201C, 0xFE01],
    // a quotation mark and VS3
    &[0x2019, 0xFE02],
    // Kirat Rai: E, E
    &[0x16D67, 0x16D67],
    // Kirat Rai: AA, E
    &[0x16D63, 0x16D67],
    // Kirat Rai: AA, E, E
    &[0x16D63, 0x16D67, 0x16D67],
    // Kirat Rai: O, E
    &[0x16D69, 0x16D67],
    // Kirat Rai: AA, AI
    &[0x16D63, 0x16D68],
    // Arabic lam, alef
    &[0x0644, 0x0627],
    // Arabic lam, shadda, alef
    &[0x0644, 0x0651, 0x0627],
    // Hebrew alef, ZWJ, lamed
    &[0x05D0, 0x200D, 0x05DC],
    // Buginese a, i, ZWJ, ya
    &[0x1A15, 0x1A17, 0x200D, 0x1A10],
    // Khmer letter, coeng, letter
    &[0x1780, 0x17D2, 0x1780],
    // Lisu tone letters
    &[0xA4F8, 0xA4FC],
    // Old Turkic
    &[0x10C32, 0x200D, 0x10C03],
    // Tifinagh consonant, joiner, consonant
    &[0x2D31, 0x2D7F, 0x2D32],
    // Tifinagh consonant, ZWJ, consonant
    &[0x2D31, 0x200D, 0x2D32],
    // less-than sign and the solidus overlay
    &[0x003C, 0x0338],
    // equals sign, an acute accent and the solidus overlay
    &[0x003D, 0x0301, 0x0338],
    // Hebrew ligature with a default-ignorable mark inside
    &[0x05D0, 0x034F, 0x200D, 0x05DC],
];

const SOLIDUS: &[&[u32]] = &[
    &[0x003C, 0x1011B, 0x0338],
    &[0x003C, 0x1016B, 0x0338],
    &[0x003C, 0x102F5, 0x0338],
    &[0x003C, 0x109D4, 0x0338],
    &[0x003C, 0x10E74, 0x0338],
    &[0x003C, 0x1EC85, 0x0338],
    &[0x003C, 0x1ED15, 0x0338],
];

const SINGLES: &[u32] = &[
    0x0009, 0x000A, 0x000D, 0x0023, 0x002A, 0x0030, 0x003C, 0x003D, 0x003E,
    0x0041, 0x0061, 0x007F, 0x0085, 0x00A0, 0x00A1, 0x00A9, 0x00AD, 0x00AE,
    0x00E9, 0x0300, 0x0301, 0x0338, 0x0345, 0x034F, 0x05D0, 0x05DC, 0x0600,
    0x061C, 0x0622, 0x0627, 0x0644, 0x064B, 0x0651, 0x0670, 0x0671, 0x06B5,
    0x0773, 0x08A6, 0x093C, 0x0F39, 0x115F, 0x1160, 0x1780, 0x1783, 0x17A4,
    0x17B4, 0x17D2, 0x17D8, 0x180B, 0x180F, 0x1A10, 0x1A15, 0x1A16, 0x1A17,
    0x200D, 0x2018, 0x2019, 0x201C, 0x201D, 0x203C, 0x20E3, 0x2260, 0x226E,
    0x231A, 0x261D, 0x2640, 0x2764, 0x2B50, 0x2D31, 0x2D32, 0x2D65, 0x2D66,
    0x2D6F, 0x2D7F, 0x3000, 0x3030, 0x3299, 0x4E00, 0xA4F8, 0xA4FB, 0xA4FC,
    0xA4FD, 0xFE00, 0xFE01, 0xFE02, 0xFE03, 0xFE0E, 0xFE0F, 0xFF01, 0xFF9E,
    0x10C03, 0x10C32, 0x16D63, 0x16D67, 0x16D68, 0x16D69, 0x16D6A, 0x1D15E,
    0x1D165, 0x1D173, 0x1F004, 0x1F1E6, 0x1F1FF, 0x1F201, 0x1F202, 0x1F21A,
    0x1F250, 0x1F3F4, 0x1F3FB, 0x1F3FF, 0x1F44D, 0x1F468, 0x1F469, 0x1F600,
    0x1F9D1, 0xE0001, 0xE0020, 0xE0030, 0xE0039, 0xE0061, 0xE0062, 0xE007A,
    0xE007F,
];

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: string-widths COUNT SEED > FILE");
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
        "string-widths: unicode-width for Unicode {:?}",
        unicode_width::UNICODE_VERSION
    );
    let fixed = SEQUENCES.len() + SOLIDUS.len();
    let pieces = SEQUENCES.len() + SINGLES.len();
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();
    for number in 0..fixed + count {
        let cps: Vec<u32> = if number < SEQUENCES.len() {
            SEQUENCES[number].to_vec()
        } else if number < fixed {
            SOLIDUS[number - SEQUENCES.len()].to_vec()
        } else {
            let length = 1 + (next() % 6) as usize;
            let mut cps = Vec::new();
            for _ in 0..length {
                let piece = (next() % pieces as u64) as usize;
                if piece < SEQUENCES.len() {
                    cps.extend_from_slice(SEQUENCES[piece]);
                } else {
                    cps.push(SINGLES[piece - SEQUENCES.len()]);
                }
            }
            cps
        };
        let text: String = cps
            .iter()
            .map(|&c| char::from_u32(c).unwrap())
            .collect();
        let cps: Vec<String> = cps.iter().map(|c| c.to_string()).collect();
        writeln!(
            out,
            " (({}) {} {})",
            cps.join(" "),
            text.width(),
            text.width_cjk()
        )
        .unwrap();
    }
    writeln!(out, ")").unwrap();
}
