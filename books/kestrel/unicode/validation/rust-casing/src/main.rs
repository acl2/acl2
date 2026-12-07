// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their conversions to lowercase and to
//! uppercase, as the standard library of Rust gives them (str::to_lowercase
//! and str::to_uppercase), for comparison with the ACL2 library: see the
//! book compare-casing in the directory above, and the section "Validation"
//! of ../../README.md.
//!
//! Usage: casing VERSION COUNT SEED > FILE
//!
//! VERSION, e.g. 17.0.0, must be the version of Unicode of the standard
//! library of the toolchain (char::UNICODE_VERSION); the program stops if
//! it is not.
//!
//! The output is one ACL2 object, a list of COUNT cases, each of the form
//! (code-points lowercase uppercase): a string of one to ten code points,
//! and the code points of its two conversions.  The code points are drawn,
//! with a pseudo-random generator seeded with SEED, from ALPHABET, which
//! has U+03A3 GREEK CAPITAL LETTER SIGMA, whose lowercase mapping depends
//! on the casing context Final_Sigma, characters that are cased, that are
//! case-ignorable, that are both, and that are neither, characters whose
//! full case mappings have more than one code point, and characters whose
//! case mappings change from a version of Unicode to the next.  The script
//! ../casing.py writes the same strings, with the conversions of Python or
//! of ICU, and must keep the same ALPHABET.

use std::env;
use std::io::{self, Write};

const ALPHABET: &[u32] = &[
    0x03A3, 0x03A3, 0x03A3, 0x03A3, // GREEK CAPITAL LETTER SIGMA
    0x0391, 0x03B1, 0x03C2, 0x03C3, 0x0041, 0x0061, 0x01C5, // cased
    0x10400, 0x10428, 0x1E921, // cased, outside the BMP
    0x0345, 0x02B0, // cased and case-ignorable
    0x0027, 0x00B7, 0x2019, 0x0300, 0x00AD, 0x02C2, 0x200D, // case-ignorable
    0x0020, 0x0031, 0x3042, // neither
    0x00DF, 0x0130, 0xFB03, 0x1F88, 0x1FB3, 0x0149, 0x1E9E, // full mappings
    0xA7D3, 0xA7D2, 0x0277, 0xA7DD, 0x1DF95, // changed in a later version
];

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        eprintln!("usage: casing VERSION COUNT SEED > FILE");
        std::process::exit(2);
    }
    let (a, b, c) = char::UNICODE_VERSION;
    let version = format!("{a}.{b}.{c}");
    if version != args[1] {
        eprintln!(
            "casing: error: the standard library has Unicode {version}, \
             not {}",
            args[1]
        );
        std::process::exit(1);
    }
    eprintln!("casing: the standard library has Unicode {version}");
    let count: usize = args[2].parse().expect("COUNT");
    let mut state: u64 = args[3].parse::<u64>().expect("SEED") | 1;
    // xorshift64*
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545F4914F6CDD1D)
    };
    let join = |text: &str| {
        text.chars()
            .map(|c| (c as u32).to_string())
            .collect::<Vec<_>>()
            .join(" ")
    };
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();
    for _ in 0..count {
        let length = 1 + (next() % 10) as usize;
        let text: String = (0..length)
            .map(|_| ALPHABET[(next() % ALPHABET.len() as u64) as usize])
            .map(|c| char::from_u32(c).unwrap())
            .collect();
        writeln!(
            out,
            " (({}) ({}) ({}))",
            join(&text),
            join(&text.to_lowercase()),
            join(&text.to_uppercase())
        )
        .unwrap();
    }
    writeln!(out, ")").unwrap();
}
