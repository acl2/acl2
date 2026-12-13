// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their break opportunities, as the line
//! segmenter of ICU4X gives them, for comparison with the ACL2 library: see
//! the book compare-lines in the directory above, and the section
//! "Validation" of ../../README.md.
//!
//! This one source file is built by one Cargo package for each version of
//! Unicode (v17.0.0 and v18.0.0, in this directory), which pins the version
//! of the crate icu_segmenter whose data are for that version.  Usage:
//!
//!     lines VERSION COUNT SEED [default] > FILE
//!
//! The segmenter is LineSegmenter::new_neo_for_non_complex_scripts, with
//! the default options, which follows the rules of UAX #14 for the version
//! of Unicode of the data of the crate; with the argument default, it is
//! LineSegmenter::new_for_non_complex_scripts, whose rules are those of
//! Unicode 15.1.0, as the crate says.  Neither breaks the scripts whose
//! class is SA as UAX #14 does by default, so the strings have none of
//! them.  VERSION, e.g. 17.0.0, must be the version of Unicode of the
//! data of the crate.  The crate 2.3.0 does not say which version its data
//! are for, so the program checks it with the first segmenter on two texts
//! that are broken differently in different versions: U+0020 U+2010 a,
//! whose U+2010 is a hyphen of the class HH from 17.0.0 on, and U+2013
//! U+00A0, whose U+2013 is of the class BA in 18.0.0 and HH in 17.0.0.
//!
//! The output is one ACL2 object, a list of cases, each of the form
//! (code-points positions): a string, and the positions where a line may
//! end, each given by the number of code points before it, in increasing
//! order; the last is the end of the string.  The segmenter also gives the
//! start of the string, where no line may end: it is not written.  The
//! first strings are TEXTS, the texts of the theorems line-breaking-examples
//! and line-breaks-and-grapheme-clusters-examples of the library.  The
//! others are COUNT strings of one to twelve code points, drawn, with a
//! pseudo-random generator seeded with SEED, from ALPHABET, which has code
//! points of every class of Line_Break but SA and SG, those that rules
//! LB15a to LB30b look at for other properties, and those whose class is
//! not the same in all of Unicode 16.0.0, 17.0.0 and 18.0.0; the space,
//! the combining marks and some letters and digits are there several
//! times, so that the contexts of the rules come up often.

use icu_segmenter::options::LineBreakOptions;
use icu_segmenter::LineSegmenter;
use std::env;
use std::io::{self, Write};

const ALPHABET: &[u32] = &[
    0x000D, 0x000A, 0x0085, 0x000B, 0x2028, // CR, LF, NL, BK
    0x0020, 0x0020, 0x0020, 0x0020, // SP
    0x200B, 0x2060, 0x200D, // ZW, WJ, ZWJ
    0x0301, 0x0301, 0x0308, 0x0001, // CM
    0x00A0, 0x202F, // GL
    0x0022, 0x201C, 0x201D, 0x00AB, 0x00BB, 0x2018, // QU
    0x0028, 0x005B, 0x300C, 0xFF08, // OP, the last two East Asian
    0x007D, 0x3001, 0x300D, // CL, the last two East Asian
    0x0029, 0x005D, 0xFF09, // CP, the last East Asian
    0x0021, 0x003F, 0xFF01, // EX
    0x002C, 0x002E, 0x002E, 0x003A, // IS
    0x002F, // SY
    0x0030, 0x0031, 0x0031, 0x0661, // NU
    0x0024, 0x002B, 0x20B9, // PR
    0x0025, 0x00A2, // PO
    0x0061, 0x0061, 0x0062, 0x0041, 0x25CC, // AL
    0x05D0, 0x05D1, // HL
    0x002D, 0x002D, // HY
    0x058A, // HH from 17.0.0 on
    0x0009, 0x007C, 0x3000, // BA, the last East Asian
    0x00B4, // BB
    0x2014, // B2
    0x2026, // IN
    0x3005, 0xFF9E, 0x3041, // NS, and CJ
    0x4E00, 0x3042, 0x1F600, // ID
    0x1F466, 0x261D, // EB
    0x1F3FB, // EM
    0x1F1E6, 0x1F1E8, 0x1F1E8, // RI
    0x1100, 0x1160, 0x11A8, 0xAC00, 0xAC01, // JL, JV, JT, H2, H3
    0x1B05, 0x11003, 0x1B50, 0x1BF2, 0x1B44, // AK, AP, AS, VF, VI
    0xFFFC, // CB
    0x00A7, // AI
    0xE000, 0x0378, // XX
    0x1FC00, // unassigned and Extended_Pictographic
    // Line_Break is not the same in 16.0.0 and in 17.0.0
    0x034F, 0x2010, 0x2800,
    // Line_Break is not the same in 17.0.0 and in 18.0.0
    0x00AD, 0x00B7, 0x0387, 0x2012, 0x2013, 0xFE51,
];

const TEXTS: &[&[u32]] = &[
    &[0x0024, 0x0028, 0x0031, 0x0032, 0x002E, 0x0033, 0x0035, 0x0029],
    &[0x0032, 0x002C, 0x0031, 0x0032, 0x0033, 0x0034],
    &[0x0028, 0x0031, 0x0032, 0x0029, 0x00A2],
    &[0x0031, 0x0032, 0x002E, 0x0035, 0x0034, 0x00A2],
    &[0x002E, 0x0035, 0x0030],
    &[
        0x20B9, 0x0031, 0x002C, 0x0030, 0x0030, 0x002C, 0x0030, 0x0030,
        0x0030, 0x002E, 0x0030, 0x0030,
    ],
    &[0x002D, 0x0031, 0x002F, 0x0031, 0x0032],
    &[
        0x0070, 0x0065, 0x0072, 0x0073, 0x006F, 0x006E, 0x0028, 0x0073,
        0x0029,
    ],
    &[
        0x65E5, 0x4E2D, 0x97D3, 0x7D71, 0x5408, 0x6F22, 0x5B57, 0x62E1,
        0x5F35, 0x0047, 0x300C, 0x30E6, 0x30CB, 0x30B3, 0x30FC, 0x30C9,
        0x300D,
    ],
    &[0x0061, 0x0020, 0x002E, 0x0035],
    &[0x0061, 0x0020, 0x201C, 0x0062, 0x201D, 0x0020, 0x0063],
    &[0x0061, 0x000D, 0x000A, 0x0062, 0x0020, 0x0063],
    &[0x1F1E6, 0x1F1E8, 0x1F1E6, 0x1F1E8, 0x1F1E6],
    &[0x0020, 0x0301],
    &[0x00A0, 0x0301, 0x002D, 0x0041],
    &[0x2013, 0x00A0],
    &[0x0020, 0x002D, 0x05D0],
    &[0x4E00, 0x0E33],
    &[0x0061, 0x1F3FB],
];

fn die(message: &str) -> ! {
    eprintln!("lines: error: {message}");
    std::process::exit(2);
}

fn string_of(cps: &[u32]) -> String {
    cps.iter()
        .map(|&c| char::from_u32(c).unwrap_or_else(|| die("not a char")))
        .collect()
}

/// The positions where a line may end, in code points, without the start.
fn positions(
    segmenter: &icu_segmenter::LineSegmenterBorrowed,
    text: &str,
) -> Vec<usize> {
    let mut result = Vec::new();
    for offset in segmenter.segment_str(text) {
        if offset == 0 {
            continue;
        }
        if !text.is_char_boundary(offset) {
            die("a break inside a code point");
        }
        result.push(text[..offset].chars().count());
    }
    result
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 && !(args.len() == 5 && args[4] == "default") {
        die("usage: lines VERSION COUNT SEED [default] > FILE");
    }
    let count: usize = args[2].parse().unwrap_or_else(|_| die("COUNT"));
    let mut state: u64 =
        args[3].parse::<u64>().unwrap_or_else(|_| die("SEED")) | 1;
    // xorshift64*
    let mut next = move || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545F4914F6CDD1D)
    };
    let neo = LineSegmenter::new_neo_for_non_complex_scripts(
        LineBreakOptions::default(),
    );
    // Which version of Unicode the data are for.
    let has_17 =
        positions(&neo, &string_of(&[0x0020, 0x2010, 0x0061])) == vec![1, 3];
    let has_18 = positions(&neo, &string_of(&[0x2013, 0x00A0])) == vec![2];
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
    let default_rules = args.len() == 5;
    let segmenter = if default_rules {
        LineSegmenter::new_for_non_complex_scripts(LineBreakOptions::default())
    } else {
        neo
    };
    eprintln!(
        "lines: icu_segmenter with data for {data_version}, {} rules",
        if default_rules { "default" } else { "neo" }
    );
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    writeln!(out, "(").unwrap();
    for number in 0..TEXTS.len() + count {
        let cps: Vec<u32> = if number < TEXTS.len() {
            TEXTS[number].to_vec()
        } else {
            let length = 1 + (next() % 12) as usize;
            (0..length)
                .map(|_| ALPHABET[(next() % ALPHABET.len() as u64) as usize])
                .collect()
        };
        let found = positions(&segmenter, &string_of(&cps));
        let cps: Vec<String> = cps.iter().map(|c| c.to_string()).collect();
        let found: Vec<String> = found.iter().map(|p| p.to_string()).collect();
        writeln!(out, " (({}) ({}))", cps.join(" "), found.join(" ")).unwrap();
    }
    writeln!(out, ")").unwrap();
}
