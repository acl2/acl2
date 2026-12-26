// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random strings with their bytes in CESU-8, and random byte
//! sequences with what they decode to as CESU-8, as the crate cesu8 gives
//! them (cesu8::to_cesu8 and cesu8::from_cesu8), for comparison with the
//! ACL2 library: see the book compare-encodings in the directory above,
//! and the section "Validation" of ../../README.md.
//!
//! Usage: cesu8-cases COUNT SEED > FILE
//!
//! The output is one ACL2 object, a list of 2 * COUNT cases.  Half have
//! the form (CESU-8-ENCODE scalar-values bytes): one to eight scalar
//! values, drawn with a pseudo-random generator seeded with SEED from the
//! rows of Table 3-7 of the Unicode Standard, and their bytes.  The other
//! half have the form (CESU-8-DECODE bytes result), where the bytes are
//! one to eight pieces: an ASCII byte, a byte from 80 to FF, the UTF-8
//! encoding of a scalar value, the six bytes of a scalar value above
//! U+FFFF in CESU-8, or the three bytes of a surrogate code point.  The
//! result is (T scalar-values) if cesu8::from_cesu8 succeeds, and
//! (NIL NIL) if it gives an error.  The program also says, on the
//! standard error, how many of the byte sequences give an error.

use std::env;
use std::io::{self, Write};

// The ranges of the scalar values of the rows of Table 3-7.
const ROWS: &[(u32, u32)] = &[
    (0x0000, 0x007F),
    (0x0080, 0x07FF),
    (0x0800, 0x0FFF),
    (0x1000, 0xCFFF),
    (0xD000, 0xD7FF),
    (0xE000, 0xFFFF),
    (0x10000, 0x3FFFF),
    (0x40000, 0xFFFFF),
    (0x100000, 0x10FFFF),
];

// xorshift64*
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn scalar_value(rng: &mut Rng, rows: &[(u32, u32)]) -> char {
    let (low, high) = rows[rng.below(rows.len())];
    let sv = match rng.below(3) {
        0 => low,
        1 => high,
        _ => low + rng.below((high - low + 1) as usize) as u32,
    };
    char::from_u32(sv).expect("scalar value")
}

// The three bytes of a code unit from 0800 to FFFF.
fn three_bytes(unit: u16, bytes: &mut Vec<u8>) {
    bytes.push(0xE0 | (unit >> 12) as u8);
    bytes.push(0x80 | ((unit >> 6) & 0x3F) as u8);
    bytes.push(0x80 | (unit & 0x3F) as u8);
}

fn piece(rng: &mut Rng, bytes: &mut Vec<u8>) {
    match rng.below(8) {
        0 => bytes.push(rng.below(0x80) as u8),
        1 => bytes.push(0x80 + rng.below(0x80) as u8),
        2 | 3 => {
            let mut buffer = [0u8; 4];
            let ch = scalar_value(rng, ROWS);
            bytes.extend_from_slice(ch.encode_utf8(&mut buffer).as_bytes());
        }
        4 | 5 | 6 => {
            let mut units = [0u16; 2];
            let ch = scalar_value(rng, &ROWS[6..]);
            for unit in ch.encode_utf16(&mut units) {
                three_bytes(*unit, bytes);
            }
        }
        _ => three_bytes(0xD800 + rng.below(0x800) as u16, bytes),
    }
}

fn numbers(values: impl Iterator<Item = u32>) -> String {
    values.map(|v| v.to_string()).collect::<Vec<_>>().join(" ")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: cesu8-cases COUNT SEED > FILE");
        std::process::exit(2);
    }
    let count: usize = args[1].parse().expect("COUNT");
    let mut rng = Rng(args[2].parse::<u64>().expect("SEED") | 1);
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut errors = 0;
    writeln!(out, "(").unwrap();
    for _ in 0..count {
        let text: String = (0..1 + rng.below(8))
            .map(|_| scalar_value(&mut rng, ROWS))
            .collect();
        let encoded = cesu8::to_cesu8(&text);
        writeln!(
            out,
            "(CESU-8-ENCODE ({}) ({}))",
            numbers(text.chars().map(|c| c as u32)),
            numbers(encoded.iter().map(|&b| b as u32))
        )
        .unwrap();
        let mut bytes = Vec::new();
        for _ in 0..1 + rng.below(8) {
            piece(&mut rng, &mut bytes);
        }
        let input = numbers(bytes.iter().map(|&b| b as u32));
        match cesu8::from_cesu8(&bytes) {
            Ok(decoded) => writeln!(
                out,
                "(CESU-8-DECODE ({input}) (T ({})))",
                numbers(decoded.chars().map(|c| c as u32))
            )
            .unwrap(),
            Err(_) => {
                errors += 1;
                writeln!(out, "(CESU-8-DECODE ({input}) (NIL NIL))").unwrap()
            }
        }
    }
    writeln!(out, ")").unwrap();
    eprintln!("cesu8-cases: {count} byte sequences, {errors} errors");
}
