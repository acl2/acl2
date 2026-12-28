// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write random byte sequences with the scalar values that the standard
//! library of Rust decodes from them with String::from_utf8_lossy, which
//! puts U+FFFD for the ill-formed parts, for comparison with the UTF-8
//! decoder of the ACL2 library: see the book compare-encodings in the
//! directory above, and the section "Validation" of ../../README.md.
//!
//! Usage: utf8 COUNT SEED > FILE
//!
//! The output is one ACL2 object, a list of COUNT cases, each of the form
//! (UTF-8 bytes scalar-values offset length).  The bytes are one to eight
//! pieces drawn with a pseudo-random generator seeded with SEED, of the
//! kinds of the UTF-8 cases of the script ../python-encodings.py: an ASCII
//! byte, a trailing byte (80..BF), a byte that is never in UTF-8 (C0, C1,
//! F5..FF), the first byte of a row of Table 3-7 of the Unicode Standard, a
//! byte at an end of the range of the second byte of a row, or the
//! encoding of a scalar value, whole or without its last bytes.  The last
//! two elements are what std::str::from_utf8 says of the first error:
//! valid_up_to and error_len, with NIL for None; if there is no error, they
//! are the length of the bytes and 0.  After the case of a well-formed
//! byte sequence there is a second case, of the form
//! (UTF-8-BOUNDARIES bytes offsets), with the offsets, from 0 to one more
//! than the length of the bytes, for which str::is_char_boundary is true.
//! The program also says, on the standard error, how many of the byte
//! sequences are ill-formed (std::str::from_utf8 fails on them).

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

const FIRST_BYTES: &[u8] = &[
    0xC2, 0xDF, 0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4,
];

const SECOND_BYTE_ENDS: &[u8] =
    &[0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0];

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

fn piece(rng: &mut Rng, bytes: &mut Vec<u8>) {
    match rng.below(8) {
        0 => bytes.push(rng.below(0x80) as u8),
        1 => bytes.push(0x80 + rng.below(0x40) as u8),
        2 => bytes.push(match rng.below(3) {
            0 => 0xC0,
            1 => 0xC1,
            _ => 0xF5 + rng.below(11) as u8,
        }),
        3 => bytes.push(FIRST_BYTES[rng.below(FIRST_BYTES.len())]),
        4 => bytes.push(SECOND_BYTE_ENDS[rng.below(SECOND_BYTE_ENDS.len())]),
        kind => {
            let (low, high) = ROWS[rng.below(ROWS.len())];
            let sv = match rng.below(3) {
                0 => low,
                1 => high,
                _ => low + rng.below((high - low + 1) as usize) as u32,
            };
            let mut buffer = [0u8; 4];
            let encoding = char::from_u32(sv)
                .expect("scalar value")
                .encode_utf8(&mut buffer)
                .as_bytes();
            if kind == 7 && encoding.len() > 1 {
                let n = 1 + rng.below(encoding.len() - 1);
                bytes.extend_from_slice(&encoding[..n]);
            } else {
                bytes.extend_from_slice(encoding);
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: utf8 COUNT SEED > FILE");
        std::process::exit(2);
    }
    let count: usize = args[1].parse().expect("COUNT");
    let mut rng = Rng(args[2].parse::<u64>().expect("SEED") | 1);
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut ill_formed = 0;
    writeln!(out, "(").unwrap();
    for _ in 0..count {
        let mut bytes = Vec::new();
        for _ in 0..1 + rng.below(8) {
            piece(&mut rng, &mut bytes);
        }
        let mut boundaries = None;
        let (offset, length) = match std::str::from_utf8(&bytes) {
            Ok(text) => {
                boundaries = Some(
                    (0..=bytes.len() + 1)
                        .filter(|&i| text.is_char_boundary(i))
                        .map(|i| i.to_string())
                        .collect::<Vec<_>>()
                        .join(" "),
                );
                (bytes.len(), "0".to_string())
            }
            Err(error) => {
                ill_formed += 1;
                let length = match error.error_len() {
                    Some(n) => n.to_string(),
                    None => "NIL".to_string(),
                };
                (error.valid_up_to(), length)
            }
        };
        let input = bytes
            .iter()
            .map(|b| b.to_string())
            .collect::<Vec<_>>()
            .join(" ");
        let output = String::from_utf8_lossy(&bytes)
            .chars()
            .map(|c| (c as u32).to_string())
            .collect::<Vec<_>>()
            .join(" ");
        writeln!(out, "(UTF-8 ({input}) ({output}) {offset} {length})")
            .unwrap();
        if let Some(offsets) = boundaries {
            writeln!(out, "(UTF-8-BOUNDARIES ({input}) ({offsets}))").unwrap();
        }
    }
    writeln!(out, ")").unwrap();
    eprintln!("utf8: {count} cases, {ill_formed} ill-formed");
}
