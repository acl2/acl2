// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the ranges of the scalar values that the standard library of Rust
//! escapes (char::escape_debug), for comparison with the ACL2 library: see
//! the book compare-escapes in the directory above, and the section
//! "Validation" of ../../README.md.
//!
//! Usage: escapes VERSION > FILE
//!
//! VERSION, e.g. 17.0.0, must be the version of Unicode of the standard
//! library of the toolchain (char::UNICODE_VERSION); the program stops if
//! it is not.
//!
//! The output is one ACL2 object, a list of ranges, each of the form
//! (first last).  A scalar value is in a range if what char::escape_debug
//! writes for it is neither the character itself nor a backslash followed
//! by the character itself.  So the ranges have the characters written as
//! \u{...} and U+0000, the tab, the line feed and the carriage return,
//! which are written as \0, \t, \n and \r; they do not have the two
//! quotation marks and the backslash, which are written after a backslash.
//! The program also says, on the standard error, how many scalar values
//! are in the ranges.

use std::env;
use std::io::{self, Write};

fn escaped(ch: char) -> bool {
    let written: Vec<char> = ch.escape_debug().collect();
    !(written == [ch] || written == ['\\', ch])
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: escapes VERSION > FILE");
        std::process::exit(2);
    }
    let (major, minor, update) = char::UNICODE_VERSION;
    let version = format!("{major}.{minor}.{update}");
    if version != args[1] {
        eprintln!("escapes: the standard library has Unicode {version}");
        std::process::exit(1);
    }
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut first: Option<u32> = None;
    let mut count = 0;
    writeln!(out, "(").unwrap();
    for cp in 0u32..=0x110000 {
        let yes = match char::from_u32(cp) {
            Some(ch) => escaped(ch),
            None => false,
        };
        if yes {
            count += 1;
        }
        match (yes, first) {
            (true, None) => first = Some(cp),
            (false, Some(start)) => {
                writeln!(out, "({} {})", start, cp - 1).unwrap();
                first = None;
            }
            _ => {}
        }
    }
    writeln!(out, ")").unwrap();
    eprintln!("escapes: {count} scalar values are escaped");
}
