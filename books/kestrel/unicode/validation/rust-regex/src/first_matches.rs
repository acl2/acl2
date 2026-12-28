// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the first match that the crate regex finds for each regular
//! expression and each text of the file that the script generate.py of
//! the directory ../regex-orders writes, for comparison with the named
//! orders of the ACL2 library: see the book compare-regex-orders in the
//! directory above, and the section "Validation" of ../../README.md.
//!
//! Usage: regex-first-matches < PATTERNS > RESULTS
//!
//! Each line of PATTERNS has the number of a regular expression, a tab,
//! the pattern, and then for each text a tab, an equals sign and the
//! text.  RESULTS has, for each line, one ACL2 object
//! (number result ... result), where each result is nil, for no match,
//! or (start end), the positions of the first match.  The texts are
//! ASCII, so the positions count bytes and scalar values alike.  The
//! object is (number :rejected) for a pattern that the crate does not
//! accept.

use regex::Regex;
use std::io::{self, BufRead, Write};

fn main() -> io::Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let line = line?;
        let mut fields = line.split('\t');
        let number = fields.next().unwrap_or("");
        let pattern = fields.next().unwrap_or("");
        let regex = match Regex::new(pattern) {
            Ok(regex) => regex,
            Err(_) => {
                writeln!(out, "({} :rejected)", number)?;
                continue;
            }
        };
        write!(out, "({}", number)?;
        for field in fields {
            match regex.find(&field[1..]) {
                Some(found) => {
                    write!(out, " ({} {})", found.start(), found.end())?
                }
                None => write!(out, " nil")?,
            }
        }
        writeln!(out, ")")?;
    }
    Ok(())
}
