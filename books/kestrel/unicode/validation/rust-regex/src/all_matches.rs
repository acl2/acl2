// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the matches that the method find_iter of the crate regex finds
//! for each regular expression and each text of the file that the
//! script generate.py of the directory ../regex-orders writes, for
//! comparison with the named iterations of the ACL2 library: see the
//! book compare-regex-iterations in the directory above, and the
//! section "Validation" of ../../README.md.
//!
//! Usage: regex-all-matches < PATTERNS > RESULTS
//!
//! See first_matches.rs for the lines of PATTERNS.  RESULTS has, for
//! each line, one ACL2 object (number result ... result), where each
//! result is the list of the matches in the text, each as (start end):
//! nil if there is none.  The texts are ASCII, so the positions count
//! bytes and scalar values alike.  The object is (number :rejected)
//! for a pattern that the crate does not accept.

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
            let matches: Vec<String> = regex
                .find_iter(&field[1..])
                .map(|found| format!("({} {})", found.start(), found.end()))
                .collect();
            if matches.is_empty() {
                write!(out, " nil")?;
            } else {
                write!(out, " ({})", matches.join(" "))?;
            }
        }
        writeln!(out, ")")?;
    }
    Ok(())
}
