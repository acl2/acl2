// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Write the sets of scalar values that the crate regex gives for names
//! of properties and of their values, for comparison with the ACL2
//! library: see the book compare-regex-properties in the directory above,
//! and the section "Validation" of ../../README.md.
//!
//! Usage: regex-properties VERSION < NAMES > FILE
//!
//! VERSION, e.g. 16.0.0, must be the version of Unicode of the tables of
//! the crate, as for the program regex-matches.  NAMES is the file that
//! the function write-regex-property-names of that book writes: each line
//! has the name of a property, or that name, a tab and the name of a
//! value.
//!
//! For each line the output has one ACL2 object of the form
//!
//!   (name value :rejected)
//!   (name value (first . last) ... (first . last))
//!
//! where value is nil for a line without a value.  The first form is for
//! a line whose pattern, \p{name} or \p{name=value}, the crate does not
//! accept.  The second form has the scalar values that the pattern
//! matches, as ranges in increasing order: they are the matches of one
//! or more repetitions of the pattern in the text of every scalar value
//! in increasing order, where a match that goes across the surrogates is
//! written as two ranges.  The program says, on the standard error, how
//! many patterns the crate accepted and rejected.

mod tables;

use regex::Regex;
use std::env;
use std::io::{self, BufRead, Write};
use tables::tables_version;

/// A string as ACL2 reads it.
fn lisp_string(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: regex-properties VERSION < NAMES > FILE");
        std::process::exit(2);
    }
    let version = tables_version();
    if version != args[1] {
        eprintln!(
            "regex-properties: the tables of the crate have Unicode {version}"
        );
        std::process::exit(1);
    }
    let text: String = (0..=0x10FFFF).filter_map(char::from_u32).collect();
    let out = io::stdout();
    let mut out = io::BufWriter::new(out.lock());
    let mut accepted = 0;
    let mut rejected = 0;
    for line in io::stdin().lock().lines() {
        let line = line.expect("a line of names");
        if line.is_empty() {
            continue;
        }
        let (name, value) = match line.split_once('\t') {
            Some((name, value)) => (name, Some(value)),
            None => (line.as_str(), None),
        };
        let (class, value) = match value {
            Some(value) => {
                (format!("\\p{{{name}={value}}}"), lisp_string(value))
            }
            None => (format!("\\p{{{name}}}"), String::from("nil")),
        };
        write!(out, "({} {value}", lisp_string(name)).unwrap();
        match Regex::new(&format!("(?:{class})+")) {
            Err(_) => {
                rejected += 1;
                writeln!(out, " :rejected)").unwrap();
            }
            Ok(compiled) => {
                accepted += 1;
                for m in compiled.find_iter(&text) {
                    let first = m.as_str().chars().next().unwrap() as u32;
                    let last = m.as_str().chars().next_back().unwrap() as u32;
                    if first < 0xD800 && last > 0xDFFF {
                        write!(out, " ({first} . 55295) (57344 . {last})")
                            .unwrap();
                    } else {
                        write!(out, " ({first} . {last})").unwrap();
                    }
                }
                writeln!(out, ")").unwrap();
            }
        }
    }
    out.flush().unwrap();
    eprintln!(
        "{accepted} patterns accepted, {rejected} rejected, Unicode {version}"
    );
}
