// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! The version of Unicode of the tables of the crate regex, for the two
//! programs of this directory.

use regex::Regex;

/// The newest value of the Age property that the crate accepts.
pub fn tables_version() -> String {
    for age in ["18.0", "17.0", "16.0", "15.1", "15.0"] {
        if Regex::new(&format!("\\p{{age={age}}}")).is_ok() {
            return format!("{age}.0");
        }
    }
    String::from("an age before 15.0")
}
