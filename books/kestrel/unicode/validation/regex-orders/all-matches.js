// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

// Write the matches that the method matchAll of JavaScript finds,
// with the flags g and u, for each regular expression and each text
// of the file that generate.py writes.
//
// Usage: node all-matches.js < PATTERNS > RESULTS
//
// See all-matches.pl for the two files.

"use strict";

const fs = require("fs");

const lines = fs.readFileSync(0, "ascii").split("\n");
const output = [];
for (const line of lines) {
  if (line === "") {
    continue;
  }
  const fields = line.split("\t");
  const number = fields[0];
  let regex;
  try {
    // With the flag u, the search after an empty match starts
    // one code point later, not one code unit later.
    regex = new RegExp(fields[1], "gu");
  } catch (e) {
    output.push("(" + number + " :rejected)");
    continue;
  }
  const results = [];
  for (const field of fields.slice(2)) {
    const matches = [];
    for (const match of field.slice(1).matchAll(regex)) {
      const end = match.index + match[0].length;
      matches.push("(" + match.index + " " + end + ")");
    }
    results.push(matches.length ? "(" + matches.join(" ") + ")" : "nil");
  }
  output.push("(" + number + " " + results.join(" ") + ")");
}
fs.writeFileSync(1, output.join("\n") + "\n");
