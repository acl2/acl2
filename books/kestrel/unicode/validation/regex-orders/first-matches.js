// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

// Write the first match that the regular expressions of JavaScript
// find for each regular expression and each text of the file that
// generate.py writes.
//
// Usage: node first-matches.js < PATTERNS > RESULTS
//
// See first-matches.pl for the two files.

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
    regex = new RegExp(fields[1]);
  } catch (e) {
    output.push("(" + number + " :rejected)");
    continue;
  }
  const results = [];
  for (const field of fields.slice(2)) {
    const match = regex.exec(field.slice(1));
    if (match) {
      const end = match.index + match[0].length;
      results.push("(" + match.index + " " + end + ")");
    } else {
      results.push("nil");
    }
  }
  output.push("(" + number + " " + results.join(" ") + ")");
}
fs.writeFileSync(1, output.join("\n") + "\n");
