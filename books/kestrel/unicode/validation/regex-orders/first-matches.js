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
// See first-matches.pl for the two files, and for the stretches
// of the capturing groups after the two positions of a match.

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
    // The flag d gives the positions of the groups.
    regex = new RegExp(fields[1], "d");
  } catch (e) {
    output.push("(" + number + " :rejected)");
    continue;
  }
  const results = [];
  for (const field of fields.slice(2)) {
    const match = regex.exec(field.slice(1));
    if (match) {
      const end = match.index + match[0].length;
      let groups = "";
      for (const span of match.indices.slice(1)) {
        groups += span ? " (" + span[0] + " " + span[1] + ")" : " nil";
      }
      results.push("(" + match.index + " " + end + groups + ")");
    } else {
      results.push("nil");
    }
  }
  output.push("(" + number + " " + results.join(" ") + ")");
}
fs.writeFileSync(1, output.join("\n") + "\n");
