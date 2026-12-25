// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

////////////////////////////////////////////////////////////////////////////////

// The properties of strings and the character classes with strings
// of the regular expressions of JavaScript (the flag v), for the comparison
// with this library: see the book compare-string-classes of this directory
// and the section "Validation" of ../README.md.
//
//   node string-classes.js CASES RESULTS
//
// CASES is the file that the function write-string-class-cases
// of that book writes.  Each line has a letter, a space and
// - P: the name of a property of strings;
// - S: a string for the properties, as code points in hexadecimal;
// - C: the number and the pattern of a character class;
// - M: a string for the classes, as code points in hexadecimal;
// - T: a text for the classes, as code points in hexadecimal.
//
// RESULTS gets one object, in the syntax of Lisp, for the version
// of Unicode, then one for each property and one for each class:
//
//   (:unicode "17.0")
//   (:property NAME ((MIN MAX) ...) BITS)
//   (:class NUMBER BITS (MATCH ...))
//   (:class NUMBER :rejected)
//
// The ranges are the code points whose string of one code point
// has the property.  BITS is a string with a 1 or a 0 for each string
// (S for a property, M for a class): 1 if the whole string matches.
// Each MATCH is for a text: nil, or (START END), the first match
// of the class in the text, in code points.
// A class is rejected if the pattern is a syntax error.

'use strict';

const fs = require('fs');

function fromHex(words) {
  return words.filter((w) => w.length > 0)
    .map((w) => String.fromCodePoint(parseInt(w, 16))).join('');
}

function bits(regex, strings) {
  return strings.map((s) => (regex.test(s) ? '1' : '0')).join('');
}

function ranges(regex) {
  const result = [];
  let min = -1;
  for (let cp = 0; cp <= 0x110000; cp++) {
    const yes = cp < 0x110000 && regex.test(String.fromCodePoint(cp));
    if (yes && min < 0) {
      min = cp;
    } else if (!yes && min >= 0) {
      result.push('(' + min + ' ' + (cp - 1) + ')');
      min = -1;
    }
  }
  return '(' + result.join(' ') + ')';
}

function firstMatch(regex, text) {
  const match = regex.exec(text);
  if (match === null) {
    return 'nil';
  }
  const start = Array.from(text.slice(0, match.index)).length;
  const end = start + Array.from(match[0]).length;
  return '(' + start + ' ' + end + ')';
}

function main() {
  const [casesFile, resultsFile] = process.argv.slice(2);
  const properties = [];
  const propertyStrings = [];
  const classes = [];
  const classStrings = [];
  const texts = [];
  for (const line of fs.readFileSync(casesFile, 'utf8').split('\n')) {
    const kind = line.slice(0, 1);
    const rest = line.slice(2);
    if (kind === 'P') {
      properties.push(rest);
    } else if (kind === 'S') {
      propertyStrings.push(fromHex(rest.split(' ')));
    } else if (kind === 'C') {
      const space = rest.indexOf(' ');
      classes.push([rest.slice(0, space), rest.slice(space + 1)]);
    } else if (kind === 'M') {
      classStrings.push(fromHex(rest.split(' ')));
    } else if (kind === 'T') {
      texts.push(fromHex(rest.split(' ')));
    }
  }
  const out = ['(:unicode "' + process.versions.unicode + '")'];
  for (const name of properties) {
    const whole = new RegExp('^\\p{' + name + '}$', 'v');
    out.push('(:property "' + name + '" ' + ranges(whole) + ' "' +
             bits(whole, propertyStrings) + '")');
  }
  for (const [number, pattern] of classes) {
    let whole;
    let part;
    try {
      whole = new RegExp('^' + pattern + '$', 'v');
      part = new RegExp(pattern, 'v');
    } catch (error) {
      out.push('(:class ' + number + ' :rejected)');
      continue;
    }
    out.push('(:class ' + number + ' "' + bits(whole, classStrings) + '" (' +
             texts.map((t) => firstMatch(part, t)).join(' ') + '))');
  }
  fs.writeFileSync(resultsFile, out.join('\n') + '\n');
}

main();
