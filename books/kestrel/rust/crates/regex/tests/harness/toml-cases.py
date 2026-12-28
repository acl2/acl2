#!/usr/bin/env python3
#
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write a file of cases for regex-driver from files of tests in TOML.

    python3 toml-cases.py FILE-OR-DIRECTORY ... > CASES

Each argument is a file, or a directory, of which every file whose name
ends with .toml is read, in its subdirectories too.  The files have the
form of the tests of the crate regex (its directory testdata), which is
also the form of syntax-cases.toml in this directory: tables [[test]]
with the keys regex, a string or a list of strings, and haystack, a
string.  Only the patterns and the haystacks are taken, as patterns and
texts to give to the crate; what a test says that the result should be
is not read, since regex-driver asks the crate.

Three more keys are read.  If unicode is false, the pattern is put in
a group that clears the flag u, (?-u:...); if case-insensitive is true,
in a group that sets the flag i; and if unescape is true, these escapes
of the haystack are replaced: a backslash and x with two hexadecimal
digits by the byte, and a backslash with n, r, t, 0 or a backslash by
the character that it stands for in Rust.  A haystack whose bytes are
then not UTF-8 is left out, since the methods of the crate that the
tests are about take a &str.  The other keys of a test set options
that Regex::new does not have, and are not read: the pattern is given
to the crate without them.

The output has a line for each pattern, in the order in which the
patterns are first met: the pattern and its texts, with a tab between
two of them, each as the scalar values in hexadecimal digits with a
space between two of them.  This needs the module tomllib, which Python
has from its version 3.11.
"""

import os
import re
import sys
import tomllib


def files_of(argument):
    if not os.path.isdir(argument):
        return [argument]
    found = []
    for directory, _, names in os.walk(argument):
        for name in names:
            if name.endswith('.toml'):
                found.append(os.path.join(directory, name))
    return sorted(found)


SIMPLE = {'n': 0x0A, 'r': 0x0D, 't': 0x09, '0': 0x00, '\\': 0x5C}


def unescaped(haystack):
    """The text of a haystack with escapes, or None if it is not UTF-8."""
    out = bytearray()
    i = 0
    while i < len(haystack):
        c = haystack[i]
        rest = haystack[i + 1:]
        if c == '\\' and re.match(r'x[0-9A-Fa-f]{2}', rest):
            out.append(int(rest[1:3], 16))
            i += 4
        elif c == '\\' and rest[:1] in SIMPLE:
            out.append(SIMPLE[rest[0]])
            i += 2
        else:
            out.extend(c.encode('utf-8'))
            i += 1
    try:
        return out.decode('utf-8')
    except UnicodeDecodeError:
        return None


def encoded(text):
    return ' '.join('%X' % ord(c) for c in text)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    cases = {}
    tests = 0
    left_out = 0
    for argument in sys.argv[1:]:
        for path in files_of(argument):
            with open(path, 'rb') as f:
                data = tomllib.load(f)
            for test in data.get('test', []):
                tests += 1
                regexes = test['regex']
                if isinstance(regexes, str):
                    regexes = [regexes]
                flags = 'i' if test.get('case-insensitive') else ''
                if test.get('unicode') is False:
                    flags += '-u'
                haystack = test['haystack']
                if test.get('unescape'):
                    haystack = unescaped(haystack)
                    if haystack is None:
                        left_out += 1
                for regex in regexes:
                    if flags:
                        regex = '(?%s:%s)' % (flags, regex)
                    texts = cases.setdefault(regex, [])
                    if haystack is not None and haystack not in texts:
                        texts.append(haystack)
    for regex, texts in cases.items():
        print('\t'.join([encoded(regex)] + [encoded(t) for t in texts]))
    print('%d tests, %d patterns, %d texts; %d haystacks that are not UTF-8'
          % (tests, len(cases), sum(len(t) for t in cases.values()),
             left_out),
          file=sys.stderr)


if __name__ == '__main__':
    main()
