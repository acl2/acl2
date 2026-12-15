#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write what Python says of strings as identifiers, for comparison with
the ACL2 library by compare-identifiers.lisp.

Usage:

    python-identifiers.py VERSION COUNT SEED > FILE

VERSION is the version of Unicode of the module unicodedata of the
interpreter that runs this script (16.0.0 for Python 3.14, 17.0.0 for
Python 3.15); the script stops if it is another one.

The identifiers of Python are those of UAX #31 with a profile: a string
is an identifier if its first character has XID_Start or is the
underscore and the others have XID_Continue.  The parser puts each
identifier in Normalization Form KC, and two identifiers are the same
name if they have the same form: this is requirement UAX31-R4 of UAX #31
with that form.

The output is one ACL2 object: a list of COUNT + 1 cases of the form
(code-points identifier name), where

  - code-points is a string, as a list of code points: the empty string
    first, and then COUNT strings of one to six code points, drawn with
    the seed SEED so that many are identifiers or almost;
  - identifier is t or nil: what str.isidentifier says of the string;
  - name is the list of the code points of the name that the parser
    gives for the string, when the string is an identifier without
    surrogates that the parser reads as a name, and otherwise nil (for
    example, for a keyword).
"""

import ast
import random
import sys
import unicodedata

# Code points of interest for identifiers: the optional characters of
# UAX #31, characters whose properties are exceptions, and characters
# with decompositions.
SPECIAL = [
    0x0020, 0x0023, 0x0024, 0x0027, 0x002D, 0x002E, 0x003A, 0x005F,
    0x00A0, 0x00AA, 0x00B2, 0x00B5, 0x00B7, 0x00BA, 0x00DF, 0x00E1,
    0x0130, 0x01F0, 0x0300, 0x0301, 0x0345, 0x037A, 0x0387, 0x058A,
    0x05F3, 0x05F4, 0x0F0B, 0x115F, 0x1885, 0x1886, 0x2010, 0x2019,
    0x2027, 0x200C, 0x200D, 0x2054, 0x2070, 0x2118, 0x2122, 0x212E,
    0x2207, 0x2460, 0x2605, 0x309B, 0x309C, 0x30A0, 0x30FB, 0x3164,
    0xFB01, 0xFE5F, 0xFF03, 0xFF21, 0xFF3F, 0xFFA0, 0x1D7CE, 0x1F600,
    0xE0100]

# Blocks with many letters.
BLOCKS = [
    (0x00C0, 0x024F), (0x0370, 0x03FF), (0x0400, 0x04FF), (0x0590, 0x06FF),
    (0x0900, 0x097F), (0x3040, 0x30FF), (0x4E00, 0x9FFF), (0xAC00, 0xD7A3),
    (0xFB00, 0xFDFF), (0xFF00, 0xFFEF), (0x1D400, 0x1D7FF)]

ASCII = [ord(c) for c in
         "abcxyzABCXYZ0123456789_"]


def draw_code_point(rng):
    kind = rng.randrange(8)
    if kind < 3:
        return rng.choice(ASCII)
    if kind == 3:
        return rng.choice(SPECIAL)
    if kind < 6:
        first, last = rng.choice(BLOCKS)
        return rng.randrange(first, last + 1)
    if kind == 6:
        return rng.randrange(0x10000)  # with the surrogates
    return rng.randrange(0x110000)


def parsed_name(cps):
    """The code points of the name that the parser gives for a string,
    or None."""
    if any(0xD800 <= cp <= 0xDFFF for cp in cps):
        return None
    try:
        tree = ast.parse("".join(map(chr, cps)), mode="eval")
    except (SyntaxError, ValueError):
        return None
    if not isinstance(tree.body, ast.Name):
        return None
    return [ord(c) for c in tree.body.id]


def lisp_list(cps):
    return "(%s)" % " ".join("#x%X" % cp for cp in cps)


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    version, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if unicodedata.unidata_version != version:
        sys.exit("python-identifiers.py: error: "
                 "this Python has Unicode %s, not %s"
                 % (unicodedata.unidata_version, version))
    rng = random.Random(seed)
    strings = [[]]
    for _ in range(count):
        strings.append([draw_code_point(rng)
                        for _ in range(rng.randrange(1, 7))])
    identifiers = names = 0
    print("(")
    for cps in strings:
        identifier = "".join(map(chr, cps)).isidentifier()
        name = parsed_name(cps) if identifier else None
        identifiers += identifier
        names += name is not None
        print(" (%s %s %s)" % (lisp_list(cps),
                               "t" if identifier else "nil",
                               "nil" if name is None else lisp_list(name)))
    print(")")
    print("python-identifiers.py: %d strings, %d identifiers, %d names"
          % (len(strings), identifiers, names), file=sys.stderr)


if __name__ == "__main__":
    main()
