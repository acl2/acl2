#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write the code points that three classes of the regular expressions of
Python match, for comparison with the ACL2 library by
compare-regular-expressions.lisp.

Usage:

    python-regular-expressions.py VERSION > FILE

VERSION is the version of Unicode of the module unicodedata of the
interpreter that runs this script (16.0.0 for Python 3.14, 17.0.0 for
Python 3.15); the script stops if it is another one.

The classes are those of the module re for a string pattern: the digits,
the white space characters and the word characters.  Each code point is
matched alone against the class (re.fullmatch).

The output is one ACL2 object, in the format of the output of
icu-regular-expressions.py: a list of three lists, of which the second
and the third are empty.  The first has, for each class, a list of a
name, as a string, and of the ranges of the code points that the class
matches, each one a pair (FIRST . LAST) of code points, in increasing
order.
"""

import re
import sys
import unicodedata

NUM_CP = 0x110000

# The names are those that compare-regular-expressions.lisp knows.
CLASSES = [
    ("Python digit", r"\d"),
    ("Python white space", r"\s"),
    ("Python word character", r"\w"),
]


def to_ranges(cps):
    """The ranges of a list of code points in increasing order."""
    ranges = []
    for cp in cps:
        if ranges and ranges[-1][1] == cp - 1:
            ranges[-1][1] = cp
        else:
            ranges.append([cp, cp])
    return ranges


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    version = sys.argv[1]
    if unicodedata.unidata_version != version:
        sys.exit("python-regular-expressions.py: error: "
                 "this Python has Unicode %s, not %s"
                 % (unicodedata.unidata_version, version))
    print("(")
    print(" (")
    for name, pattern in CLASSES:
        compiled = re.compile(pattern)
        ranges = to_ranges([cp for cp in range(NUM_CP)
                            if compiled.fullmatch(chr(cp))])
        print('  ("%s"' % name)
        for first, last in ranges:
            print("   (#x%X . #x%X)" % (first, last))
        print("  )")
        print("python-regular-expressions.py: %s: %d ranges, "
              "%d code points"
              % (name, len(ranges),
                 sum(last - first + 1 for first, last in ranges)),
              file=sys.stderr)
    print(" )")
    print(" ()")
    print(" ()")
    print(")")


if __name__ == "__main__":
    main()
