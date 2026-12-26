#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write the matches that the function finditer of the module re of
Python finds for each regular expression and each text of the file
that generate.py writes.

Usage: python3 all-matches.py < PATTERNS > RESULTS

See all-matches.pl for the two files.
"""

import re
import sys


def main():
    for line in sys.stdin:
        fields = line.rstrip("\n").split("\t")
        number = fields[0]
        try:
            regex = re.compile(fields[1])
        except re.error:
            print("(%s :rejected)" % number)
            continue
        results = []
        for field in fields[2:]:
            matches = ["(%d %d)" % match.span()
                       for match in regex.finditer(field[1:])]
            results.append("(%s)" % " ".join(matches) if matches else "nil")
        print("(%s %s)" % (number, " ".join(results)))


if __name__ == "__main__":
    main()
