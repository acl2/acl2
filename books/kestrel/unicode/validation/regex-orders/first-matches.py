#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write the first match that the module re of Python finds for each
regular expression and each text of the file that generate.py writes.

Usage: python3 first-matches.py < PATTERNS > RESULTS

See first-matches.pl for the two files, and for the stretches
of the capturing groups after the two positions of a match.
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
            match = regex.search(field[1:])
            if match:
                groups = ""
                for k in range(1, regex.groups + 1):
                    span = match.span(k)
                    groups += " nil" if span[0] < 0 else " (%d %d)" % span
                results.append("(%d %d%s)" % (match.span() + (groups,)))
            else:
                results.append("nil")
        print("(%s %s)" % (number, " ".join(results)))


if __name__ == "__main__":
    main()
