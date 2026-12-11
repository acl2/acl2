#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write the sets of code points of the identifiers of UAX #31, as the ICU
library computes them, for comparison with the ACL2 library by
compare-identifiers.lisp.

Usage:

    icu-identifiers.py VERSION ICU-LIB-DIR > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.

UAX #31 defines the lexical classes of its kinds of identifiers with sets
of code points, in the UnicodeSet notation of UTS #35 or in words.  ICU
evaluates that notation: uset_openPattern gives the set of a pattern.
Each set below is a pattern for a set of UAX #31, which ICU evaluates
with its own data of the properties and its own operations on sets.

One more set is not a pattern: the code points that the full case folding
of ICU changes (u_strFoldCase with the default option) and that do not
have the property Changes_When_Casefolded.  It is for the note of
UAX31-R7.

The output is one ACL2 object: a list with, for each set, a list of its
name, as a string, and of its ranges, each one as a pair (FIRST . LAST)
of code points, in increasing order.
"""

import ctypes
import importlib.util
import pathlib
import sys

# The end-of-line characters of UAX31-R3a-1.
END_OF_LINE = r"[\u000A-\u000D\u0085\u2028\u2029]"

# The characters with syntactic use of UAX31-R3c-1: those of
# Pattern_Syntax that are assigned.
SYNTAX = r"[\p{Pattern_Syntax}-\p{Cn}]"

# The names are those that compare-identifiers.lisp knows.
SETS = [
    # UAX31-R1-1 and UAX31-R1-2.
    ("default Start", r"[\p{XID_Start}]"),
    ("default Continue", r"[\p{XID_Continue}]"),
    ("ID Start", r"[\p{ID_Start}]"),
    ("ID Continue", r"[\p{ID_Continue}]"),
    # UAX31-R2-1: what an immutable identifier does not contain.
    ("immutable",
     r"[^\p{Pattern_White_Space}\p{Pattern_Syntax}"
     r"\p{Co}\p{Cs}\p{Cc}\p{Noncharacter_Code_Point}]"),
    # UAX31-R3a-1.
    ("ignorable format controls",
     r"[\p{Pattern_White_Space}&\p{Default_Ignorable_Code_Point}]"),
    ("horizontal space",
     r"[\p{Pattern_White_Space}-\p{Default_Ignorable_Code_Point}-"
     + END_OF_LINE + "]"),
    # UAX31-R3c-1.
    ("operator Start", SYNTAX),
    ("operator Continue", "[" + SYNTAX + r"\p{Mn}]"),
    # UAX31-R8-1; the pattern is the one of UAX #31, with the three number
    # signs, the hyphen-minus and the plus sign written as escapes.
    ("hashtag Continue",
     r"[\p{XID_Continue}\p{Extended_Pictographic}\p{Emoji_Component}"
     r"[\u002D\u002B_]-[\u0023\uFE5F\uFF03]]"),
    # Section 7.1, the Mathematical Compatibility Notation Profile.
    ("mathematical Start", r"[\p{XID_Start}\p{ID_Compat_Math_Start}]"),
    ("mathematical Continue",
     r"[\p{XID_Continue}\p{ID_Compat_Math_Continue}]"),
    ("mathematical syntax",
     r"[\p{Pattern_Syntax}-\p{ID_Compat_Math_Continue}]"),
    # Section 7.3, the Default Ignorable Exclusion Profile.
    ("default ignorable exclusion Start",
     r"[\p{XID_Start}-\p{Default_Ignorable_Code_Point}]"),
    ("default ignorable exclusion Continue",
     r"[\p{XID_Continue}-\p{Default_Ignorable_Code_Point}]"),
]

FOLD_NAME = "changed by full case folding, not Changes_When_Casefolded"


def load_oracle():
    """The module icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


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
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    version = sys.argv[1]
    oracle = load_oracle()
    function = oracle.load_icu(sys.argv[2])
    c_int, c_int32, c_void_p = ctypes.c_int, ctypes.c_int32, ctypes.c_void_p
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])
    error = c_int(0)

    def check(what):
        # Warnings are negative.
        if error.value > 0:
            sys.exit("icu-identifiers.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    if unicode_version != version:
        sys.exit("icu-identifiers.py: error: the ICU has Unicode %s, not %s"
                 % (unicode_version, version))

    open_pattern = function("uset_openPattern", c_void_p,
                            [c_void_p, c_int32, error_p])
    close_set = function("uset_close", None, [c_void_p])
    item_count = function("uset_getItemCount", c_int32, [c_void_p])
    get_item = function("uset_getItem", c_int32,
                        [c_void_p, c_int32, ctypes.POINTER(c_int32),
                         ctypes.POINTER(c_int32), c_void_p, c_int32,
                         error_p])
    start, end = c_int32(0), c_int32(0)
    results = []
    for name, pattern in SETS:
        units = [ord(c) for c in pattern]  # the patterns are ASCII
        buffer = (ctypes.c_uint16 * len(units))(*units)
        uset = open_pattern(buffer, len(units), ctypes.byref(error))
        check("uset_openPattern " + pattern)
        ranges = []
        for i in range(item_count(uset)):
            length = get_item(uset, i, ctypes.byref(start),
                              ctypes.byref(end), None, 0,
                              ctypes.byref(error))
            check("uset_getItem")
            if length != 0:
                sys.exit("icu-identifiers.py: error: a string in the set %s"
                         % name)
            ranges.append([start.value, end.value])
        close_set(uset)
        results.append((name, ranges))

    # The code points that full case folding changes and that do not have
    # Changes_When_Casefolded.
    has_property = function("u_hasBinaryProperty", ctypes.c_int8,
                            [c_int32, c_int])
    get_property_enum = function("u_getPropertyEnum", c_int,
                                 [ctypes.c_char_p])
    cwcf = get_property_enum(b"Changes_When_Casefolded")
    if cwcf < 0:
        sys.exit("icu-identifiers.py: error: "
                 "ICU does not have Changes_When_Casefolded")
    fold = function("u_strFoldCase", c_int32,
                    [c_void_p, c_int32, c_void_p, c_int32, ctypes.c_uint32,
                     error_p])
    capacity = 16
    out = (ctypes.c_uint16 * capacity)()
    changed = []
    for cp in range(0x110000):
        units = oracle.utf16([cp])
        source = (ctypes.c_uint16 * len(units))(*units)
        # 0 is U_FOLD_CASE_DEFAULT.
        length = fold(out, capacity, source, len(units), 0,
                      ctypes.byref(error))
        check("u_strFoldCase")
        if list(out[:length]) != units and not has_property(cp, cwcf):
            changed.append(cp)
    results.append((FOLD_NAME, to_ranges(changed)))

    print("(")
    for name, ranges in results:
        print(' ("%s"' % name)
        for first, last in ranges:
            print("  (#x%X . #x%X)" % (first, last))
        print(" )")
        print("icu-identifiers.py: %s: %d ranges, %d code points"
              % (name, len(ranges),
                 sum(last - first + 1 for first, last in ranges)),
              file=sys.stderr)
    print(")")


if __name__ == "__main__":
    main()
