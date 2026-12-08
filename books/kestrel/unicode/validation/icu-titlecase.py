#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their conversions to titlecase, as the ICU
library gives them, for comparison with the ACL2 library by
compare-casing.lisp.

Usage:

    icu-titlecase.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  The conversion is ucasemap_toTitle of ICU, for
the root locale, with the option U_TITLECASE_ADJUST_TO_CASED, with which
ICU titlecases the first cased character after each word boundary, as
toTitlecase(X) of the Unicode Standard does (Section 3.13.2, R3); without
it, ICU titlecases the first letter, digit or symbol.  The word
boundaries are those of the word break iterator of ICU for the root
locale, which ucasemap_toTitle opens.  The alphabet has no character that
this iterator hands to a dictionary (see icu-words.py).

The output is one ACL2 object, a list of COUNT cases, each of the form
(code-points titlecase), a string of one to twelve code points and the
code points of its conversion.  The strings are drawn from ALPHABET with
the pseudo-random generator of the program in the directory rust-words.
"""

import ctypes
import importlib.util
import pathlib
import sys

ALPHABET = [
    0x03A3, 0x03A3, 0x03A3,  # GREEK CAPITAL LETTER SIGMA
    0x0391, 0x03B1, 0x03C2, 0x0041, 0x0061, 0x0042, 0x0062,  # cased
    0x01C4, 0x01C5, 0x01C6, 0x01F1,  # digraphs, with titlecase forms
    0x10400, 0x10428, 0x1E921,  # cased, outside the BMP
    0x10D0,  # GEORGIAN LETTER AN, its own titlecase mapping
    0x0345, 0x02B0,  # cased and case-ignorable
    0x0027, 0x00B7, 0x2019, 0x0300, 0x00AD, 0x005E, 0x200D,  # ignorable
    0x0020, 0x0020, 0x002E, 0x002C, 0x003A, 0x0021, 0x005F,  # neither
    0x0031,
    0x00DF, 0x0130, 0xFB03, 0x1F80, 0x1F88, 0x1FB3, 0x0149,  # full mappings
    0x1E9E,
]

U_TITLECASE_ADJUST_TO_CASED = 0x400
MASK = (1 << 64) - 1


def load_oracle():
    """The module icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def generator(seed):
    """The xorshift64* generator of rust-words/src/main.rs."""
    state = (seed | 1) & MASK

    def next_value():
        nonlocal state
        state ^= state >> 12
        state ^= (state << 25) & MASK
        state ^= state >> 27
        return (state * 0x2545F4914F6CDD1D) & MASK
    return next_value


def main():
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    version = sys.argv[1]
    count = int(sys.argv[3])
    next_value = generator(int(sys.argv[4]))
    oracle = load_oracle()
    function = oracle.load_icu(sys.argv[2])
    c_int, c_int32, c_void_p = ctypes.c_int, ctypes.c_int32, ctypes.c_void_p
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])
    error = c_int(0)

    def check(what):
        # Warnings are negative.
        if error.value > 0:
            sys.exit("icu-titlecase.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-titlecase.py: error: ICU %s has Unicode %s, not %s"
                 % (icu_version, unicode_version, version))
    print("icu-titlecase.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)

    open_map = function("ucasemap_open", c_void_p,
                        [ctypes.c_char_p, ctypes.c_uint32, error_p])
    to_title = function("ucasemap_toTitle", c_int32,
                        [c_void_p, c_void_p, c_int32, c_void_p, c_int32,
                         error_p])
    close_map = function("ucasemap_close", None, [c_void_p])
    # The empty name is the root locale.
    case_map = open_map(b"", U_TITLECASE_ADJUST_TO_CASED,
                        ctypes.byref(error))
    check("ucasemap_open")
    capacity = 256
    dest = (ctypes.c_uint16 * capacity)()

    print("(")
    for _ in range(count):
        length = 1 + next_value() % 12
        cps = [ALPHABET[next_value() % len(ALPHABET)]
               for _ in range(length)]
        units = oracle.utf16(cps)
        source = (ctypes.c_uint16 * len(units))(*units)
        result = to_title(case_map, dest, capacity, source, len(units),
                          ctypes.byref(error))
        check("the conversion of %s" % oracle.seq(cps))
        title = oracle.from_utf16(dest, result)
        print(" ((%s) (%s))" % (oracle.seq(cps), oracle.seq(title)))
    print(")")
    close_map(case_map)


if __name__ == "__main__":
    main()
