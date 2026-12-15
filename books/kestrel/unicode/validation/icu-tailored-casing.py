#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their case conversions tailored for
Lithuanian, Turkish and Azerbaijani, and with their case foldings for
Turkic languages, as the ICU library gives them, for comparison with the
ACL2 library by compare-casing.lisp.

Usage:

    icu-tailored-casing.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  For each of the locales lt, tr and az, the
conversions are u_strToLower, u_strToUpper and ucasemap_toTitle; the last
one has the option U_TITLECASE_ADJUST_TO_CASED, with which ICU titlecases
the first cased character after each word boundary, as toTitlecase(X) of
the Unicode Standard does (Section 3.13.2, R3).  The word boundaries are
those of the word break iterator of ICU for the locale, which
ucasemap_toTitle opens.  The foldings are u_strFoldCase, and u_foldCase on
each code point, with the option U_FOLD_CASE_EXCLUDE_SPECIAL_I, which
makes ICU use the mappings of CaseFolding.txt with the status T.

The output is one ACL2 object, a list of COUNT cases, each of the form

    (code-points
     lt-lower lt-upper lt-title
     tr-lower tr-upper tr-title
     az-lower az-upper az-title
     turkic-fold turkic-simple-fold)

a string of one to eight code points and the code points of its
conversions.  The strings are drawn from ALPHABET with the pseudo-random
generator of the program in the directory rust-words.
"""

import ctypes
import importlib.util
import pathlib
import sys

ALPHABET = [
    # The code points that have a line with a language in
    # SpecialCasing.txt, some of them several times.
    0x0049, 0x0049, 0x0049, 0x004A, 0x012E, 0x00CC, 0x00CD, 0x0128,
    0x0069, 0x0069, 0x0130, 0x0130,
    0x0307, 0x0307, 0x0307, 0x0307,
    # Other letters with a soft dot, and U+0131, which has none.
    0x006A, 0x012F, 0x0131, 0x0456, 0x1E2D, 0x1ECB, 0x2071, 0x1D422,
    0x1DF6F, 0x1DFD9,
    # Marks of combining class 230, of other classes that are not 0,
    # and of class 0.
    0x0300, 0x0301, 0x0303, 0x0308, 0x0323, 0x0323, 0x0328, 0x0345,
    0x034F, 0x200D, 0x0903,
    # Other cased letters, with full mappings and with Final_Sigma.
    0x0041, 0x0061, 0x03A3, 0x00DF, 0xFB01, 0xFB03, 0x0149, 0x01C5,
    # Neither cased nor marks.
    0x0020, 0x0020, 0x002E, 0x0027, 0x0031,
]

LOCALES = [b"lt", b"tr", b"az"]

U_TITLECASE_ADJUST_TO_CASED = 0x400
U_FOLD_CASE_EXCLUDE_SPECIAL_I = 1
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
    c_uint32 = ctypes.c_uint32
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])
    error = c_int(0)

    def check(what):
        # Warnings are negative.
        if error.value > 0:
            sys.exit("icu-tailored-casing.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-tailored-casing.py: error: ICU %s has Unicode %s, "
                 "not %s" % (icu_version, unicode_version, version))
    print("icu-tailored-casing.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)

    arguments = [c_void_p, c_int32, c_void_p, c_int32, ctypes.c_char_p,
                 error_p]
    to_lower = function("u_strToLower", c_int32, arguments)
    to_upper = function("u_strToUpper", c_int32, arguments)
    open_map = function("ucasemap_open", c_void_p,
                        [ctypes.c_char_p, c_uint32, error_p])
    to_title = function("ucasemap_toTitle", c_int32,
                        [c_void_p, c_void_p, c_int32, c_void_p, c_int32,
                         error_p])
    close_map = function("ucasemap_close", None, [c_void_p])
    fold_string = function("u_strFoldCase", c_int32,
                           [c_void_p, c_int32, c_void_p, c_int32, c_uint32,
                            error_p])
    fold = function("u_foldCase", c_int32, [c_int32, c_uint32])
    case_maps = []
    for locale in LOCALES:
        case_maps.append(open_map(locale, U_TITLECASE_ADJUST_TO_CASED,
                                  ctypes.byref(error)))
        check("ucasemap_open for %s" % locale.decode())
    capacity = 256
    dest = (ctypes.c_uint16 * capacity)()

    print("(")
    for _ in range(count):
        length = 1 + next_value() % 8
        cps = [ALPHABET[next_value() % len(ALPHABET)]
               for _ in range(length)]
        units = oracle.utf16(cps)
        source = (ctypes.c_uint16 * len(units))(*units)
        results = []

        def result(units_length):
            check("the conversion of %s" % oracle.seq(cps))
            results.append(oracle.from_utf16(dest, units_length))

        for locale, case_map in zip(LOCALES, case_maps):
            result(to_lower(dest, capacity, source, len(units), locale,
                            ctypes.byref(error)))
            result(to_upper(dest, capacity, source, len(units), locale,
                            ctypes.byref(error)))
            result(to_title(case_map, dest, capacity, source, len(units),
                            ctypes.byref(error)))
        result(fold_string(dest, capacity, source, len(units),
                           U_FOLD_CASE_EXCLUDE_SPECIAL_I,
                           ctypes.byref(error)))
        results.append([fold(cp, U_FOLD_CASE_EXCLUDE_SPECIAL_I)
                        for cp in cps])
        print(" ((%s)%s)"
              % (oracle.seq(cps),
                 "".join(" (%s)" % oracle.seq(r) for r in results)))
    print(")")
    for case_map in case_maps:
        close_map(case_map)


if __name__ == "__main__":
    main()
