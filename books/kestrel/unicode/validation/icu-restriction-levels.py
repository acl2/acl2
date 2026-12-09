#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their restriction levels, as the spoof checker
of the ICU library gives them, for comparison with the ACL2 library by
compare-restriction-levels.lisp.

Usage:

    icu-restriction-levels.py VERSION ICU-LIB-DIR PROFILE COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  PROFILE is the identifier profile of UTS #39,
Section 5.2: `gsp` for the General Security Profile, the code points
whose Identifier_Status is Allowed (uset_applyIntPropertyValue with the
property UCHAR_IDENTIFIER_STATUS), or `all` for no profile, the set of
every code point.  The spoof checker (uspoof_open) is given the profile
as its allowed characters (uspoof_setAllowedChars), and the checks
USPOOF_RESTRICTION_LEVEL and USPOOF_AUX_INFO (uspoof_setChecks); the
restriction level of a string is what uspoof_getCheckResultRestrictionLevel
gives after uspoof_check2.

The output is one ACL2 object, a list of COUNT cases, each of the form
(code-points level), a string of one to six code points and its level,
from 1 (ASCII-Only) to 6 (Unrestricted).  The strings are drawn from
ALPHABET with the pseudo-random generator of the program in the directory
rust-words; the program in the directory rust-restriction-levels draws
the same strings.
"""

import ctypes
import importlib.util
import pathlib
import sys

ALPHABET = [
    0x0061, 0x0062, 0x0041, 0x0031, 0x002D, 0x005F, 0x0020,  # ASCII
    0x00E9,  # Latin
    0x0430, 0x03B1, 0x03A9,  # Cyrillic, Greek
    0x05E9, 0x0627, 0x0780,  # Hebrew, Arabic, Thaana
    0x064B,  # ARABIC FATHATAN: Arabic and Syriac
    0x0640,  # ARABIC TATWEEL: Arabic and eight other scripts
    0x0561, 0x10D0, 0x1200, 0x1780, 0x0E81, 0x0D85, 0x0E01, 0x0F40,
    0x1000,  # Armenian, Georgian, Ethiopic, Khmer, Lao, Sinhala, Thai,
             # Tibetan, Myanmar
    0x0938, 0x094D, 0x0995, 0x0A15, 0x0A95, 0x0B15, 0x0B95, 0x0C15,
    0x0C95, 0x0D15,  # Indic scripts
    0x0951,  # DEVANAGARI STRESS SIGN UDATTA: Latin and Indic scripts
    0x0965,  # DEVANAGARI DOUBLE DANDA: many Indic scripts
    0x3042, 0x30AB, 0x6F22, 0x5207, 0xD55C, 0x3105,  # Hiragana, Katakana,
                                                     # Han, Hangul, Bopomofo
    0x30FC,  # KATAKANA-HIRAGANA PROLONGED SOUND MARK: Hiragana, Katakana
    0x3006,  # IDEOGRAPHIC CLOSING MARK: Han, Hiragana, Katakana
    0x3001, 0x30FB,  # CJK punctuation of several scripts
    0x1100,  # HANGUL CHOSEONG KIYEOK
    0x0300, 0x0301, 0x0342, 0x0345, 0x0483, 0x3099, 0x1CD0,  # marks
    0x0485,  # COMBINING CYRILLIC DASIA PNEUMATA: Cyrillic and Latin
    0x1DF8,  # COMBINING DOT ABOVE LEFT: Cyrillic and Syriac
    0x00B7, 0x10FB, 0x202F, 0x20F0, 0xA92E, 0xA700, 0x3030,  # several
                                                             # scripts
    0x13A0, 0x1401, 0x15AF, 0x0710, 0x1820, 0x2D30, 0x2C80, 0x2C00,
    0x16A0, 0xA000, 0x1950, 0x07C0,  # scripts that are not Recommended
    0x1D5C2, 0x2135,  # mathematical letters
    0x200C, 0x200D,  # joining controls
]

MASK = (1 << 64) - 1

UCHAR_IDENTIFIER_STATUS = 0x1019
U_ID_STATUS_ALLOWED = 1
USPOOF_RESTRICTION_LEVEL = 16
USPOOF_AUX_INFO = 0x40000000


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
    if len(sys.argv) != 6 or sys.argv[3] not in ("gsp", "all"):
        sys.exit(__doc__)
    version = sys.argv[1]
    profile = sys.argv[3]
    count = int(sys.argv[4])
    next_value = generator(int(sys.argv[5]))
    oracle = load_oracle()
    function = oracle.load_icu(sys.argv[2])
    c_int, c_int32, c_void_p = ctypes.c_int, ctypes.c_int32, ctypes.c_void_p
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])
    error = c_int(0)

    def check(what):
        # Warnings are negative.
        if error.value > 0:
            sys.exit("icu-restriction-levels.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-restriction-levels.py: error: ICU %s has Unicode %s, "
                 "not %s" % (icu_version, unicode_version, version))

    allowed = function("uset_openEmpty", c_void_p, [])()
    if profile == "gsp":
        function("uset_applyIntPropertyValue", None,
                 [c_void_p, c_int, c_int32, error_p])(
            allowed, UCHAR_IDENTIFIER_STATUS, U_ID_STATUS_ALLOWED,
            ctypes.byref(error))
        check("uset_applyIntPropertyValue")
    else:
        function("uset_addRange", None, [c_void_p, c_int32, c_int32])(
            allowed, 0, 0x10FFFF)
    size = function("uset_size", c_int32, [c_void_p])(allowed)
    print("icu-restriction-levels.py: ICU %s has Unicode %s; the profile "
          "%s has %d code points" % (icu_version, unicode_version, profile,
                                     size), file=sys.stderr)

    checker = function("uspoof_open", c_void_p, [error_p])(
        ctypes.byref(error))
    check("uspoof_open")
    function("uspoof_setAllowedChars", None, [c_void_p, c_void_p, error_p])(
        checker, allowed, ctypes.byref(error))
    check("uspoof_setAllowedChars")
    function("uspoof_setChecks", None, [c_void_p, c_int32, error_p])(
        checker, USPOOF_RESTRICTION_LEVEL | USPOOF_AUX_INFO,
        ctypes.byref(error))
    check("uspoof_setChecks")
    result = function("uspoof_openCheckResult", c_void_p, [error_p])(
        ctypes.byref(error))
    check("uspoof_openCheckResult")
    check2 = function("uspoof_check2", c_int32,
                      [c_void_p, c_void_p, c_int32, c_void_p, error_p])
    get_level = function("uspoof_getCheckResultRestrictionLevel", c_int32,
                         [c_void_p, error_p])

    print("(")
    for _ in range(count):
        length = 1 + next_value() % 6
        cps = [ALPHABET[next_value() % len(ALPHABET)]
               for _ in range(length)]
        units = oracle.utf16(cps)
        source = (ctypes.c_uint16 * len(units))(*units)
        check2(checker, source, len(units), result, ctypes.byref(error))
        check("uspoof_check2 on %s" % oracle.seq(cps))
        level = get_level(result, ctypes.byref(error))
        check("uspoof_getCheckResultRestrictionLevel")
        # USPOOF_ASCII is 0x10000000, and so on, to
        # USPOOF_UNRESTRICTIVE, which is 0x60000000.
        print(" ((%s) %d)" % (oracle.seq(cps), level >> 28))
    print(")")


if __name__ == "__main__":
    main()
