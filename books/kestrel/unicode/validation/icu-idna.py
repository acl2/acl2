#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write domain names with the results of ToUnicode and ToASCII of UTS #46,
as the ICU library gives them, for comparison with the ACL2 library by
compare-idna.lisp.

Usage:

    icu-idna.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  The results are those of uidna_nameToUnicode and
uidna_nameToASCII, for an object of uidna_openUTS46 with the options
UIDNA_USE_STD3_RULES, UIDNA_CHECK_BIDI and UIDNA_CHECK_CONTEXTJ: with
UIDNA_NONTRANSITIONAL_TO_UNICODE and UIDNA_NONTRANSITIONAL_TO_ASCII for
ToUnicode and the first ToASCII, and without them for the second ToASCII.

The domain names are the texts of TEXTS, and then COUNT strings that are
drawn with the xorshift64* generator of SEED: each is one to sixteen
pieces, a piece being a code point of ALPHABET, the prefix xn--, or xn--
followed by the Punycode of one to four code points of ALPHABET.  The
output is one ACL2 object, a list of cases, each of the form

  (code-points unicode errors ascii-n errors ascii-t errors)

where each errors is the set of the errors of ICU (UIDNAInfo.errors) as
a number.
"""

import ctypes
import importlib.util
import pathlib
import sys

# Code points of every Status of the IDNA Mapping Table, and of the
# classes that the validity criteria look at.
ALPHABET = [
    0x0061, 0x0062, 0x0063, 0x0078, 0x006E, 0x007A,  # a b c x n z
    0x0041, 0x0058, 0x004E,  # A X N
    0x0030, 0x0031,  # 0 1
    0x002D, 0x002D, 0x002D,  # hyphen
    0x002E, 0x002E, 0x002E,  # full stop
    0x3002, 0xFF0E, 0xFF61,  # the other label separators
    0x005F, 0x0020, 0x003D, 0x0021, 0x002B, 0x002C,  # _ space = ! + ,
    0x00DF, 0x03C2, 0x200C, 0x200C, 0x200D, 0x200D,  # deviation
    0x1E9E, 0x03A3, 0x00C0, 0xFB01, 0x0130, 0xFF21,  # mapped
    0x00AD, 0x115F,  # ignored
    0x2488, 0x0378, 0xE000, 0xFFFD, 0x0080,  # disallowed
    0x0300, 0x0308, 0x0338,  # combining marks, the last for U+2260
    0x0915, 0x094D,  # KA and VIRAMA of Devanagari
    0x0628, 0x0627, 0x0644, 0x0640, 0x064B, 0xA872,  # joining types
    0x05D0, 0x05D1, 0x0660, 0x06F0,  # R, R, AN, EN
    0x00A2, 0x2615, 0xAC00, 0x2260,  # other valid code points
    # The Status is not the same in 16.0.0, 17.0.0 and 18.0.0.
    0x088F, 0x0C5C, 0x0558, 0x05C8,
]

# The examples of UTS #46, Section 4.5, Table 2, and other edge cases.
TEXTS = [
    "Blo\u00DF.de", "BLO\u1E9E.de", "xn--blo-7ka.de", "u\u0308.com",
    "xn--tda.com", "xn--u-ccb.com", "a\u2488com", "xn--a-ecp.ru",
    "xn--0.pt", "\u65E5\u672C\u8A9E\u3002\uFF2A\uFF30", "\u2615.us", "a..c",
    "", ".", "a.b.", "xn--a.com", "xn--0-sfa.xn--4db", "a\u200Cb",
    "xn--xn--a--gua.pt", "xn--", "xn--.a",
    "a" * 63, "a" * 64, ("a" * 63 + ".") * 3 + "a" * 61,
    ("a" * 63 + ".") * 3 + "a" * 62, ("a" * 63 + ".") * 3 + "a" * 61 + ".",
]

USE_STD3_RULES = 2
CHECK_BIDI = 4
CHECK_CONTEXTJ = 8
NONTRANSITIONAL_TO_ASCII = 0x10
NONTRANSITIONAL_TO_UNICODE = 0x20
MASK = (1 << 64) - 1


class UIDNAInfo(ctypes.Structure):
    _fields_ = [("size", ctypes.c_int16),
                ("isTransitionalDifferent", ctypes.c_int8),
                ("reservedB3", ctypes.c_int8),
                ("errors", ctypes.c_uint32),
                ("reservedI2", ctypes.c_int32),
                ("reservedI3", ctypes.c_int32)]


def load_oracle():
    """The module icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def generator(seed):
    """A xorshift64* generator."""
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
    c_int = ctypes.c_int
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [ctypes.c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [ctypes.c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-idna.py: error: ICU %s has Unicode %s, not %s"
                 % (icu_version, unicode_version, version))
    print("icu-idna.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)

    open_idna = function("uidna_openUTS46", ctypes.c_void_p,
                         [ctypes.c_uint32, error_p])
    arguments = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
                 ctypes.c_void_p, ctypes.c_int32,
                 ctypes.POINTER(UIDNAInfo), error_p]
    to_unicode = function("uidna_nameToUnicode", ctypes.c_int32, arguments)
    to_ascii = function("uidna_nameToASCII", ctypes.c_int32, arguments)
    close = function("uidna_close", None, [ctypes.c_void_p])
    error = c_int(0)
    options = USE_STD3_RULES | CHECK_BIDI | CHECK_CONTEXTJ
    nontransitional = open_idna(options | NONTRANSITIONAL_TO_UNICODE
                                | NONTRANSITIONAL_TO_ASCII,
                                ctypes.byref(error))
    transitional = open_idna(options, ctypes.byref(error))
    if error.value > 0:
        sys.exit("icu-idna.py: error: uidna_openUTS46: %s"
                 % error_name(error.value).decode())

    def call(operation, idna, cps):
        units = oracle.utf16(cps)
        source = (ctypes.c_uint16 * max(1, len(units)))(*units)
        capacity = 4 * len(units) + 64
        target = (ctypes.c_uint16 * capacity)()
        info = UIDNAInfo()
        info.size = ctypes.sizeof(UIDNAInfo)
        error = c_int(0)
        length = operation(idna, source, len(units), target, capacity,
                           ctypes.byref(info), ctypes.byref(error))
        # Warnings are negative.
        if error.value > 0:
            sys.exit("icu-idna.py: error: %s on %s"
                     % (error_name(error.value).decode(), oracle.seq(cps)))
        return oracle.from_utf16(target, length), info.errors

    def piece():
        kind = next_value() % 16
        if kind == 0:
            return [0x78, 0x6E, 0x2D, 0x2D]
        if kind == 1:
            text = "".join(chr(ALPHABET[next_value() % len(ALPHABET)])
                           for _ in range(1 + next_value() % 4))
            return [ord(c) for c in "xn--" + text.encode("punycode")
                    .decode("ascii")]
        return [ALPHABET[next_value() % len(ALPHABET)]]

    def random_string():
        cps = []
        for _ in range(1 + next_value() % 16):
            cps += piece()
        return cps

    print("(")
    for number in range(len(TEXTS) + count):
        if number < len(TEXTS):
            cps = [ord(c) for c in TEXTS[number]]
        else:
            cps = random_string()
        unicode, unicode_errors = call(to_unicode, nontransitional, cps)
        ascii_n, ascii_n_errors = call(to_ascii, nontransitional, cps)
        ascii_t, ascii_t_errors = call(to_ascii, transitional, cps)
        print(" ((%s) (%s) %d (%s) %d (%s) %d)"
              % (oracle.seq(cps), oracle.seq(unicode), unicode_errors,
                 oracle.seq(ascii_n), ascii_n_errors,
                 oracle.seq(ascii_t), ascii_t_errors))
    print(")")
    close(nontransitional)
    close(transitional)
    print("icu-idna.py: %d texts and %d strings written"
          % (len(TEXTS), count), file=sys.stderr)


if __name__ == "__main__":
    main()
