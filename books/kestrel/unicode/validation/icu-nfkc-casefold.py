#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their toNFKC_Casefold, and that of their NFD,
as the ICU library gives them, for comparison with the ACL2 library by
compare-nfkc-casefold.lisp.

Usage:

    icu-nfkc-casefold.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  The toNFKC_Casefold of a string (the Unicode
Standard, Section 3.13.3, R5) is what unorm2_normalize gives with the
normalizer of unorm2_getNFKCCasefoldInstance, which is the NFKC_Casefold
normalization of ICU; the NFD is what it gives with the normalizer of
unorm2_getNFDInstance.  The identifier caseless match of two strings
compares the toNFKC_Casefold of their NFD (D147).

The output is one ACL2 object, a list of COUNT cases, each of the form
(code-points casefold identifier), a string of one to eight code points,
its toNFKC_Casefold, and the toNFKC_Casefold of its NFD.  The strings
are drawn from ALPHABET with the pseudo-random generator of the program
in the directory rust-words.
"""

import ctypes
import importlib.util
import pathlib
import sys

ALPHABET = [
    0x0345, 0x0345,  # COMBINING GREEK YPOGEGRAMMENI, which folds to a starter
    0x1FB3, 0x1F80, 0x1F88, 0x1FB4, 0x037A,  # with U+0345 in a decomposition
    0x03B1, 0x0391, 0x03B9, 0x0399, 0x03AC, 0x03A3, 0x03C2, 0x0390,
    0x0300, 0x0301, 0x0308, 0x0313, 0x0323, 0x0342, 0x064E, 0x05B4,
    0x0344, 0x0340,  # marks with canonical decompositions
    0x034F, 0x200C, 0x200D, 0xFE00, 0x00AD, 0x180B, 0xE0001,  # ignorable
    0xFB01, 0x3392, 0x1E9B, 0x017F, 0x212B, 0x212A, 0xFF21, 0x00BD,
    0x1D400,  # compatibility characters
    0x0041, 0x0061, 0x0049, 0x0069, 0x0130, 0x0131, 0x00DF, 0x1E9E,
    0x01F0, 0x004A, 0x030C, 0x13A0, 0xAB70,  # case
    0x1100, 0x1161, 0x11A8, 0xAC00,  # Hangul
    0x0020,
]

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
            sys.exit("icu-nfkc-casefold.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-nfkc-casefold.py: error: ICU %s has Unicode %s, not %s"
                 % (icu_version, unicode_version, version))
    print("icu-nfkc-casefold.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)

    nfd = function("unorm2_getNFDInstance", c_void_p, [error_p])(
        ctypes.byref(error))
    check("unorm2_getNFDInstance")
    casefold = function("unorm2_getNFKCCasefoldInstance", c_void_p,
                        [error_p])(ctypes.byref(error))
    check("unorm2_getNFKCCasefoldInstance")
    normalize = function("unorm2_normalize", c_int32,
                         [c_void_p, c_void_p, c_int32, c_void_p, c_int32,
                          error_p])
    capacity = 256
    dest = (ctypes.c_uint16 * capacity)()

    def apply(normalizer, cps):
        units = oracle.utf16(cps)
        source = (ctypes.c_uint16 * len(units))(*units)
        result = normalize(normalizer, source, len(units), dest, capacity,
                           ctypes.byref(error))
        check("unorm2_normalize on %s" % oracle.seq(cps))
        return oracle.from_utf16(dest, result)

    print("(")
    for _ in range(count):
        length = 1 + next_value() % 8
        cps = [ALPHABET[next_value() % len(ALPHABET)]
               for _ in range(length)]
        folded = apply(casefold, cps)
        identifier = apply(casefold, apply(nfd, cps))
        print(" ((%s) (%s) (%s))" % (oracle.seq(cps), oracle.seq(folded),
                                     oracle.seq(identifier)))
    print(")")


if __name__ == "__main__":
    main()
