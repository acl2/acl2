#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their extended grapheme clusters, as the ICU
library gives them, for comparison with the ACL2 library by
compare-graphemes.lisp.

Usage:

    icu-graphemes.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  The clusters are those of the character break
iterator of ICU for the root locale (ubrk_open with UBRK_CHARACTER), which
ICU builds from the rules of its file icu4c/source/data/brkitr/rules/
char.txt.

The output is that of the program in the directory rust-graphemes, with
the same strings for the same COUNT and SEED: one ACL2 object, a list of
COUNT cases, each of the form (code-points lengths), a string of one to
twelve code points and the numbers of code points of its clusters, in
order.  The strings are drawn from the same alphabet, with the same
pseudo-random generator, as in that program, whose ALPHABET this one
must keep the same.
"""

import ctypes
import importlib.util
import pathlib
import sys

# The alphabet of rust-graphemes/src/main.rs, in the same order.
ALPHABET = [
    0x000D, 0x000A, 0x0000, 0x0007, 0x200B, 0x2028,  # CR, LF, Control
    0x0300, 0x0308, 0x093C, 0x094D, 0x09CD, 0x1039,  # Extend
    0x17D2, 0x1F3FB, 0xFE0F, 0xE0020, 0xE007F, 0x200C, 0x0951, 0x0D3B,
    0x200D,  # ZWJ
    0x1F1E6, 0x1F1E7, 0x1F1E8,  # Regional_Indicator
    0x0600, 0x0605, 0x110BD, 0x0D4E,  # Prepend
    0x0903, 0x093E, 0x0E33,  # SpacingMark
    0x1100, 0xA960, 0x1160, 0x11A2, 0xD7B0, 0x16D63,  # L, V
    0x11A8, 0xD7CB, 0xAC00, 0xAC1C, 0xAC01, 0xAC02,  # T, LV, LVT
    0x0061, 0x0020, 0x05D0, 0x00A9, 0x0E01,  # Other
    0x0915, 0x0924, 0x0930, 0x0995, 0x0A95, 0x0B15, 0x0C15,  # Consonant
    0x0D15,
    0x1000, 0x1780, 0x1CF5,  # Consonant or Linker in some versions
    0x2764, 0x1F466, 0x1F469, 0x1F468,  # Extended_Pictographic
]

UBRK_CHARACTER = 0
UBRK_DONE = -1
MASK = (1 << 64) - 1


def load_oracle():
    """The module icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def generator(seed):
    """The xorshift64* generator of rust-graphemes/src/main.rs."""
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
            sys.exit("icu-graphemes.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-graphemes.py: error: ICU %s has Unicode %s, not %s"
                 % (icu_version, unicode_version, version))
    print("icu-graphemes.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)

    open_iterator = function("ubrk_open", c_void_p,
                             [c_int, ctypes.c_char_p, c_void_p, c_int32,
                              error_p])
    set_text = function("ubrk_setText", None,
                        [c_void_p, c_void_p, c_int32, error_p])
    first = function("ubrk_first", c_int32, [c_void_p])
    following = function("ubrk_next", c_int32, [c_void_p])
    close = function("ubrk_close", None, [c_void_p])
    # The empty name is the root locale.
    iterator = open_iterator(UBRK_CHARACTER, b"", None, 0,
                             ctypes.byref(error))
    check("ubrk_open")

    print("(")
    for _ in range(count):
        length = 1 + next_value() % 12
        cps = [ALPHABET[next_value() % len(ALPHABET)]
               for _ in range(length)]
        units = oracle.utf16(cps)
        text = (ctypes.c_uint16 * len(units))(*units)
        set_text(iterator, text, len(units), ctypes.byref(error))
        check("ubrk_setText")
        # The index of the code point at each offset in code units.
        index = {}
        offset = 0
        for i, cp in enumerate(cps):
            index[offset] = i
            offset += 2 if cp >= 0x10000 else 1
        index[offset] = len(cps)
        boundaries = []
        boundary = first(iterator)
        while boundary != UBRK_DONE:
            if boundary not in index:
                sys.exit("icu-graphemes.py: error: a boundary inside a"
                         " code point in %s" % oracle.seq(cps))
            boundaries.append(index[boundary])
            boundary = following(iterator)
        lengths = [end - start
                   for start, end in zip(boundaries, boundaries[1:])]
        if (boundaries[:1] != [0] or boundaries[-1:] != [len(cps)]
                or sum(lengths) != len(cps)):
            sys.exit("icu-graphemes.py: error: the boundaries %s of %s"
                     % (boundaries, oracle.seq(cps)))
        print(" ((%s) (%s))" % (oracle.seq(cps), oracle.seq(lengths)))
    print(")")
    close(iterator)


if __name__ == "__main__":
    main()
