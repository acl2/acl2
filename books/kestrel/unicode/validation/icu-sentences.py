#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their sentences, as the ICU library gives
them, for comparison with the ACL2 library by compare-sentences.lisp.

Usage:

    icu-sentences.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  The sentences are the pieces between the
boundaries of the sentence break iterator of ICU for the root locale
(ubrk_open with UBRK_SENTENCE), which ICU builds from the rules of its
file icu4c/source/data/brkitr/rules/sent.txt.

The strings are those of the program in the directory rust-sentences,
for the same COUNT and SEED: its six texts, and then COUNT strings that
are drawn from the same alphabet, with the same pseudo-random generator,
as in that program, whose TEXTS and ALPHABET this one must keep the same.
The output is that of the program: one ACL2 object, a list of cases, each
of the form (code-points lengths), a string and the numbers of code
points of its sentences, in order.
"""

import ctypes
import importlib.util
import pathlib
import sys

# The alphabet of rust-sentences/src/main.rs, in the same order.
ALPHABET = [
    0x000D, 0x000A,  # CR, LF
    0x0085, 0x2028, 0x2029,  # Sep
    0x0300, 0x0308, 0x0903, 0x200D, 0xE0020,  # Extend
    0x00AD, 0x200E, 0x2060, 0x070F,  # Format
    0x0020, 0x0020, 0x0020, 0x0009, 0x00A0, 0x3000,  # Sp
    0x0061, 0x0061, 0x0062, 0x03B1,  # Lower
    0x0041, 0x0041, 0x0042, 0x01C5,  # Upper
    0x05D0, 0x4E00, 0x0E33, 0x0915, 0x05F3, 0xAC00, 0x01BB,  # OLetter
    0x0031, 0x0661, 0x0600, 0xFF11,  # Numeric
    0x002E, 0x002E, 0x002E, 0x2024, 0xFF0E,  # ATerm
    0x002C, 0x003A, 0x2014,  # SContinue
    0x0021, 0x003F, 0x3002, 0x203C,  # STerm
    0x0022, 0x0028, 0x0029, 0x2019, 0x00BB,  # Close
    0x0001, 0x0023, 0x00A9, 0x1F600, 0x1F3FB, 0x1F1E6,  # Other
    # Sentence_Break is not the same in 16.0.0 and in 17.0.0
    0x0295, 0x1ACF, 0xA7CE, 0xA7CF, 0x11DE0,
    # Sentence_Break is not the same in 17.0.0 and in 18.0.0
    0x0558, 0x05C8, 0x2E60, 0x2E62, 0xA7DD,
]

# The texts of rust-sentences/src/main.rs, in the same order.
TEXTS = [
    [0x0021, 0x1F3FB],
    [0x0021, 0x0E33],
    [0x0021, 0x070F, 0x0061],
    [0x0021, 0x094D, 0x0915],
    [0x203C, 0x200D, 0x1F600],
    [0x05D0, 0x002E, 0x05D0],
]

UBRK_SENTENCE = 3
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
    """The xorshift64* generator of rust-sentences/src/main.rs."""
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
            sys.exit("icu-sentences.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-sentences.py: error: ICU %s has Unicode %s, not %s"
                 % (icu_version, unicode_version, version))
    print("icu-sentences.py: ICU %s has Unicode %s"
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
    iterator = open_iterator(UBRK_SENTENCE, b"", None, 0,
                             ctypes.byref(error))
    check("ubrk_open")

    def random_string():
        length = 1 + next_value() % 16
        return [ALPHABET[next_value() % len(ALPHABET)]
                for _ in range(length)]

    print("(")
    for number in range(len(TEXTS) + count):
        cps = TEXTS[number] if number < len(TEXTS) else random_string()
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
                sys.exit("icu-sentences.py: error: a boundary inside a"
                         " code point in %s" % oracle.seq(cps))
            boundaries.append(index[boundary])
            boundary = following(iterator)
        lengths = [end - start
                   for start, end in zip(boundaries, boundaries[1:])]
        if (boundaries[:1] != [0] or boundaries[-1:] != [len(cps)]
                or sum(lengths) != len(cps)):
            sys.exit("icu-sentences.py: error: the boundaries %s of %s"
                     % (boundaries, oracle.seq(cps)))
        print(" ((%s) (%s))" % (oracle.seq(cps), oracle.seq(lengths)))
    print(")")
    close(iterator)
    print("icu-sentences.py: %d texts and %d strings written"
          % (len(TEXTS), count), file=sys.stderr)


if __name__ == "__main__":
    main()
