#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their break opportunities, as the ICU library
gives them, for comparison with the ACL2 library by compare-lines.lisp.

Usage:

    icu-lines.py VERSION ICU-LIB-DIR COUNT SEED > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.  The break opportunities are the boundaries of
the line break iterator of ICU for the root locale (ubrk_open with
UBRK_LINE), which ICU builds from the rules of its file
icu4c/source/data/brkitr/rules/line.txt; the boundaries whose rule status
is from UBRK_LINE_HARD to UBRK_LINE_HARD_LIMIT are the mandatory breaks.

The strings are those of the program in the directory icu4x-lines, for the
same COUNT and SEED: its texts, and then COUNT strings that are drawn from
the same alphabet, with the same pseudo-random generator, as in that
program, whose TEXTS and ALPHABET this one must keep the same.  The output
is one ACL2 object, a list of cases, each of the form
(code-points positions mandatory): a string, the positions where a line may
end, and those where it must end, each given by the number of code points
before it, in increasing order; the last of each is the end of the string.
"""

import ctypes
import importlib.util
import pathlib
import sys

# The alphabet of icu4x-lines/src/main.rs, in the same order.
ALPHABET = [
    0x000D, 0x000A, 0x0085, 0x000B, 0x2028,  # CR, LF, NL, BK
    0x0020, 0x0020, 0x0020, 0x0020,  # SP
    0x200B, 0x2060, 0x200D,  # ZW, WJ, ZWJ
    0x0301, 0x0301, 0x0308, 0x0001,  # CM
    0x00A0, 0x202F,  # GL
    0x0022, 0x201C, 0x201D, 0x00AB, 0x00BB, 0x2018,  # QU
    0x0028, 0x005B, 0x300C, 0xFF08,  # OP, the last two East Asian
    0x007D, 0x3001, 0x300D,  # CL, the last two East Asian
    0x0029, 0x005D, 0xFF09,  # CP, the last East Asian
    0x0021, 0x003F, 0xFF01,  # EX
    0x002C, 0x002E, 0x002E, 0x003A,  # IS
    0x002F,  # SY
    0x0030, 0x0031, 0x0031, 0x0661,  # NU
    0x0024, 0x002B, 0x20B9,  # PR
    0x0025, 0x00A2,  # PO
    0x0061, 0x0061, 0x0062, 0x0041, 0x25CC,  # AL
    0x05D0, 0x05D1,  # HL
    0x002D, 0x002D,  # HY
    0x058A,  # HH from 17.0.0 on
    0x0009, 0x007C, 0x3000,  # BA, the last East Asian
    0x00B4,  # BB
    0x2014,  # B2
    0x2026,  # IN
    0x3005, 0xFF9E, 0x3041,  # NS, and CJ
    0x4E00, 0x3042, 0x1F600,  # ID
    0x1F466, 0x261D,  # EB
    0x1F3FB,  # EM
    0x1F1E6, 0x1F1E8, 0x1F1E8,  # RI
    0x1100, 0x1160, 0x11A8, 0xAC00, 0xAC01,  # JL, JV, JT, H2, H3
    0x1B05, 0x11003, 0x1B50, 0x1BF2, 0x1B44,  # AK, AP, AS, VF, VI
    0xFFFC,  # CB
    0x00A7,  # AI
    0xE000, 0x0378,  # XX
    0x1FC00,  # unassigned and Extended_Pictographic
    # Line_Break is not the same in 16.0.0 and in 17.0.0
    0x034F, 0x2010, 0x2800,
    # Line_Break is not the same in 17.0.0 and in 18.0.0
    0x00AD, 0x00B7, 0x0387, 0x2012, 0x2013, 0xFE51,
]

# The texts of icu4x-lines/src/main.rs, in the same order.
TEXTS = [
    [0x0024, 0x0028, 0x0031, 0x0032, 0x002E, 0x0033, 0x0035, 0x0029],
    [0x0032, 0x002C, 0x0031, 0x0032, 0x0033, 0x0034],
    [0x0028, 0x0031, 0x0032, 0x0029, 0x00A2],
    [0x0031, 0x0032, 0x002E, 0x0035, 0x0034, 0x00A2],
    [0x002E, 0x0035, 0x0030],
    [0x20B9, 0x0031, 0x002C, 0x0030, 0x0030, 0x002C, 0x0030, 0x0030, 0x0030,
     0x002E, 0x0030, 0x0030],
    [0x002D, 0x0031, 0x002F, 0x0031, 0x0032],
    [0x0070, 0x0065, 0x0072, 0x0073, 0x006F, 0x006E, 0x0028, 0x0073, 0x0029],
    [0x65E5, 0x4E2D, 0x97D3, 0x7D71, 0x5408, 0x6F22, 0x5B57, 0x62E1, 0x5F35,
     0x0047, 0x300C, 0x30E6, 0x30CB, 0x30B3, 0x30FC, 0x30C9, 0x300D],
    [0x0061, 0x0020, 0x002E, 0x0035],
    [0x0061, 0x0020, 0x201C, 0x0062, 0x201D, 0x0020, 0x0063],
    [0x0061, 0x000D, 0x000A, 0x0062, 0x0020, 0x0063],
    [0x1F1E6, 0x1F1E8, 0x1F1E6, 0x1F1E8, 0x1F1E6],
    [0x0020, 0x0301],
    [0x00A0, 0x0301, 0x002D, 0x0041],
    [0x2013, 0x00A0],
    [0x0020, 0x002D, 0x05D0],
    [0x4E00, 0x0E33],
    [0x0061, 0x1F3FB],
]

UBRK_LINE = 2
UBRK_LINE_HARD = 100
UBRK_LINE_HARD_LIMIT = 200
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
    """The xorshift64* generator of icu4x-lines/src/main.rs."""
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
            sys.exit("icu-lines.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        sys.exit("icu-lines.py: error: ICU %s has Unicode %s, not %s"
                 % (icu_version, unicode_version, version))
    print("icu-lines.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)

    open_iterator = function("ubrk_open", c_void_p,
                             [c_int, ctypes.c_char_p, c_void_p, c_int32,
                              error_p])
    set_text = function("ubrk_setText", None,
                        [c_void_p, c_void_p, c_int32, error_p])
    first = function("ubrk_first", c_int32, [c_void_p])
    following = function("ubrk_next", c_int32, [c_void_p])
    rule_status = function("ubrk_getRuleStatus", c_int32, [c_void_p])
    close = function("ubrk_close", None, [c_void_p])
    # The empty name is the root locale.
    iterator = open_iterator(UBRK_LINE, b"", None, 0, ctypes.byref(error))
    check("ubrk_open")

    def random_string():
        length = 1 + next_value() % 12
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
        positions = []
        mandatory = []
        boundary = first(iterator)
        while boundary != UBRK_DONE:
            if boundary not in index:
                sys.exit("icu-lines.py: error: a boundary inside a"
                         " code point in %s" % oracle.seq(cps))
            if boundary != 0:
                positions.append(index[boundary])
                status = rule_status(iterator)
                if UBRK_LINE_HARD <= status < UBRK_LINE_HARD_LIMIT:
                    mandatory.append(index[boundary])
            boundary = following(iterator)
        if positions[-1:] != [len(cps)]:
            sys.exit("icu-lines.py: error: the boundaries %s of %s"
                     % (positions, oracle.seq(cps)))
        print(" ((%s) (%s) (%s))" % (oracle.seq(cps), oracle.seq(positions),
                                     oracle.seq(mandatory)))
    print(")")
    close(iterator)
    print("icu-lines.py: %d texts and %d strings written"
          % (len(TEXTS), count), file=sys.stderr)


if __name__ == "__main__":
    main()
