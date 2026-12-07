#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random strings with their conversions to lowercase and to
uppercase, as Python or the ICU library gives them, for comparison with
the ACL2 library by compare-casing.lisp.

Usage:

    casing.py VERSION COUNT SEED [ICU-LIB-DIR] > FILE

Without ICU-LIB-DIR, the conversions are str.lower and str.upper of the
Python interpreter, whose unicodedata module must be for VERSION
(unicodedata.unidata_version); the script stops if it is not.  Python
3.14 has Unicode 16.0.0 and Python 3.15 has Unicode 17.0.0.

With ICU-LIB-DIR, the conversions are u_strToLower and u_strToUpper of
ICU, for the root locale; VERSION and ICU-LIB-DIR are as for
icu-oracle.py, whose functions this script uses to load ICU.

The output is that of the program in the directory rust-casing, with the
same strings for the same COUNT and SEED: one ACL2 object, a list of
COUNT cases, each of the form (code-points lowercase uppercase), a string
of one to ten code points and the code points of its two conversions.
The strings are drawn from the same alphabet, with the same pseudo-random
generator, as in that program, whose ALPHABET this one must keep the
same.
"""

import ctypes
import importlib.util
import pathlib
import sys
import unicodedata

# The alphabet of rust-casing/src/main.rs, in the same order.
ALPHABET = [
    0x03A3, 0x03A3, 0x03A3, 0x03A3,  # GREEK CAPITAL LETTER SIGMA
    0x0391, 0x03B1, 0x03C2, 0x03C3, 0x0041, 0x0061, 0x01C5,  # cased
    0x10400, 0x10428, 0x1E921,  # cased, outside the BMP
    0x0345, 0x02B0,  # cased and case-ignorable
    0x0027, 0x00B7, 0x2019, 0x0300, 0x00AD, 0x02C2, 0x200D,  # ignorable
    0x0020, 0x0031, 0x3042,  # neither
    0x00DF, 0x0130, 0xFB03, 0x1F88, 0x1FB3, 0x0149, 0x1E9E,  # full mappings
    0xA7D3, 0xA7D2, 0x0277, 0xA7DD, 0x1DF95,  # changed in a later version
]

MASK = (1 << 64) - 1


def die(message):
    sys.exit("casing.py: error: " + message)


def generator(seed):
    """The xorshift64* generator of rust-casing/src/main.rs."""
    state = (seed | 1) & MASK

    def next_value():
        nonlocal state
        state ^= state >> 12
        state ^= (state << 25) & MASK
        state ^= state >> 27
        return (state * 0x2545F4914F6CDD1D) & MASK
    return next_value


def python_conversions(version):
    """The conversions of the interpreter."""
    if unicodedata.unidata_version != version:
        die("Python %s has Unicode %s, not %s"
            % (sys.version.split()[0], unicodedata.unidata_version,
               version))
    print("casing.py: Python %s has Unicode %s"
          % (sys.version.split()[0], version), file=sys.stderr)

    def convert(cps):
        text = "".join(chr(cp) for cp in cps)
        return ([ord(c) for c in text.lower()],
                [ord(c) for c in text.upper()])
    return convert


def icu_conversions(version, lib_dir):
    """The conversions of ICU, loaded with the functions of
    icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    oracle = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(oracle)
    function = oracle.load_icu(lib_dir)
    c_int, c_int32, c_void_p = ctypes.c_int, ctypes.c_int32, ctypes.c_void_p
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])
    error = c_int(0)

    def check(what):
        # Warnings are negative.
        if error.value > 0:
            die("%s: %s" % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    function("u_getVersion", None, [c_void_p])(versions)
    icu_version = "%d.%d" % tuple(versions[:2])
    if unicode_version != version:
        die("ICU %s has Unicode %s, not %s"
            % (icu_version, unicode_version, version))
    print("casing.py: ICU %s has Unicode %s"
          % (icu_version, unicode_version), file=sys.stderr)
    arguments = [c_void_p, c_int32, c_void_p, c_int32, ctypes.c_char_p,
                 error_p]
    to_lower = function("u_strToLower", c_int32, arguments)
    to_upper = function("u_strToUpper", c_int32, arguments)
    capacity = 256
    dest = (ctypes.c_uint16 * capacity)()

    def convert(cps):
        units = oracle.utf16(cps)
        source = (ctypes.c_uint16 * len(units))(*units)
        results = []
        for mapping in (to_lower, to_upper):
            # The empty locale is the root locale.
            length = mapping(dest, capacity, source, len(units), b"",
                             ctypes.byref(error))
            check("the conversion of %s" % oracle.seq(cps))
            results.append(oracle.from_utf16(dest, length))
        return results
    return convert


def main():
    if len(sys.argv) not in (4, 5):
        sys.exit(__doc__)
    version = sys.argv[1]
    count = int(sys.argv[2])
    next_value = generator(int(sys.argv[3]))
    if len(sys.argv) == 5:
        convert = icu_conversions(version, sys.argv[4])
    else:
        convert = python_conversions(version)

    def seq(cps):
        return " ".join(str(cp) for cp in cps)

    print("(")
    for _ in range(count):
        length = 1 + next_value() % 10
        cps = [ALPHABET[next_value() % len(ALPHABET)]
               for _ in range(length)]
        lower, upper = convert(cps)
        print(" ((%s) (%s) (%s))" % (seq(cps), seq(lower), seq(upper)))
    print(")")


if __name__ == "__main__":
    main()
