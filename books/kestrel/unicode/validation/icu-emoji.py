#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write the RGI emoji sets of the ICU library, for comparison with the
ACL2 library by compare-emoji.lisp.

Usage:

    icu-emoji.py VERSION ICU-LIB-DIR > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.

ICU has the seven properties of strings of UTS #51, ED-20 to ED-27:
Basic_Emoji, Emoji_Keycap_Sequence, RGI_Emoji_Modifier_Sequence,
RGI_Emoji_Flag_Sequence, RGI_Emoji_Tag_Sequence, RGI_Emoji_ZWJ_Sequence
and RGI_Emoji.  For each one, u_getBinaryPropertySet gives the set of its
strings: single code points, as ranges, and longer strings.

The output is one ACL2 object: a list with, for each property, a list of
its name, as a string, and of all its strings, each one as a list of code
points, in the order of the set.
"""

import ctypes
import importlib.util
import pathlib
import sys

PROPERTIES = ["Basic_Emoji", "Emoji_Keycap_Sequence",
              "RGI_Emoji_Modifier_Sequence", "RGI_Emoji_Flag_Sequence",
              "RGI_Emoji_Tag_Sequence", "RGI_Emoji_ZWJ_Sequence",
              "RGI_Emoji"]


def load_oracle():
    """The module icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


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
            sys.exit("icu-emoji.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    if unicode_version != version:
        sys.exit("icu-emoji.py: error: the ICU has Unicode %s, not %s"
                 % (unicode_version, version))

    get_property_enum = function("u_getPropertyEnum", c_int,
                                 [ctypes.c_char_p])
    get_set = function("u_getBinaryPropertySet", c_void_p, [c_int, error_p])
    item_count = function("uset_getItemCount", c_int32, [c_void_p])
    get_item = function("uset_getItem", c_int32,
                        [c_void_p, c_int32, ctypes.POINTER(c_int32),
                         ctypes.POINTER(c_int32), c_void_p, c_int32,
                         error_p])
    start, end = c_int32(0), c_int32(0)
    capacity = 64
    buffer = (ctypes.c_uint16 * capacity)()
    print("(")
    for name in PROPERTIES:
        enum = get_property_enum(name.encode())
        if enum < 0:
            sys.exit("icu-emoji.py: error: ICU does not have the property %s"
                     % name)
        uset = get_set(enum, ctypes.byref(error))
        check(name)
        strings = []
        for i in range(item_count(uset)):
            length = get_item(uset, i, ctypes.byref(start), ctypes.byref(end),
                              buffer, capacity, ctypes.byref(error))
            check("uset_getItem")
            if length == 0:
                strings.extend([cp] for cp in
                               range(start.value, end.value + 1))
            else:
                strings.append(oracle.from_utf16(buffer, length))
        print(' ("%s"' % name)
        for cps in strings:
            print("  (%s)" % " ".join("#x%X" % cp for cp in cps))
        print(" )")
        print("icu-emoji.py: %s: %d strings" % (name, len(strings)),
              file=sys.stderr)
    print(")")


if __name__ == "__main__":
    main()
