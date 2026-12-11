#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write what the ICU library computes for the parts of UTS #18 (Unicode
Regular Expressions) that are in the ACL2 library, for comparison by
compare-regular-expressions.lisp.

Usage:

    icu-regular-expressions.py VERSION ICU-LIB-DIR > FILE

VERSION and ICU-LIB-DIR are as for icu-oracle.py, whose functions this
script uses to load ICU.

The output is one ACL2 object, a list of three lists.

1. Sets of code points.  Each is a list of a name, as a string, and of
   ranges, each one a pair (FIRST . LAST) of code points, in increasing
   order.  There are four kinds of sets:

   * The compatibility properties of Annex C of UTS #18, each from the
     pattern of its row of the table, which ICU evaluates
     (uset_openPattern) with its own data of the properties and its own
     operations on sets.  The names are those of the properties, and
     "POSIX punct", "POSIX digit", "POSIX xdigit" and "POSIX alnum" for
     the four that differ in the POSIX Compatible column.

   * The five properties that ICU implements for Annex C by functions of
     its own: [:alnum:], [:blank:], [:graph:], [:print:] and [:xdigit:]
     (the binary properties UCHAR_POSIX_ALNUM and so on).

   * The code points that the regular expressions of ICU (uregex) match
     with the classes for a word character, a digit, a white space
     character, a horizontal white space character, a vertical white
     space character, and with the pattern for a newline sequence.  Each
     is found by matching the pattern against a text of all the code
     points.

   * The closure of some sets under simple case folding
     (uset_closeOver with USET_SIMPLE_CASE_INSENSITIVE).

2. For each code point whose closure under simple case folding, as a set
   of one code point, has more than one code point: a list of the code
   point and then of the code points of that closure, in increasing
   order.

3. Texts and their lines.  Each is a list of a text, as a list of code
   points, and then of its lines: the pieces of the text between the
   matches of the pattern for a newline sequence, which ICU finds one
   after the other (uregex_findNext).  The texts are random, from a
   fixed seed, over a few letters, spaces and control characters.
"""

import ctypes
import importlib.util
import pathlib
import random
import sys

NUM_CP = 0x110000

ALPHA = r"\p{Alphabetic}"
DIGIT = r"\p{gc=Decimal_Number}"
# Annex C writes U+0009 as \N{CHARACTER TABULATION}.  That is an alias
# of the code point, which has no name, and uset_openPattern does not
# take it: the code point is written by its number here.
BLANK = r"[\p{gc=Space_Separator}\x{9}]"
CNTRL = r"\p{gc=Control}"
GRAPH = (r"[^\p{Whitespace}\p{gc=Control}\p{gc=Surrogate}"
         r"\p{gc=Unassigned}]")

# The patterns of the table of Annex C.
PATTERN_SETS = [
    ("alpha", "[" + ALPHA + "]"),
    ("lower", r"[\p{Lowercase}]"),
    ("upper", r"[\p{Uppercase}]"),
    ("punct", r"[\p{gc=Punctuation}]"),
    ("digit", "[" + DIGIT + "]"),
    ("xdigit", "[" + DIGIT + r"\p{Hex_Digit}]"),
    ("alnum", "[" + ALPHA + DIGIT + "]"),
    ("space", r"[\p{Whitespace}]"),
    ("blank", BLANK),
    ("cntrl", "[" + CNTRL + "]"),
    ("graph", GRAPH),
    ("print", "[[" + GRAPH + BLANK + "]-" + CNTRL + "]"),
    ("word",
     "[" + ALPHA + r"\p{gc=Mark}" + DIGIT
     + r"\p{gc=Connector_Punctuation}\p{Join_Control}]"),
    ("POSIX punct",
     r"[[\p{gc=Punctuation}\p{gc=Symbol}]-" + ALPHA + "]"),
    ("POSIX digit", "[0-9]"),
    ("POSIX xdigit", "[0-9A-Fa-f]"),
    ("POSIX alnum", "[" + ALPHA + "[0-9]]"),
    # The properties that ICU implements by functions of its own.
    ("ICU [:alnum:]", "[[:alnum:]]"),
    ("ICU [:blank:]", "[[:blank:]]"),
    ("ICU [:graph:]", "[[:graph:]]"),
    ("ICU [:print:]", "[[:print:]]"),
    ("ICU [:xdigit:]", "[[:xdigit:]]"),
]

# The classes of the regular expressions of ICU.
REGEX_SETS = [
    ("regular expression word character", r"\w"),
    ("regular expression digit", r"\d"),
    ("regular expression white space", r"\s"),
    ("regular expression horizontal white space", r"\h"),
    ("regular expression vertical white space", r"\v"),
    ("regular expression newline sequence of one code point",
     r"\R"),
]

NEWLINE_PATTERN = r"\R"

# The sets whose closure under simple case folding is written.
CLOSURE_SETS = [
    ("closure of lower", r"[\p{Lowercase}]"),
    ("closure of upper", r"[\p{Uppercase}]"),
    ("closure of alpha", "[" + ALPHA + "]"),
    ("closure of ASCII", r"[\x{0}-\x{7F}]"),
    ("closure of the marks", r"[\p{gc=Mark}]"),
    ("closure of the example of UTS #18",
     r"[\p{Block=Phonetic_Extensions}[A-E]]"),
]

USET_SIMPLE_CASE_INSENSITIVE = 6

# The code points of the random texts: two letters, a tab, a space, the
# seven that are a newline sequence by themselves, and two information
# separators.  The carriage return and the line feed are there three
# times, so that many texts have one after the other.
TEXT_ALPHABET = [0x61, 0x62, 0x09, 0x20,
                 0x0A, 0x0A, 0x0A, 0x0D, 0x0D, 0x0D,
                 0x0B, 0x0C, 0x85, 0x2028, 0x2029, 0x1C, 0x1E]
TEXT_COUNT = 20000
TEXT_MAX_LENGTH = 12
TEXT_SEED = 18


def load_oracle():
    """The module icu-oracle.py, which is next to this script."""
    path = pathlib.Path(__file__).resolve().parent / "icu-oracle.py"
    spec = importlib.util.spec_from_file_location("icu_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def to_ranges(cps):
    """The ranges of a list of code points in increasing order."""
    ranges = []
    for cp in cps:
        if ranges and ranges[-1][1] == cp - 1:
            ranges[-1][1] = cp
        else:
            ranges.append([cp, cp])
    return ranges


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    version = sys.argv[1]
    oracle = load_oracle()
    function = oracle.load_icu(sys.argv[2])
    c_int, c_int32, c_void_p = ctypes.c_int, ctypes.c_int32, ctypes.c_void_p
    c_int8 = ctypes.c_int8
    error_p = ctypes.POINTER(c_int)
    error_name = function("u_errorName", ctypes.c_char_p, [c_int])
    error = c_int(0)

    def check(what):
        # Warnings are negative.
        if error.value > 0:
            sys.exit("icu-regular-expressions.py: error: %s: %s"
                     % (what, error_name(error.value).decode()))

    def units_of(string):
        units = [ord(c) for c in string]  # the patterns are ASCII
        return (ctypes.c_uint16 * len(units))(*units), len(units)

    versions = (ctypes.c_uint8 * 4)()
    function("u_getUnicodeVersion", None, [c_void_p])(versions)
    unicode_version = "%d.%d.%d" % tuple(versions[:3])
    if unicode_version != version:
        sys.exit("icu-regular-expressions.py: error: "
                 "the ICU has Unicode %s, not %s"
                 % (unicode_version, version))

    # Sets.
    open_pattern = function("uset_openPattern", c_void_p,
                            [c_void_p, c_int32, error_p])
    open_empty = function("uset_openEmpty", c_void_p, [])
    close_set = function("uset_close", None, [c_void_p])
    clear_set = function("uset_clear", None, [c_void_p])
    add_to_set = function("uset_add", None, [c_void_p, c_int32])
    close_over = function("uset_closeOver", None, [c_void_p, c_int32])
    set_size = function("uset_size", c_int32, [c_void_p])
    item_count = function("uset_getItemCount", c_int32, [c_void_p])
    get_item = function("uset_getItem", c_int32,
                        [c_void_p, c_int32, ctypes.POINTER(c_int32),
                         ctypes.POINTER(c_int32), c_void_p, c_int32,
                         error_p])
    start, end = c_int32(0), c_int32(0)

    def ranges_of(uset, name):
        ranges = []
        for i in range(item_count(uset)):
            length = get_item(uset, i, ctypes.byref(start),
                              ctypes.byref(end), None, 0,
                              ctypes.byref(error))
            check("uset_getItem")
            if length != 0:
                sys.exit("icu-regular-expressions.py: error: "
                         "a string in the set %s" % name)
            ranges.append([start.value, end.value])
        return ranges

    sets = []
    for name, pattern in PATTERN_SETS:
        buffer, length = units_of(pattern)
        uset = open_pattern(buffer, length, ctypes.byref(error))
        check("uset_openPattern " + pattern)
        sets.append((name, ranges_of(uset, name)))
        close_set(uset)

    # Regular expressions.
    regex_open = function("uregex_open", c_void_p,
                          [c_void_p, c_int32, ctypes.c_uint32, c_void_p,
                           error_p])
    regex_close = function("uregex_close", None, [c_void_p])
    regex_set_text = function("uregex_setText", None,
                              [c_void_p, c_void_p, c_int32, error_p])
    regex_find_next = function("uregex_findNext", c_int8,
                               [c_void_p, error_p])
    regex_start = function("uregex_start", c_int32,
                           [c_void_p, c_int32, error_p])
    regex_end = function("uregex_end", c_int32,
                         [c_void_p, c_int32, error_p])

    def matches(regex, units):
        """The matches of a pattern in a text of UTF-16 code units, as
        pairs of the offsets of their start and of their end."""
        buffer = (ctypes.c_uint16 * max(len(units), 1))(*units)
        regex_set_text(regex, buffer, len(units), ctypes.byref(error))
        check("uregex_setText")
        found = []
        while regex_find_next(regex, ctypes.byref(error)):
            check("uregex_findNext")
            first = regex_start(regex, 0, ctypes.byref(error))
            last = regex_end(regex, 0, ctypes.byref(error))
            check("uregex_start")
            found.append((first, last))
        check("uregex_findNext")
        return found

    # Two texts: all the code points that are not surrogates, in order;
    # and each surrogate followed by a full stop, so that no two
    # surrogates make a pair.
    code_points = [cp for cp in range(NUM_CP)
                   if not 0xD800 <= cp <= 0xDFFF]
    offsets = {}
    all_units = []
    for cp in code_points:
        offsets[len(all_units)] = cp
        all_units.extend(oracle.utf16([cp]))
    surrogate_units = []
    for cp in range(0xD800, 0xE000):
        surrogate_units.extend([cp, 0x2E])

    for name, pattern in REGEX_SETS:
        buffer, length = units_of(pattern)
        regex = regex_open(buffer, length, 0, None, ctypes.byref(error))
        check("uregex_open " + pattern)
        matched = []
        for first, last in matches(regex, all_units):
            cp = offsets.get(first)
            if cp is None or last - first != len(oracle.utf16([cp])):
                sys.exit("icu-regular-expressions.py: error: a match of "
                         "%s that is not one code point" % name)
            matched.append(cp)
        for first, last in matches(regex, surrogate_units):
            if last - first != 1:
                sys.exit("icu-regular-expressions.py: error: a match of "
                         "%s that is not one code point" % name)
            if first % 2 == 0:
                matched.append(surrogate_units[first])
        regex_close(regex)
        sets.append((name, to_ranges(sorted(matched))))

    # Closures of sets under simple case folding.
    for name, pattern in CLOSURE_SETS:
        buffer, length = units_of(pattern)
        uset = open_pattern(buffer, length, ctypes.byref(error))
        check("uset_openPattern " + pattern)
        close_over(uset, USET_SIMPLE_CASE_INSENSITIVE)
        sets.append((name, ranges_of(uset, name)))
        close_set(uset)

    # The closure of each code point.
    classes = []
    uset = open_empty()
    for cp in range(NUM_CP):
        clear_set(uset)
        add_to_set(uset, cp)
        close_over(uset, USET_SIMPLE_CASE_INSENSITIVE)
        if set_size(uset) > 1:
            members = []
            for first, last in ranges_of(uset, "closure of a code point"):
                members.extend(range(first, last + 1))
            classes.append((cp, members))
    close_set(uset)

    # Texts and their lines.
    buffer, length = units_of(NEWLINE_PATTERN)
    regex = regex_open(buffer, length, 0, None, ctypes.byref(error))
    check("uregex_open " + NEWLINE_PATTERN)
    generator = random.Random(TEXT_SEED)
    texts = []
    for _ in range(TEXT_COUNT):
        text = [generator.choice(TEXT_ALPHABET)
                for _ in range(generator.randint(0, TEXT_MAX_LENGTH))]
        # The code points of the texts are one code unit each.
        lines = []
        position = 0
        for first, last in matches(regex, text):
            lines.append(text[position:first])
            position = last
        lines.append(text[position:])
        texts.append((text, lines))
    regex_close(regex)

    def write_list(cps):
        return "(" + " ".join("#x%X" % cp for cp in cps) + ")"

    print("(")
    print(" (")
    for name, ranges in sets:
        print('  ("%s"' % name)
        for first, last in ranges:
            print("   (#x%X . #x%X)" % (first, last))
        print("  )")
        print("icu-regular-expressions.py: %s: %d ranges, %d code points"
              % (name, len(ranges),
                 sum(last - first + 1 for first, last in ranges)),
              file=sys.stderr)
    print(" )")
    print(" (")
    for cp, members in classes:
        print("  (#x%X %s)" % (cp, " ".join("#x%X" % m for m in members)))
    print(" )")
    print(" (")
    for text, lines in texts:
        print("  (%s %s)" % (write_list(text),
                             " ".join(write_list(line) for line in lines)))
    print(" )")
    print(")")
    print("icu-regular-expressions.py: %d code points with a closure of "
          "more than one, %d texts" % (len(classes), len(texts)),
          file=sys.stderr)


if __name__ == "__main__":
    main()
