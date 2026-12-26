#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write random regular expressions and random texts, for a comparison
of the first match that several engines find with the named orders of
the ACL2 library: see the book compare-regex-orders in the directory
above, and the section "Validation" of ../../README.md.

Usage:

    generate.py SEED COUNT PATTERNS TREES [groups]

SEED is a number, and COUNT is the number of regular expressions.
With the word groups as a last argument, about one part in four of a
regular expression is a capturing group, for the comparison of the
captures: see the book compare-regex-captures in the directory above.
Without it there is no capturing group, and the regular expressions of
a seed are the same as they were before that argument existed.

The regular expressions are written in a syntax that every engine of
this directory reads in the same way, and with the same meaning on the
texts, which have from one to six characters, each one the letter a,
the letter b or the space.  No text is empty: one of the engines finds
no position that is not a word boundary in the empty text, which is a
difference in that assertion, and not in the order of the matches.
The regular expressions are made of one letter, the classes [ab] and
[^a], the dot, the word boundary and its negation, the start and the
end of the text (^ and $), the empty group, the concatenation, the
alternation, the non-capturing group, the repetitions *, + and ?, the
repetitions with numbers {n}, {n,} and {n,m}, and the lazy forms of the
repetitions but {n}.  What a repetition repeats is one letter, one
class, the dot or a group.  The capturing groups are numbered from 1,
in the order of their opening parentheses.

The functions of the library list the end of every way in which a
regular expression matches from a position, so they are slow for a
regular expression that matches in many ways.  A regular expression is
left out, and another one is made in its place, if in one of its texts
there is a position from which the :passing order or the :ending order
of the library lists more than MAX_WAYS ends.  The script counts those
ends by the definitions of the library, without making the lists, and
says on the standard error how many regular expressions it left out.

The file PATTERNS has one line for each regular expression: its number,
a tab, the pattern, and then for each text a tab, an equals sign and
the text.  The programs of the engines read this file.

The file TREES has one ACL2 object for each regular expression,

    (number tree text ... text)

where the tree is in the form that compare-regex-matches.lisp reads,
with (:group n r) for the capturing group with the number n,
and each text is a list of code points.
"""

import random
import sys
from collections import Counter

TEXTS = 8
MAX_TEXT = 6
MAX_DEPTH = 4
MAX_WAYS = 2000

# A regular expression is a tuple: a kind, and then
#   for "atom", the pattern, the tree, and whether a repetition can
#     follow the pattern without a group;
#   for "cat" and "alt", the two parts;
#   for "star", "plus" and "opt", the part and whether it is lazy;
#   for "rep", the part, the least number, the greatest number or None,
#     and whether it is lazy;
#   for "group", the part, and its number once the groups are numbered.
ATOMS = [
    ("atom", "a", "(:lit 97)", True),
    ("atom", "a", "(:lit 97)", True),
    ("atom", "a", "(:lit 97)", True),
    ("atom", "b", "(:lit 98)", True),
    ("atom", "b", "(:lit 98)", True),
    ("atom", "[ab]", "(:class (:ranges (97 98)))", True),
    ("atom", "[^a]", "(:class (:not (:ranges (97 97))))", True),
    ("atom", ".", "(:dot)", True),
    ("atom", "\\b", "(:wb)", False),
    ("atom", "\\B", "(:nwb)", False),
    ("atom", "^", "(:bot)", False),
    ("atom", "$", "(:eot)", False),
    ("atom", "(?:)", "(:empty)", True),
]

EMPTY = ("atom", "(?:)", "(:empty)", True)


def repetition(rng, sub):
    """A random repetition of the regular expression SUB."""
    choice = rng.randrange(10)
    lazy = rng.randrange(3) == 0
    if choice < 3:
        return ("star", sub, lazy)
    if choice < 6:
        return ("plus", sub, lazy)
    if choice < 8:
        return ("opt", sub, lazy)
    low = rng.randrange(3)
    form = rng.randrange(3)
    if form == 0:
        # {n} has no lazy form: one engine reads {n}? as an option.
        return ("rep", sub, low, low, False)
    if form == 1:
        return ("rep", sub, low, None, lazy)
    return ("rep", sub, low, low + 1 + rng.randrange(2), lazy)


def regex(rng, depth, groups):
    """A random regular expression, with capturing groups if GROUPS."""
    choice = rng.randrange(20)
    if depth == 0 or choice < 4:
        node = rng.choice(ATOMS)
    elif choice < 9:
        node = ("cat",
                regex(rng, depth - 1, groups),
                regex(rng, depth - 1, groups))
    elif choice < 13:
        node = ("alt",
                regex(rng, depth - 1, groups),
                regex(rng, depth - 1, groups))
    else:
        node = repetition(rng, regex(rng, depth - 1, groups))
    if groups and rng.randrange(4) == 0:
        return ("group", node)
    return node


def numbered(node, count):
    """NODE with a number in each capturing group, in the order of the
    opening parentheses of the pattern.  COUNT is a list of one number,
    the number of the groups so far."""
    kind = node[0]
    if kind == "atom":
        return node
    if kind == "group":
        count[0] += 1
        number = count[0]
        return ("group", numbered(node[1], count), number)
    if kind in ("cat", "alt"):
        left = numbered(node[1], count)
        return (kind, left, numbered(node[2], count))
    return (kind, numbered(node[1], count)) + node[2:]


def pattern(node, context):
    """The pattern of a regular expression.  CONTEXT says where it is:
    "top", "cat" for a part of a concatenation, or "rep" for what a
    repetition repeats."""
    kind = node[0]
    if kind == "atom":
        text = node[1]
        return text if node[3] or context != "rep" else "(?:" + text + ")"
    if kind == "group":
        return "(" + pattern(node[1], "top") + ")"
    if kind == "cat":
        text = pattern(node[1], "cat") + pattern(node[2], "cat")
        return "(?:" + text + ")" if context == "rep" else text
    if kind == "alt":
        text = pattern(node[1], "top") + "|" + pattern(node[2], "top")
        return text if context == "top" else "(?:" + text + ")"
    sub = pattern(node[1], "rep")
    if kind == "rep":
        low, high = node[2], node[3]
        if high is None:
            text = sub + "{%d,}" % low
        elif high == low:
            text = sub + "{%d}" % low
        else:
            text = sub + "{%d,%d}" % (low, high)
    else:
        text = sub + {"star": "*", "plus": "+", "opt": "?"}[kind]
    if node[-1]:
        text += "?"
    return "(?:" + text + ")" if context == "rep" else text


def tree(node):
    """The tree of a regular expression, for ACL2."""
    kind = node[0]
    if kind == "atom":
        return node[2]
    if kind == "group":
        return "(:group %d %s)" % (node[2], tree(node[1]))
    if kind in ("cat", "alt"):
        return "(:%s %s %s)" % (kind, tree(node[1]), tree(node[2]))
    if kind == "rep":
        return "(:rep %s %d %s %s)" % (tree(node[1]),
                                       node[2],
                                       "nil" if node[3] is None else node[3],
                                       "nil" if node[4] else "t")
    return "(:%s%s %s)" % ("l" if node[-1] else "", kind, tree(node[1]))


def word(text, position):
    return 0 <= position < len(text) and text[position] in "ab"


def atom_matches(node, text, start):
    """Whether an atom matches at START, and how many characters."""
    name = node[1]
    if name in ("a", "b", "[ab]", "[^a]", "."):
        if start >= len(text):
            return False, 0
        char = text[start]
        ok = {"a": char == "a",
              "b": char == "b",
              "[ab]": char in "ab",
              "[^a]": char != "a",
              ".": True}[name]
        return ok, 1
    boundary = word(text, start - 1) != word(text, start)
    ok = {"\\b": boundary,
          "\\B": not boundary,
          "^": start == 0,
          "$": start == len(text),
          "(?:)": True}[name]
    return ok, 0


def scaled(counts, factor):
    return Counter({end: n * factor for end, n in counts.items()})


def copies(node, number):
    """NUMBER copies of NODE in a row, as the library builds them."""
    if number == 0:
        return EMPTY
    if number == 1:
        return node
    return ("cat", node, copies(node, number - 1))


def options(node, number):
    """NUMBER optional copies of NODE, one inside the other."""
    if number == 0:
        return EMPTY
    if number == 1:
        return ("opt", node, False)
    return ("opt", ("cat", node, options(node, number - 1)), False)


def expand(node):
    """The repetition with numbers NODE as the library builds it."""
    sub, low, high = node[1], node[2], node[3]
    if high is None:
        if low == 0:
            return ("star", sub, False)
        if low == 1:
            return ("plus", sub, False)
        return ("cat", copies(sub, low - 1), ("plus", sub, False))
    if low == high:
        return copies(sub, low)
    if low == 0:
        return options(sub, high)
    return ("cat", copies(sub, low), options(sub, high - low))


def ends(node, text, start, ending, memo):
    """How many times each end is in the list of the library for the
    matches of NODE from START: in the :ending order if ENDING, and in
    the :passing order otherwise."""
    key = (node, start)
    if key in memo:
        return memo[key]
    kind = node[0]
    result = Counter()
    if kind == "atom":
        ok, length = atom_matches(node, text, start)
        if ok:
            result[start + length] = 1
    elif kind == "cat":
        for mid, n in ends(node[1], text, start, ending, memo).items():
            result += scaled(ends(node[2], text, mid, ending, memo), n)
    elif kind == "alt":
        result = (ends(node[1], text, start, ending, memo)
                  + ends(node[2], text, start, ending, memo))
    elif kind == "opt":
        result = ends(node[1], text, start, ending, memo) + Counter([start])
    elif kind == "star":
        plus = ("plus", node[1], False)
        result = ends(plus, text, start, ending, memo) + Counter([start])
    elif kind == "rep":
        result = ends(expand(node), text, start, ending, memo)
    elif kind == "group":
        result = ends(node[1], text, start, ending, memo)
    else:
        for mid, n in ends(node[1], text, start, ending, memo).items():
            if mid == start:
                result[start] += n
            elif ending:
                further = ends(node, text, mid, ending, memo)
                result += scaled(further + Counter([mid]), n)
            else:
                result += scaled(loop(node, text, mid, memo), n)
    memo[key] = result
    return result


def loop(node, text, start, memo):
    """The same for the further repetitions of the repetition NODE from
    START, in the :passing order."""
    key = (node, start, "loop")
    if key in memo:
        return memo[key]
    result = Counter([start])
    for mid, n in ends(node[1], text, start, False, memo).items():
        if mid > start:
            result += scaled(loop(node, text, mid, memo), n)
    memo[key] = result
    return result


def ways(node, text):
    """The greatest number of ends that an order lists from a position."""
    most = 0
    for ending in (False, True):
        memo = {}
        for start in range(len(text) + 1):
            counts = ends(node, text, start, ending, memo)
            most = max(most, sum(counts.values()))
    return most


def random_text(rng):
    return "".join(rng.choice("aaaabbb  ")
                   for _ in range(1 + rng.randrange(MAX_TEXT)))


def main():
    groups = sys.argv[5:] == ["groups"]
    if len(sys.argv) != 5 and not groups:
        sys.exit("Usage: generate.py SEED COUNT PATTERNS TREES [groups]")
    rng = random.Random(int(sys.argv[1]))
    count = int(sys.argv[2])
    left_out = 0
    with open(sys.argv[3], "w", encoding="ascii") as patterns, \
         open(sys.argv[4], "w", encoding="ascii") as trees:
        number = 0
        while number < count:
            node = numbered(regex(rng, MAX_DEPTH, groups), [0])
            texts = [random_text(rng) for _ in range(TEXTS)]
            if max(ways(node, text) for text in texts) > MAX_WAYS:
                left_out += 1
                continue
            patterns.write("%d\t%s" % (number, pattern(node, "top")))
            for text in texts:
                patterns.write("\t=" + text)
            patterns.write("\n")
            trees.write("(%d %s" % (number, tree(node)))
            for text in texts:
                trees.write(" (" + " ".join(str(ord(c)) for c in text) + ")")
            trees.write(")\n")
            number += 1
    sys.stderr.write("Left out: %d regular expressions.\n" % left_out)


if __name__ == "__main__":
    main()
