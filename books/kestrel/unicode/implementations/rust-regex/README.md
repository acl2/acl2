# The Rust crate `regex`

This directory is for the specification of the Rust crate `regex`,
where the books of the Unicode library are not a sufficient model of
it.  Nothing is specified here yet.  (The directory
`../../validation/rust-regex` is another thing: the program that runs
the crate for the comparisons.)

## What the library has for the crate

The crate does not follow UTS #18 in everything, and UTS #18 does not
address everything that the crate does.  The library has, without the
name of the crate:

- Nonconforming behavior: lines that end with U+000A only, or with
  U+000D U+000A, U+000D or U+000A (book
  `regular-expression-line-variants`).
- Unspecified behavior: the order of the matches, the match that a
  search finds, the lazy repetitions and the repetitions with numbers
  (topic `regular-expression-match-order`), and the captures of the
  groups (book `regular-expression-captures`).  That order has the name
  `:passing` in the book `regular-expression-match-orders`, which has
  two more, `:ending` and `:rejecting`.
- Unspecified behavior: the list of the matches of a text, one after
  the other (book `regular-expression-match-iterations`).  The
  iteration of the crate has the name `:skipping` there: after a match,
  an empty match at the end of that match is not given, and the search
  goes on one scalar value later.  The book has two more, `:retrying`
  and `:advancing`.

These were compared with `regex` 1.13.2, whose tables are those of
Unicode 16.0.0: see "Validation" in `../../README.md`.  They give the
first match and the captures of the crate on every text of the
comparison when no repetition repeats a part that can match the empty
stretch (`regular-expression-repetitions-nonempty-p`).

The library also has, from the specifications, the code points of the
names of properties that the crate accepts in a class; the same section
says how those were compared.

## What a specification of the crate has to add

1. The order of the matches of a repetition whose repeated part can
   match the empty stretch.  The library and the crate differ on some of
   these: for `(?:a*b??)+` in `ab`, the crate finds the match from 0 to
   1 and the library the one from 0 to 2; for `(?:(?:.)*?)*a` in a space
   followed by `aa`, the crate finds 0 to 2 and the library 0 to 3.  The
   results of the crate are those of a matcher that does not enter a
   part of the regular expression twice at the same position of the
   text, which is how a search of an automaton behaves.  The
   documentation of the crate `regex-automata`, on which `regex` is
   built, says that the match is the one that a backtracking engine such
   as Perl finds; for these repetitions that is not a rule, because
   backtracking engines differ there, and the crate does not always find
   the match of Perl (`(?:\B|.)*` in `aaa`: 0 to 3 for the crate, 0 to 1
   for Perl).  In the crate, `X+` and `X X*` do not always find the same
   match (`(?:\B|a)+` and `(?:\B|a)(?:\B|a)*` in `aa`: 0 to 2 and 0 to
   1).  Of the three named orders of the library, `:ending` gives the
   first match of Perl on every text of the comparison with eight
   engines, `:rejecting` that of JavaScript on every text, and
   `:passing` is the nearest to the crate: of the 320,000 texts of that
   comparison, the crate differs from `:passing` on 78, from `:ending`
   on 486 and from `:rejecting` on 9,486.  Issue
   779 of the crate counts a difference of this kind as a
   bug, so the results of the crate for such patterns may change from a
   version to the next, and a definition has to say which version it is
   of.  A definition of the order needs the automaton that the crate
   builds, or a statement of the order that the crate documents.  With
   it there should be a theorem that it finds the matches of
   `regular-expression-match-p`, and that it agrees with
   `regular-expression-search` under
   `regular-expression-repetitions-nonempty-p`.
2. Matching without regard to case where the Unicode mode is off:
   `(?i)` with `(?-u)`.  The crate is expected to match among the ASCII
   letters only; this has not been compared.
3. The positions as offsets in bytes of UTF-8, the rule that a match
   does not start or end inside the encoding of a scalar value, and
   the search in bytes (`regex::bytes`).
4. What is built on the iteration over the matches of a text: the
   replacement of the matches and the splitting of a text at them.  The
   iteration itself is in the library (see above): the method
   `find_iter` of the crate gives the list of the `:skipping` iteration
   in the `:passing` order on every text of the comparison of
   2026-12-26 for the regular expressions in which no quantifier is on
   a part that can match the empty stretch, and on all but a few of the
   others, where the first match of the crate is not that of the order
   (item 1).
5. The syntax of patterns: flags and their scope, escapes, named
   groups, and the patterns that are errors.

The names of properties in character classes are not in this list:
they are names of UTS #18 and of the Unicode Character Database, and
they are in the library (book `property-classes`).  Every name of the
files of aliases that the crate accepts is a name there, with the same
code points.  The crate does not accept every name of those files that
the library accepts: for example, it does not accept a binary property
with a value, nor the value `Other` of the three break properties.
Which names a pattern of the crate can have belongs to its syntax
(item 5).
