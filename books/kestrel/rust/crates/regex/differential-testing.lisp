; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book only documents the differential tests.
; The program that runs the crate, and the ACL2 book that compares,
; are in tests/harness; its README.md has the commands.
; The numbers in the section on results are from 2026-12-26:
; update them, with the versions, when the comparison is run again.

(defxdoc+ regex-differential-testing
  :parents (regex-crate)
  :short "How the translation of patterns is tested
          against the crate @('regex')."
  :long
  (xdoc::topstring
   (xdoc::p
    "That the abstract syntax and the translation
     (see @(see regex-abstract-syntax) and @(see regex-translation))
     describe what the crate does with a pattern
     is not something to prove:
     the crate is a program, and its documentation is prose.
     So that part is tested,
     by giving the same patterns and the same texts
     to the crate and to the translation
     and comparing the results.")
   (xdoc::h3 "What is compared")
   (xdoc::p
    "A program that uses the crate makes random patterns,
     as values of the abstract syntax.
     It writes each one as a pattern, gives it to @('Regex::new'),
     and writes the same value in a notation that an ACL2 book reads.
     For a pattern that the crate accepts,
     it also writes what the crate returns for eight random texts.
     The ACL2 side translates each pattern
     with the flags that hold where a pattern starts
     (see @(tsee regex-pattern-regular-expression)).
     The comparison is on the following.")
   (xdoc::ul
    (xdoc::li
     "Whether the crate accepts the pattern,
      and whether the pattern has a translation.")
    (xdoc::li
     "The number of capture groups:
      that of the method @('captures_len'), less one for the whole match,
      and that of @(tsee regex-pattern-capture-count).
      The two are not always the same: see below.")
    (xdoc::li
     "The matches of each text, one after the other:
      those of the method @('find_iter'),
      and those of the regular expression of the translation
      in the @(':passing') order with the @(':skipping') iteration
      (see @(tsee unicode::regular-expression-all-matches)).")
    (xdoc::li
     "The captures of the first match of each text:
      those of the method @('captures'),
      and those of the regular expression of the translation
      in the @(':passing') order
      (see @(tsee unicode::regular-expression-ordered-search-captures))."))
   (xdoc::p
    "The order and the iteration are those of the Unicode library
     that its own comparisons found nearest to the crate
     (see @(see regex-crate)).
     The positions count scalar values:
     the program turns the offsets in bytes that the crate returns
     into numbers of scalar values.")
   (xdoc::h3 "The patterns")
   (xdoc::p
    "The patterns have literals, the dot, the Perl classes,
     bracketed classes with ranges, ASCII classes, Perl classes,
     nested classes and the three set operations,
     the ten assertions, concatenations, alternations,
     greedy and lazy repetitions with numbers and without,
     capture groups with names and without, groups that change flags,
     and items that change flags,
     also as whole alternatives and inside groups.
     The changes of flags have the seven flags.
     The flag @('u') is changed less often than the others,
     since the crate rejects most patterns in which it is cleared.
     Some literals are written as @('\\x') with two hexadecimal digits.
     The texts and the literals are from twenty scalar values,
     among them U+000A and U+000D, two other line terminators,
     letters of both cases, and the two characters that are not ASCII
     and match @('k') and @('s') without regard to case,
     U+212A KELVIN SIGN and U+017F LATIN SMALL LETTER LONG S.")
   (xdoc::p
    "About one pattern in forty has a range of a bracketed class,
     or the two numbers of a repetition, in the wrong order,
     so that the patterns that the crate rejects are compared too.
     To bound the work of the comparison,
     a pattern is inside at most three repetitions,
     at most two of them with numbers,
     and a repetition of a part that can match the empty stretch
     is not inside another such repetition:
     the functions of the Unicode library
     that give the matches in order take long on those.")
   (xdoc::h3 "What is not compared")
   (xdoc::p
    "The patterns have no Unicode class,
     which has no translation yet.
     The flag @('x') is in the patterns,
     but the program writes no white space in a pattern,
     so the comparison says nothing on what that flag lets a pattern have.
     The program writes each pattern from a value of the abstract syntax:
     the comparison checks how the program writes each form,
     and not that the crate's parser reads a pattern as that value.
     A comparison with the trees of the crate's parser
     is future work (see @(see regex-crate)).")
   (xdoc::h3 "Results")
   (xdoc::p
    "With the version 1.13.2 of the crate,
     which has the tables of Unicode 16.0.0,
     and 10,000 patterns (the seed 1):")
   (xdoc::ul
    (xdoc::li
     "The crate rejects 1,061 patterns.
      They are the patterns with no translation.
      The flag @('u') is cleared somewhere in 1,838 patterns,
      of which the crate rejects 891;
      the flag @('i') is set somewhere in 3,803 patterns.")
    (xdoc::li
     "In 6,046 of the patterns that the crate accepts,
      no repetition repeats a part that can match the empty stretch
      (see @(tsee unicode::regular-expression-repeated-parts-nonempty-p)).
      On each of their 48,368 texts,
      the matches and the captures are the same.")
    (xdoc::li
     "On the 23,144 texts of the other 2,893 patterns,
      the matches differ on two texts,
      and the captures on no other.
      The patterns of the two texts have a greedy repetition
      of a lazy one, @('X*?*') and @('.{0,}?+'):
      in each text the crate finds two matches, one after the other,
      where the @(':passing') order finds one match
      from the start of the first to the end of the second.
      This is the difference in the order of the matches
      of a repetition whose repeated part can match the empty stretch,
      which a specification of the methods has to deal with
      (see @(see regex-crate)).")
    (xdoc::li
     "For 61 patterns the crate reports fewer capture groups
      than the pattern has; for all the others, the same number."))
   (xdoc::h3 "The capture groups that the crate does not count")
   (xdoc::p
    "The crate discards a repetition whose largest number
     of repetitions is 0, such as @('(a){0}'),
     with the capture groups inside it,
     and the method @('captures_len') returns one more
     than the largest number of a group that is left:
     2 for @('(b)(a){0}'), and 3 for @('(a){0}(b)').
     The method @('capture_names') does not give the name
     of a group that was discarded.
     This is issue 1445 of the repository @('rust-lang/regex'),
     which is open as of this writing.
     The numbers of the other groups do not change,
     and a group that was discarded has no capture in any match,
     so the captures of the translation, which keeps every group,
     are those of the crate for the groups that the crate reports.
     The ACL2 side of the comparison computes the number
     that the crate reports from the pattern,
     and it was that number for every pattern.
     The specification of the two methods has to say this
     (see @(see regex-crate))."))
  :order-subtopics t
  :default-parent t)
