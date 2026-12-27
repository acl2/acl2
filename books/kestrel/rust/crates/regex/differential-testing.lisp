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
; The numbers in the section on results are from 2026-12-27:
; update them, with the versions, when the comparison is run again.

(defxdoc+ regex-differential-testing
  :parents (regex-crate)
  :short "How the translation of patterns and the methods
          are tested against the crate @('regex')."
  :long
  (xdoc::topstring
   (xdoc::p
    "That the abstract syntax, the translation and the methods
     (see @(see regex-abstract-syntax), @(see regex-translation)
     and @(see regex-methods))
     describe what the crate does with a pattern
     is not something to prove:
     the crate is a program, and its documentation is prose.
     So that part is tested,
     by giving the same patterns and the same texts
     to the crate and to the functions here
     and comparing the results.")
   (xdoc::p
    "There are three comparisons with the same program and the same book:
     one of random patterns, on what they match in random texts;
     one of the names of Unicode classes,
     on the scalar values that each class has;
     and one of the Perl classes and of the matching without regard
     to case, on every scalar value.")
   (xdoc::h3 "What is compared for the random patterns")
   (xdoc::p
    "A program that uses the crate makes random patterns,
     as values of the abstract syntax.
     It writes each one as a pattern, gives it to @('Regex::new'),
     and writes the same value in a notation that an ACL2 book reads.
     For a pattern that the crate accepts,
     it also writes what the methods of the crate return
     for the pattern and for eight random texts.
     The ACL2 side translates each pattern
     with the flags that hold where a pattern starts
     (see @(tsee regex-pattern-regular-expression)),
     and calls the functions of @(see regex-methods).
     The comparison is on the following.")
   (xdoc::ul
    (xdoc::li
     "Whether the crate accepts the pattern,
      and whether the pattern has a translation.
      Where the crate rejects a pattern,
      the program writes whether the error is a syntax error
      or that the compiled pattern is too big:
      a pattern that is too big has a translation,
      which does not look at the size (see @(see regex-translation)).")
    (xdoc::li
     "The capture groups:
      what the method @('capture_names') gives,
      whose length is the result of @('captures_len'),
      and @(tsee regex-capture-names).
      They are not always as many as the capture groups of the pattern:
      see below.")
    (xdoc::li
     "For each text, whether there is a match:
      the method @('is_match') and @(tsee regex-is-match).")
    (xdoc::li
     "The first match of each text:
      the method @('find') and @(tsee regex-find).")
    (xdoc::li
     "The matches of each text, one after the other:
      the method @('find_iter') and @(tsee regex-find-iter).")
    (xdoc::li
     "The first match of each text with the match of each group:
      the method @('captures') and @(tsee regex-captures)."))
   (xdoc::p
    "The offsets are in the bytes of the text, as the crate returns them.
     The texts have scalar values of one, two, three and four bytes.")
   (xdoc::h3 "The random patterns")
   (xdoc::p
    "The patterns have literals, the dot, the Perl classes,
     Unicode classes, bracketed classes with ranges, ASCII classes,
     Perl classes, Unicode classes,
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
     The Unicode classes have names from two short lists,
     some of which the crate does not accept,
     written with other letter cases, with underscores and hyphens,
     and with @('is') at the start.
     The texts and the literals are from twenty scalar values,
     among them U+000A and U+000D, two other line terminators,
     letters of both cases, and the two characters that are not ASCII
     and match @('k') and @('s') without regard to case,
     U+212A KELVIN SIGN and U+017F LATIN SMALL LETTER LONG S.")
   (xdoc::p
    "About one pattern in forty has a range of a bracketed class,
     or the two numbers of a repetition, in the wrong order,
     so that the patterns that the crate rejects are compared too.
     About one pattern in eight is chosen to get one
     of six other things, if it has a place for it:
     a repetition of an item that changes flags, or of nothing;
     a flag twice in a change of flags;
     an item that changes no flag;
     two capture groups with the same name
     or, one time in three, with names that differ
     in the case of a letter, which the crate accepts;
     a number of a repetition from 4,294,967,295 up,
     of which the first makes the compiled pattern too big
     and the others are syntax errors;
     and groups, bracketed classes, concatenations and alternations
     around the pattern up to a nesting from 246 to 254,
     where the limit is 250.")
   (xdoc::p
    "To bound the work of the comparison,
     a pattern is inside at most three repetitions,
     at most two of them with numbers,
     and a repetition of a part that can match the empty stretch
     is not inside another such repetition:
     the functions of the Unicode library
     that give the matches in order take long on those.")
   (xdoc::h3 "The names of Unicode classes")
   (xdoc::p
    "The second comparison is of every name that the files of Unicode
     give to a property or to a value.
     A function of the Unicode library writes the names
     of a version of Unicode:
     every alias of every property; every alias of every value
     of @('General_Category') and of @('Script'), alone;
     and, for every property with values in @('PropertyValueAliases.txt')
     and for @('Script_Extensions'),
     the short name of the property with every alias of every value,
     and its long name with the long name of every value.
     For 16.0.0 these are 5,151 names.
     The program adds 40 names that the files do not have,
     such as @('Any'), @('L&'), @('isc') and an empty name.
     It makes three Unicode classes for each:
     the names as they are, and two of ten variants,
     which are small letters, capital letters,
     separators inside and at the end,
     @('is') in four places, a tab, a negation,
     and the flag @('i').
     For each class it writes whether the crate accepts it,
     and the scalar values that the class matches,
     found as the matches of one or more repetitions of the class
     in the text of every scalar value in increasing order.
     The ACL2 side compares whether the class has a translation,
     and the scalar values of the class of the translation.")
   (xdoc::p
    "The same comparison is made of the names that the crate itself has.
     The source of @('regex-syntax') has two tables of names,
     in the files @('property_names.rs') and @('property_values.rs')
     of its directory @('src/unicode_tables'):
     the keys of the properties, and the keys of the values
     of the seven properties that the crate has with values.
     The program reads the two files and writes
     every key of a property, alone and with the value @('yes');
     every key of a value of @('General_Category')
     and of @('Script'), alone;
     and every key of a value with every key of its property
     and with one key of each of the six other properties.
     So this comparison does not depend on the names
     that the Unicode library has.")
   (xdoc::h3 "The Perl classes and the matching without regard to case")
   (xdoc::p
    "The third comparison is of the three Perl classes
     of the Unicode mode, @('\\d'), @('\\s') and @('\\w'),
     and of the flag @('i').
     The program writes the scalar values of each class.
     With the simple case folding of @('regex-syntax'),
     it finds every scalar value that has others
     to which it is equal without regard to case,
     and writes their list;
     and for each of them it writes the scalar values
     that its literal matches under the flag @('i') in the crate.
     The ACL2 side compares the classes with those of the translation,
     the list with the code points that the Unicode library has
     as having case variants
     (see @(tsee unicode::simple-case-variants)),
     and each set with the class of the translation of the literal.
     So the comparison is of every scalar value.")
   (xdoc::h3 "What is not compared")
   (xdoc::p
    "The flag @('x') is in the patterns,
     but the program writes no white space in a pattern,
     so the comparison says nothing on what that flag lets a pattern have.
     No name of the comparisons has a character that is not ASCII;
     an example of the tests has one.
     The program writes each pattern from a value of the abstract syntax:
     the comparison checks how the program writes each form,
     and not that the crate's parser reads a pattern as that value.
     A comparison with the trees of the crate's parser
     is future work (see @(see regex-crate)).
     The names of the capture groups of the patterns
     are a letter and digits:
     which characters a name can have is not compared.
     The patterns that are too big for the crate
     are those of the numbers near 4,294,967,296 only.")
   (xdoc::h3 "Results")
   (xdoc::p
    "With the version 1.13.2 of the crate,
     which has the tables of Unicode 16.0.0,
     the 5,151 names give 15,573 classes with the 40 others.
     The crate accepts 4,617 of them and rejects 10,956.
     The classes that the crate rejects
     are the classes with no translation,
     and each of the 4,617 others has the same scalar values
     as the class of its translation.
     The tables of names of @('regex-syntax') 0.8.12
     have 271 keys of properties and 908 keys of values,
     which give 5,512 lines and, with the 40 others, 16,656 classes.
     The crate accepts 5,386 of them and rejects 11,270,
     with the same two results.")
   (xdoc::p
    "The classes @('\\d'), @('\\s') and @('\\w') have the scalar values
     of their translations.
     The scalar values that have others under simple case folding
     are 2,938, in the crate and in the Unicode library,
     and the literal of each matches, under the flag @('i'),
     the scalar values of the class of its translation.")
   (xdoc::p
    "With the same version and 10,000 random patterns (the seed 1):")
   (xdoc::ul
    (xdoc::li
     "The crate rejects 2,969 patterns with a syntax error.
      They are the patterns with no translation.
      It rejects 21 more as too big, each of which has a translation.
      The flag @('u') is cleared somewhere in 1,705 patterns,
      of which the crate rejects 1,131;
      the flag @('i') is set somewhere in 3,463 patterns;
      and 4,204 patterns have a Unicode class,
      of which the crate rejects 2,387.")
    (xdoc::li
     "Of the six other things for which the crate rejects a pattern:
      144 patterns have a repetition of an item that changes flags
      or of nothing, 121 a flag twice, 102 an item that changes no flag,
      and 162 a number near 4,294,967,296, and the crate rejects them all;
      193 have two groups whose names are the same
      or differ in the case of a letter, of which the crate rejects 152;
      and 231 are nested about as deep as the limit,
      of which the crate rejects 133.")
    (xdoc::li
     "For every pattern that the crate accepts,
      the names that it reports for the capture groups
      are those of @(tsee regex-capture-names).
      For 12 patterns they are fewer than the capture groups
      of the pattern.")
    (xdoc::li
     "In 5,193 of the patterns that the crate accepts,
      no repetition repeats a part that can match the empty string
      (see @(tsee regex-pattern-repeated-parts-nonempty-p)).
      On each of their 41,544 texts,
      the results of the four methods that search are the same.")
    (xdoc::li
     "On the 14,536 texts of the other 1,817 patterns,
      the match of @('find') or the matches of @('find_iter')
      differ on six texts, and the result of @('captures') on one other.
      The seven are texts of three patterns,
      each of which has a greedy repetition of a lazy one
      (@('X*?*'), @('(?:X*?)*'), @('X*?{2,}')):
      where the @(':passing') order finds one match,
      the crate finds two or more matches inside it.
      This is the difference in the order of the matches
      of a repetition whose repeated part can match the empty string
      (see @(see regex-crate)).")
    (xdoc::li
     "On all the 56,080 texts, of the two kinds of patterns,
      the result of @('is_match') and the start of the match
      of @('find') are the same."))
   (xdoc::h3 "What the file of the crate on Unicode does not say")
   (xdoc::p
    "The comparison of the names shows two things
     that the file @('UNICODE.md') of the crate does not say
     (see @(see regex-unicode-classes)).
     Its list of the properties that the crate has is not complete:
     the crate accepts 16 binary properties that are not in it,
     such as @('Bidi_Mirrored') and @('Other_Alphabetic').
     And the names are not matched as it says,
     without regard for case, white space or underscores:
     the crate also disregards the hyphens, an @('is') at the start,
     and every character that is not ASCII,
     and of the white space it disregards the space only.")
   (xdoc::h3 "The capture groups that the crate does not count")
   (xdoc::p
    "The method @('captures_len') does not count a capture group
     that is inside a repetition whose largest number
     of repetitions is 0, such as @('(a){0}'):
     it returns one more than the largest number of a group
     that is not inside such a repetition,
     which is 2 for @('(b)(a){0}') and 3 for @('(a){0}(b)').
     The method @('capture_names') does not give the name
     of a group inside such a repetition.
     In the source, the translator of @('regex-syntax') makes
     such a repetition the empty expression
     (the function @('Hir::repetition') of the file @('src/hir/mod.rs')
     of its version 0.8.12), and no other form loses a group;
     and @('regex-automata') 0.4.19 records the groups that it compiles,
     with a group of no name for each number that it has not seen
     below the number of one that it compiles
     (the function @('add_capture_start')
     of its file @('src/nfa/thompson/builder.rs')).
     This is issue 1445 of the repository @('rust-lang/regex'),
     which is open as of this writing.
     The numbers of the other groups do not change,
     and a group inside such a repetition has no capture in any match,
     so the captures of the translation, which keeps every group,
     are those of the crate for the groups that the crate reports.
     The functions @(tsee regex-captures-len)
     and @(tsee regex-capture-names) say this
     (see @(tsee regex-reported-groups)),
     and their results were those of the crate for every pattern."))
  :order-subtopics t
  :default-parent t)
