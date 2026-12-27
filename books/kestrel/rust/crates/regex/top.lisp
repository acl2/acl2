; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "abstract-syntax")
(include-book "translation")
(include-book "translation-theorems")
(include-book "differential-testing")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The separation of concerns.
;
; The Unicode library (kestrel/unicode) does not depend on a model
; of a programming language, and has no specification of one implementation.
; It has what can be stated without naming an implementation
; and is of use beyond one implementation, actual or future:
; for regular expressions, their meaning, and a name for each behavior
; that the Unicode specifications leave to an implementation.
; This directory is for what can only be stated for the crate regex:
; its syntax of patterns, its methods, and how it finds a match.
; Its books include books of the Unicode library; none of those includes
; a book of this library.

(defxdoc+ regex-crate
  :parents (rust)
  :short "The Rust crate @('regex'):
          a specification of it, in progress."
  :long
  (xdoc::topstring
   (xdoc::p
    "The directory @('crates/regex') of this library
     is for a specification of the crate @('regex'),
     against which the crate could be verified.
     It has an abstract syntax of the patterns
     (see @(see regex-abstract-syntax)),
     and the translation of a pattern
     to a regular expression of the Unicode library,
     for some of the flags (see @(see regex-translation)),
     which is tested against the crate
     (see @(see regex-differential-testing)).
     This topic says why the specification is here,
     what it builds on, and what it still has to add.")
   (xdoc::h3 "Why here")
   (xdoc::p
    "The crate matches regular expressions in Unicode text.
     What a regular expression means
     (the stretches of a text that it matches,
     the characters of a class, the boundaries)
     is the subject of [UTS #18],
     which the Unicode library of the community books,
     @('kestrel/unicode'), formalizes.
     That library does not depend on a model of a programming language,
     and it has no specification of one implementation:
     it has what can be stated without naming an implementation
     and is of use beyond one, actual or future.
     Where the Unicode specifications leave a behavior
     to the implementation, it gives each behavior
     that implementations are known to have a name,
     so that a model of an implementation can say which one it has.")
   (xdoc::p
    "What can only be stated for the crate is here:
     its syntax of patterns, its methods,
     and the way it finds a match.
     The books of this directory include books of the Unicode library,
     as other books of this library do
     (see @(see rust$::extra-grammatical-restrictions));
     no book of the Unicode library includes a book of this library.")
   (xdoc::h3 "What the Unicode library has for the crate")
   (xdoc::p
    "The crate does not follow [UTS #18] in everything,
     and [UTS #18] does not address everything that the crate does.
     The Unicode library has the following, without the name of the crate
     in its documentation topics;
     a comment in each book names the implementations
     that are known to have each behavior.")
   (xdoc::ul
    (xdoc::li
     "A behavior that does not conform to [UTS #18, Section 1.6]:
      lines that end with U+000A only (the flag @('m') of the crate),
      or with U+000D U+000A, U+000D or U+000A
      (the flags @('m') and @('R')).
      This is the book @('regular-expression-line-variants').")
    (xdoc::li
     "A behavior that [UTS #18] does not specify:
      the order of the matches, and so the match that a search finds,
      for greedy and lazy repetitions and for repetitions with numbers,
      and the captures of the groups.
      The book @('regular-expression-match-orders') has three orders;
      the one named @(':passing') is the nearest to the crate.")
    (xdoc::li
     "Another behavior that [UTS #18] does not specify:
      the list of the matches of a text, one after the other.
      The book @('regular-expression-match-iterations')
      has three iterations;
      the one named @(':skipping') is that of the method @('find_iter'):
      after a match, an empty match at the end of that match is not given,
      and the search goes on one scalar value later.")
    (xdoc::li
     "From the specifications themselves:
      the code points of each name of a property
      that the crate accepts in a class
      (the book @('property-classes')).
      The crate accepts fewer names than that book:
      for example, it does not accept a binary property with a value."))
   (xdoc::p
    "These were compared with the version 1.13.2 of the crate,
     which is built on @('regex-syntax') 0.8.12
     and @('regex-automata') 0.4.19
     and has the tables of Unicode 16.0.0.
     The comparisons are in the directory @('validation')
     of the Unicode library, and its file @('README.md') has the results.
     They run the crate as it is, to check the definitions of that library;
     they are not a model of the crate.
     The first match and the captures of the @(':passing') order
     are those of the crate on every text of the comparisons
     when no repetition repeats a part that can match the empty stretch;
     so is the list of the @(':skipping') iteration.")
   (xdoc::h3 "What the specification still has to add")
   (xdoc::ol
    (xdoc::li
     "The rest of the patterns.
      The abstract syntax follows the syntax
      that the documentation of the crate gives,
      with the flags as they are written,
      and the translation says which definition of the Unicode library
      each form is under the flags that hold where it is:
      @('m') and @('R') choose the lines,
      @('s') what the dot matches,
      and @('U') which repetitions are greedy.
      Still to translate are the forms where the Unicode mode is off
      (the flag @('u')), which have the classes
      and the word boundary of ASCII;
      the matching without regard to case (the flag @('i'));
      and the Unicode classes,
      with the names of properties that the crate accepts.
      Then fixtypes that mirror the trees of the crate's own parser,
      the types @('Ast') and @('Hir') of @('regex-syntax'),
      for a version of it, with a mapping to them,
      so that our trees can be compared with the trees that the crate makes,
      as is done for the trees of rustc
      (see @(see rust$::rustc-abstract-syntax-trees));
      and the concrete syntax, with a grammar,
      and parsing specified as it is for Rust
      (see @(see rust$::syntax-for-tools)).")
    (xdoc::li
     "The methods @('is_match'), @('find'), @('find_iter')
      and @('captures') on a @('&str'):
      each as a function of the Unicode library, in the order
      and the iteration of the crate, on the translation of the pattern.
      The positions are offsets in the bytes of UTF-8,
      and a match does not start or end
      inside the encoding of a scalar value.
      With them, the predicate of the patterns
      on which the specification is exact.
      The methods @('captures_len') and @('capture_names')
      do not count every capture group of a pattern
      (see @(see regex-differential-testing)).")
    (xdoc::li
     "The order of the matches of a repetition
      whose repeated part can match the empty stretch.
      No order of the Unicode library is that of the crate for all of these:
      for @('(?:a*b??)+') in @('ab'), the crate finds
      the match from 0 to 1 and the @(':passing') order the one from 0 to 2.
      On the 320,000 texts of a comparison,
      the crate differs from the @(':passing') order on 78.
      The results of the crate are those of a matcher
      that does not enter a part of the regular expression
      twice at the same position of the text,
      which is how the search of an automaton behaves.
      A definition needs the automaton that the crate builds,
      or a statement of the order that the crate documents;
      and it has to say which version of the crate it is of,
      since issue 779 of the crate counts a difference of this kind
      as a bug.")
    (xdoc::li
     "The matching without regard to case where the Unicode mode is off
      (@('(?i)') with @('(?-u)')), which has not been compared.")
    (xdoc::li
     "The replacement of the matches and the splitting of a text at them,
      which are built on the iteration.")
    (xdoc::li
     "The search in bytes that need not be UTF-8 (@('regex::bytes'))."))
   (xdoc::h3 "Rules for the books of this directory")
   (xdoc::ul
    (xdoc::li
     "Each definition says which version of the crate it describes;
      whether the behavior conforms to [UTS #18],
      does not conform, or is not specified there;
      which definition of the Unicode library it builds on;
      and where the evidence is:
      the documentation of the crate, or a comparison with the crate.")
    (xdoc::li
     "Where a definition agrees with one of the Unicode library,
      a theorem says when.")
    (xdoc::li
     "A definition that turns out to be of use beyond the crate,
      and that can be stated without it,
      moves to the Unicode library, with a name."))))
