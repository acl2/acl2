; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "abstraction")
(include-book "translation")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-construction
  :parents (regex-crate)
  :short "The function @('Regex::new') of the crate @('regex'):
          the pattern that it makes of a text, or an error."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Regex::new') takes a text, a @('&str'),
     and returns a value of the type @('Regex'),
     which has the methods that search (see @(see regex-methods)),
     or an error.
     Here the value is the pattern of the text,
     a value of the abstract syntax (see @(see regex-abstract-syntax)),
     which is what the functions for the methods take.
     The function @(tsee regex-new) puts together the three parts
     of this directory that go from a text to a regular expression:")
   (xdoc::ul
    (xdoc::li
     "The parser, from the text to a tree of the grammar
      (see @(see regex-parser)).")
    (xdoc::li
     "The pattern of the tree, with the side conditions
      that say which trees have none
      (see @(see regex-abstraction)).")
    (xdoc::li
     "The translation of the pattern to a regular expression
      of the Unicode library, under the flags
      that hold where a pattern starts
      (see @(see regex-translation)).
      Some patterns have none:
      those with a Unicode class that the crate does not have,
      and those that could match what is not UTF-8."))
   (xdoc::p
    "The first two are the parser of the crate
     and the third is its translator
     (the files @('src/ast/parse.rs') and @('src/hir/translate.rs')
     of @('regex-syntax') 0.8.12).
     @('Regex::new') has two kinds of errors (its type @('Error')):
     a syntax error, which is an error of the parser or of the translator,
     and an error for a pattern whose compiled form is too big.
     The function returns an error for the first kind.
     It says nothing of the second:
     the size is that of an automaton that is not modelled here
     (see @(see regex-translation)),
     so the crate rejects some texts for which the function
     returns a pattern, such as @('a{1000000}').")
   (xdoc::p
    "The function has been compared with the crate:
     on every text of the comparison,
     @('Regex::new') returns a syntax error
     exactly when the function returns an error
     (see @(see regex-differential-testing)).")
   (xdoc::h3 "The two versions of Unicode")
   (xdoc::p
    "The function takes two versions of Unicode.
     One is that of the Rust standard library
     that the crate is built with, which says
     which characters the name of a group can have
     (see @(see regex-abstraction)).
     The other is that of the tables of the crate,
     which says what the classes and the flag @('i') match
     and which names of Unicode classes the crate has
     (see @(tsee regex-unicode-version)).
     The two need not be the same:
     the crate 1.13.2 has the tables of Unicode 16.0.0,
     and Rust 1.97.0 has a standard library of Unicode 17.0.0."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable regex-patternp-when-result-not-error)))

(define regex-new ((text nat-listp)
                   (std-ver unicode::versionp)
                   (ver unicode::versionp))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern that @('Regex::new') makes of a text, or an error."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is given as its Unicode scalar values.
     The argument @('std-ver') is the version of Unicode
     of the Rust standard library, and @('ver') that of the tables
     of the crate (see @(see regex-construction)).")
   (xdoc::p
    "The result is the pattern of the text
     (see @(tsee regex-text-to-pattern)),
     if the text has one and the pattern has a translation
     (see @(tsee regex-pattern-regular-expression))
     under the flags that hold where a pattern starts
     (see @(tsee regex-flags-at-start)).
     Otherwise it is an error, whose information is
     @(':no-tree') for a text that the parser rejects,
     the keyword of a side condition for a tree that has no pattern
     (see @(see regex-abstraction)),
     and @(':no-translation') for a pattern that has no translation."))
  (b* (((fty::ok pattern) (regex-text-to-pattern text std-ver))
       ((mv erp &) (regex-pattern-regular-expression pattern
                                                     (regex-flags-at-start)
                                                     ver))
       ((when erp) (fty::reserr :no-translation)))
    pattern)
  :hooks (:fix)

  ///

  (defret regex-new-pattern-has-translation
    (implies (not (fty::reserrp pattern))
             (not (mv-nth 0 (regex-pattern-regular-expression
                             pattern
                             (regex-flags-at-start)
                             ver))))))
