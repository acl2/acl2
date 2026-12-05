; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "ranges")
(include-book "range-trees")
(include-book "range-operations")
(include-book "general-category")
(include-book "word-break")
(include-book "cased")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-ignorable
  :parents (unicode)
  :short "The @('Case_Ignorable') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard defines a case-ignorable character
     as one whose @('Word_Break') is
     @('MidLetter'), @('MidNumLet') or @('Single_Quote')
     (see @(see word-break-property)),
     or whose @('General_Category') is
     @('Mn') (@('Nonspacing_Mark')), @('Me') (@('Enclosing_Mark')),
     @('Cf') (@('Format')), @('Lm') (@('Modifier_Letter'))
     or @('Sk') (@('Modifier_Symbol'))
     [Unicode, Section 3.13, D136],
     and the property @('Case_Ignorable') as the property of these characters.
     They are the characters that the operations on case look past
     when they look for a cased character (see @(see cased)),
     as in the condition @('Final_Sigma')
     under which the capital sigma is lowercased to the final small sigma
     [Unicode, Section 3.13, Table 3-17].")
   (xdoc::p
    "@('Case_Ignorable') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version.
     A theorem here checks that it is what the definition says.")
   (xdoc::p
    "Some characters are both cased and case-ignorable,
     such as U+0345 COMBINING GREEK YPOGEGRAMMENI,
     which has @('Other_Lowercase') and is a nonspacing mark.
     The Standard points this out in its note on Table 3-17:
     the operator @('*') of the table consumes as many characters as it can,
     so the condition before the sigma is not satisfied
     when only U+0345 precedes it.")
   (xdoc::p
    "A code point that has this property in a version
     has it in every later supported version:
     see @(see case-ignorable-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define case-ignorable-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Case_Ignorable') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *case-ignorable-v16.0.0*
                :v17.0.0 *case-ignorable-v17.0.0*
                :v18.0.0 *case-ignorable-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree case-ignorable-tree
  :ranges (case-ignorable-ranges ver)
  :enable (case-ignorable-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Case_Ignorable') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define case-ignorable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Case_Ignorable') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (case-ignorable-ranges ver))
       :exec (code-point-in-range-tree-p cp (case-ignorable-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-ignorable-derivation
  :short "@('Case_Ignorable') is what [Unicode, Section 3.13, D136] defines."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedCoreProperties.txt') cites the definition
     for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the three values of @('Word_Break')
     and of the five values of @('General_Category').
     The three values of @('Word_Break') have seventeen code points
     (see @(see word-break-theorems))."))

  (defrulel case-ignorable-ranges-in-terms-of-other-properties
    (equal (case-ignorable-ranges ver)
           (ranges-union
            (ranges-union
             (ranges-union
              (word-break-ranges (word-break-mid-letter) ver)
              (word-break-ranges (word-break-mid-num-let) ver))
             (word-break-ranges (word-break-single-quote) ver))
            (ranges-union
             (ranges-union
              (general-category-ranges (general-category-nonspacing-mark) ver)
              (general-category-ranges (general-category-enclosing-mark) ver))
             (ranges-union
              (ranges-union
               (general-category-ranges (general-category-format) ver)
               (general-category-ranges (general-category-modifier-letter)
                                        ver))
              (general-category-ranges (general-category-modifier-symbol)
                                       ver)))))
    :enable (case-ignorable-ranges
             word-break-ranges
             word-break-runs
             general-category-ranges
             general-category-runs))

  (defruled case-ignorable-p-in-terms-of-other-properties
    (equal (case-ignorable-p cp ver)
           (or (equal (code-point-word-break cp ver)
                      (word-break-mid-letter))
               (equal (code-point-word-break cp ver)
                      (word-break-mid-num-let))
               (equal (code-point-word-break cp ver)
                      (word-break-single-quote))
               (equal (code-point-general-category cp ver)
                      (general-category-nonspacing-mark))
               (equal (code-point-general-category cp ver)
                      (general-category-enclosing-mark))
               (equal (code-point-general-category cp ver)
                      (general-category-format))
               (equal (code-point-general-category cp ver)
                      (general-category-modifier-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-modifier-symbol))))
    :enable (case-ignorable-p
             code-point-in-word-break-ranges
             code-point-in-general-category-ranges)
    :disable (word-break-ranges-of-mid-letter
              word-break-ranges-of-mid-num-let
              word-break-ranges-of-single-quote
              (:e word-break-mid-letter)
              (:e word-break-mid-num-let)
              (:e word-break-single-quote)
              (:e general-category-nonspacing-mark)
              (:e general-category-enclosing-mark)
              (:e general-category-format)
              (:e general-category-modifier-letter)
              (:e general-category-modifier-symbol))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cased-and-case-ignorable
  :short "U+0345 COMBINING GREEK YPOGEGRAMMENI
          is both cased and case-ignorable, in every supported version."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the two sets of characters are not disjoint,
     as the Standard notes [Unicode, Section 3.13, Table 3-17]."))

  (defrule cased-p-and-case-ignorable-p-of-u+0345
    (and (cased-p #x0345 ver)
         (case-ignorable-p #x0345 ver))
    :rule-classes nil
    :enable (cased-p
             cased-ranges
             case-ignorable-p
             case-ignorable-ranges)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-ignorable-across-versions
  :short "A code point that has the @('Case_Ignorable') property
          in a version of Unicode has it in every later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard does not promise this.
     Here it is a theorem about the supported versions,
     in the order of @(tsee version<=),
     proved by evaluation on the tables, for each pair of versions:
     the ranges of the property in a version
     are within its ranges in every later version.")
   (xdoc::p
    "The theorem is disabled by default:
     it has a version in its hypotheses that is not in its conclusion."))

  (defrulel case-ignorable-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (case-ignorable-ranges ver1)
                                     (case-ignorable-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             case-ignorable-ranges))

  (defruled case-ignorable-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (case-ignorable-p cp ver1))
             (case-ignorable-p cp ver2))
    :enable (case-ignorable-p
             code-point-in-ranges-p-when-ranges-within-ranges-p)))
