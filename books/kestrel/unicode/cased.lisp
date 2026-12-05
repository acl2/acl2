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
(include-book "lowercase")
(include-book "uppercase")
(include-book "alphabetic")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ cased
  :parents (unicode)
  :short "The @('Cased') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard defines a cased character
     as one that has the @('Lowercase') or the @('Uppercase') property
     or whose @('General_Category') is @('Lt') (@('Titlecase_Letter'))
     [Unicode, Section 3.13, D135],
     and the property @('Cased') as the property of these characters.
     The titlecase letters,
     such as U+01C5 LATIN CAPITAL LETTER D WITH SMALL LETTER Z WITH CARON,
     are cased and have neither @('Lowercase') nor @('Uppercase').
     The Standard uses the cased characters
     in its definitions of the operations on case,
     such as the condition @('Final_Sigma')
     under which the capital sigma is lowercased to the final small sigma
     [Unicode, Section 3.13, Table 3-17];
     see also @(see case-ignorable).")
   (xdoc::p
    "@('Cased') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version.
     A theorem here checks that it is what the definition says.
     Every cased character has the @('Alphabetic') property
     (see @(see alphabetic)).
     A code point that has this property in a version
     has it in every later supported version
     in which its @('General_Category') is the same:
     see @(see cased-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define cased-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that have the @('Cased') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *cased-v16.0.0*
                :v17.0.0 *cased-v17.0.0*
                :v18.0.0 *cased-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree cased-tree
  :ranges (cased-ranges ver)
  :enable (cased-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Cased') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define cased-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Cased') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (cased-ranges ver))
       :exec (code-point-in-range-tree-p cp (cased-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cased-derivation
  :short "@('Cased') is the union of @('Lowercase'), @('Uppercase')
          and @('Lt'), as [Unicode, Section 3.13, D135] defines it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedCoreProperties.txt') cites the definition
     for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of @('Lowercase'), of @('Uppercase')
     and of the value @('Lt') of @('General_Category')."))

  (defrulel cased-ranges-in-terms-of-other-properties
    (equal (cased-ranges ver)
           (ranges-union
            (ranges-union (lowercase-ranges ver)
                          (uppercase-ranges ver))
            (general-category-ranges (general-category-titlecase-letter)
                                     ver)))
    :enable (cased-ranges
             lowercase-ranges
             uppercase-ranges
             general-category-ranges
             general-category-runs))

  (defruled cased-p-in-terms-of-other-properties
    (equal (cased-p cp ver)
           (or (lowercase-p cp ver)
               (uppercase-p cp ver)
               (equal (code-point-general-category cp ver)
                      (general-category-titlecase-letter))))
    :enable (cased-p
             lowercase-p
             uppercase-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-titlecase-letter))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cased-and-alphabetic
  :short "Every cased character has the @('Alphabetic') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from the derivations of the two properties
     (see @(see cased-derivation) and @(see alphabetic-derivation)):
     @('Alphabetic') is derived from
     @('Lowercase'), @('Uppercase'), @('Lt') and more."))

  (defrule alphabetic-p-when-cased-p
    (implies (cased-p cp ver)
             (alphabetic-p cp ver))
    :rule-classes (:rewrite :forward-chaining)
    :enable (cased-p-in-terms-of-other-properties
             alphabetic-p-in-terms-of-other-properties)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cased-across-versions
  :short "A code point that has the @('Cased') property
          in a version of Unicode has it in every later version
          in which its @('General_Category') is the same."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard does not promise this.
     Here it is a theorem about the supported versions,
     in the order of @(tsee version<=).
     It follows from the derivation of the property
     (see @(see cased-derivation))
     and from the theorems about @('Lowercase') and @('Uppercase')
     in later versions
     (see @(see lowercase-across-versions)
     and @(see uppercase-across-versions)).")
   (xdoc::p
    "The condition on @('General_Category') matters
     for the same code point as for @('Lowercase'):
     U+0295 LATIN LETTER PHARYNGEAL VOICED FRICATIVE
     is cased in 16.0.0, where its @('General_Category') is @('Ll'),
     and not in 17.0.0 or 18.0.0, where it is @('Lo').")
   (xdoc::p
    "The theorem is disabled by default:
     it has a version in its hypotheses that is not in its conclusion."))

  (defruled cased-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (cased-p cp ver1)
                  (equal (code-point-general-category cp ver2)
                         (code-point-general-category cp ver1)))
             (cased-p cp ver2))
    :enable (cased-p-in-terms-of-other-properties
             lowercase-p-of-later-version
             uppercase-p-of-later-version))

  (defrule cased-p-of-u+0295-example
    (and (cased-p #x0295 (version-v16.0.0))
         (not (cased-p #x0295 (version-v17.0.0)))
         (not (cased-p #x0295 (version-v18.0.0))))
    :rule-classes nil))
