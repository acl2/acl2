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

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")
(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ lowercase
  :parents (unicode)
  :short "The @('Lowercase') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters with this property are lowercase in form:
     the lowercase letters, whose @('General_Category')
     is @('Ll') (@('Lowercase_Letter')),
     and the characters with the @('Other_Lowercase') property,
     such as U+00AA FEMININE ORDINAL INDICATOR,
     modifier letters such as U+02B0 MODIFIER LETTER SMALL H,
     U+0345 COMBINING GREEK YPOGEGRAMMENI,
     the small Roman numerals
     and the circled small Latin letters.
     The definition of the cased characters
     [Unicode, Section 3.13, D135] uses this property
     (see @(see cased)).")
   (xdoc::p
    "@('Lowercase') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version,
     and @('Other_Lowercase') from the file @('PropList.txt').
     The first file says that the property is generated from
     @('Ll') and @('Other_Lowercase');
     a theorem here checks it.
     A code point that has this property in a version
     has it in every later supported version
     in which its @('General_Category') is the same:
     see @(see lowercase-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lowercase-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Lowercase') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *lowercase-v16.0.0*
                :v17.0.0 *lowercase-v17.0.0*
                :v18.0.0 *lowercase-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree lowercase-tree
  :ranges (lowercase-ranges ver)
  :enable (lowercase-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Lowercase') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define lowercase-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Lowercase') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (lowercase-ranges ver))
       :exec (code-point-in-range-tree-p cp (lowercase-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define other-lowercase-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Other_Lowercase') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *other-lowercase-v16.0.0*
                :v17.0.0 *other-lowercase-v17.0.0*
                :v18.0.0 *other-lowercase-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define other-lowercase-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Other_Lowercase') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property is one of those
     from which @('Lowercase') is derived:
     see @(see lowercase)."))
  (code-point-in-ranges-p cp (other-lowercase-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection lowercase-derivation
  :short "@('Lowercase') is the union of @('Ll') and @('Other_Lowercase')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the derivation that the file @('DerivedCoreProperties.txt')
     states for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the value of @('General_Category')
     and of the ranges of @('Other_Lowercase')."))

  (defrulel lowercase-ranges-in-terms-of-other-properties
    (equal (lowercase-ranges ver)
           (ranges-union
            (general-category-ranges (general-category-lowercase-letter) ver)
            (other-lowercase-ranges ver)))
    :enable (lowercase-ranges
             other-lowercase-ranges
             general-category-ranges
             general-category-runs))

  (defruled lowercase-p-in-terms-of-other-properties
    (equal (lowercase-p cp ver)
           (or (equal (code-point-general-category cp ver)
                      (general-category-lowercase-letter))
               (other-lowercase-p cp ver)))
    :enable (lowercase-p
             other-lowercase-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-lowercase-letter))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection lowercase-across-versions
  :short "A code point that has the @('Lowercase') property
          in a version of Unicode has it in every later version
          in which its @('General_Category') is the same."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard does not promise this.
     Here it is a theorem about the supported versions,
     in the order of @(tsee version<=).
     It follows from the derivation of the property
     (see @(see lowercase-derivation))
     and from a theorem proved by evaluation on the tables,
     for each pair of versions:
     a code point that has @('Other_Lowercase') in a version
     has it in every later version.")
   (xdoc::p
    "The condition on @('General_Category') matters:
     U+0295 LATIN LETTER PHARYNGEAL VOICED FRICATIVE
     has the property in 16.0.0, where its @('General_Category') is @('Ll'),
     and not in 17.0.0 or 18.0.0, where it is @('Lo')
     (see @(see general-category-across-versions)).")
   (xdoc::p
    "The two theorems about later versions are disabled by default:
     they have a version in their hypotheses
     that is not in their conclusions."))

  (defrulel other-lowercase-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (other-lowercase-ranges ver1)
                                     (other-lowercase-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             other-lowercase-ranges))

  (defruled other-lowercase-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (other-lowercase-p cp ver1))
             (other-lowercase-p cp ver2))
    :enable (other-lowercase-p
             code-point-in-ranges-p-when-ranges-within-ranges-p))

  (defruled lowercase-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (lowercase-p cp ver1)
                  (equal (code-point-general-category cp ver2)
                         (code-point-general-category cp ver1)))
             (lowercase-p cp ver2))
    :enable (lowercase-p-in-terms-of-other-properties
             other-lowercase-p-of-later-version))

  (defrule lowercase-p-of-u+0295-example
    (and (lowercase-p #x0295 (version-v16.0.0))
         (not (lowercase-p #x0295 (version-v17.0.0)))
         (not (lowercase-p #x0295 (version-v18.0.0))))
    :rule-classes nil))
