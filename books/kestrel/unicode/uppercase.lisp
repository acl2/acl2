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

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")
(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ uppercase
  :parents (unicode)
  :short "The @('Uppercase') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters with this property are uppercase in form:
     the uppercase letters, whose @('General_Category')
     is @('Lu') (@('Uppercase_Letter')),
     and the characters with the @('Other_Uppercase') property,
     which are the capital Roman numerals
     and the circled, squared, negative circled and negative squared
     capital Latin letters.
     The definition of the cased characters
     [Unicode, Section 3.13, D135] uses this property
     (see @(see cased)).
     No code point has both this property and @('Lowercase')
     (see @(see lowercase)).")
   (xdoc::p
    "@('Uppercase') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version,
     and @('Other_Uppercase') from the file @('PropList.txt').
     The first file says that the property is generated from
     @('Lu') and @('Other_Uppercase');
     a theorem here checks it.
     A code point that has this property in a version
     has it in every later supported version:
     see @(see uppercase-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define uppercase-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Uppercase') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *uppercase-v16.0.0*
                :v17.0.0 *uppercase-v17.0.0*
                :v18.0.0 *uppercase-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree uppercase-tree
  :ranges (uppercase-ranges ver)
  :enable (uppercase-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Uppercase') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define uppercase-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Uppercase') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (uppercase-ranges ver))
       :exec (code-point-in-range-tree-p cp (uppercase-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define other-uppercase-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Other_Uppercase') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *other-uppercase-v16.0.0*
                :v17.0.0 *other-uppercase-v17.0.0*
                :v18.0.0 *other-uppercase-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define other-uppercase-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Other_Uppercase') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property is one of those
     from which @('Uppercase') is derived:
     see @(see uppercase)."))
  (code-point-in-ranges-p cp (other-uppercase-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection uppercase-derivation
  :short "@('Uppercase') is the union of @('Lu') and @('Other_Uppercase')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the derivation that the file @('DerivedCoreProperties.txt')
     states for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the value of @('General_Category')
     and of the ranges of @('Other_Uppercase')."))

  (defrulel uppercase-ranges-in-terms-of-other-properties
    (equal (uppercase-ranges ver)
           (ranges-union
            (general-category-ranges (general-category-uppercase-letter) ver)
            (other-uppercase-ranges ver)))
    :enable (uppercase-ranges
             other-uppercase-ranges
             general-category-ranges
             general-category-runs))

  (defruled uppercase-p-in-terms-of-other-properties
    (equal (uppercase-p cp ver)
           (or (equal (code-point-general-category cp ver)
                      (general-category-uppercase-letter))
               (other-uppercase-p cp ver)))
    :enable (uppercase-p
             other-uppercase-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-uppercase-letter))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection uppercase-and-lowercase
  :short "No code point has both @('Uppercase') and @('Lowercase')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is proved by evaluation on the tables, for each version:
     no range of one property overlaps a range of the other."))

  (defrulel uppercase-ranges-disjoint-from-lowercase-ranges
    (ranges-disjoint-from-ranges-p (uppercase-ranges ver)
                                   (lowercase-ranges ver))
    :enable (uppercase-ranges
             lowercase-ranges))

  (defrule not-lowercase-p-when-uppercase-p
    (implies (uppercase-p cp ver)
             (not (lowercase-p cp ver)))
    :rule-classes (:rewrite :forward-chaining)
    :enable (uppercase-p
             lowercase-p
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection uppercase-across-versions
  :short "A code point that has the @('Uppercase') property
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

  (defrulel uppercase-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (uppercase-ranges ver1)
                                     (uppercase-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             uppercase-ranges))

  (defruled uppercase-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (uppercase-p cp ver1))
             (uppercase-p cp ver2))
    :enable (uppercase-p
             code-point-in-ranges-p-when-ranges-within-ranges-p)))
