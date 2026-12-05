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

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")
(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ alphabetic
  :parents (unicode)
  :short "The @('Alphabetic') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters with this property
     are the letters of all the scripts,
     the letters that are numbers (such as the Roman numerals),
     and the characters with the @('Other_Alphabetic') property,
     which are mostly the signs of vowels and the other marks
     that are written as part of letters,
     such as U+093E DEVANAGARI VOWEL SIGN AA.")
   (xdoc::p
    "@('Alphabetic') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version,
     and @('Other_Alphabetic') from the file @('PropList.txt').
     The first file says that the property is generated from
     @('Uppercase') (see @(see uppercase)), @('Lowercase')
     (see @(see lowercase)), the values @('Lt'), @('Lm'), @('Lo') and @('Nl')
     of @('General_Category'), and @('Other_Alphabetic');
     a theorem here checks it.
     A code point that has this property in a version
     has it in every later supported version:
     see @(see alphabetic-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define alphabetic-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Alphabetic') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *alphabetic-v16.0.0*
                :v17.0.0 *alphabetic-v17.0.0*
                :v18.0.0 *alphabetic-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree alphabetic-tree
  :ranges (alphabetic-ranges ver)
  :enable (alphabetic-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Alphabetic') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define alphabetic-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Alphabetic') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (alphabetic-ranges ver))
       :exec (code-point-in-range-tree-p cp (alphabetic-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define other-alphabetic-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Other_Alphabetic') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *other-alphabetic-v16.0.0*
                :v17.0.0 *other-alphabetic-v17.0.0*
                :v18.0.0 *other-alphabetic-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define other-alphabetic-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Other_Alphabetic') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property is one of those
     from which @('Alphabetic') is derived:
     see @(see alphabetic)."))
  (code-point-in-ranges-p cp (other-alphabetic-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection alphabetic-derivation
  :short "@('Alphabetic') is the union of
          @('Uppercase'), @('Lowercase'), @('Lt'), @('Lm'), @('Lo'), @('Nl')
          and @('Other_Alphabetic')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the derivation that the file @('DerivedCoreProperties.txt')
     states for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the other properties and of the values of @('General_Category').")
   (xdoc::p
    "@('Uppercase') and @('Lowercase') could be replaced by
     the values @('Lu') and @('Ll') of @('General_Category'),
     whose union with @('Other_Uppercase') and @('Other_Lowercase')
     they are: in every supported version,
     the code points of @('Other_Uppercase') and @('Other_Lowercase')
     have @('Other_Alphabetic') or one of the six values of
     @('General_Category'), as the second theorem shows."))

  (defrulel alphabetic-ranges-in-terms-of-other-properties
    (equal (alphabetic-ranges ver)
           (ranges-union
            (ranges-union
             (ranges-union (uppercase-ranges ver)
                           (lowercase-ranges ver))
             (ranges-union
              (general-category-ranges (general-category-titlecase-letter)
                                       ver)
              (general-category-ranges (general-category-modifier-letter)
                                       ver)))
            (ranges-union
             (ranges-union
              (general-category-ranges (general-category-other-letter) ver)
              (general-category-ranges (general-category-letter-number) ver))
             (other-alphabetic-ranges ver))))
    :enable (alphabetic-ranges
             uppercase-ranges
             lowercase-ranges
             other-alphabetic-ranges
             general-category-ranges
             general-category-runs))

  (defruled alphabetic-p-in-terms-of-other-properties
    (equal (alphabetic-p cp ver)
           (or (uppercase-p cp ver)
               (lowercase-p cp ver)
               (equal (code-point-general-category cp ver)
                      (general-category-titlecase-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-modifier-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-other-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-letter-number))
               (other-alphabetic-p cp ver)))
    :enable (alphabetic-p
             uppercase-p
             lowercase-p
             other-alphabetic-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-titlecase-letter)
              (:e general-category-modifier-letter)
              (:e general-category-other-letter)
              (:e general-category-letter-number)))

  (defrulel alphabetic-ranges-with-letters-in-place-of-case
    (equal (alphabetic-ranges ver)
           (ranges-union
            (ranges-union
             (ranges-union
              (general-category-ranges (general-category-uppercase-letter)
                                       ver)
              (general-category-ranges (general-category-lowercase-letter)
                                       ver))
             (ranges-union
              (general-category-ranges (general-category-titlecase-letter)
                                       ver)
              (general-category-ranges (general-category-modifier-letter)
                                       ver)))
            (ranges-union
             (ranges-union
              (general-category-ranges (general-category-other-letter) ver)
              (general-category-ranges (general-category-letter-number) ver))
             (other-alphabetic-ranges ver))))
    :enable (alphabetic-ranges
             other-alphabetic-ranges
             general-category-ranges
             general-category-runs))

  (defruled alphabetic-p-in-terms-of-letters
    (equal (alphabetic-p cp ver)
           (or (equal (code-point-general-category cp ver)
                      (general-category-uppercase-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-lowercase-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-titlecase-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-modifier-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-other-letter))
               (equal (code-point-general-category cp ver)
                      (general-category-letter-number))
               (other-alphabetic-p cp ver)))
    :enable (alphabetic-p
             other-alphabetic-p
             code-point-in-general-category-ranges)
    :disable (alphabetic-ranges-in-terms-of-other-properties
              (:e general-category-uppercase-letter)
              (:e general-category-lowercase-letter)
              (:e general-category-titlecase-letter)
              (:e general-category-modifier-letter)
              (:e general-category-other-letter)
              (:e general-category-letter-number))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection alphabetic-across-versions
  :short "A code point that has the @('Alphabetic') property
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

  (defrulel alphabetic-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (alphabetic-ranges ver1)
                                     (alphabetic-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             alphabetic-ranges))

  (defruled alphabetic-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (alphabetic-p cp ver1))
             (alphabetic-p cp ver2))
    :enable (alphabetic-p
             code-point-in-ranges-p-when-ranges-within-ranges-p)))
