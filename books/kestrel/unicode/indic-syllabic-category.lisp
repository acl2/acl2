; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "indic-syllabic-category-tables")
(include-book "grapheme-cluster-break")

(include-book "data/v16.0.0/indic-syllabic-category")
(include-book "data/v17.0.0/indic-syllabic-category")
(include-book "data/v18.0.0/indic-syllabic-category")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ indic-syllabic-category-property
  :parents (unicode)
  :short "The @('Indic_Syllabic_Category') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property, @('InSC') for short, tells,
     for each character of the scripts of India and Southeast Asia
     that the Unicode Character Database assesses as Indic,
     which part of a syllable it is:
     a consonant, an independent vowel, a virama, and so on.
     Every other code point has the value @('Other').
     See @(see indic-syllabic-category-tables) for its values.
     We take it from the file @('IndicSyllabicCategory.txt')
     of the Unicode Character Database, for each supported version.")
   (xdoc::p
    "[UAX #29, Table 2] describes the value @('Prepend')
     of @('Grapheme_Cluster_Break')
     (see @(see grapheme-cluster-break-property))
     with this property:
     it is the code points
     whose @('Indic_Syllabic_Category') is
     @('Consonant_Preceding_Repha') or @('Consonant_Prefixed'),
     and those with the property @('Prepended_Concatenation_Mark')
     (see @(see prepended-concatenation-marks)).
     This is checked in each supported version:
     see @(see indic-syllabic-category-theorems).
     The derivation of @('Indic_Conjunct_Break') uses this property too:
     see @(see indic-conjunct-break-derivation)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define indic-syllabic-category-runs ((ver versionp))
  :returns (runs indic-syllabic-category-run-listp)
  :short "The @('Indic_Syllabic_Category') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *indic-syllabic-category-v16.0.0*
                :v17.0.0 *indic-syllabic-category-v17.0.0*
                :v18.0.0 *indic-syllabic-category-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule indic-syllabic-category-runs-cover-all-code-points
    (indic-syllabic-category-run-list-covers-p
     0 #x10FFFF (indic-syllabic-category-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree indic-syllabic-category-tree
  :runs (indic-syllabic-category-runs ver)
  :runs-name indic-syllabic-category
  :enable (indic-syllabic-category-runs)
  :short "The search tree of the runs of @('Indic_Syllabic_Category'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-indic-syllabic-category ((cp code-point-p)
                                            (ver versionp))
  :returns (value indic-syllabic-category-p)
  :short "The @('Indic_Syllabic_Category') of a code point,
          in a version of Unicode."
  (mbe :logic (indic-syllabic-category-run-list-lookup
               cp (indic-syllabic-category-runs ver))
       :exec (indic-syllabic-category-range-tree-lookup
              cp (indic-syllabic-category-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define indic-syllabic-category-ranges ((value indic-syllabic-category-p)
                                        (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Indic_Syllabic_Category'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (indic-syllabic-category-run-list-ranges value
                                           (indic-syllabic-category-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-indic-syllabic-category-ranges
    (equal (code-point-in-ranges-p cp (indic-syllabic-category-ranges value
                                                                      ver))
           (equal (code-point-indic-syllabic-category cp ver)
                  (indic-syllabic-category-fix value)))
    :enable (code-point-indic-syllabic-category
             code-point-in-indic-syllabic-category-run-list-ranges))

  (defruled equal-of-code-point-indic-syllabic-category
    (equal (equal (code-point-indic-syllabic-category cp ver) value)
           (and (indic-syllabic-category-p value)
                (code-point-in-ranges-p
                 cp (indic-syllabic-category-ranges value ver))))
    :enable code-point-in-indic-syllabic-category-ranges
    :disable indic-syllabic-category-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection indic-syllabic-category-theorems
  :short "The value @('Prepend') of @('Grapheme_Cluster_Break')
          checked against the description of [UAX #29, Table 2],
          which uses @('Indic_Syllabic_Category')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorem is proved by evaluation on the tables, for each version:
     the ranges of @('Prepend') are equal to the ranges
     computed from the description with the operations
     of @(see range-operations)."))

  (defrule grapheme-cluster-break-ranges-of-prepend
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-prepend)
                                          ver)
           (ranges-union
            (ranges-union
             (indic-syllabic-category-ranges
              (indic-syllabic-category-consonant-preceding-repha) ver)
             (indic-syllabic-category-ranges
              (indic-syllabic-category-consonant-prefixed) ver))
            (prepended-concatenation-mark-ranges ver)))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             indic-syllabic-category-ranges
             indic-syllabic-category-runs
             prepended-concatenation-mark-ranges)))
