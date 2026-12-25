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

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ indic-conjunct-break-property
  :parents (unicode)
  :short "The @('Indic_Conjunct_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property, @('InCB') for short,
     is what rule GB9c of [UAX #29, Section 3.1.1] knows about a character:
     it keeps a conjunct of some scripts of India and Southeast Asia,
     a consonant joined to the next one by a virama or a similar sign,
     in one grapheme cluster
     (see @(see grapheme-cluster-boundaries)).
     Its values are:")
   (xdoc::ul
    (xdoc::li "@('Linker'): the viramas and the other signs
               that join two consonants into a conjunct.")
    (xdoc::li "@('Consonant'): the consonants that a linker can join.")
    (xdoc::li "@('Extend'): the marks and other characters
               that can come between a consonant and a linker,
               or between a linker and the next consonant,
               without breaking the conjunct.")
    (xdoc::li "@('None'): every other code point,
               which is the default value."))
   (xdoc::p
    "@('Indic_Conjunct_Break') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version,
     as the three lists of the ranges of the code points
     that have the values other than @('None').
     The file derives it from other properties,
     as [UAX #44] says;
     see @(see indic-conjunct-break-derivation)
     for that derivation, checked in each supported version.
     The three lists have no code point in common, in every version:
     the theorems here check it.")
   (xdoc::p
    "The set of the linkers grows with the versions:
     six in Unicode 16.0.0, for six scripts of India;
     twenty in Unicode 17.0.0;
     twenty-three in Unicode 18.0.0."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum indic-conjunct-break
  :parents (indic-conjunct-break-property)
  :short "Fixtype of the values of the @('Indic_Conjunct_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The four values are @('None'), @('Linker'), @('Consonant')
     and @('Extend'): see @(see indic-conjunct-break-property).
     The type is introduced with @(tsee fty::deftagsum),
     with the constructors @('(indic-conjunct-break-none)'),
     @('(indic-conjunct-break-linker)'),
     @('(indic-conjunct-break-consonant)')
     and @('(indic-conjunct-break-extend)'),
     the recognizer @('indic-conjunct-break-p'),
     the fixer @('indic-conjunct-break-fix'),
     the function @('indic-conjunct-break-kind'),
     which returns the keyword of a value, such as @(':linker'),
     and the macro @('indic-conjunct-break-case')."))
  (:none ())
  (:linker ())
  (:consonant ())
  (:extend ())
  :pred indic-conjunct-break-p)

;;;;;;;;;;;;;;;;;;;;

(define indic-conjunct-break-name ((value indic-conjunct-break-p))
  :returns (name stringp)
  :short "The name of a value of the @('Indic_Conjunct_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database."))
  (indic-conjunct-break-case value
                             :none "None"
                             :linker "Linker"
                             :consonant "Consonant"
                             :extend "Extend")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define indic-conjunct-break-linker-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Linker'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *indic-conjunct-break-linker-v16.0.0*
                :v17.0.0 *indic-conjunct-break-linker-v17.0.0*
                :v18.0.0 *indic-conjunct-break-linker-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define indic-conjunct-break-consonant-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Consonant'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *indic-conjunct-break-consonant-v16.0.0*
                :v17.0.0 *indic-conjunct-break-consonant-v17.0.0*
                :v18.0.0 *indic-conjunct-break-consonant-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree indic-conjunct-break-consonant-tree
  :ranges (indic-conjunct-break-consonant-ranges ver)
  :enable (indic-conjunct-break-consonant-ranges)
  :short "The search tree of the ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Consonant'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define indic-conjunct-break-extend-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Extend'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *indic-conjunct-break-extend-v16.0.0*
                :v17.0.0 *indic-conjunct-break-extend-v17.0.0*
                :v18.0.0 *indic-conjunct-break-extend-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree indic-conjunct-break-extend-tree
  :ranges (indic-conjunct-break-extend-ranges ver)
  :enable (indic-conjunct-break-extend-ranges)
  :short "The search tree of the ranges of the code points
          whose @('Indic_Conjunct_Break') is @('Extend'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-indic-conjunct-break ((cp code-point-p) (ver versionp))
  :returns (value indic-conjunct-break-p)
  :short "The @('Indic_Conjunct_Break') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The value is @('Linker'), @('Consonant') or @('Extend')
     if the code point is in the ranges of that value,
     and @('None') otherwise.
     The three lists of ranges have no code point in common,
     so the order in which they are tried does not matter:
     see @(see indic-conjunct-break-theorems)."))
  (cond ((code-point-in-ranges-p cp (indic-conjunct-break-linker-ranges ver))
         (indic-conjunct-break-linker))
        ((mbe :logic (code-point-in-ranges-p
                      cp (indic-conjunct-break-consonant-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (indic-conjunct-break-consonant-tree ver)))
         (indic-conjunct-break-consonant))
        ((mbe :logic (code-point-in-ranges-p
                      cp (indic-conjunct-break-extend-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (indic-conjunct-break-extend-tree ver)))
         (indic-conjunct-break-extend))
        (t (indic-conjunct-break-none)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection indic-conjunct-break-theorems
  :short "The three lists of ranges of @('Indic_Conjunct_Break')
          have no code point in common,
          and each value is had by the code points of its list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lists have no code point in common
     because their intersections are empty,
     which is proved by evaluation on the tables, for each version."))

  (defrulel linker-and-consonant-ranges-are-disjoint
    (not (consp (ranges-intersection
                 (indic-conjunct-break-linker-ranges ver)
                 (indic-conjunct-break-consonant-ranges ver))))
    :enable (indic-conjunct-break-linker-ranges
             indic-conjunct-break-consonant-ranges))

  (defrulel linker-and-extend-ranges-are-disjoint
    (not (consp (ranges-intersection
                 (indic-conjunct-break-linker-ranges ver)
                 (indic-conjunct-break-extend-ranges ver))))
    :enable (indic-conjunct-break-linker-ranges
             indic-conjunct-break-extend-ranges))

  (defrulel consonant-and-extend-ranges-are-disjoint
    (not (consp (ranges-intersection
                 (indic-conjunct-break-consonant-ranges ver)
                 (indic-conjunct-break-extend-ranges ver))))
    :enable (indic-conjunct-break-consonant-ranges
             indic-conjunct-break-extend-ranges))

  ;; A code point of a list is not in a list
  ;; that has no code point in common with the first one.

  (defrulel not-code-point-in-ranges-p-when-in-disjoint-ranges
    (implies (and (code-point-in-ranges-p cp ranges1)
                  (not (consp (ranges-intersection ranges1 ranges2))))
             (not (code-point-in-ranges-p cp ranges2)))
    :disable code-point-in-ranges-p-of-ranges-intersection
    :use ((:instance code-point-in-ranges-p-of-ranges-intersection)
          (:instance not-code-point-in-ranges-p-when-not-consp
                     (ranges (ranges-intersection ranges1 ranges2)))))

  (defrulel not-code-point-in-ranges-p-when-in-disjoint-ranges-2
    (implies (and (code-point-in-ranges-p cp ranges1)
                  (not (consp (ranges-intersection ranges2 ranges1))))
             (not (code-point-in-ranges-p cp ranges2)))
    :enable not-code-point-in-ranges-p-when-not-consp)

  (defruled indic-conjunct-break-linker-iff
    (equal (equal (code-point-indic-conjunct-break cp ver)
                  (indic-conjunct-break-linker))
           (code-point-in-ranges-p cp (indic-conjunct-break-linker-ranges ver)))
    :enable code-point-indic-conjunct-break)

  (defruled indic-conjunct-break-consonant-iff
    (equal (equal (code-point-indic-conjunct-break cp ver)
                  (indic-conjunct-break-consonant))
           (code-point-in-ranges-p
            cp (indic-conjunct-break-consonant-ranges ver)))
    :enable code-point-indic-conjunct-break)

  (defruled indic-conjunct-break-extend-iff
    (equal (equal (code-point-indic-conjunct-break cp ver)
                  (indic-conjunct-break-extend))
           (code-point-in-ranges-p
            cp (indic-conjunct-break-extend-ranges ver)))
    :enable code-point-indic-conjunct-break)

  (defruled indic-conjunct-break-none-iff
    (equal (equal (code-point-indic-conjunct-break cp ver)
                  (indic-conjunct-break-none))
           (not (or (code-point-in-ranges-p
                     cp (indic-conjunct-break-linker-ranges ver))
                    (code-point-in-ranges-p
                     cp (indic-conjunct-break-consonant-ranges ver))
                    (code-point-in-ranges-p
                     cp (indic-conjunct-break-extend-ranges ver)))))
    :enable code-point-indic-conjunct-break))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define indic-conjunct-break-ranges ((value indic-conjunct-break-p)
                                     (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Indic_Conjunct_Break'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For @('None') they are the code points
     that are in none of the three lists of ranges of the other values."))
  (indic-conjunct-break-case
   value
   :linker (indic-conjunct-break-linker-ranges ver)
   :consonant (indic-conjunct-break-consonant-ranges ver)
   :extend (indic-conjunct-break-extend-ranges ver)
   :none (ranges-complement
          (ranges-union
           (indic-conjunct-break-linker-ranges ver)
           (ranges-union (indic-conjunct-break-consonant-ranges ver)
                         (indic-conjunct-break-extend-ranges ver)))))
  :hooks (:fix)

  ///

  (defruled code-point-in-indic-conjunct-break-ranges
    (equal (code-point-in-ranges-p
            cp (indic-conjunct-break-ranges value ver))
           (equal (code-point-indic-conjunct-break cp ver)
                  (indic-conjunct-break-fix value)))
    :enable (indic-conjunct-break-linker-iff
             indic-conjunct-break-consonant-iff
             indic-conjunct-break-extend-iff
             indic-conjunct-break-none-iff
             indic-conjunct-break-fix-when-linker
             indic-conjunct-break-fix-when-consonant
             indic-conjunct-break-fix-when-extend
             indic-conjunct-break-fix-when-none)
    :disable ((:e indic-conjunct-break-linker)
              (:e indic-conjunct-break-consonant)
              (:e indic-conjunct-break-extend)
              (:e indic-conjunct-break-none))))
