; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "hangul-syllable-type-tables")
(include-book "grapheme-cluster-break")

(include-book "data/v16.0.0/hangul-syllable-type")
(include-book "data/v17.0.0/hangul-syllable-type")
(include-book "data/v18.0.0/hangul-syllable-type")

(local (include-book "std/lists/top" :dir :system)) ; for DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ hangul-syllable-type-property
  :parents (unicode)
  :short "The @('Hangul_Syllable_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property tells whether a code point is
     a leading consonant (@('L')), a vowel (@('V'))
     or a trailing consonant (@('T')) of the Hangul syllables,
     as a conjoining jamo,
     or a precomposed Hangul syllable
     without (@('LV')) or with (@('LVT')) a trailing consonant;
     every other code point has the value @('NA'), for not applicable.
     See @(see hangul-syllable-type-tables) for its values.
     We take it from the file @('HangulSyllableType.txt')
     of the Unicode Character Database, for each supported version.")
   (xdoc::p
    "[UAX #29, Table 2] describes the values
     @('L'), @('V'), @('T'), @('LV') and @('LVT')
     of @('Grapheme_Cluster_Break')
     (see @(see grapheme-cluster-break-property))
     by this property:
     each is the code points with the same value of @('Hangul_Syllable_Type'),
     except that @('V') also has
     U+16D63 KIRAT RAI VOWEL SIGN AA
     and U+16D67 KIRAT RAI VOWEL SIGN E to U+16D6A KIRAT RAI VOWEL SIGN AU.
     This is checked in each supported version:
     see @(see hangul-syllable-type-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-type-runs ((ver versionp))
  :returns (runs hangul-syllable-type-run-listp)
  :short "The @('Hangul_Syllable_Type') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *hangul-syllable-type-v16.0.0*
                :v17.0.0 *hangul-syllable-type-v17.0.0*
                :v18.0.0 *hangul-syllable-type-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule hangul-syllable-type-runs-cover-all-code-points
    (hangul-syllable-type-run-list-covers-p
     0 #x10FFFF (hangul-syllable-type-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree hangul-syllable-type-tree
  :runs (hangul-syllable-type-runs ver)
  :runs-name hangul-syllable-type
  :enable (hangul-syllable-type-runs)
  :short "The search tree of the runs of @('Hangul_Syllable_Type'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-hangul-syllable-type ((cp code-point-p) (ver versionp))
  :returns (value hangul-syllable-type-p)
  :short "The @('Hangul_Syllable_Type') of a code point,
          in a version of Unicode."
  (mbe :logic (hangul-syllable-type-run-list-lookup
               cp (hangul-syllable-type-runs ver))
       :exec (hangul-syllable-type-range-tree-lookup
              cp (hangul-syllable-type-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-type-ranges ((value hangul-syllable-type-p)
                                     (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Hangul_Syllable_Type'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (hangul-syllable-type-run-list-ranges value
                                        (hangul-syllable-type-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-hangul-syllable-type-ranges
    (equal (code-point-in-ranges-p cp (hangul-syllable-type-ranges value
                                                                   ver))
           (equal (code-point-hangul-syllable-type cp ver)
                  (hangul-syllable-type-fix value)))
    :enable (code-point-hangul-syllable-type
             code-point-in-hangul-syllable-type-run-list-ranges))

  (defruled equal-of-code-point-hangul-syllable-type
    (equal (equal (code-point-hangul-syllable-type cp ver) value)
           (and (hangul-syllable-type-p value)
                (code-point-in-ranges-p
                 cp (hangul-syllable-type-ranges value ver))))
    :enable code-point-in-hangul-syllable-type-ranges
    :disable hangul-syllable-type-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hangul-syllable-type-theorems
  :short "The values @('L'), @('V'), @('T'), @('LV') and @('LVT')
          of @('Grapheme_Cluster_Break')
          checked against the descriptions of [UAX #29, Table 2],
          which use @('Hangul_Syllable_Type')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each theorem about the ranges of a value
     is proved by evaluation on the tables, for each version:
     the ranges of the value of @('Grapheme_Cluster_Break')
     are equal to the ranges
     computed from the description with the operations
     of @(see range-operations).
     The theorem that gives @('Hangul_Syllable_Type')
     from @('Grapheme_Cluster_Break')
     is proved by checking every code point, for each version."))

  (defrule grapheme-cluster-break-ranges-of-l
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-l) ver)
           (hangul-syllable-type-ranges (hangul-syllable-type-l) ver))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             hangul-syllable-type-ranges
             hangul-syllable-type-runs))

  (defrule grapheme-cluster-break-ranges-of-v
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-v) ver)
           (ranges-union
            (hangul-syllable-type-ranges (hangul-syllable-type-v) ver)
            (list (range #x16D63 #x16D63)
                  (range #x16D67 #x16D6A))))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             hangul-syllable-type-ranges
             hangul-syllable-type-runs))

  (defrule grapheme-cluster-break-ranges-of-t
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-t) ver)
           (hangul-syllable-type-ranges (hangul-syllable-type-t) ver))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             hangul-syllable-type-ranges
             hangul-syllable-type-runs))

  (defrule grapheme-cluster-break-ranges-of-lv
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-lv) ver)
           (hangul-syllable-type-ranges (hangul-syllable-type-lv) ver))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             hangul-syllable-type-ranges
             hangul-syllable-type-runs))

  (defrule grapheme-cluster-break-ranges-of-lvt
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-lvt) ver)
           (hangul-syllable-type-ranges (hangul-syllable-type-lvt) ver))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             hangul-syllable-type-ranges
             hangul-syllable-type-runs))

  ;; Every code point, checked.

  (local
   (define hangul-type-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (code-point-hangul-syllable-type cp ver)
            (hangul-syllable-type-of-break cp ver))
     :hooks nil
     :prepwork
     ((define hangul-syllable-type-of-break ((cp code-point-p)
                                             (ver versionp))
        :returns (value hangul-syllable-type-p)
        (b* ((gcb (code-point-grapheme-cluster-break cp ver)))
          (grapheme-cluster-break-case
           gcb
           :l (hangul-syllable-type-l)
           :v (if (member (code-point-fix cp)
                          '(#x16D63 #x16D67 #x16D68 #x16D69 #x16D6A))
                  (hangul-syllable-type-na)
                (hangul-syllable-type-v))
           :t (hangul-syllable-type-t)
           :lv (hangul-syllable-type-lv)
           :lvt (hangul-syllable-type-lvt)
           :otherwise (hangul-syllable-type-na)))
        :hooks nil))))

  (local
   (std::deflist hangul-type-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (hangul-type-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full list.

  (defrulel hangul-type-ok-listp-of-all-code-points
    (hangul-type-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable hangul-type-ok-listp-of-cons)

  (defrulel hangul-type-ok-of-code-point
    (hangul-type-ok (code-point-fix cp) (version-fix ver))
    :disable hangul-type-ok-when-member-equal-of-hangul-type-ok-listp
    :use (hangul-type-ok-listp-of-all-code-points
          (:instance hangul-type-ok-when-member-equal-of-hangul-type-ok-listp
                     (acl2::a (code-point-fix cp))
                     (x (all-code-points))
                     (ver (version-fix ver)))))

  (defruled code-point-hangul-syllable-type-in-terms-of-break
    (equal (code-point-hangul-syllable-type cp ver)
           (b* ((gcb (code-point-grapheme-cluster-break cp ver)))
             (grapheme-cluster-break-case
              gcb
              :l (hangul-syllable-type-l)
              :v (if (member (code-point-fix cp)
                             '(#x16D63 #x16D67 #x16D68 #x16D69 #x16D6A))
                     (hangul-syllable-type-na)
                   (hangul-syllable-type-v))
              :t (hangul-syllable-type-t)
              :lv (hangul-syllable-type-lv)
              :lvt (hangul-syllable-type-lvt)
              :otherwise (hangul-syllable-type-na))))
    :enable (hangul-type-ok hangul-syllable-type-of-break)
    :disable hangul-type-ok-of-code-point
    :use hangul-type-ok-of-code-point))
