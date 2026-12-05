; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "grapheme-cluster-break-tables")
(include-book "range-trees")
(include-book "range-operations")
(include-book "grapheme-extend")
(include-book "emoji")
(include-book "general-category")
(include-book "default-ignorable")
(include-book "prepended-concatenation-marks")
(include-book "hangul")

(include-book "data/v16.0.0/grapheme-break-property")
(include-book "data/v17.0.0/grapheme-break-property")
(include-book "data/v18.0.0/grapheme-break-property")

(local (include-book "std/lists/top" :dir :system)) ; for DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-cluster-break-property
  :parents (unicode)
  :short "The @('Grapheme_Cluster_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property gives every code point
     one of the values of [UAX #29, Table 2]:
     see @(tsee grapheme-cluster-break) for the values.
     The rules for the boundaries of grapheme clusters
     are stated with these values (see @(see grapheme-cluster-boundaries)).")
   (xdoc::p
    "We take the property from the file
     @('auxiliary/GraphemeBreakProperty.txt')
     of the Unicode Character Database, for each supported version.
     The values in that file are the normative ones;
     [UAX #29, Table 2] describes each value with other properties,
     and calls its lists of characters illustrative.
     The theorems in @(see grapheme-cluster-break-theorems)
     check these descriptions against the file,
     for the values whose descriptions use properties of this library:")
   (xdoc::ul
    (xdoc::li "@('CR'), @('LF') and @('ZWJ') are one code point each,
               and @('Regional_Indicator') is
               the @('Regional_Indicator') property.")
    (xdoc::li "@('Extend') is
               @('Grapheme_Extend') or @('Emoji_Modifier'),
               as Table 2 says.")
    (xdoc::li "@('SpacingMark') is as Table 2 says:
               the spacing marks that are not @('Extend'),
               apart from the exceptions it lists,
               and two letters of Thai and Lao.")
    (xdoc::li "@('Control') is as Table 2 says,
               except that the code points with @('Grapheme_Extend')
               are not @('Control').
               Table 2 says that the format characters are @('Control'),
               with a few exceptions;
               the tag characters U+E0020 to U+E007F are format characters
               that are not among the exceptions,
               but they have @('Grapheme_Extend'),
               so they are also in the description of @('Extend').
               The file gives them @('Extend').")
    (xdoc::li "@('LV') and @('LVT') are the precomposed Hangul syllables
               without and with a trailing consonant,
               as given by the arithmetic of the Hangul syllables
               (see @(see hangul))."))
   (xdoc::p
    "The descriptions of @('Prepend'), @('L'), @('V') and @('T')
     use @('Indic_Syllabic_Category') and @('Hangul_Syllable_Type'),
     whose books include this one;
     they are checked in @(see indic-syllabic-category-theorems)
     and @(see hangul-syllable-type-theorems),
     with @('LV') and @('LVT') again."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-cluster-break-runs ((ver versionp))
  :returns (runs grapheme-cluster-break-run-listp)
  :short "The @('Grapheme_Cluster_Break') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *grapheme-cluster-break-v16.0.0*
                :v17.0.0 *grapheme-cluster-break-v17.0.0*
                :v18.0.0 *grapheme-cluster-break-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule grapheme-cluster-break-runs-cover-all-code-points
    (grapheme-cluster-break-run-list-covers-p
     0 #x10FFFF (grapheme-cluster-break-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree grapheme-cluster-break-tree
  :runs (grapheme-cluster-break-runs ver)
  :runs-name grapheme-cluster-break
  :enable (grapheme-cluster-break-runs)
  :short "The search tree of the runs of @('Grapheme_Cluster_Break'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-grapheme-cluster-break ((cp code-point-p) (ver versionp))
  :returns (value grapheme-cluster-break-p)
  :short "The @('Grapheme_Cluster_Break') of a code point,
          in a version of Unicode."
  (mbe :logic (grapheme-cluster-break-run-list-lookup
               cp (grapheme-cluster-break-runs ver))
       :exec (grapheme-cluster-break-range-tree-lookup
              cp (grapheme-cluster-break-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-cluster-break-ranges ((value grapheme-cluster-break-p)
                                       (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Grapheme_Cluster_Break'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (grapheme-cluster-break-run-list-ranges value
                                          (grapheme-cluster-break-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-grapheme-cluster-break-ranges
    (equal (code-point-in-ranges-p cp (grapheme-cluster-break-ranges value
                                                                     ver))
           (equal (code-point-grapheme-cluster-break cp ver)
                  (grapheme-cluster-break-fix value)))
    :enable (code-point-grapheme-cluster-break
             code-point-in-grapheme-cluster-break-run-list-ranges))

  (defruled equal-of-code-point-grapheme-cluster-break
    (equal (equal (code-point-grapheme-cluster-break cp ver) value)
           (and (grapheme-cluster-break-p value)
                (code-point-in-ranges-p
                 cp (grapheme-cluster-break-ranges value ver))))
    :enable code-point-in-grapheme-cluster-break-ranges
    :disable grapheme-cluster-break-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-cluster-break-theorems
  :short "The values of @('Grapheme_Cluster_Break')
          checked against the descriptions of [UAX #29, Table 2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see grapheme-cluster-break-property) for what is checked.
     Each theorem about the ranges of a value
     is proved by evaluation on the tables, for each version:
     the ranges of the value are equal to the ranges
     computed from the description with the operations
     of @(see range-operations),
     which are in normal form, like the ranges of a value.
     The theorem about the Hangul syllables
     is proved by checking every code point, for each version."))

  (defrule grapheme-cluster-break-ranges-of-cr
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-cr) ver)
           (list (range #x000D #x000D)))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs))

  (defrule grapheme-cluster-break-ranges-of-lf
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-lf) ver)
           (list (range #x000A #x000A)))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs))

  (defrule grapheme-cluster-break-ranges-of-zwj
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-zwj) ver)
           (list (range #x200D #x200D)))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs))

  (defrule grapheme-cluster-break-ranges-of-regional-indicator
    (equal (grapheme-cluster-break-ranges
            (grapheme-cluster-break-regional-indicator) ver)
           (regional-indicator-ranges ver))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             regional-indicator-ranges))

  (defrule grapheme-cluster-break-ranges-of-extend
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-extend) ver)
           (ranges-union (grapheme-extend-ranges ver)
                         (emoji-modifier-ranges ver)))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             grapheme-extend-ranges
             emoji-modifier-ranges))

  (defruled grapheme-cluster-break-extend-iff
    (equal (equal (code-point-grapheme-cluster-break cp ver)
                  (grapheme-cluster-break-extend))
           (or (grapheme-extend-p cp ver)
               (emoji-modifier-p cp ver)))
    :enable (equal-of-code-point-grapheme-cluster-break
             grapheme-extend-p
             emoji-modifier-p)
    :disable ((:e grapheme-cluster-break-extend)))

  (defconst *spacing-mark-exceptions*
    ;; The spacing marks that [UAX #29, Table 2] excludes from SpacingMark.
    (list (range #x102B #x102C)
          (range #x1038 #x1038)
          (range #x1062 #x1064)
          (range #x1067 #x106D)
          (range #x1083 #x1083)
          (range #x1087 #x108C)
          (range #x108F #x108F)
          (range #x109A #x109C)
          (range #x1A61 #x1A61)
          (range #x1A63 #x1A64)
          (range #xAA7B #xAA7B)
          (range #xAA7D #xAA7D)
          (range #x11720 #x11721)))

  (defrule grapheme-cluster-break-ranges-of-spacing-mark
    (equal (grapheme-cluster-break-ranges
            (grapheme-cluster-break-spacing-mark) ver)
           (ranges-union
            (ranges-difference
             (ranges-difference
              (general-category-ranges (general-category-spacing-mark) ver)
              (grapheme-cluster-break-ranges (grapheme-cluster-break-extend)
                                             ver))
             *spacing-mark-exceptions*)
            (list (range #x0E33 #x0E33)
                  (range #x0EB3 #x0EB3))))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             general-category-ranges
             general-category-runs))

  (defrule grapheme-cluster-break-ranges-of-control
    (equal (grapheme-cluster-break-ranges (grapheme-cluster-break-control)
                                          ver)
           (ranges-difference
            (ranges-difference
             (ranges-difference
              (ranges-union
               (ranges-union
                (ranges-union
                 (general-category-ranges
                  (general-category-line-separator) ver)
                 (general-category-ranges
                  (general-category-paragraph-separator) ver))
                (ranges-union
                 (general-category-ranges (general-category-control) ver)
                 (general-category-ranges (general-category-format) ver)))
               (ranges-intersection
                (general-category-ranges (general-category-unassigned) ver)
                (default-ignorable-ranges ver)))
              (list (range #x000A #x000A)
                    (range #x000D #x000D)
                    (range #x200C #x200D)))
             (prepended-concatenation-mark-ranges ver))
            (grapheme-extend-ranges ver)))
    :enable (grapheme-cluster-break-ranges
             grapheme-cluster-break-runs
             general-category-ranges
             general-category-runs
             default-ignorable-ranges
             prepended-concatenation-mark-ranges
             grapheme-extend-ranges))

  ;; The Hangul syllables, checked on every code point.

  (local
   (define hangul-break-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((value (code-point-grapheme-cluster-break cp ver)))
       (if (hangul-syllable-p cp)
           (equal value (if (hangul-lv-syllable-p cp)
                            (grapheme-cluster-break-lv)
                          (grapheme-cluster-break-lvt)))
         (not (member-eq (grapheme-cluster-break-kind value)
                         '(:lv :lvt)))))
     :hooks nil))

  (local
   (std::deflist hangul-break-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (hangul-break-ok x ver)))

  (local (comp t))

  (defrulel hangul-break-ok-listp-of-all-code-points
    (hangul-break-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable hangul-break-ok-listp-of-cons)

  (defrulel hangul-break-ok-of-code-point
    (hangul-break-ok (code-point-fix cp) (version-fix ver))
    :disable hangul-break-ok-when-member-equal-of-hangul-break-ok-listp
    :use (hangul-break-ok-listp-of-all-code-points
          (:instance hangul-break-ok-when-member-equal-of-hangul-break-ok-listp
                     (acl2::a (code-point-fix cp))
                     (x (all-code-points))
                     (ver (version-fix ver)))))

  (defrule code-point-grapheme-cluster-break-when-hangul-syllable-p
    (implies (hangul-syllable-p cp)
             (equal (code-point-grapheme-cluster-break cp ver)
                    (if (hangul-lv-syllable-p cp)
                        (grapheme-cluster-break-lv)
                      (grapheme-cluster-break-lvt))))
    :enable hangul-break-ok
    :disable hangul-break-ok-of-code-point
    :use hangul-break-ok-of-code-point)

  (defrule hangul-syllable-p-when-grapheme-cluster-break-lv-or-lvt
    (implies (member-eq (grapheme-cluster-break-kind
                         (code-point-grapheme-cluster-break cp ver))
                        '(:lv :lvt))
             (hangul-syllable-p (code-point-fix cp)))
    :enable hangul-break-ok
    :disable hangul-break-ok-of-code-point
    :use hangul-break-ok-of-code-point))
