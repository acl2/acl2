; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "indic-positional-category-tables")
(include-book "general-category")
(include-book "logical-order-exception")

(include-book "data/v16.0.0/indic-positional-category")
(include-book "data/v17.0.0/indic-positional-category")
(include-book "data/v18.0.0/indic-positional-category")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ indic-positional-category-property
  :parents (unicode)
  :short "The @('Indic_Positional_Category') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property, @('InPC') for short, tells,
     for a dependent vowel or a similar sign
     of the scripts of India and Southeast Asia
     that the Unicode Character Database assesses as Indic,
     on which side of the consonant it is placed:
     to the right, to the left, above, below,
     or on more than one side.
     Every other code point has the value @('NA') (Not Applicable).
     See @(see indic-positional-category-tables) for its values.
     We take it from the file @('IndicPositionalCategory.txt')
     of the Unicode Character Database, for each supported version.
     That file says that the property supplements
     @('Indic_Syllabic_Category')
     (see @(see indic-syllabic-category-property)),
     and that it does not prescribe how a font places the signs.")
   (xdoc::p
    "The value @('Visual_Order_Left') is for the vowels
     that are displayed to the left of a consonant
     and are stored before it, in the order of the display.
     [Unicode, Section 4.3.1] says that these are the code points
     with the property @('Logical_Order_Exception')
     (see @(see logical-order-exception)).
     This is checked in each supported version,
     with the general categories of the code points
     whose value is not @('NA'):
     see @(see indic-positional-category-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define indic-positional-category-runs ((ver versionp))
  :returns (runs indic-positional-category-run-listp)
  :short "The @('Indic_Positional_Category') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *indic-positional-category-v16.0.0*
                :v17.0.0 *indic-positional-category-v17.0.0*
                :v18.0.0 *indic-positional-category-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule indic-positional-category-runs-cover-all-code-points
    (indic-positional-category-run-list-covers-p
     0 #x10FFFF (indic-positional-category-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree indic-positional-category-tree
  :runs (indic-positional-category-runs ver)
  :runs-name indic-positional-category
  :enable (indic-positional-category-runs)
  :short "The search tree of the runs of @('Indic_Positional_Category'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-indic-positional-category ((cp code-point-p)
                                              (ver versionp))
  :returns (value indic-positional-category-p)
  :short "The @('Indic_Positional_Category') of a code point,
          in a version of Unicode."
  (mbe :logic (indic-positional-category-run-list-lookup
               cp (indic-positional-category-runs ver))
       :exec (indic-positional-category-range-tree-lookup
              cp (indic-positional-category-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define indic-positional-category-ranges ((value indic-positional-category-p)
                                          (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Indic_Positional_Category'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (indic-positional-category-run-list-ranges
   value (indic-positional-category-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-indic-positional-category-ranges
    (equal (code-point-in-ranges-p
            cp (indic-positional-category-ranges value ver))
           (equal (code-point-indic-positional-category cp ver)
                  (indic-positional-category-fix value)))
    :enable (code-point-indic-positional-category
             code-point-in-indic-positional-category-run-list-ranges))

  (defruled equal-of-code-point-indic-positional-category
    (equal (equal (code-point-indic-positional-category cp ver) value)
           (and (indic-positional-category-p value)
                (code-point-in-ranges-p
                 cp (indic-positional-category-ranges value ver))))
    :enable code-point-in-indic-positional-category-ranges
    :disable indic-positional-category-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection indic-positional-category-theorems
  :short "Theorems about @('Indic_Positional_Category')
          that hold in every supported version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that the code points whose value
     is @('Visual_Order_Left') are those with the property
     @('Logical_Order_Exception'),
     as [Unicode, Section 4.3.1] says.
     The second theorem is the same for one code point.")
   (xdoc::p
    "The third theorem is about the code points
     whose value is not @('NA'):
     the @('General_Category') of each is
     @('Mn') (Nonspacing_Mark), @('Mc') (Spacing_Mark),
     @('Lo') (Other_Letter) or @('Lm') (Modifier_Letter).
     Most are combining marks;
     the file @('IndicPositionalCategory.txt') says that the letters
     are signs that are displayed as marks on another letter.
     The fourth theorem is the same for one code point.")
   (xdoc::p
    "These are proved by evaluation on the tables, for each version:
     so adding a version checks them for that version."))

  (defruled indic-positional-category-ranges-of-visual-order-left
    (equal (indic-positional-category-ranges
            (indic-positional-category-visual-order-left) ver)
           (logical-order-exception-ranges ver))
    :enable (indic-positional-category-ranges
             indic-positional-category-runs
             logical-order-exception-ranges))

  (defrulel indic-positional-category-kind-is-visual-order-left
    (implies (indic-positional-category-p value)
             (equal (equal (indic-positional-category-kind value)
                           :visual-order-left)
                    (equal value
                           (indic-positional-category-visual-order-left))))
    :enable equal-of-indic-positional-category-visual-order-left
    :disable ((:e indic-positional-category-visual-order-left)))

  (defruled logical-order-exception-p-in-terms-of-indic-positional-category
    (equal (logical-order-exception-p cp ver)
           (equal (indic-positional-category-kind
                   (code-point-indic-positional-category cp ver))
                  :visual-order-left))
    :enable (equal-of-code-point-indic-positional-category
             indic-positional-category-ranges-of-visual-order-left
             logical-order-exception-p)
    :disable ((:e indic-positional-category-visual-order-left)))

  (defruled indic-positional-category-ranges-within-marks-and-letters
    (ranges-within-ranges-p
     (ranges-complement
      (indic-positional-category-ranges (indic-positional-category-na) ver))
     (ranges-union
      (ranges-union
       (general-category-ranges (general-category-nonspacing-mark) ver)
       (general-category-ranges (general-category-spacing-mark) ver))
      (ranges-union
       (general-category-ranges (general-category-other-letter) ver)
       (general-category-ranges (general-category-modifier-letter) ver))))
    :enable (indic-positional-category-ranges
             indic-positional-category-runs
             general-category-ranges
             general-category-runs))

  (defrulel indic-positional-category-kind-is-na
    (implies (indic-positional-category-p value)
             (equal (equal (indic-positional-category-kind value) :na)
                    (equal value (indic-positional-category-na))))
    :enable equal-of-indic-positional-category-na
    :disable ((:e indic-positional-category-na)))

  (defruled general-category-when-indic-positional-category
    (implies (not (equal (indic-positional-category-kind
                          (code-point-indic-positional-category cp ver))
                         :na))
             (member-equal (general-category-kind
                            (code-point-general-category cp ver))
                           '(:nonspacing-mark
                             :spacing-mark
                             :other-letter
                             :modifier-letter)))
    :enable (equal-of-code-point-indic-positional-category
             code-point-in-general-category-ranges
             member-equal)
    :disable ((:e indic-positional-category-na))
    :use ((:instance indic-positional-category-ranges-within-marks-and-letters)
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (ranges-complement
                  (indic-positional-category-ranges
                   (indic-positional-category-na) ver)))
           (sups (ranges-union
                  (ranges-union
                   (general-category-ranges
                    (general-category-nonspacing-mark) ver)
                   (general-category-ranges
                    (general-category-spacing-mark) ver))
                  (ranges-union
                   (general-category-ranges
                    (general-category-other-letter) ver)
                   (general-category-ranges
                    (general-category-modifier-letter) ver))))))))
