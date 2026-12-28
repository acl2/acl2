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

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ punctuation-properties
  :parents (unicode)
  :short "The @('Dash'), @('Hyphen'), @('Quotation_Mark'),
          @('Terminal_Punctuation') and @('Sentence_Terminal') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "These five binary properties say what a punctuation character is for
     [UAX #44, Section 5.1, Table 9]:")
   (xdoc::ul
    (xdoc::li
     "@('Dash') has the characters that the Unicode Standard
      calls dashes, with their compatibility equivalents,
      such as U+2013 EN DASH and U+2212 MINUS SIGN.")
    (xdoc::li
     "@('Hyphen') has the dashes that mark connections
      between pieces of words, and the Katakana middle dot.
      Three of its eleven code points do not have @('Dash'):
      U+00AD SOFT HYPHEN, U+30FB KATAKANA MIDDLE DOT
      and U+FF65 HALFWIDTH KATAKANA MIDDLE DOT.
      The property is deprecated,
      and it is stabilized: its values no longer change
      [UAX #44, Sections 2.3.3 and 2.3.4].")
    (xdoc::li
     "@('Quotation_Mark') has the punctuation characters
      that are used as quotation marks.")
    (xdoc::li
     "@('Terminal_Punctuation') has the punctuation characters
      that generally mark the end of a textual unit,
      such as the comma, the colon and the full stop.")
    (xdoc::li
     "@('Sentence_Terminal') has those that generally mark
      the end of a sentence, such as the full stop and the question mark.
      The sentence boundaries of [UAX #29] use it:
      see @(see sentence-boundaries)."))
   (xdoc::p
    "We take the properties from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.
     The theorems in @(see punctuation-property-theorems)
     relate them to each other and to the @('General_Category'),
     and those in @(see punctuation-properties-across-versions)
     say what stays the same from a version to a later one."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define dash-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Dash') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *dash-v16.0.0*
                :v17.0.0 *dash-v17.0.0*
                :v18.0.0 *dash-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define dash-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Dash') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (dash-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define hyphen-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Hyphen') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *hyphen-v16.0.0*
                :v17.0.0 *hyphen-v17.0.0*
                :v18.0.0 *hyphen-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled hyphen-ranges-alt-def
    (equal (hyphen-ranges ver)
           (list (range #x002D #x002D) ; HYPHEN-MINUS
                 (range #x00AD #x00AD) ; SOFT HYPHEN
                 (range #x058A #x058A) ; ARMENIAN HYPHEN
                 (range #x1806 #x1806) ; MONGOLIAN TODO SOFT HYPHEN
                 (range #x2010 #x2011) ; HYPHEN, NON-BREAKING HYPHEN
                 (range #x2E17 #x2E17) ; DOUBLE OBLIQUE HYPHEN
                 (range #x30FB #x30FB) ; KATAKANA MIDDLE DOT
                 (range #xFE63 #xFE63) ; SMALL HYPHEN-MINUS
                 (range #xFF0D #xFF0D) ; FULLWIDTH HYPHEN-MINUS
                 (range #xFF65 #xFF65))))) ; HALFWIDTH KATAKANA MIDDLE DOT

;;;;;;;;;;;;;;;;;;;;

(define hyphen-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Hyphen') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (hyphen-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quotation-mark-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Quotation_Mark') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *quotation-mark-v16.0.0*
                :v17.0.0 *quotation-mark-v17.0.0*
                :v18.0.0 *quotation-mark-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define quotation-mark-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Quotation_Mark') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (quotation-mark-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define terminal-punctuation-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Terminal_Punctuation') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *terminal-punctuation-v16.0.0*
                :v17.0.0 *terminal-punctuation-v17.0.0*
                :v18.0.0 *terminal-punctuation-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree terminal-punctuation-tree
  :ranges (terminal-punctuation-ranges ver)
  :enable (terminal-punctuation-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Terminal_Punctuation') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define terminal-punctuation-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Terminal_Punctuation') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (terminal-punctuation-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (terminal-punctuation-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentence-terminal-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Sentence_Terminal') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *sentence-terminal-v16.0.0*
                :v17.0.0 *sentence-terminal-v17.0.0*
                :v18.0.0 *sentence-terminal-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree sentence-terminal-tree
  :ranges (sentence-terminal-ranges ver)
  :enable (sentence-terminal-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Sentence_Terminal') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define sentence-terminal-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Sentence_Terminal') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (sentence-terminal-ranges ver))
       :exec (code-point-in-range-tree-p cp (sentence-terminal-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection punctuation-property-theorems
  :short "Theorems that relate the five punctuation properties
          to each other and to the @('General_Category')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character that has @('Sentence_Terminal')
     has @('Terminal_Punctuation').
     A character that has @('Hyphen') has @('Dash'),
     unless it is U+00AD SOFT HYPHEN,
     U+30FB KATAKANA MIDDLE DOT
     or U+FF65 HALFWIDTH KATAKANA MIDDLE DOT.")
   (xdoc::p
    "The @('General_Category') of a character
     that has @('Terminal_Punctuation'), and so of one
     that has @('Sentence_Terminal'), is @('Po') (@('Other_Punctuation')).
     That of a character that has @('Quotation_Mark')
     is one of the values for punctuation.
     That of a character that has @('Dash')
     is @('Pd') (@('Dash_Punctuation')) or @('Sm') (@('Math_Symbol')),
     as [UAX #44, Section 5.1, Table 9] says,
     unless the character is U+2053 SWUNG DASH, for which it is @('Po').")
   (xdoc::p
    "The Unicode Standard does not promise these facts.
     Each is proved by evaluation on the tables, for each version:
     the ranges of a property are within other ranges.
     The theorems about the @('General_Category')
     are disabled by default, or are not rules."))

  (defrulel sentence-terminal-ranges-within-terminal-punctuation-ranges
    (ranges-within-ranges-p (sentence-terminal-ranges ver)
                            (terminal-punctuation-ranges ver))
    :enable (sentence-terminal-ranges
             terminal-punctuation-ranges))

  (defrule terminal-punctuation-p-when-sentence-terminal-p
    (implies (sentence-terminal-p cp ver)
             (terminal-punctuation-p cp ver))
    :enable (sentence-terminal-p
             terminal-punctuation-p
             code-point-in-ranges-p-when-ranges-within-ranges-p))

  (defrulel hyphen-ranges-within-dash-ranges-and-three-code-points
    (ranges-within-ranges-p
     (hyphen-ranges ver)
     (ranges-union (dash-ranges ver)
                   (list (range #x00AD #x00AD)
                         (range #x30FB #x30FB)
                         (range #xFF65 #xFF65))))
    :rule-classes nil
    :enable (hyphen-ranges
             dash-ranges))

  (defruled dash-p-when-hyphen-p
    (implies (and (hyphen-p cp ver)
                  (not (member-equal (code-point-fix cp)
                                     '(#x00AD #x30FB #xFF65))))
             (dash-p cp ver))
    :enable (hyphen-p
             dash-p
             code-point-in-range-p)
    :disable code-point-in-ranges-p-when-ranges-within-ranges-p
    :use (hyphen-ranges-within-dash-ranges-and-three-code-points
          (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                     (subs (hyphen-ranges ver))
                     (sups (ranges-union (dash-ranges ver)
                                         (list (range #x00AD #x00AD)
                                               (range #x30FB #x30FB)
                                               (range #xFF65 #xFF65)))))))

  ;; The General_Category.

  (defrulel terminal-punctuation-ranges-within-other-punctuation-ranges
    (ranges-within-ranges-p
     (terminal-punctuation-ranges ver)
     (general-category-ranges (general-category-other-punctuation) ver))
    :enable (terminal-punctuation-ranges
             general-category-ranges
             general-category-runs))

  (defruled code-point-general-category-when-terminal-punctuation-p
    (implies (terminal-punctuation-p cp ver)
             (equal (code-point-general-category cp ver)
                    (general-category-other-punctuation)))
    :enable (terminal-punctuation-p
             equal-of-code-point-general-category
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-other-punctuation)))

  (defruled code-point-general-category-when-sentence-terminal-p
    (implies (sentence-terminal-p cp ver)
             (equal (code-point-general-category cp ver)
                    (general-category-other-punctuation)))
    :enable code-point-general-category-when-terminal-punctuation-p
    :disable ((:e general-category-other-punctuation)))

  (defrulel quotation-mark-ranges-within-punctuation-ranges
    (ranges-within-ranges-p
     (quotation-mark-ranges ver)
     (ranges-union
      (general-category-ranges (general-category-open-punctuation) ver)
      (ranges-union
       (general-category-ranges (general-category-close-punctuation) ver)
       (ranges-union
        (general-category-ranges (general-category-initial-punctuation) ver)
        (ranges-union
         (general-category-ranges (general-category-final-punctuation) ver)
         (general-category-ranges (general-category-other-punctuation)
                                  ver))))))
    :enable (quotation-mark-ranges
             general-category-ranges
             general-category-runs))

  (defruled general-category-punctuation-p-when-quotation-mark-p
    (implies (quotation-mark-p cp ver)
             (general-category-punctuation-p
              (code-point-general-category cp ver)))
    :enable (quotation-mark-p
             general-category-punctuation-p
             code-point-in-general-category-ranges)
    :disable (code-point-in-ranges-p-when-ranges-within-ranges-p
              (:e general-category-open-punctuation)
              (:e general-category-close-punctuation)
              (:e general-category-initial-punctuation)
              (:e general-category-final-punctuation)
              (:e general-category-other-punctuation))
    :use (:instance
          code-point-in-ranges-p-when-ranges-within-ranges-p
          (subs (quotation-mark-ranges ver))
          (sups
           (ranges-union
            (general-category-ranges (general-category-open-punctuation) ver)
            (ranges-union
             (general-category-ranges (general-category-close-punctuation)
                                      ver)
             (ranges-union
              (general-category-ranges (general-category-initial-punctuation)
                                       ver)
              (ranges-union
               (general-category-ranges (general-category-final-punctuation)
                                        ver)
               (general-category-ranges (general-category-other-punctuation)
                                        ver))))))))

  (defrulel dash-ranges-within-dash-punctuation-and-math-symbol-ranges
    (ranges-within-ranges-p
     (dash-ranges ver)
     (ranges-union
      (general-category-ranges (general-category-dash-punctuation) ver)
      (ranges-union
       (general-category-ranges (general-category-math-symbol) ver)
       (list (range #x2053 #x2053)))))
    :rule-classes nil
    :enable (dash-ranges
             general-category-ranges
             general-category-runs))

  (defrule code-point-general-category-when-dash-p
    (implies (and (dash-p cp ver)
                  (not (equal (code-point-fix cp) #x2053)))
             (or (equal (code-point-general-category cp ver)
                        (general-category-dash-punctuation))
                 (equal (code-point-general-category cp ver)
                        (general-category-math-symbol))))
    :rule-classes nil
    :enable (dash-p
             code-point-in-general-category-ranges
             code-point-in-range-p)
    :disable (code-point-in-ranges-p-when-ranges-within-ranges-p
              (:e general-category-dash-punctuation)
              (:e general-category-math-symbol))
    :use (dash-ranges-within-dash-punctuation-and-math-symbol-ranges
          (:instance
           code-point-in-ranges-p-when-ranges-within-ranges-p
           (subs (dash-ranges ver))
           (sups
            (ranges-union
             (general-category-ranges (general-category-dash-punctuation)
                                      ver)
             (ranges-union
              (general-category-ranges (general-category-math-symbol) ver)
              (list (range #x2053 #x2053))))))))

  (defrule code-point-general-category-of-swung-dash
    (and (dash-p #x2053 ver)
         (equal (code-point-general-category #x2053 ver)
                (general-category-other-punctuation)))
    :rule-classes nil
    :enable (dash-p
             dash-ranges
             equal-of-code-point-general-category
             general-category-ranges
             general-category-runs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection punctuation-properties-across-versions
  :short "The five punctuation properties
          from a version of Unicode to a later one."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Hyphen') is a stabilized property
     [UAX #44, Section 2.3.4],
     and it is the same in all the supported versions.
     So are @('Dash') and @('Quotation_Mark'),
     which the Unicode Standard does not promise.")
   (xdoc::p
    "A code point that is assigned in a version
     has @('Terminal_Punctuation') in a later version
     exactly when it has it in that version,
     and the same holds for @('Sentence_Terminal'):
     the code points that gain one of the two properties
     are code points that the earlier version does not assign.
     The Unicode Standard does not promise this either.
     The two theorems are disabled by default:
     they have a version in their hypotheses
     that is not in their left sides.")
   (xdoc::p
    "All these theorems are about the supported versions,
     and are checked again when a version is added."))

  (defrule hyphen-ranges-same-in-all-versions
    (equal (hyphen-ranges ver1)
           (hyphen-ranges ver2))
    :rule-classes nil
    :enable hyphen-ranges-alt-def
    :disable hyphen-ranges)

  (defrule dash-ranges-same-in-all-versions
    (equal (dash-ranges ver1)
           (dash-ranges ver2))
    :rule-classes nil
    :enable dash-ranges)

  (defrule quotation-mark-ranges-same-in-all-versions
    (equal (quotation-mark-ranges ver1)
           (quotation-mark-ranges ver2))
    :rule-classes nil
    :enable quotation-mark-ranges)

  ;; Terminal_Punctuation.

  (defrulel terminal-punctuation-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (terminal-punctuation-ranges ver1)
                                     (terminal-punctuation-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             terminal-punctuation-ranges))

  (defrulel terminal-punctuation-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (terminal-punctuation-ranges ver2)
              (ranges-union
               (terminal-punctuation-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             terminal-punctuation-ranges
             general-category-ranges
             general-category-runs))

  (defruled terminal-punctuation-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (terminal-punctuation-p cp ver2)
                    (terminal-punctuation-p cp ver1)))
    :enable (terminal-punctuation-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (terminal-punctuation-ranges ver2))
                    (sups (ranges-union
                           (terminal-punctuation-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1)))))

  ;; Sentence_Terminal.

  (defrulel sentence-terminal-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (sentence-terminal-ranges ver1)
                                     (sentence-terminal-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             sentence-terminal-ranges))

  (defrulel sentence-terminal-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (sentence-terminal-ranges ver2)
              (ranges-union
               (sentence-terminal-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             sentence-terminal-ranges
             general-category-ranges
             general-category-runs))

  (defruled sentence-terminal-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (sentence-terminal-p cp ver2)
                    (sentence-terminal-p cp ver1)))
    :enable (sentence-terminal-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (sentence-terminal-ranges ver2))
                    (sups (ranges-union
                           (sentence-terminal-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection punctuation-property-examples
  :short "Examples of the five punctuation properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first examples hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "U+002D HYPHEN-MINUS has @('Dash') and @('Hyphen').
      U+2013 EN DASH and U+2212 MINUS SIGN have @('Dash')
      and not @('Hyphen').
      U+00AD SOFT HYPHEN, U+30FB KATAKANA MIDDLE DOT
      and U+FF65 HALFWIDTH KATAKANA MIDDLE DOT
      have @('Hyphen') and not @('Dash').
      U+005F LOW LINE and U+007E TILDE have neither.")
    (xdoc::li
     "U+0022 QUOTATION MARK, U+0027 APOSTROPHE,
      U+00AB LEFT-POINTING DOUBLE ANGLE QUOTATION MARK,
      U+201C LEFT DOUBLE QUOTATION MARK
      and U+300C LEFT CORNER BRACKET have @('Quotation_Mark').
      U+0060 GRAVE ACCENT and U+2032 PRIME do not.")
    (xdoc::li
     "U+0021 EXCLAMATION MARK, U+002E FULL STOP, U+003F QUESTION MARK
      and U+3002 IDEOGRAPHIC FULL STOP
      have @('Sentence_Terminal'), and so @('Terminal_Punctuation').
      U+002C COMMA, U+003A COLON and U+003B SEMICOLON
      have @('Terminal_Punctuation') and not @('Sentence_Terminal').
      U+0028 LEFT PARENTHESIS and U+2026 HORIZONTAL ELLIPSIS
      have neither."))
   (xdoc::p
    "U+2E60 WIGGLY EXCLAMATION MARK is added in Unicode 18.0.0,
     with @('Terminal_Punctuation') and @('Sentence_Terminal');
     in the earlier versions it is not assigned and has neither."))

  (defrule dash-p-and-hyphen-p-examples
    (and (dash-p #x002D ver)
         (hyphen-p #x002D ver)
         (dash-p #x2013 ver)
         (not (hyphen-p #x2013 ver))
         (dash-p #x2212 ver)
         (not (hyphen-p #x2212 ver))
         (hyphen-p #x00AD ver)
         (not (dash-p #x00AD ver))
         (hyphen-p #x30FB ver)
         (not (dash-p #x30FB ver))
         (hyphen-p #xFF65 ver)
         (not (dash-p #xFF65 ver))
         (not (dash-p #x005F ver))
         (not (hyphen-p #x005F ver))
         (not (dash-p #x007E ver))
         (not (hyphen-p #x007E ver)))
    :rule-classes nil
    :enable (dash-p
             dash-ranges
             hyphen-p
             hyphen-ranges))

  (defrule quotation-mark-p-examples
    (and (quotation-mark-p #x0022 ver)
         (quotation-mark-p #x0027 ver)
         (quotation-mark-p #x00AB ver)
         (quotation-mark-p #x201C ver)
         (quotation-mark-p #x300C ver)
         (not (quotation-mark-p #x0060 ver))
         (not (quotation-mark-p #x2032 ver)))
    :rule-classes nil
    :enable (quotation-mark-p
             quotation-mark-ranges))

  (defrule terminal-punctuation-p-and-sentence-terminal-p-examples
    (and (sentence-terminal-p #x0021 ver)
         (sentence-terminal-p #x002E ver)
         (sentence-terminal-p #x003F ver)
         (sentence-terminal-p #x3002 ver)
         (terminal-punctuation-p #x002C ver)
         (not (sentence-terminal-p #x002C ver))
         (terminal-punctuation-p #x003A ver)
         (not (sentence-terminal-p #x003A ver))
         (terminal-punctuation-p #x003B ver)
         (not (sentence-terminal-p #x003B ver))
         (not (terminal-punctuation-p #x0028 ver))
         (not (terminal-punctuation-p #x2026 ver)))
    :rule-classes nil
    :enable (terminal-punctuation-p
             terminal-punctuation-ranges
             sentence-terminal-p
             sentence-terminal-ranges))

  (defrule punctuation-properties-of-u+2e60-example
    (and (not (terminal-punctuation-p #x2E60 (version-v17.0.0)))
         (not (sentence-terminal-p #x2E60 (version-v17.0.0)))
         (not (assigned-p #x2E60 (version-v17.0.0)))
         (terminal-punctuation-p #x2E60 (version-v18.0.0))
         (sentence-terminal-p #x2E60 (version-v18.0.0)))
    :rule-classes nil))
