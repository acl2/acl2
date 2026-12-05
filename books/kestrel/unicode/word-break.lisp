; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "word-break-tables")
(include-book "versions")
(include-book "range-trees")

(include-book "data/v16.0.0/word-break-property")
(include-book "data/v17.0.0/word-break-property")
(include-book "data/v18.0.0/word-break-property")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ word-break-property
  :parents (unicode)
  :short "The @('Word_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property gives, for each code point,
     the class that the rules of the default word boundaries
     [UAX #29, Section 4.1] use for it.
     See @(see word-break-tables) for its values.
     We take it from the file @('auxiliary/WordBreakProperty.txt')
     of the Unicode Character Database, for each supported version.
     The rules of the word boundaries are not modeled
     (see @(see unicode-coverage)).")
   (xdoc::p
    "The definition of the case-ignorable characters
     [Unicode, Section 3.13, D136] uses three values of this property:
     @('Single_Quote'), @('MidLetter') and @('MidNumLet').
     In each supported version,
     they have exactly the code points that [UAX #29, Table 3] lists for them:
     see @(see word-break-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define word-break-runs ((ver versionp))
  :returns (runs word-break-run-listp)
  :short "The @('Word_Break') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *word-break-v16.0.0*
                :v17.0.0 *word-break-v17.0.0*
                :v18.0.0 *word-break-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule word-break-runs-cover-all-code-points
    (word-break-run-list-covers-p 0 #x10FFFF (word-break-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree word-break-tree
  :runs (word-break-runs ver)
  :runs-name word-break
  :enable (word-break-runs)
  :short "The search tree of the runs of @('Word_Break'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-word-break ((cp code-point-p) (ver versionp))
  :returns (value word-break-p)
  :short "The @('Word_Break') of a code point, in a version of Unicode."
  (mbe :logic (word-break-run-list-lookup cp (word-break-runs ver))
       :exec (word-break-range-tree-lookup cp (word-break-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define word-break-ranges ((value word-break-p) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that have a given @('Word_Break'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (word-break-run-list-ranges value (word-break-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-word-break-ranges
    (equal (code-point-in-ranges-p cp (word-break-ranges value ver))
           (equal (code-point-word-break cp ver)
                  (word-break-fix value)))
    :enable (code-point-word-break
             code-point-in-word-break-run-list-ranges))

  (defruled equal-of-code-point-word-break
    (equal (equal (code-point-word-break cp ver) value)
           (and (word-break-p value)
                (code-point-in-ranges-p cp (word-break-ranges value ver))))
    :enable code-point-in-word-break-ranges
    :disable word-break-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection word-break-theorems
  :short "The values @('Single_Quote'), @('MidLetter') and @('MidNumLet')
          of @('Word_Break')
          have the code points that [UAX #29, Table 3] lists for them."
  :long
  (xdoc::topstring
   (xdoc::p
    "Table 3 says that its lists of characters are illustrative.
     For these three values, which the definition of the case-ignorable
     characters [Unicode, Section 3.13, D136] uses,
     the lists are complete, in each supported version:
     @('Single_Quote') is U+0027 APOSTROPHE;
     @('MidLetter') is U+003A COLON, U+00B7 MIDDLE DOT,
     U+0387 GREEK ANO TELEIA, U+055F ARMENIAN ABBREVIATION MARK,
     U+05F4 HEBREW PUNCTUATION GERSHAYIM, U+2027 HYPHENATION POINT,
     U+FE13 PRESENTATION FORM FOR VERTICAL COLON, U+FE55 SMALL COLON
     and U+FF1A FULLWIDTH COLON;
     and @('MidNumLet') is U+002E FULL STOP,
     U+2018 LEFT SINGLE QUOTATION MARK, U+2019 RIGHT SINGLE QUOTATION MARK,
     U+2024 ONE DOT LEADER, U+FE52 SMALL FULL STOP,
     U+FF07 FULLWIDTH APOSTROPHE and U+FF0E FULLWIDTH FULL STOP.")
   (xdoc::p
    "Each theorem is proved by evaluation on the tables, for each version."))

  (defrule word-break-ranges-of-single-quote
    (equal (word-break-ranges (word-break-single-quote) ver)
           (list (range #x0027 #x0027)))
    :enable (word-break-ranges word-break-runs))

  (defrule word-break-ranges-of-mid-letter
    (equal (word-break-ranges (word-break-mid-letter) ver)
           (list (range #x003A #x003A)
                 (range #x00B7 #x00B7)
                 (range #x0387 #x0387)
                 (range #x055F #x055F)
                 (range #x05F4 #x05F4)
                 (range #x2027 #x2027)
                 (range #xFE13 #xFE13)
                 (range #xFE55 #xFE55)
                 (range #xFF1A #xFF1A)))
    :enable (word-break-ranges word-break-runs))

  (defrule word-break-ranges-of-mid-num-let
    (equal (word-break-ranges (word-break-mid-num-let) ver)
           (list (range #x002E #x002E)
                 (range #x2018 #x2019)
                 (range #x2024 #x2024)
                 (range #xFE52 #xFE52)
                 (range #xFF07 #xFF07)
                 (range #xFF0E #xFF0E)))
    :enable (word-break-ranges word-break-runs)))
