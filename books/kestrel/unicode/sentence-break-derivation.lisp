; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "sentence-break")
(include-book "range-operations")
(include-book "general-category")
(include-book "grapheme-extend")
(include-book "white-space")
(include-book "lowercase")
(include-book "uppercase")
(include-book "alphabetic")
(include-book "punctuation-properties")
(include-book "line-break-numeric-quotation")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ sentence-break-derivation
  :parents (sentence-break-property)
  :short "The values of @('Sentence_Break') in terms of other properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Table 4] describes each value of @('Sentence_Break')
     with other properties and with lists of code points,
     and says that it is a summary
     and that its lists are for illustration:
     the file @('SentenceBreakProperty.txt')
     of the Unicode Character Database has the values,
     and this library takes them from that file
     (see @(see sentence-break-property)).
     The theorems here give, for each value but @('Other'),
     the ranges of its code points in terms of other properties,
     in each supported version.
     Each is proved by computing both sides.")
   (xdoc::p
    "For eleven of the fourteen values,
     the ranges are those that the row of the table describes:
     @('CR'), @('LF'), @('Sep'), @('Extend'), @('Sp'),
     @('Lower'), @('Upper'), @('ATerm'), @('SContinue'),
     @('STerm') and @('Close').
     For the other three, they are not:")
   (xdoc::ul
    (xdoc::li
     "The row of @('Format') has the code points
      whose @('General_Category') is @('Format'),
      but for U+200C ZERO WIDTH NON-JOINER
      and U+200D ZERO WIDTH JOINER.
      In the file, the value @('Format') is that of the code points
      with that category whose @('Sentence_Break')
      is neither @('Extend') nor @('Numeric'):
      U+0600 ARABIC NUMBER SIGN has that category
      and the value @('Numeric'),
      and U+E0020 TAG SPACE has that category and the value @('Extend').")
    (xdoc::li
     "The row of @('OLetter') has U+00A0 NO-BREAK SPACE.
      In the file, the value of U+00A0 is @('Sp'),
      as the row of @('Sp') has it,
      and the value @('OLetter') is that of the code points
      that are @('Alphabetic') or U+05F3 HEBREW PUNCTUATION GERESH
      and whose @('Sentence_Break') is not
      @('Lower'), @('Upper') or @('Extend').")
    (xdoc::li
     "The row of @('Numeric') has the code points
      whose @('Line_Break') is @('Numeric').
      In the file, the value @('Numeric') is that of those code points
      and of the code points whose @('General_Category')
      is @('Decimal_Number'):
      U+FF11 FULLWIDTH DIGIT ONE has the value @('Numeric'),
      and its @('Line_Break') is not @('Numeric')."))
   (xdoc::p
    "The @('Line_Break') classes @('Numeric') and @('Quotation')
     are in @(see line-break-numeric-and-quotation)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection sentence-break-derivation-theorems
  :short "Theorems that give the ranges of the code points
          of each value of @('Sentence_Break')
          in terms of other properties."

  (local (in-theory (enable sentence-break-ranges
                            sentence-break-runs
                            general-category-ranges
                            general-category-runs
                            grapheme-extend-ranges
                            white-space-ranges
                            lowercase-ranges
                            uppercase-ranges
                            alphabetic-ranges
                            sentence-terminal-ranges
                            line-break-numeric-ranges
                            line-break-quotation-ranges)))

  (defrule sentence-break-ranges-of-cr
    (equal (sentence-break-ranges (sentence-break-cr) ver)
           (list (range #x000D #x000D))))

  (defrule sentence-break-ranges-of-lf
    (equal (sentence-break-ranges (sentence-break-lf) ver)
           (list (range #x000A #x000A))))

  (defrule sentence-break-ranges-of-sep
    (equal (sentence-break-ranges (sentence-break-sep) ver)
           (list (range #x0085 #x0085)
                 (range #x2028 #x2029))))

  (defrule sentence-break-ranges-of-extend
    (equal (sentence-break-ranges (sentence-break-extend) ver)
           (ranges-union
            (ranges-union
             (grapheme-extend-ranges ver)
             (general-category-ranges (general-category-spacing-mark) ver))
            (list (range #x200D #x200D)))))

  (defrule sentence-break-ranges-of-format
    (equal (sentence-break-ranges (sentence-break-format) ver)
           (ranges-difference
            (ranges-difference
             (general-category-ranges (general-category-format) ver)
             (sentence-break-ranges (sentence-break-extend) ver))
            (sentence-break-ranges (sentence-break-numeric) ver))))

  (defrule sentence-break-ranges-of-sp
    (equal (sentence-break-ranges (sentence-break-sp) ver)
           (ranges-difference
            (ranges-difference
             (ranges-difference
              (white-space-ranges ver)
              (sentence-break-ranges (sentence-break-sep) ver))
             (sentence-break-ranges (sentence-break-cr) ver))
            (sentence-break-ranges (sentence-break-lf) ver))))

  (defrule sentence-break-ranges-of-lower
    (equal (sentence-break-ranges (sentence-break-lower) ver)
           (ranges-difference
            (ranges-difference (lowercase-ranges ver)
                               (grapheme-extend-ranges ver))
            ;; the Mkhedruli letters of the Georgian script
            (list (range #x10D0 #x10FA)
                  (range #x10FD #x10FF)))))

  (defrule sentence-break-ranges-of-upper
    (equal (sentence-break-ranges (sentence-break-upper) ver)
           (ranges-difference
            (ranges-union
             (general-category-ranges (general-category-titlecase-letter)
                                      ver)
             (uppercase-ranges ver))
            ;; the Mtavruli letters of the Georgian script
            (list (range #x1C90 #x1CBA)
                  (range #x1CBD #x1CBF)))))

  (defrule sentence-break-ranges-of-oletter
    (equal (sentence-break-ranges (sentence-break-oletter) ver)
           (ranges-difference
            (ranges-difference
             (ranges-difference
              (ranges-union (alphabetic-ranges ver)
                            (list (range #x05F3 #x05F3)))
              (sentence-break-ranges (sentence-break-lower) ver))
             (sentence-break-ranges (sentence-break-upper) ver))
            (sentence-break-ranges (sentence-break-extend) ver))))

  (defrule sentence-break-ranges-of-numeric
    (equal (sentence-break-ranges (sentence-break-numeric) ver)
           (ranges-union
            (line-break-numeric-ranges ver)
            (general-category-ranges (general-category-decimal-number)
                                     ver))))

  (defrule sentence-break-ranges-of-aterm
    (equal (sentence-break-ranges (sentence-break-aterm) ver)
           (list (range #x002E #x002E)      ; FULL STOP
                 (range #x2024 #x2024)      ; ONE DOT LEADER
                 (range #xFE52 #xFE52)      ; SMALL FULL STOP
                 (range #xFF0E #xFF0E))))   ; FULLWIDTH FULL STOP

  (defrule sentence-break-ranges-of-scontinue
    (equal (sentence-break-ranges (sentence-break-scontinue) ver)
           (list (range #x002C #x002D)
                 (range #x003A #x003B)
                 (range #x037E #x037E)
                 (range #x055D #x055D)
                 (range #x060C #x060D)
                 (range #x07F8 #x07F8)
                 (range #x1802 #x1802)
                 (range #x1808 #x1808)
                 (range #x2013 #x2014)
                 (range #x3001 #x3001)
                 (range #xFE10 #xFE11)
                 (range #xFE13 #xFE14)
                 (range #xFE31 #xFE32)
                 (range #xFE50 #xFE51)
                 (range #xFE54 #xFE55)
                 (range #xFE58 #xFE58)
                 (range #xFE63 #xFE63)
                 (range #xFF0C #xFF0D)
                 (range #xFF1A #xFF1B)
                 (range #xFF64 #xFF64))))

  (defrule sentence-break-ranges-of-sterm
    (equal (sentence-break-ranges (sentence-break-sterm) ver)
           (ranges-difference
            (sentence-terminal-ranges ver)
            (sentence-break-ranges (sentence-break-aterm) ver))))

  (defrule sentence-break-ranges-of-close
    (equal (sentence-break-ranges (sentence-break-close) ver)
           (ranges-difference
            (ranges-difference
             (ranges-difference
              (ranges-union
               (ranges-union
                (general-category-ranges (general-category-open-punctuation)
                                         ver)
                (general-category-ranges (general-category-close-punctuation)
                                         ver))
               (line-break-quotation-ranges ver))
              (list (range #x05F3 #x05F3)))
             (sentence-break-ranges (sentence-break-aterm) ver))
            (sentence-break-ranges (sentence-break-sterm) ver))))

  (defrulel sentence-break-and-table-4-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-general-category #x0600 ver)
                  (general-category-format))
           (equal (code-point-sentence-break #x0600 ver)
                  (sentence-break-numeric))
           (equal (code-point-general-category #xE0020 ver)
                  (general-category-format))
           (equal (code-point-sentence-break #xE0020 ver)
                  (sentence-break-extend))
           (equal (code-point-sentence-break #x00A0 ver)
                  (sentence-break-sp))
           (white-space-p #x00A0 ver)
           (equal (code-point-sentence-break #xFF11 ver)
                  (sentence-break-numeric))
           (not (line-break-numeric-p #xFF11 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule sentence-break-and-table-4
    (and (equal (code-point-general-category #x0600 ver)
                (general-category-format))
         (equal (code-point-sentence-break #x0600 ver)
                (sentence-break-numeric))
         (equal (code-point-general-category #xE0020 ver)
                (general-category-format))
         (equal (code-point-sentence-break #xE0020 ver)
                (sentence-break-extend))
         (equal (code-point-sentence-break #x00A0 ver)
                (sentence-break-sp))
         (white-space-p #x00A0 ver)
         (equal (code-point-sentence-break #xFF11 ver)
                (sentence-break-numeric))
         (not (line-break-numeric-p #xFF11 ver)))
    :use sentence-break-and-table-4-at-version-fix))
