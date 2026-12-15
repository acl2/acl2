; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "line-break-tables")
(include-book "line-break-ambiguous")
(include-book "line-break-numeric-quotation")

(include-book "data/v16.0.0/line-break")
(include-book "data/v17.0.0/line-break")
(include-book "data/v18.0.0/line-break")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ line-break-property
  :parents (unicode)
  :short "The @('Line_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Line_Break') gives each code point its line breaking class,
     which is what the Unicode Line Breaking Algorithm [UAX #14]
     looks at to find where a line of text may or must be broken:
     for example @('OP') for the opening punctuation,
     after which a line is not broken,
     @('SP') for the space, and @('BK') and @('LF')
     for characters after which a line always ends.
     [UAX #14, Table 1] lists the classes and what each is for.
     See @(see line-break-tables) for the values.
     We take the property from the file @('LineBreak.txt')
     of the Unicode Character Database, for each supported version.
     The code points that the file does not list have the class @('XX');
     the file lists the unassigned code points
     that have another class.")
   (xdoc::p
    "This is the property as the file gives it.
     The algorithm of [UAX #14] first resolves the classes
     @('AI'), @('CB'), @('CJ'), @('SA'), @('SG') and @('XX')
     into other classes, by criteria that it does not give
     [UAX #14, rule LB1]:
     see @(see line-breaking) for the algorithm.")
   (xdoc::p
    "The code points of the classes @('AI'), @('NU') and @('QU')
     also have predicates of their own,
     in @(see line-break-ambiguous)
     and in @(see line-break-numeric-and-quotation);
     theorems here say that they agree with this property."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-runs ((ver versionp))
  :returns (runs line-break-run-listp)
  :short "The @('Line_Break') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *line-break-v16.0.0*
                :v17.0.0 *line-break-v17.0.0*
                :v18.0.0 *line-break-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule line-break-runs-cover-all-code-points
    (line-break-run-list-covers-p
     0 #x10FFFF (line-break-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree line-break-tree
  :runs (line-break-runs ver)
  :runs-name line-break
  :enable (line-break-runs)
  :short "The search tree of the runs of @('Line_Break'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-line-break ((cp code-point-p) (ver versionp))
  :returns (class line-break-p)
  :short "The @('Line_Break') of a code point,
          in a version of Unicode."
  (mbe :logic (line-break-run-list-lookup
               cp (line-break-runs ver))
       :exec (line-break-range-tree-lookup
              cp (line-break-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-ranges ((class line-break-p)
                      (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Line_Break'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (line-break-run-list-ranges class (line-break-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-line-break-ranges
    (equal (code-point-in-ranges-p cp (line-break-ranges class ver))
           (equal (code-point-line-break cp ver)
                  (line-break-fix class)))
    :enable (code-point-line-break
             code-point-in-line-break-run-list-ranges))

  (defruled equal-of-code-point-line-break
    (equal (equal (code-point-line-break cp ver) class)
           (and (line-break-p class)
                (code-point-in-ranges-p
                 cp (line-break-ranges class ver))))
    :enable code-point-in-line-break-ranges
    :disable line-break-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-break-classes-in-terms-of-line-break
  :short "The code points of the classes @('AI'), @('NU') and @('QU')
          of @(see line-break-ambiguous)
          and of @(see line-break-numeric-and-quotation)
          are those that have these values of @('Line_Break')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The generated tables have the ranges of these three classes
     apart from the runs of the property.
     Each table is checked against the runs when its book is certified;
     here the same is proved of the functions, for every version."))

  (defrulel line-break-ambiguous-ranges-in-terms-of-line-break
    (equal (line-break-ambiguous-ranges ver)
           (line-break-ranges (line-break-ai) ver))
    :enable (line-break-ambiguous-ranges
             line-break-ranges
             line-break-runs))

  (defrulel line-break-numeric-ranges-in-terms-of-line-break
    (equal (line-break-numeric-ranges ver)
           (line-break-ranges (line-break-nu) ver))
    :enable (line-break-numeric-ranges
             line-break-ranges
             line-break-runs))

  (defrulel line-break-quotation-ranges-in-terms-of-line-break
    (equal (line-break-quotation-ranges ver)
           (line-break-ranges (line-break-qu) ver))
    :enable (line-break-quotation-ranges
             line-break-ranges
             line-break-runs))

  (defruled line-break-ambiguous-p-in-terms-of-line-break
    (equal (line-break-ambiguous-p cp ver)
           (equal (code-point-line-break cp ver)
                  (line-break-ai)))
    :enable (line-break-ambiguous-p
             code-point-in-line-break-ranges)
    :disable ((:e line-break-ai)))

  (defruled line-break-numeric-p-in-terms-of-line-break
    (equal (line-break-numeric-p cp ver)
           (equal (code-point-line-break cp ver)
                  (line-break-nu)))
    :enable (line-break-numeric-p
             code-point-in-line-break-ranges)
    :disable ((:e line-break-nu)))

  (defruled line-break-quotation-p-in-terms-of-line-break
    (equal (line-break-quotation-p cp ver)
           (equal (code-point-line-break cp ver)
                  (line-break-qu)))
    :enable (line-break-quotation-p
             code-point-in-line-break-ranges)
    :disable ((:e line-break-qu))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-break-examples
  :short "Examples of the @('Line_Break') of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+000A LINE FEED is @('LF'), U+000D CARRIAGE RETURN is @('CR')
     and U+0085 NEXT LINE is @('NL');
     U+0020 SPACE is @('SP'), U+00A0 NO-BREAK SPACE is @('GL'),
     U+200B ZERO WIDTH SPACE is @('ZW'),
     U+200D ZERO WIDTH JOINER is @('ZWJ')
     and U+2060 WORD JOINER is @('WJ');
     U+0041 LATIN CAPITAL LETTER A is @('AL'),
     U+05D0 HEBREW LETTER ALEF is @('HL'),
     U+0030 DIGIT ZERO is @('NU')
     and U+0301 COMBINING ACUTE ACCENT is @('CM');
     U+0028 LEFT PARENTHESIS is @('OP'),
     U+0029 RIGHT PARENTHESIS is @('CP'),
     U+0021 EXCLAMATION MARK is @('EX'),
     U+0022 QUOTATION MARK is @('QU'), U+002C COMMA is @('IS'),
     U+002F SOLIDUS is @('SY'), U+002D HYPHEN-MINUS is @('HY')
     and U+2014 EM DASH is @('B2');
     U+0024 DOLLAR SIGN is @('PR'), U+0025 PERCENT SIGN is @('PO')
     and U+2024 ONE DOT LEADER is @('IN');
     U+4E00, which is a CJK unified ideograph, is @('ID'),
     U+3041 HIRAGANA LETTER SMALL A is @('CJ'),
     U+0E01 THAI CHARACTER KO KAI is @('SA')
     and U+1B05 BALINESE LETTER AKARA is @('AK');
     U+AC00 HANGUL SYLLABLE GA is @('H2'),
     U+AC01 HANGUL SYLLABLE GAG is @('H3'),
     and the Hangul jamo U+1100, U+1160 and U+11A8
     are @('JL'), @('JV') and @('JT');
     U+1F1E6 REGIONAL INDICATOR SYMBOL LETTER A is @('RI'),
     U+1F3FB EMOJI MODIFIER FITZPATRICK TYPE-1-2 is @('EM')
     and U+FFFC OBJECT REPLACEMENT CHARACTER is @('CB');
     the surrogate code point U+D800 is @('SG');
     and the private use code point U+E000 and U+0378,
     which no character is assigned to, are @('XX').")
   (xdoc::p
    "U+2010 HYPHEN is @('BA') in Unicode 16.0.0
     and @('HH') from Unicode 17.0.0 on."))

  (defrulel line-break-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-line-break #x000A ver) (line-break-lf))
           (equal (code-point-line-break #x000D ver) (line-break-cr))
           (equal (code-point-line-break #x0085 ver) (line-break-nl))
           (equal (code-point-line-break #x0020 ver) (line-break-sp))
           (equal (code-point-line-break #x00A0 ver) (line-break-gl))
           (equal (code-point-line-break #x200B ver) (line-break-zw))
           (equal (code-point-line-break #x200D ver) (line-break-zwj))
           (equal (code-point-line-break #x2060 ver) (line-break-wj))
           (equal (code-point-line-break #x0041 ver) (line-break-al))
           (equal (code-point-line-break #x05D0 ver) (line-break-hl))
           (equal (code-point-line-break #x0030 ver) (line-break-nu))
           (equal (code-point-line-break #x0301 ver) (line-break-cm))
           (equal (code-point-line-break #x0028 ver) (line-break-op))
           (equal (code-point-line-break #x0029 ver) (line-break-cp))
           (equal (code-point-line-break #x0021 ver) (line-break-ex))
           (equal (code-point-line-break #x0022 ver) (line-break-qu))
           (equal (code-point-line-break #x002C ver) (line-break-is))
           (equal (code-point-line-break #x002F ver) (line-break-sy))
           (equal (code-point-line-break #x002D ver) (line-break-hy))
           (equal (code-point-line-break #x2014 ver) (line-break-b2))
           (equal (code-point-line-break #x0024 ver) (line-break-pr))
           (equal (code-point-line-break #x0025 ver) (line-break-po))
           (equal (code-point-line-break #x2024 ver) (line-break-in))
           (equal (code-point-line-break #x4E00 ver) (line-break-id))
           (equal (code-point-line-break #x3041 ver) (line-break-cj))
           (equal (code-point-line-break #x0E01 ver) (line-break-sa))
           (equal (code-point-line-break #x1B05 ver) (line-break-ak))
           (equal (code-point-line-break #xAC00 ver) (line-break-h2))
           (equal (code-point-line-break #xAC01 ver) (line-break-h3))
           (equal (code-point-line-break #x1100 ver) (line-break-jl))
           (equal (code-point-line-break #x1160 ver) (line-break-jv))
           (equal (code-point-line-break #x11A8 ver) (line-break-jt))
           (equal (code-point-line-break #x1F1E6 ver) (line-break-ri))
           (equal (code-point-line-break #x1F3FB ver) (line-break-em))
           (equal (code-point-line-break #xFFFC ver) (line-break-cb))
           (equal (code-point-line-break #xD800 ver) (line-break-sg))
           (equal (code-point-line-break #xE000 ver) (line-break-xx))
           (equal (code-point-line-break #x0378 ver) (line-break-xx))
           (equal (code-point-line-break #x2010 ver)
                  (if (version<= (version-v17.0.0) ver)
                      (line-break-hh)
                    (line-break-ba)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule line-break-examples
    (and (equal (code-point-line-break #x000A ver) (line-break-lf))
         (equal (code-point-line-break #x000D ver) (line-break-cr))
         (equal (code-point-line-break #x0085 ver) (line-break-nl))
         (equal (code-point-line-break #x0020 ver) (line-break-sp))
         (equal (code-point-line-break #x00A0 ver) (line-break-gl))
         (equal (code-point-line-break #x200B ver) (line-break-zw))
         (equal (code-point-line-break #x200D ver) (line-break-zwj))
         (equal (code-point-line-break #x2060 ver) (line-break-wj))
         (equal (code-point-line-break #x0041 ver) (line-break-al))
         (equal (code-point-line-break #x05D0 ver) (line-break-hl))
         (equal (code-point-line-break #x0030 ver) (line-break-nu))
         (equal (code-point-line-break #x0301 ver) (line-break-cm))
         (equal (code-point-line-break #x0028 ver) (line-break-op))
         (equal (code-point-line-break #x0029 ver) (line-break-cp))
         (equal (code-point-line-break #x0021 ver) (line-break-ex))
         (equal (code-point-line-break #x0022 ver) (line-break-qu))
         (equal (code-point-line-break #x002C ver) (line-break-is))
         (equal (code-point-line-break #x002F ver) (line-break-sy))
         (equal (code-point-line-break #x002D ver) (line-break-hy))
         (equal (code-point-line-break #x2014 ver) (line-break-b2))
         (equal (code-point-line-break #x0024 ver) (line-break-pr))
         (equal (code-point-line-break #x0025 ver) (line-break-po))
         (equal (code-point-line-break #x2024 ver) (line-break-in))
         (equal (code-point-line-break #x4E00 ver) (line-break-id))
         (equal (code-point-line-break #x3041 ver) (line-break-cj))
         (equal (code-point-line-break #x0E01 ver) (line-break-sa))
         (equal (code-point-line-break #x1B05 ver) (line-break-ak))
         (equal (code-point-line-break #xAC00 ver) (line-break-h2))
         (equal (code-point-line-break #xAC01 ver) (line-break-h3))
         (equal (code-point-line-break #x1100 ver) (line-break-jl))
         (equal (code-point-line-break #x1160 ver) (line-break-jv))
         (equal (code-point-line-break #x11A8 ver) (line-break-jt))
         (equal (code-point-line-break #x1F1E6 ver) (line-break-ri))
         (equal (code-point-line-break #x1F3FB ver) (line-break-em))
         (equal (code-point-line-break #xFFFC ver) (line-break-cb))
         (equal (code-point-line-break #xD800 ver) (line-break-sg))
         (equal (code-point-line-break #xE000 ver) (line-break-xx))
         (equal (code-point-line-break #x0378 ver) (line-break-xx))
         (equal (code-point-line-break #x2010 ver)
                (if (version<= (version-v17.0.0) ver)
                    (line-break-hh)
                  (line-break-ba))))
    :rule-classes nil
    :use line-break-examples-at-version-fix))
