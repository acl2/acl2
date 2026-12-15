; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "runs")

(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ sentence-break-tables
  :parents (tables)
  :short "The values of the @('Sentence_Break') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Sentence_Break') property gives, for each code point,
     the class that the rules of the default sentence boundaries
     [UAX #29, Section 5.1] use for it.
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum sentence-break
   (:cr ())
   (:lf ())
   (:extend ())
   (:sep ())
   (:format ())
   (:sp ())
   (:lower ())
   (:upper ())
   (:oletter ())
   (:numeric ())
   (:aterm ())
   (:scontinue ())
   (:sterm ())
   (:close ())
   (:other ())
   :pred sentence-break-p))

(defxdoc sentence-break
  :parents (sentence-break-tables)
  :short "Fixtype of the values of the @('Sentence_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fifteen values,
     in the order of [UAX #29, Table 4],
     with the names that the file @('SentenceBreakProperty.txt')
     of the Unicode Character Database uses, are
     @('CR'), @('LF'), @('Extend'), @('Sep'), @('Format'), @('Sp'),
     @('Lower'), @('Upper'), @('OLetter'), @('Numeric'), @('ATerm'),
     @('SContinue'), @('STerm'), @('Close'),
     and @('Other'), which is the default value
     and which the table does not list.
     The table summarizes which characters have each value,
     and says that its lists of characters are illustrative,
     and that the values in the file are the normative ones.")
   (xdoc::p
    "[UAX #29] does not spell the names out.
     This is what the table and the notes on the rules
     [UAX #29, Section 5.1.1] say of the characters:")
   (xdoc::ul
    (xdoc::li
     "@('CR') is the carriage return and @('LF') the line feed.
      @('Sep') is three more characters that separate lines or paragraphs:
      U+0085 NEXT LINE, U+2028 LINE SEPARATOR
      and U+2029 PARAGRAPH SEPARATOR.
      The rules call the three values together @('ParaSep')
      [UAX #29, Table 4a].")
    (xdoc::li
     "@('Extend') is the characters that have @('Grapheme_Extend'),
      the spacing marks and U+200D ZERO WIDTH JOINER.
      @('Format') is the format characters,
      without U+200C ZERO WIDTH NON-JOINER and U+200D.
      Rule SB5 ignores the characters of these two values.")
    (xdoc::li
     "@('Sp') is the characters that have @('White_Space')
      and are not @('CR'), @('LF') or @('Sep').")
    (xdoc::li
     "@('Lower') is the characters that have @('Lowercase')
      and @('Upper') those that have @('Uppercase')
      or are titlecase letters,
      each with exceptions for Georgian letters.
      @('OLetter') is the other characters that have @('Alphabetic'),
      with two more characters.
      @('Numeric') is the characters
      whose @('Line_Break') is @('Numeric').")
    (xdoc::li
     "@('ATerm') is U+002E FULL STOP and three characters like it.
      The notes call them ambiguous terminators:
      a full stop can end a sentence, and it can also
      be in an abbreviation or in a number.
      @('STerm') is the other characters
      that have @('Sentence_Terminal'),
      such as the question mark and the exclamation mark.
      The rules call the two values together @('SATerm')
      [UAX #29, Table 4a].")
    (xdoc::li
     "@('SContinue') is the comma, the colon, the semicolon,
      some dashes and more punctuation of that kind:
      a sentence continues after a full stop that they follow.")
    (xdoc::li
     "@('Close') is the opening and the closing punctuation
      and the quotation marks:
      after the terminator of a sentence,
      they still belong to the sentence."))
   (xdoc::p
    "How far the data of the supported versions
     agree with the summaries of the table
     is in @(see sentence-break-derivation).")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('sentence-break-') followed by the name of the value
     in lower case:
     for example, @('(sentence-break-aterm)'),
     @('(sentence-break-oletter)') and @('(sentence-break-scontinue)').
     The recognizer of the type is @('sentence-break-p'),
     its fixer is @('sentence-break-fix'),
     and its equivalence is @('sentence-break-equiv').
     The function @('sentence-break-kind')
     returns the keyword of a value, such as @(':aterm'),
     and the macro @('sentence-break-case')
     distinguishes the values by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 51 topics for this type,
     three of them for each value,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc sentence-break-p
  :parents (sentence-break)
  :short "Recognizer of the values of the type @(tsee sentence-break).")

;;;;;;;;;;;;;;;;;;;;

(define sentence-break-name ((value sentence-break-p))
  :returns (name stringp)
  :short "The name of a value of the @('Sentence_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the file @('SentenceBreakProperty.txt')
     of the Unicode Character Database."))
  (sentence-break-case value
                       :cr "CR"
                       :lf "LF"
                       :extend "Extend"
                       :sep "Sep"
                       :format "Format"
                       :sp "Sp"
                       :lower "Lower"
                       :upper "Upper"
                       :oletter "OLetter"
                       :numeric "Numeric"
                       :aterm "ATerm"
                       :scontinue "SContinue"
                       :sterm "STerm"
                       :close "Close"
                       :other "Other")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns sentence-break
  :property "Sentence_Break"
  :value-type sentence-break
  :value-pred sentence-break-p
  :value-fix sentence-break-fix
  :default (sentence-break-other))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection sentence-break-run-table
  :short "Write a list of runs of @('Sentence_Break') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the value, as a string
     (see @(tsee sentence-break-name)):")
   (xdoc::codeblock
    "(sentence-break-run-table"
    " (#x0000 #x0008 \"Other\")"
    " (#x0009 #x0009 \"Sp\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *sentence-break-constructors*
    '(("CR" . sentence-break-cr)
      ("LF" . sentence-break-lf)
      ("Extend" . sentence-break-extend)
      ("Sep" . sentence-break-sep)
      ("Format" . sentence-break-format)
      ("Sp" . sentence-break-sp)
      ("Lower" . sentence-break-lower)
      ("Upper" . sentence-break-upper)
      ("OLetter" . sentence-break-oletter)
      ("Numeric" . sentence-break-numeric)
      ("ATerm" . sentence-break-aterm)
      ("SContinue" . sentence-break-scontinue)
      ("STerm" . sentence-break-sterm)
      ("Close" . sentence-break-close)
      ("Other" . sentence-break-other)))

  (defmacro sentence-break-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *sentence-break-constructors*
                              'sentence-break-run
                              'sentence-break-run-table))))
