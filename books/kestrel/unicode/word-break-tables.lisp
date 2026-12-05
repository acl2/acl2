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

(defxdoc+ word-break-tables
  :parents (tables)
  :short "The values of the @('Word_Break') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Word_Break') property gives, for each code point,
     the class that the rules of the default word boundaries
     [UAX #29, Section 4.1] use for it.
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum word-break
   (:cr ())
   (:lf ())
   (:newline ())
   (:extend ())
   (:zwj ())
   (:regional-indicator ())
   (:format ())
   (:katakana ())
   (:hebrew-letter ())
   (:aletter ())
   (:single-quote ())
   (:double-quote ())
   (:mid-num-let ())
   (:mid-letter ())
   (:mid-num ())
   (:numeric ())
   (:extend-num-let ())
   (:wseg-space ())
   (:other ())
   :pred word-break-p))

(defxdoc word-break
  :parents (word-break-tables)
  :short "Fixtype of the values of the @('Word_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The nineteen values,
     in the order of [UAX #29, Table 3],
     with the names that the file @('WordBreakProperty.txt')
     of the Unicode Character Database uses, are
     @('CR'), @('LF'), @('Newline'), @('Extend'), @('ZWJ'),
     @('Regional_Indicator'), @('Format'), @('Katakana'),
     @('Hebrew_Letter'), @('ALetter'), @('Single_Quote'),
     @('Double_Quote'), @('MidNumLet'), @('MidLetter'), @('MidNum'),
     @('Numeric'), @('ExtendNumLet'), @('WSegSpace'),
     and @('Other'), which is the default value.
     The table also lists four values that it calls obsolete and unused,
     @('E_Base'), @('E_Modifier'), @('Glue_After_Zwj') and @('E_Base_GAZ');
     no code point has them, and the type does not have them.
     The table summarizes which characters have each value;
     for example, @('Single_Quote') is U+0027 APOSTROPHE,
     @('MidLetter') is the colon, the middle dot and a few more,
     and @('MidNumLet') is the full stop,
     the single quotation marks and a few more.
     It says that its lists of characters are illustrative,
     and that the values in the file are the normative ones.")
   (xdoc::p
    "Several names say where the rules of the word boundaries
     [UAX #29, Section 4.1.1] let a character stand
     without a boundary next to it:
     @('MidLetter') between two letters,
     @('MidNum') between two digits,
     @('MidNumLet') and @('Single_Quote') between two letters
     or between two digits,
     and @('ExtendNumLet') after or before
     letters, digits and Katakana.
     @('ALetter') has most letters,
     apart from the Hebrew letters, the Katakana
     and a few more kinds that the table names;
     @('WSegSpace') is the spaces
     that the rules keep together (rule WB3d).")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('word-break-') followed by the name of the value
     in lower case,
     with a hyphen in place of each low line
     and before each capital letter that follows a small letter:
     for example, @('(word-break-mid-num-let)'),
     @('(word-break-aletter)') and @('(word-break-wseg-space)').
     The recognizer of the type is @('word-break-p'),
     its fixer is @('word-break-fix'),
     and its equivalence is @('word-break-equiv').
     The function @('word-break-kind')
     returns the keyword of a value, such as @(':mid-num-let'),
     and the macro @('word-break-case')
     distinguishes the values by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 63 topics for this type,
     three of them for each value,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc word-break-p
  :parents (word-break)
  :short "Recognizer of the values of the type @(tsee word-break).")

;;;;;;;;;;;;;;;;;;;;

(define word-break-name ((value word-break-p))
  :returns (name stringp)
  :short "The name of a value of the @('Word_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the file @('WordBreakProperty.txt')
     of the Unicode Character Database."))
  (word-break-case value
                   :cr "CR"
                   :lf "LF"
                   :newline "Newline"
                   :extend "Extend"
                   :zwj "ZWJ"
                   :regional-indicator "Regional_Indicator"
                   :format "Format"
                   :katakana "Katakana"
                   :hebrew-letter "Hebrew_Letter"
                   :aletter "ALetter"
                   :single-quote "Single_Quote"
                   :double-quote "Double_Quote"
                   :mid-num-let "MidNumLet"
                   :mid-letter "MidLetter"
                   :mid-num "MidNum"
                   :numeric "Numeric"
                   :extend-num-let "ExtendNumLet"
                   :wseg-space "WSegSpace"
                   :other "Other")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns word-break
  :property "Word_Break"
  :value-type word-break
  :value-pred word-break-p
  :value-fix word-break-fix
  :default (word-break-other))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection word-break-run-table
  :short "Write a list of runs of @('Word_Break') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the value, as a string
     (see @(tsee word-break-name)):")
   (xdoc::codeblock
    "(word-break-run-table"
    " (#x0000 #x0009 \"Other\")"
    " (#x000A #x000A \"LF\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *word-break-constructors*
    '(("CR" . word-break-cr)
      ("LF" . word-break-lf)
      ("Newline" . word-break-newline)
      ("Extend" . word-break-extend)
      ("ZWJ" . word-break-zwj)
      ("Regional_Indicator" . word-break-regional-indicator)
      ("Format" . word-break-format)
      ("Katakana" . word-break-katakana)
      ("Hebrew_Letter" . word-break-hebrew-letter)
      ("ALetter" . word-break-aletter)
      ("Single_Quote" . word-break-single-quote)
      ("Double_Quote" . word-break-double-quote)
      ("MidNumLet" . word-break-mid-num-let)
      ("MidLetter" . word-break-mid-letter)
      ("MidNum" . word-break-mid-num)
      ("Numeric" . word-break-numeric)
      ("ExtendNumLet" . word-break-extend-num-let)
      ("WSegSpace" . word-break-wseg-space)
      ("Other" . word-break-other)))

  (defmacro word-break-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *word-break-constructors*
                              'word-break-run
                              'word-break-run-table))))
