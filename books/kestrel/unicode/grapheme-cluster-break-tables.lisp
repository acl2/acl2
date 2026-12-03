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

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-cluster-break-tables
  :parents (tables)
  :short "The values of the @('Grapheme_Cluster_Break') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Grapheme_Cluster_Break') property assigns to every code point
     one of the values of Unicode Standard Annex #29,
     Unicode Text Segmentation, which we cite as [UAX #29],
     Table 2: what the rules for the boundaries of grapheme clusters
     know about a character.
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum grapheme-cluster-break
  :short "Fixtype of the values of the @('Grapheme_Cluster_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fourteen values, in the order of [UAX #29, Table 2],
     with the names that the file @('GraphemeBreakProperty.txt')
     of the Unicode Character Database uses, are:")
   (xdoc::ul
    (xdoc::li "@('CR'): U+000D CARRIAGE RETURN.")
    (xdoc::li "@('LF'): U+000A LINE FEED.")
    (xdoc::li "@('Control'): the other controls, the line and paragraph
               separators, and most format characters.")
    (xdoc::li "@('Extend'): the characters that extend
               the character before them,
               which are those with the @('Grapheme_Extend') property
               or the @('Emoji_Modifier') property.")
    (xdoc::li "@('ZWJ'): U+200D ZERO WIDTH JOINER.")
    (xdoc::li "@('Regional_Indicator'): the regional indicator symbols,
               pairs of which make flags.")
    (xdoc::li "@('Prepend'): the characters that join
               the character after them.")
    (xdoc::li "@('SpacingMark'): most spacing marks.")
    (xdoc::li "@('L'), @('V') and @('T'): the leading consonants,
               the vowels and the trailing consonants
               of the Hangul syllables,
               as conjoining jamo;
               @('V') also has a few other characters
               that join like the vowels.")
    (xdoc::li "@('LV') and @('LVT'): the precomposed Hangul syllables
               without and with a trailing consonant.")
    (xdoc::li "@('Other'): every other code point,
               which is the default value."))
   (xdoc::p
    "[UAX #29, Table 2] also lists four values
     that it calls obsolete and unused:
     @('E_Base'), @('E_Modifier'), @('Glue_After_Zwj')
     and @('E_Base_GAZ').
     No code point has them, and they are not here.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('grapheme-cluster-break-') followed by the name of the value
     in lower case, with hyphens between its words:
     for example, @('(grapheme-cluster-break-spacing-mark)').
     The recognizer of the type is @('grapheme-cluster-break-p'),
     its fixer is @('grapheme-cluster-break-fix'),
     and its equivalence is @('grapheme-cluster-break-equiv').
     The function @('grapheme-cluster-break-kind')
     returns the keyword of a value, such as @(':spacing-mark'),
     and the macro @('grapheme-cluster-break-case')
     distinguishes the values by their keywords."))
  (:cr ())
  (:lf ())
  (:control ())
  (:extend ())
  (:zwj ())
  (:regional-indicator ())
  (:prepend ())
  (:spacing-mark ())
  (:l ())
  (:v ())
  (:t ())
  (:lv ())
  (:lvt ())
  (:other ())
  :pred grapheme-cluster-break-p)

;;;;;;;;;;;;;;;;;;;;

(define grapheme-cluster-break-name ((value grapheme-cluster-break-p))
  :returns (name stringp)
  :short "The name of a value of the @('Grapheme_Cluster_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the file @('GraphemeBreakProperty.txt')
     of the Unicode Character Database."))
  (grapheme-cluster-break-case value
                               :cr "CR"
                               :lf "LF"
                               :control "Control"
                               :extend "Extend"
                               :zwj "ZWJ"
                               :regional-indicator "Regional_Indicator"
                               :prepend "Prepend"
                               :spacing-mark "SpacingMark"
                               :l "L"
                               :v "V"
                               :t "T"
                               :lv "LV"
                               :lvt "LVT"
                               :other "Other")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns grapheme-cluster-break
  :property "Grapheme_Cluster_Break"
  :value-type grapheme-cluster-break
  :value-pred grapheme-cluster-break-p
  :value-fix grapheme-cluster-break-fix
  :default (grapheme-cluster-break-other))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-cluster-break-run-table
  :short "Write a list of runs of @('Grapheme_Cluster_Break') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the value, as a string
     (see @(tsee grapheme-cluster-break-name)):")
   (xdoc::codeblock
    "(grapheme-cluster-break-run-table"
    " (#x0000 #x0009 \"Control\")"
    " (#x000A #x000A \"LF\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *grapheme-cluster-break-constructors*
    '(("CR" . grapheme-cluster-break-cr)
      ("LF" . grapheme-cluster-break-lf)
      ("Control" . grapheme-cluster-break-control)
      ("Extend" . grapheme-cluster-break-extend)
      ("ZWJ" . grapheme-cluster-break-zwj)
      ("Regional_Indicator" . grapheme-cluster-break-regional-indicator)
      ("Prepend" . grapheme-cluster-break-prepend)
      ("SpacingMark" . grapheme-cluster-break-spacing-mark)
      ("L" . grapheme-cluster-break-l)
      ("V" . grapheme-cluster-break-v)
      ("T" . grapheme-cluster-break-t)
      ("LV" . grapheme-cluster-break-lv)
      ("LVT" . grapheme-cluster-break-lvt)
      ("Other" . grapheme-cluster-break-other)))

  (defmacro grapheme-cluster-break-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *grapheme-cluster-break-constructors*
                              'grapheme-cluster-break-run
                              'grapheme-cluster-break-run-table))))
