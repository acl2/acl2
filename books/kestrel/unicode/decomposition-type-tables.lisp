; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "runs")

(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ decomposition-type-tables
  :parents (tables)
  :short "The values of the @('Decomposition_Type') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Decomposition_Type') property tells,
     for each code point,
     whether the character has a decomposition mapping,
     and of what kind [UAX #44, Table 14].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum decomposition-type
   (:none ())
   (:canonical ())
   (:compat ())
   (:circle ())
   (:final ())
   (:font ())
   (:fraction ())
   (:initial ())
   (:isolated ())
   (:medial ())
   (:narrow ())
   (:nobreak ())
   (:small ())
   (:square ())
   (:sub ())
   (:super ())
   (:vertical ())
   (:wide ())
   :pred decomposition-type-p))

(defxdoc decomposition-type
  :parents (decomposition-type-tables)
  :short "Fixtype of the values of the @('Decomposition_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "There are eighteen values [UAX #44, Table 14].
     We use the long names that the file
     @('extracted/DerivedDecompositionType.txt')
     of the Unicode Character Database uses.")
   (xdoc::ul
    (xdoc::li "@('None'): the character has no decomposition mapping;
               this is the default value.")
    (xdoc::li "@('Canonical'): the mapping is a canonical one.
               The precomposed Hangul syllables have this value.")
    (xdoc::li "The sixteen kinds of compatibility mapping:
               @('Compat'), @('Circle'), @('Final'), @('Font'),
               @('Fraction'), @('Initial'), @('Isolated'), @('Medial'),
               @('Narrow'), @('Nobreak'), @('Small'), @('Square'),
               @('Sub'), @('Super'), @('Vertical') and @('Wide').
               The file @('UnicodeData.txt') writes the kind as a tag
               before the mapping: see @(tsee decomposition-type-tag)."))
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('decomposition-type-') followed by the name of the value
     in lower case: for example, @('(decomposition-type-canonical)').
     The recognizer of the type is @('decomposition-type-p'),
     its fixer is @('decomposition-type-fix'),
     and its equivalence is @('decomposition-type-equiv').
     The function @('decomposition-type-kind')
     returns the keyword of a value, such as @(':canonical'),
     and the macro @('decomposition-type-case')
     distinguishes the values by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 60 topics for this type,
     three of them for each value,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc decomposition-type-p
  :parents (decomposition-type)
  :short "Recognizer of the values
          of the type @(tsee decomposition-type).")

;;;;;;;;;;;;;;;;;;;;

(define decomposition-type-name ((value decomposition-type-p))
  :returns (name stringp)
  :short "The long name of a value
          of the @('Decomposition_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value in the data lines of the file
     @('extracted/DerivedDecompositionType.txt')
     of the Unicode Character Database."))
  (decomposition-type-case value
                           :none "None"
                           :canonical "Canonical"
                           :compat "Compat"
                           :circle "Circle"
                           :final "Final"
                           :font "Font"
                           :fraction "Fraction"
                           :initial "Initial"
                           :isolated "Isolated"
                           :medial "Medial"
                           :narrow "Narrow"
                           :nobreak "Nobreak"
                           :small "Small"
                           :square "Square"
                           :sub "Sub"
                           :super "Super"
                           :vertical "Vertical"
                           :wide "Wide")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define decomposition-type-tag ((value decomposition-type-p))
  :returns (tag stringp)
  :short "The tag of a value of the @('Decomposition_Type') property
          in the file @('UnicodeData.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the field of the decomposition mapping of @('UnicodeData.txt'),
     a compatibility mapping is preceded by a tag in angle brackets
     that tells its kind, such as @('<font>') or @('<noBreak>')
     [UAX #44, Section 5.7.3].
     The tag is the name of the value with a small first letter,
     and with a capital B in @('<noBreak>').
     A canonical mapping has no tag,
     and for it, and for the value @('None'),
     the result is the empty string."))
  (decomposition-type-case value
                           :none ""
                           :canonical ""
                           :compat "<compat>"
                           :circle "<circle>"
                           :final "<final>"
                           :font "<font>"
                           :fraction "<fraction>"
                           :initial "<initial>"
                           :isolated "<isolated>"
                           :medial "<medial>"
                           :narrow "<narrow>"
                           :nobreak "<noBreak>"
                           :small "<small>"
                           :square "<square>"
                           :sub "<sub>"
                           :super "<super>"
                           :vertical "<vertical>"
                           :wide "<wide>")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns decomposition-type
  :property "Decomposition_Type"
  :value-type decomposition-type
  :value-pred decomposition-type-p
  :value-fix decomposition-type-fix
  :default (decomposition-type-none))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-type-run-table
  :short "Write a list of runs of @('Decomposition_Type') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the long name of the value, as a string
     (see @(tsee decomposition-type-name)):")
   (xdoc::codeblock
    "(decomposition-type-run-table"
    " (#x0000 #x009F \"None\")"
    " (#x00A0 #x00A0 \"Nobreak\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *decomposition-type-constructors*
    '(("None" . decomposition-type-none)
      ("Canonical" . decomposition-type-canonical)
      ("Compat" . decomposition-type-compat)
      ("Circle" . decomposition-type-circle)
      ("Final" . decomposition-type-final)
      ("Font" . decomposition-type-font)
      ("Fraction" . decomposition-type-fraction)
      ("Initial" . decomposition-type-initial)
      ("Isolated" . decomposition-type-isolated)
      ("Medial" . decomposition-type-medial)
      ("Narrow" . decomposition-type-narrow)
      ("Nobreak" . decomposition-type-nobreak)
      ("Small" . decomposition-type-small)
      ("Square" . decomposition-type-square)
      ("Sub" . decomposition-type-sub)
      ("Super" . decomposition-type-super)
      ("Vertical" . decomposition-type-vertical)
      ("Wide" . decomposition-type-wide)))

  (defmacro decomposition-type-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *decomposition-type-constructors*
                              'decomposition-type-run
                              'decomposition-type-run-table))))
