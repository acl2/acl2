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

(defxdoc+ hangul-syllable-type-tables
  :parents (tables)
  :short "The values of the @('Hangul_Syllable_Type') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Hangul_Syllable_Type') property tells,
     for each code point,
     whether it is a conjoining jamo of the Hangul script,
     and which kind,
     or a precomposed Hangul syllable, and which kind.
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum hangul-syllable-type
  :short "Fixtype of the values of the @('Hangul_Syllable_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The six values, with the short names
     that the file @('HangulSyllableType.txt')
     of the Unicode Character Database uses
     and, in parentheses, their long names, are:")
   (xdoc::ul
    (xdoc::li "@('L') (@('Leading_Jamo')):
               the leading consonants of the Hangul syllables,
               as conjoining jamo.")
    (xdoc::li "@('V') (@('Vowel_Jamo')):
               the vowels of the Hangul syllables,
               as conjoining jamo.")
    (xdoc::li "@('T') (@('Trailing_Jamo')):
               the trailing consonants of the Hangul syllables,
               as conjoining jamo.")
    (xdoc::li "@('LV') (@('LV_Syllable')):
               the precomposed Hangul syllables
               without a trailing consonant.")
    (xdoc::li "@('LVT') (@('LVT_Syllable')):
               the precomposed Hangul syllables
               with a trailing consonant.")
    (xdoc::li "@('NA') (@('Not_Applicable')):
               every other code point,
               which is the default value."))
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('hangul-syllable-type-') followed by the short name of the value
     in lower case:
     for example, @('(hangul-syllable-type-lv)').
     The recognizer of the type is @('hangul-syllable-type-p'),
     its fixer is @('hangul-syllable-type-fix'),
     and its equivalence is @('hangul-syllable-type-equiv').
     The function @('hangul-syllable-type-kind')
     returns the keyword of a value, such as @(':lv'),
     and the macro @('hangul-syllable-type-case')
     distinguishes the values by their keywords."))
  (:l ())
  (:v ())
  (:t ())
  (:lv ())
  (:lvt ())
  (:na ())
  :pred hangul-syllable-type-p)

;;;;;;;;;;;;;;;;;;;;

(define hangul-syllable-type-name ((value hangul-syllable-type-p))
  :returns (name stringp)
  :short "The short name of a value of the @('Hangul_Syllable_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the data lines of the file @('HangulSyllableType.txt')
     of the Unicode Character Database."))
  (hangul-syllable-type-case value
                             :l "L"
                             :v "V"
                             :t "T"
                             :lv "LV"
                             :lvt "LVT"
                             :na "NA")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns hangul-syllable-type
  :property "Hangul_Syllable_Type"
  :value-type hangul-syllable-type
  :value-pred hangul-syllable-type-p
  :value-fix hangul-syllable-type-fix
  :default (hangul-syllable-type-na))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection hangul-syllable-type-run-table
  :short "Write a list of runs of @('Hangul_Syllable_Type') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the short name of the value, as a string
     (see @(tsee hangul-syllable-type-name)):")
   (xdoc::codeblock
    "(hangul-syllable-type-run-table"
    " (#x0000 #x10FF \"NA\")"
    " (#x1100 #x115F \"L\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *hangul-syllable-type-constructors*
    '(("L" . hangul-syllable-type-l)
      ("V" . hangul-syllable-type-v)
      ("T" . hangul-syllable-type-t)
      ("LV" . hangul-syllable-type-lv)
      ("LVT" . hangul-syllable-type-lvt)
      ("NA" . hangul-syllable-type-na)))

  (defmacro hangul-syllable-type-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *hangul-syllable-type-constructors*
                              'hangul-syllable-type-run
                              'hangul-syllable-type-run-table))))
