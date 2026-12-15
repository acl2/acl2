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

(defxdoc+ vertical-orientation-tables
  :parents (tables)
  :short "The values of the @('Vertical_Orientation') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Vertical_Orientation') property tells,
     for each code point,
     how the character is oriented by default
     in a line of text that runs from top to bottom [UAX #50].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum vertical-orientation
  :short "Fixtype of the values of the @('Vertical_Orientation') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The four values, with the short names
     that the file @('VerticalOrientation.txt')
     of the Unicode Character Database uses
     and, in parentheses, their long names,
     in the order in which that file describes them, are:")
   (xdoc::ul
    (xdoc::li "@('U') (@('Upright')):
               the characters that are displayed upright,
               with the orientation that they have in the code charts,
               such as U+3042 HIRAGANA LETTER A.")
    (xdoc::li "@('R') (@('Rotated')):
               the characters that are displayed sideways,
               rotated 90 degrees clockwise
               from their orientation in the code charts,
               such as U+0041 LATIN CAPITAL LETTER A;
               this is the default value.")
    (xdoc::li "@('Tu') (@('Transformed_Upright')):
               the characters that need a different glyph
               in vertical text,
               and that are displayed upright if there is no such glyph,
               such as U+3001 IDEOGRAPHIC COMMA.")
    (xdoc::li "@('Tr') (@('Transformed_Rotated')):
               the characters that need a different glyph
               in vertical text,
               and that are displayed rotated if there is no such glyph,
               such as U+300C LEFT CORNER BRACKET."))
   (xdoc::p
    "[UAX #50] defines the values in its Section 3.1.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('vertical-orientation-') followed by the long name of the value
     in lower case, with hyphens for the underscores:
     for example, @('(vertical-orientation-transformed-upright)').
     The recognizer of the type is @('vertical-orientation-p'),
     its fixer is @('vertical-orientation-fix'),
     and its equivalence is @('vertical-orientation-equiv').
     The function @('vertical-orientation-kind')
     returns the keyword of a value, such as @(':transformed-upright'),
     and the macro @('vertical-orientation-case')
     distinguishes the values by their keywords."))
  (:upright ())
  (:rotated ())
  (:transformed-upright ())
  (:transformed-rotated ())
  :pred vertical-orientation-p)

;;;;;;;;;;;;;;;;;;;;

(define vertical-orientation-name ((value vertical-orientation-p))
  :returns (name stringp)
  :short "The short name of a value
          of the @('Vertical_Orientation') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the data lines of the file @('VerticalOrientation.txt')
     of the Unicode Character Database."))
  (vertical-orientation-case value
                             :upright "U"
                             :rotated "R"
                             :transformed-upright "Tu"
                             :transformed-rotated "Tr")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns vertical-orientation
  :property "Vertical_Orientation"
  :value-type vertical-orientation
  :value-pred vertical-orientation-p
  :value-fix vertical-orientation-fix
  :default (vertical-orientation-rotated))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection vertical-orientation-run-table
  :short "Write a list of runs of @('Vertical_Orientation') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the short name of the value, as a string
     (see @(tsee vertical-orientation-name)):")
   (xdoc::codeblock
    "(vertical-orientation-run-table"
    " (#x0000 #x00A6 \"R\")"
    " (#x00A7 #x00A7 \"U\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *vertical-orientation-constructors*
    '(("U" . vertical-orientation-upright)
      ("R" . vertical-orientation-rotated)
      ("Tu" . vertical-orientation-transformed-upright)
      ("Tr" . vertical-orientation-transformed-rotated)))

  (defmacro vertical-orientation-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *vertical-orientation-constructors*
                              'vertical-orientation-run
                              'vertical-orientation-run-table))))
