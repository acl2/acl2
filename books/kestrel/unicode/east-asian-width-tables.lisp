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

(defxdoc+ east-asian-width-tables
  :parents (tables)
  :short "The values of the @('East_Asian_Width') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('East_Asian_Width') property tells,
     for each code point,
     how wide the character is in East Asian legacy character sets
     and typography [UAX #11].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum east-asian-width
  :short "Fixtype of the values of the @('East_Asian_Width') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The six values, with the short names
     that the file @('EastAsianWidth.txt')
     of the Unicode Character Database uses
     and, in parentheses, their long names,
     in the order of their definitions ED2 to ED7 [UAX #11], are:")
   (xdoc::ul
    (xdoc::li "@('F') (@('Fullwidth')):
               the characters whose compatibility decomposition
               has the tag @('<wide>').")
    (xdoc::li "@('H') (@('Halfwidth')):
               the characters whose compatibility decomposition
               has the tag @('<narrow>'),
               and U+20A9 WON SIGN.")
    (xdoc::li "@('W') (@('Wide')):
               the other characters that are always wide,
               such as the ideographs,
               and the characters that have @('Emoji_Presentation'),
               except the regional indicators.")
    (xdoc::li "@('Na') (@('Narrow')):
               the characters that are always narrow
               and have a fullwidth or wide counterpart,
               such as ASCII.")
    (xdoc::li "@('A') (@('Ambiguous')):
               the characters that are wide in some contexts
               and narrow in others,
               such as the characters of the private use areas.")
    (xdoc::li "@('N') (@('Neutral')):
               every other code point,
               which is the default value."))
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('east-asian-width-') followed by the long name of the value
     in lower case:
     for example, @('(east-asian-width-ambiguous)').
     The recognizer of the type is @('east-asian-width-p'),
     its fixer is @('east-asian-width-fix'),
     and its equivalence is @('east-asian-width-equiv').
     The function @('east-asian-width-kind')
     returns the keyword of a value, such as @(':ambiguous'),
     and the macro @('east-asian-width-case')
     distinguishes the values by their keywords."))
  (:fullwidth ())
  (:halfwidth ())
  (:wide ())
  (:narrow ())
  (:ambiguous ())
  (:neutral ())
  :pred east-asian-width-p)

;;;;;;;;;;;;;;;;;;;;

(define east-asian-width-name ((value east-asian-width-p))
  :returns (name stringp)
  :short "The short name of a value of the @('East_Asian_Width') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the data lines of the file @('EastAsianWidth.txt')
     of the Unicode Character Database."))
  (east-asian-width-case value
                         :fullwidth "F"
                         :halfwidth "H"
                         :wide "W"
                         :narrow "Na"
                         :ambiguous "A"
                         :neutral "N")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns east-asian-width
  :property "East_Asian_Width"
  :value-type east-asian-width
  :value-pred east-asian-width-p
  :value-fix east-asian-width-fix
  :default (east-asian-width-neutral))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection east-asian-width-run-table
  :short "Write a list of runs of @('East_Asian_Width') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the short name of the value, as a string
     (see @(tsee east-asian-width-name)):")
   (xdoc::codeblock
    "(east-asian-width-run-table"
    " (#x0000 #x001F \"N\")"
    " (#x0020 #x007E \"Na\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *east-asian-width-constructors*
    '(("F" . east-asian-width-fullwidth)
      ("H" . east-asian-width-halfwidth)
      ("W" . east-asian-width-wide)
      ("Na" . east-asian-width-narrow)
      ("A" . east-asian-width-ambiguous)
      ("N" . east-asian-width-neutral)))

  (defmacro east-asian-width-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *east-asian-width-constructors*
                              'east-asian-width-run
                              'east-asian-width-run-table))))
