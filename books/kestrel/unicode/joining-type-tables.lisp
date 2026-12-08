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

(defxdoc+ joining-type-tables
  :parents (tables)
  :short "The values of the @('Joining_Type') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Joining_Type') property tells,
     for each code point,
     how the character joins with its neighbors
     in the scripts that join their letters,
     such as Arabic [Unicode, Section 9.2].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum joining-type
  :short "Fixtype of the values of the @('Joining_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The six values, with the short names
     that the file @('extracted/DerivedJoiningType.txt')
     of the Unicode Character Database uses
     and, in parentheses, their long names,
     in the order of the file @('ArabicShaping.txt'), are:")
   (xdoc::ul
    (xdoc::li "@('R') (@('Right_Joining')):
               the characters that join only on their right side,
               such as U+0627 ARABIC LETTER ALEF.")
    (xdoc::li "@('L') (@('Left_Joining')):
               the characters that join only on their left side.")
    (xdoc::li "@('D') (@('Dual_Joining')):
               the characters that join on both sides,
               such as U+0628 ARABIC LETTER BEH.")
    (xdoc::li "@('C') (@('Join_Causing')):
               the characters that make the characters next to them join
               with them, such as U+0640 ARABIC TATWEEL
               and U+200D ZERO WIDTH JOINER.")
    (xdoc::li "@('U') (@('Non_Joining')):
               the characters that do not join,
               such as U+200C ZERO WIDTH NON-JOINER;
               this is the default value.")
    (xdoc::li "@('T') (@('Transparent')):
               the characters that the joining of their neighbors
               goes through, such as the combining marks."))
   (xdoc::p
    "[Unicode, Section 9.2] describes how the characters of each type join.
     @('ArabicShaping.txt') adds that,
     in the scripts that are written from top to bottom,
     @('L') is joining at the bottom and @('R') joining at the top.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('joining-type-') followed by the long name of the value
     in lower case, with hyphens for the underscores:
     for example, @('(joining-type-dual-joining)').
     The recognizer of the type is @('joining-type-p'),
     its fixer is @('joining-type-fix'),
     and its equivalence is @('joining-type-equiv').
     The function @('joining-type-kind')
     returns the keyword of a value, such as @(':dual-joining'),
     and the macro @('joining-type-case')
     distinguishes the values by their keywords."))
  (:right-joining ())
  (:left-joining ())
  (:dual-joining ())
  (:join-causing ())
  (:non-joining ())
  (:transparent ())
  :pred joining-type-p)

;;;;;;;;;;;;;;;;;;;;

(define joining-type-name ((value joining-type-p))
  :returns (name stringp)
  :short "The short name of a value of the @('Joining_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the data lines of the file @('extracted/DerivedJoiningType.txt')
     of the Unicode Character Database."))
  (joining-type-case value
                     :right-joining "R"
                     :left-joining "L"
                     :dual-joining "D"
                     :join-causing "C"
                     :non-joining "U"
                     :transparent "T")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns joining-type
  :property "Joining_Type"
  :value-type joining-type
  :value-pred joining-type-p
  :value-fix joining-type-fix
  :default (joining-type-non-joining))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-type-run-table
  :short "Write a list of runs of @('Joining_Type') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the short name of the value, as a string
     (see @(tsee joining-type-name)):")
   (xdoc::codeblock
    "(joining-type-run-table"
    " (#x0000 #x00AC \"U\")"
    " (#x00AD #x00AD \"T\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *joining-type-constructors*
    '(("R" . joining-type-right-joining)
      ("L" . joining-type-left-joining)
      ("D" . joining-type-dual-joining)
      ("C" . joining-type-join-causing)
      ("U" . joining-type-non-joining)
      ("T" . joining-type-transparent)))

  (defmacro joining-type-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *joining-type-constructors*
                              'joining-type-run
                              'joining-type-run-table))))
