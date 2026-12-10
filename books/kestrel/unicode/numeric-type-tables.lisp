; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "runs")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ numeric-type-tables
  :parents (tables)
  :short "The values of the @('Numeric_Type') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Numeric_Type') property tells,
     for each code point,
     whether the character is used as a number, and how
     [Unicode, Section 4.6] [UAX #44, Table 9].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum numeric-type
  :short "Fixtype of the values of the @('Numeric_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The four values, with the long names
     that the file @('extracted/DerivedNumericType.txt')
     of the Unicode Character Database uses, are:")
   (xdoc::ul
    (xdoc::li "@('None'):
               the characters that are not used as numbers;
               this is the default value.")
    (xdoc::li "@('Decimal'):
               the digits of a system that writes numbers
               with ten digits and a radix of ten,
               such as U+0030 DIGIT ZERO
               and U+0660 ARABIC-INDIC DIGIT ZERO.")
    (xdoc::li "@('Digit'):
               the variants of the decimal digits
               that need special handling,
               such as U+00B2 SUPERSCRIPT TWO.")
    (xdoc::li "@('Numeric'):
               the other characters that have a numeric value,
               such as U+00BD VULGAR FRACTION ONE HALF,
               U+2167 ROMAN NUMERAL EIGHT
               and the ideograph U+4E94, which stands for five."))
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('numeric-type-') followed by the name of the value
     in lower case: for example, @('(numeric-type-decimal)').
     The recognizer of the type is @('numeric-type-p'),
     its fixer is @('numeric-type-fix'),
     and its equivalence is @('numeric-type-equiv').
     The function @('numeric-type-kind')
     returns the keyword of a value, such as @(':decimal'),
     and the macro @('numeric-type-case')
     distinguishes the values by their keywords."))
  (:none ())
  (:decimal ())
  (:digit ())
  (:numeric ())
  :pred numeric-type-p)

;;;;;;;;;;;;;;;;;;;;

(define numeric-type-name ((value numeric-type-p))
  :returns (name stringp)
  :short "The long name of a value of the @('Numeric_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the data lines of the file @('extracted/DerivedNumericType.txt')
     of the Unicode Character Database."))
  (numeric-type-case value
                     :none "None"
                     :decimal "Decimal"
                     :digit "Digit"
                     :numeric "Numeric")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns numeric-type
  :property "Numeric_Type"
  :value-type numeric-type
  :value-pred numeric-type-p
  :value-fix numeric-type-fix
  :default (numeric-type-none))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection numeric-type-run-table
  :short "Write a list of runs of @('Numeric_Type') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the long name of the value, as a string
     (see @(tsee numeric-type-name)):")
   (xdoc::codeblock
    "(numeric-type-run-table"
    " (#x0000 #x002F \"None\")"
    " (#x0030 #x0039 \"Decimal\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *numeric-type-constructors*
    '(("None" . numeric-type-none)
      ("Decimal" . numeric-type-decimal)
      ("Digit" . numeric-type-digit)
      ("Numeric" . numeric-type-numeric)))

  (defmacro numeric-type-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *numeric-type-constructors*
                              'numeric-type-run
                              'numeric-type-run-table))))
