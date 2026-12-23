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

(defxdoc+ indic-positional-category-tables
  :parents (tables)
  :short "The values of the @('Indic_Positional_Category') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Indic_Positional_Category') property tells,
     for a dependent vowel or a similar sign
     of the scripts of India and Southeast Asia
     that the Unicode Character Database assesses as Indic,
     on which side of the consonant it is placed.
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum indic-positional-category
   (:right ())
   (:left ())
   (:visual-order-left ())
   (:left-and-right ())
   (:top ())
   (:bottom ())
   (:top-and-bottom ())
   (:top-and-right ())
   (:top-and-left ())
   (:top-and-left-and-right ())
   (:bottom-and-right ())
   (:bottom-and-left ())
   (:top-and-bottom-and-right ())
   (:top-and-bottom-and-left ())
   (:overstruck ())
   (:na ())
   :pred indic-positional-category-p))

(defxdoc indic-positional-category
  :parents (indic-positional-category-tables)
  :short "Fixtype of the values
          of the @('Indic_Positional_Category') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The sixteen values,
     in the order of the file @('IndicPositionalCategory.txt')
     of the Unicode Character Database,
     with the names that it uses, are
     @('Right'), @('Left'), @('Visual_Order_Left'), @('Left_And_Right'),
     @('Top'), @('Bottom'), @('Top_And_Bottom'), @('Top_And_Right'),
     @('Top_And_Left'), @('Top_And_Left_And_Right'), @('Bottom_And_Right'),
     @('Bottom_And_Left'), @('Top_And_Bottom_And_Right'),
     @('Top_And_Bottom_And_Left'), @('Overstruck'),
     and @('NA') (Not Applicable), which is the default value.
     The file describes what each value is;
     for example, @('Left') is a sign that is displayed
     to the left of the consonant after which it is stored,
     and @('Visual_Order_Left') is a sign that is displayed there
     and is stored before the consonant.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('indic-positional-category-') followed by the name of the value
     in lower case, with hyphens between its words:
     for example, @('(indic-positional-category-top-and-bottom)').
     The recognizer of the type is @('indic-positional-category-p'),
     its fixer is @('indic-positional-category-fix'),
     and its equivalence is @('indic-positional-category-equiv').
     The function @('indic-positional-category-kind')
     returns the keyword of a value, such as @(':top-and-bottom'),
     and the macro @('indic-positional-category-case')
     distinguishes the values by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 54 topics for this type,
     three of them for each value,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc indic-positional-category-p
  :parents (indic-positional-category)
  :short "Recognizer of the values of the type
          @(tsee indic-positional-category).")

;;;;;;;;;;;;;;;;;;;;

(define indic-positional-category-name ((value indic-positional-category-p))
  :returns (name stringp)
  :short "The name of a value of the @('Indic_Positional_Category') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the data lines of the file @('IndicPositionalCategory.txt')
     of the Unicode Character Database, and @('NA') for the default value,
     whose long name is @('Not_Applicable')."))
  (indic-positional-category-case
   value
   :right "Right"
   :left "Left"
   :visual-order-left "Visual_Order_Left"
   :left-and-right "Left_And_Right"
   :top "Top"
   :bottom "Bottom"
   :top-and-bottom "Top_And_Bottom"
   :top-and-right "Top_And_Right"
   :top-and-left "Top_And_Left"
   :top-and-left-and-right "Top_And_Left_And_Right"
   :bottom-and-right "Bottom_And_Right"
   :bottom-and-left "Bottom_And_Left"
   :top-and-bottom-and-right "Top_And_Bottom_And_Right"
   :top-and-bottom-and-left "Top_And_Bottom_And_Left"
   :overstruck "Overstruck"
   :na "NA")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns indic-positional-category
  :property "Indic_Positional_Category"
  :value-type indic-positional-category
  :value-pred indic-positional-category-p
  :value-fix indic-positional-category-fix
  :default (indic-positional-category-na))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection indic-positional-category-run-table
  :short "Write a list of runs of @('Indic_Positional_Category') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the value, as a string
     (see @(tsee indic-positional-category-name)):")
   (xdoc::codeblock
    "(indic-positional-category-run-table"
    " (#x0000 #x08FF \"NA\")"
    " (#x0900 #x0902 \"Top\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *indic-positional-category-constructors*
    '(("Right" . indic-positional-category-right)
      ("Left" . indic-positional-category-left)
      ("Visual_Order_Left" . indic-positional-category-visual-order-left)
      ("Left_And_Right" . indic-positional-category-left-and-right)
      ("Top" . indic-positional-category-top)
      ("Bottom" . indic-positional-category-bottom)
      ("Top_And_Bottom" . indic-positional-category-top-and-bottom)
      ("Top_And_Right" . indic-positional-category-top-and-right)
      ("Top_And_Left" . indic-positional-category-top-and-left)
      ("Top_And_Left_And_Right"
       . indic-positional-category-top-and-left-and-right)
      ("Bottom_And_Right" . indic-positional-category-bottom-and-right)
      ("Bottom_And_Left" . indic-positional-category-bottom-and-left)
      ("Top_And_Bottom_And_Right"
       . indic-positional-category-top-and-bottom-and-right)
      ("Top_And_Bottom_And_Left"
       . indic-positional-category-top-and-bottom-and-left)
      ("Overstruck" . indic-positional-category-overstruck)
      ("NA" . indic-positional-category-na)))

  (defmacro indic-positional-category-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *indic-positional-category-constructors*
                              'indic-positional-category-run
                              'indic-positional-category-run-table))))
