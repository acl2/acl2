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

(defxdoc+ indic-syllabic-category-tables
  :parents (tables)
  :short "The values of the @('Indic_Syllabic_Category') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Indic_Syllabic_Category') property tells,
     for each character of the scripts of India and Southeast Asia
     that the Unicode Character Database assesses as Indic,
     which part of a syllable it is.
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum indic-syllabic-category
   (:bindu ())
   (:visarga ())
   (:avagraha ())
   (:nukta ())
   (:virama ())
   (:pure-killer ())
   (:reordering-killer ())
   (:invisible-stacker ())
   (:vowel-independent ())
   (:vowel-dependent ())
   (:vowel ())
   (:consonant-placeholder ())
   (:consonant ())
   (:consonant-dead ())
   (:consonant-with-stacker ())
   (:consonant-prefixed ())
   (:consonant-preceding-repha ())
   (:consonant-initial-postfixed ())
   (:consonant-succeeding-repha ())
   (:consonant-subjoined ())
   (:consonant-medial ())
   (:consonant-final ())
   (:consonant-head-letter ())
   (:modifying-letter ())
   (:tone-letter ())
   (:tone-mark ())
   (:gemination-mark ())
   (:cantillation-mark ())
   (:register-shifter ())
   (:syllable-modifier ())
   (:consonant-killer ())
   (:non-joiner ())
   (:joiner ())
   (:number-joiner ())
   (:number ())
   (:brahmi-joining-number ())
   (:other ())
   :pred indic-syllabic-category-p))

(defxdoc indic-syllabic-category
  :parents (indic-syllabic-category-tables)
  :short "Fixtype of the values of the @('Indic_Syllabic_Category') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The thirty-seven values,
     in the order of the file @('IndicSyllabicCategory.txt')
     of the Unicode Character Database,
     with the names that it uses, are
     @('Bindu'), @('Visarga'), @('Avagraha'), @('Nukta'), @('Virama'),
     @('Pure_Killer'), @('Reordering_Killer'), @('Invisible_Stacker'),
     @('Vowel_Independent'), @('Vowel_Dependent'), @('Vowel'),
     @('Consonant_Placeholder'), @('Consonant'), @('Consonant_Dead'),
     @('Consonant_With_Stacker'), @('Consonant_Prefixed'),
     @('Consonant_Preceding_Repha'), @('Consonant_Initial_Postfixed'),
     @('Consonant_Succeeding_Repha'), @('Consonant_Subjoined'),
     @('Consonant_Medial'), @('Consonant_Final'), @('Consonant_Head_Letter'),
     @('Modifying_Letter'), @('Tone_Letter'), @('Tone_Mark'),
     @('Gemination_Mark'), @('Cantillation_Mark'), @('Register_Shifter'),
     @('Syllable_Modifier'), @('Consonant_Killer'), @('Non_Joiner'),
     @('Joiner'), @('Number_Joiner'), @('Number'), @('Brahmi_Joining_Number'),
     and @('Other'), which is the default value.
     The file describes what each value is;
     for example, @('Virama') is a sign that removes the vowel of a consonant
     and joins it to the next one,
     @('Consonant') is a consonant,
     and @('Vowel_Independent') is a vowel written on its own.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('indic-syllabic-category-') followed by the name of the value
     in lower case, with hyphens between its words:
     for example, @('(indic-syllabic-category-vowel-independent)').
     The recognizer of the type is @('indic-syllabic-category-p'),
     its fixer is @('indic-syllabic-category-fix'),
     and its equivalence is @('indic-syllabic-category-equiv').
     The function @('indic-syllabic-category-kind')
     returns the keyword of a value, such as @(':vowel-independent'),
     and the macro @('indic-syllabic-category-case')
     distinguishes the values by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 117 topics for this type,
     three of them for each value,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc indic-syllabic-category-p
  :parents (indic-syllabic-category)
  :short "Recognizer of the values of the type
          @(tsee indic-syllabic-category).")

;;;;;;;;;;;;;;;;;;;;

(define indic-syllabic-category-name ((value indic-syllabic-category-p))
  :returns (name stringp)
  :short "The name of a value of the @('Indic_Syllabic_Category') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value
     in the file @('IndicSyllabicCategory.txt')
     of the Unicode Character Database."))
  (indic-syllabic-category-case
   value
   :bindu "Bindu"
   :visarga "Visarga"
   :avagraha "Avagraha"
   :nukta "Nukta"
   :virama "Virama"
   :pure-killer "Pure_Killer"
   :reordering-killer "Reordering_Killer"
   :invisible-stacker "Invisible_Stacker"
   :vowel-independent "Vowel_Independent"
   :vowel-dependent "Vowel_Dependent"
   :vowel "Vowel"
   :consonant-placeholder "Consonant_Placeholder"
   :consonant "Consonant"
   :consonant-dead "Consonant_Dead"
   :consonant-with-stacker "Consonant_With_Stacker"
   :consonant-prefixed "Consonant_Prefixed"
   :consonant-preceding-repha "Consonant_Preceding_Repha"
   :consonant-initial-postfixed "Consonant_Initial_Postfixed"
   :consonant-succeeding-repha "Consonant_Succeeding_Repha"
   :consonant-subjoined "Consonant_Subjoined"
   :consonant-medial "Consonant_Medial"
   :consonant-final "Consonant_Final"
   :consonant-head-letter "Consonant_Head_Letter"
   :modifying-letter "Modifying_Letter"
   :tone-letter "Tone_Letter"
   :tone-mark "Tone_Mark"
   :gemination-mark "Gemination_Mark"
   :cantillation-mark "Cantillation_Mark"
   :register-shifter "Register_Shifter"
   :syllable-modifier "Syllable_Modifier"
   :consonant-killer "Consonant_Killer"
   :non-joiner "Non_Joiner"
   :joiner "Joiner"
   :number-joiner "Number_Joiner"
   :number "Number"
   :brahmi-joining-number "Brahmi_Joining_Number"
   :other "Other")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns indic-syllabic-category
  :property "Indic_Syllabic_Category"
  :value-type indic-syllabic-category
  :value-pred indic-syllabic-category-p
  :value-fix indic-syllabic-category-fix
  :default (indic-syllabic-category-other))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection indic-syllabic-category-run-table
  :short "Write a list of runs of @('Indic_Syllabic_Category') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the value, as a string
     (see @(tsee indic-syllabic-category-name)):")
   (xdoc::codeblock
    "(indic-syllabic-category-run-table"
    " (#x0000 #x00B1 \"Other\")"
    " (#x00B2 #x00B3 \"Syllable_Modifier\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *indic-syllabic-category-constructors*
    '(("Bindu" . indic-syllabic-category-bindu)
      ("Visarga" . indic-syllabic-category-visarga)
      ("Avagraha" . indic-syllabic-category-avagraha)
      ("Nukta" . indic-syllabic-category-nukta)
      ("Virama" . indic-syllabic-category-virama)
      ("Pure_Killer" . indic-syllabic-category-pure-killer)
      ("Reordering_Killer" . indic-syllabic-category-reordering-killer)
      ("Invisible_Stacker" . indic-syllabic-category-invisible-stacker)
      ("Vowel_Independent" . indic-syllabic-category-vowel-independent)
      ("Vowel_Dependent" . indic-syllabic-category-vowel-dependent)
      ("Vowel" . indic-syllabic-category-vowel)
      ("Consonant_Placeholder" . indic-syllabic-category-consonant-placeholder)
      ("Consonant" . indic-syllabic-category-consonant)
      ("Consonant_Dead" . indic-syllabic-category-consonant-dead)
      ("Consonant_With_Stacker"
       . indic-syllabic-category-consonant-with-stacker)
      ("Consonant_Prefixed" . indic-syllabic-category-consonant-prefixed)
      ("Consonant_Preceding_Repha"
       . indic-syllabic-category-consonant-preceding-repha)
      ("Consonant_Initial_Postfixed"
       . indic-syllabic-category-consonant-initial-postfixed)
      ("Consonant_Succeeding_Repha"
       . indic-syllabic-category-consonant-succeeding-repha)
      ("Consonant_Subjoined" . indic-syllabic-category-consonant-subjoined)
      ("Consonant_Medial" . indic-syllabic-category-consonant-medial)
      ("Consonant_Final" . indic-syllabic-category-consonant-final)
      ("Consonant_Head_Letter" . indic-syllabic-category-consonant-head-letter)
      ("Modifying_Letter" . indic-syllabic-category-modifying-letter)
      ("Tone_Letter" . indic-syllabic-category-tone-letter)
      ("Tone_Mark" . indic-syllabic-category-tone-mark)
      ("Gemination_Mark" . indic-syllabic-category-gemination-mark)
      ("Cantillation_Mark" . indic-syllabic-category-cantillation-mark)
      ("Register_Shifter" . indic-syllabic-category-register-shifter)
      ("Syllable_Modifier" . indic-syllabic-category-syllable-modifier)
      ("Consonant_Killer" . indic-syllabic-category-consonant-killer)
      ("Non_Joiner" . indic-syllabic-category-non-joiner)
      ("Joiner" . indic-syllabic-category-joiner)
      ("Number_Joiner" . indic-syllabic-category-number-joiner)
      ("Number" . indic-syllabic-category-number)
      ("Brahmi_Joining_Number" . indic-syllabic-category-brahmi-joining-number)
      ("Other" . indic-syllabic-category-other)))

  (defmacro indic-syllabic-category-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *indic-syllabic-category-constructors*
                              'indic-syllabic-category-run
                              'indic-syllabic-category-run-table))))
