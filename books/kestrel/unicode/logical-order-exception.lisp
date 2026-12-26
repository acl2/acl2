; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "ranges")
(include-book "range-operations")
(include-book "general-category")
(include-book "scripts")

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ logical-order-exception
  :parents (unicode)
  :short "The @('Logical_Order_Exception') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the Thai, Lao, New Tai Lue and Tai Viet scripts,
     some vowels are displayed to the left of
     the consonant that begins their syllable,
     and they are stored before that consonant,
     in the order of the display
     [Unicode, Section 4.3.1].
     In many Indic scripts such a vowel is stored after the consonant,
     and it is moved to the left for display.
     The vowels of the four scripts that are stored before the consonant
     have this property [UAX #44, Section 5.1, Table 9].
     A process such as searching or sorting
     has to treat them specially.")
   (xdoc::p
    "We take the property from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.
     It has 19 code points, the same in all the supported versions:
     see the theorem @('logical-order-exception-ranges-alt-def').
     The Unicode Standard does not promise that;
     the theorem is checked again when a version is added.")
   (xdoc::p
    "Each of these code points is a letter,
     with the @('General_Category') @('Lo') (@('Other_Letter')),
     and its @('Script') is one of the four above:
     see @(see logical-order-exception-theorems).")
   (xdoc::p
    "[Unicode, Section 4.3.1] also says that these are the code points
     whose @('Indic_Positional_Category') is @('Visual_Order_Left').
     That is a theorem of the book of that property,
     which loads this one:
     see @(see indic-positional-category-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define logical-order-exception-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Logical_Order_Exception') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *logical-order-exception-v16.0.0*
                :v17.0.0 *logical-order-exception-v17.0.0*
                :v18.0.0 *logical-order-exception-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled logical-order-exception-ranges-alt-def
    (equal (logical-order-exception-ranges ver)
           (list (range #x0E40 #x0E44) ; THAI CHARACTER SARA E to ... MAIMALAI
                 (range #x0EC0 #x0EC4) ; LAO VOWEL SIGN E to ... AI
                 (range #x19B5 #x19B7) ; NEW TAI LUE VOWEL SIGN E to ... O
                 (range #x19BA #x19BA) ; NEW TAI LUE VOWEL SIGN AY
                 (range #xAAB5 #xAAB6) ; TAI VIET VOWEL E and ... O
                 (range #xAAB9 #xAAB9) ; TAI VIET VOWEL UEA
                 (range #xAABB #xAABC)))) ; TAI VIET VOWEL AUE and ... AY

  (defrule logical-order-exception-ranges-same-in-all-versions
    (equal (logical-order-exception-ranges ver1)
           (logical-order-exception-ranges ver2))
    :rule-classes nil
    :enable logical-order-exception-ranges-alt-def
    :disable logical-order-exception-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define logical-order-exception-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has
          the @('Logical_Order_Exception') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (logical-order-exception-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection logical-order-exception-theorems
  :short "A code point with the @('Logical_Order_Exception') property
          is a letter of the Thai, Lao, New Tai Lue or Tai Viet script."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its @('General_Category') is @('Lo') (@('Other_Letter')):
     it is not a combining mark.
     These are proved by evaluation on the tables, for each version."))

  (defrulel logical-order-exception-ranges-within-other-letter-ranges
    (ranges-within-ranges-p
     (logical-order-exception-ranges ver)
     (general-category-ranges (general-category-other-letter) ver))
    :enable (logical-order-exception-ranges
             general-category-ranges
             general-category-runs))

  (defrule code-point-general-category-when-logical-order-exception-p
    (implies (logical-order-exception-p cp ver)
             (equal (code-point-general-category cp ver)
                    (general-category-other-letter)))
    :enable (logical-order-exception-p
             equal-of-code-point-general-category
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-other-letter)))

  (defrulel logical-order-exception-ranges-within-script-ranges
    (ranges-within-ranges-p
     (logical-order-exception-ranges ver)
     (ranges-union
      (script-ranges (script-thai) ver)
      (ranges-union
       (script-ranges (script-lao) ver)
       (ranges-union
        (script-ranges (script-new-tai-lue) ver)
        (script-ranges (script-tai-viet) ver)))))
    :enable (logical-order-exception-ranges
             script-ranges
             script-runs))

  (defrule code-point-script-when-logical-order-exception-p
    (implies (logical-order-exception-p cp ver)
             (or (equal (code-point-script cp ver) (script-thai))
                 (equal (code-point-script cp ver) (script-lao))
                 (equal (code-point-script cp ver) (script-new-tai-lue))
                 (equal (code-point-script cp ver) (script-tai-viet))))
    :rule-classes nil
    :enable (logical-order-exception-p
             equal-of-code-point-script)
    :disable ((:e script-thai)
              (:e script-lao)
              (:e script-new-tai-lue)
              (:e script-tai-viet)
              code-point-in-ranges-p-when-ranges-within-ranges-p)
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (logical-order-exception-ranges ver))
                    (sups (ranges-union
                           (script-ranges (script-thai) ver)
                           (ranges-union
                            (script-ranges (script-lao) ver)
                            (ranges-union
                             (script-ranges (script-new-tai-lue) ver)
                             (script-ranges (script-tai-viet) ver))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection logical-order-exception-examples
  :short "Examples of the @('Logical_Order_Exception') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     U+0E40 THAI CHARACTER SARA E, U+0EC0 LAO VOWEL SIGN E,
     U+19B5 NEW TAI LUE VOWEL SIGN E and U+AAB5 TAI VIET VOWEL E
     have the property.
     U+0E01 THAI CHARACTER KO KAI,
     U+0E32 THAI CHARACTER SARA AA
     and U+093F DEVANAGARI VOWEL SIGN I do not."))

  (defrule logical-order-exception-p-examples
    (and (logical-order-exception-p #x0E40 ver)
         (logical-order-exception-p #x0EC0 ver)
         (logical-order-exception-p #x19B5 ver)
         (logical-order-exception-p #xAAB5 ver)
         (not (logical-order-exception-p #x0E01 ver))
         (not (logical-order-exception-p #x0E32 ver))
         (not (logical-order-exception-p #x093F ver))
         (equal (range-list-size (logical-order-exception-ranges ver))
                19))
    :rule-classes nil
    :enable (logical-order-exception-p
             logical-order-exception-ranges-alt-def)
    :disable logical-order-exception-ranges))
