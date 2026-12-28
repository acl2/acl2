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
(include-book "range-trees")
(include-book "range-operations")
(include-book "general-category")

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ diacritics-and-extenders
  :parents (unicode)
  :short "The @('Diacritic') and @('Extender') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character has the @('Diacritic') property
     when it modifies the meaning of another character
     to which it applies:
     accent marks, tone marks and letters,
     and phonetic modifier letters are typical.
     A diacritic need not be a combining character,
     and a combining character need not be a diacritic.
     A character has the @('Extender') property
     when its main function is to extend
     the value of the alphabetic character before it
     or the shape of the characters next to it:
     length marks, repetition marks and the Arabic tatweel are typical
     [UAX #44, Section 5.1, Table 9].
     The tools that give the characters their default weights
     for the Unicode Collation Algorithm use both properties;
     that algorithm is in @(see collation).")
   (xdoc::p
    "We take the properties from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.
     Both are informative.
     How they change from a version to a later one
     is in @(see diacritics-and-extenders-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define diacritic-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Diacritic') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *diacritic-v16.0.0*
                :v17.0.0 *diacritic-v17.0.0*
                :v18.0.0 *diacritic-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree diacritic-tree
  :ranges (diacritic-ranges ver)
  :enable (diacritic-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Diacritic') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define diacritic-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Diacritic') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (diacritic-ranges ver))
       :exec (code-point-in-range-tree-p cp (diacritic-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define extender-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Extender') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *extender-v16.0.0*
                :v17.0.0 *extender-v17.0.0*
                :v18.0.0 *extender-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define extender-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Extender') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (extender-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection diacritics-and-extenders-across-versions
  :short "The @('Diacritic') and @('Extender') properties
          from a version of Unicode to a later one."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that has the @('Diacritic') property in a version
     has it in every later version.
     The converse does not hold for the assigned code points:
     U+05A2 HEBREW ACCENT ATNAH HAFUKH, which is assigned in 16.0.0,
     has the property from 17.0.0 on,
     and U+0656 ARABIC SUBSCRIPT ALEF from 18.0.0 on.")
   (xdoc::p
    "A code point that is assigned in a version
     has the @('Extender') property in a later version
     exactly when it has it in that version:
     the code points that gain the property
     are code points that the earlier version does not assign.")
   (xdoc::p
    "The Unicode Standard does not promise these facts;
     the theorems are about the supported versions,
     and are checked again when a version is added.
     The two about later versions are disabled by default:
     they have a version in their hypotheses
     that is not in their conclusions."))

  (defrulel diacritic-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (diacritic-ranges ver1)
                                     (diacritic-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             diacritic-ranges))

  (defruled diacritic-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (diacritic-p cp ver1))
             (diacritic-p cp ver2))
    :enable (diacritic-p
             code-point-in-ranges-p-when-ranges-within-ranges-p))

  (defrule diacritic-p-of-assigned-code-points-examples
    (and (assigned-p #x05A2 (version-v16.0.0))
         (not (diacritic-p #x05A2 (version-v16.0.0)))
         (diacritic-p #x05A2 (version-v17.0.0))
         (assigned-p #x0656 (version-v17.0.0))
         (not (diacritic-p #x0656 (version-v17.0.0)))
         (diacritic-p #x0656 (version-v18.0.0)))
    :rule-classes nil)

  (defrulel extender-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (extender-ranges ver1)
                                     (extender-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             extender-ranges))

  (defrulel extender-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (extender-ranges ver2)
              (ranges-union
               (extender-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             extender-ranges
             general-category-ranges
             general-category-runs))

  (defruled extender-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (extender-p cp ver2)
                    (extender-p cp ver1)))
    :enable (extender-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (extender-ranges ver2))
                    (sups (ranges-union
                           (extender-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection diacritics-and-extenders-examples
  :short "Examples of the @('Diacritic') and @('Extender') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "U+0301 COMBINING ACUTE ACCENT has @('Diacritic').
      So do U+005E CIRCUMFLEX ACCENT and U+00A8 DIAERESIS,
      which are not combining characters:
      their @('General_Category') is @('Sk') (@('Modifier_Symbol')).
      So does U+02B0 MODIFIER LETTER SMALL H.")
    (xdoc::li
     "U+20DD COMBINING ENCLOSING CIRCLE, a combining character,
      does not have @('Diacritic'),
      and the letter A does not.")
    (xdoc::li
     "U+0640 ARABIC TATWEEL, U+3005 IDEOGRAPHIC ITERATION MARK
      and U+0E46 THAI CHARACTER MAIYAMOK have @('Extender')
      and not @('Diacritic').
      U+00B7 MIDDLE DOT and
      U+30FC KATAKANA-HIRAGANA PROLONGED SOUND MARK have both.
      U+002D HYPHEN-MINUS has neither.")))

  (defrule diacritic-p-examples
    (and (diacritic-p #x0301 ver)
         (diacritic-p #x005E ver)
         (equal (code-point-general-category #x005E ver)
                (general-category-modifier-symbol))
         (diacritic-p #x00A8 ver)
         (equal (code-point-general-category #x00A8 ver)
                (general-category-modifier-symbol))
         (diacritic-p #x02B0 ver)
         (not (diacritic-p #x20DD ver))
         (equal (code-point-general-category #x20DD ver)
                (general-category-enclosing-mark))
         (not (diacritic-p #x0041 ver)))
    :rule-classes nil
    :enable (diacritic-p
             diacritic-ranges
             equal-of-code-point-general-category
             general-category-ranges
             general-category-runs))

  (defrule extender-p-examples
    (and (extender-p #x0640 ver)
         (not (diacritic-p #x0640 ver))
         (extender-p #x3005 ver)
         (not (diacritic-p #x3005 ver))
         (extender-p #x0E46 ver)
         (not (diacritic-p #x0E46 ver))
         (extender-p #x00B7 ver)
         (diacritic-p #x00B7 ver)
         (extender-p #x30FC ver)
         (diacritic-p #x30FC ver)
         (not (extender-p #x002D ver))
         (not (diacritic-p #x002D ver)))
    :rule-classes nil
    :enable (extender-p
             extender-ranges
             diacritic-p
             diacritic-ranges)))
