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

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ ideographic
  :parents (unicode)
  :short "The @('Ideographic') and @('Unified_Ideograph') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character has the @('Ideographic') property when it is considered
     an ideograph of Chinese, Japanese, Korean or Vietnamese,
     or another ideograph of a writing system related to Chinese,
     such as Tangut
     [UAX #44, Section 5.1, Table 9].
     An Egyptian hieroglyph, which is not of such a writing system,
     does not have it (see @(see ideographic-examples)).")
   (xdoc::p
    "The @('Unified_Ideograph') property gives
     the exact set of the CJK unified ideographs,
     where CJK stands for Chinese, Japanese and Korean
     [UAX #44, Section 5.1, Table 9].
     Every character that has it has @('Ideographic'),
     and not the other way round:
     see @(see unified-ideograph-theorems).
     No character that has it has a decomposition mapping,
     and an ideographic character that has a mapping
     is mapped to one unified ideograph:
     see @(see ideograph-decompositions).")
   (xdoc::p
    "We take the two properties from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.
     @('Ideographic') is informative and @('Unified_Ideograph') normative.
     In the supported versions,
     a code point that is assigned in a version
     has each property in a later version
     exactly when it has it in that version:
     see @(see ideographic-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ideographic-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Ideographic') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *ideographic-v16.0.0*
                :v17.0.0 *ideographic-v17.0.0*
                :v18.0.0 *ideographic-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ideographic-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Ideographic') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (ideographic-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define unified-ideograph-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Unified_Ideograph') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *unified-ideograph-v16.0.0*
                :v17.0.0 *unified-ideograph-v17.0.0*
                :v18.0.0 *unified-ideograph-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define unified-ideograph-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Unified_Ideograph') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (unified-ideograph-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection unified-ideograph-theorems
  :short "A character that has the @('Unified_Ideograph') property
          has the @('Ideographic') property,
          and its @('General_Category') is @('Lo')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first fact is stated in [UAX #44, Section 5.1, Table 9],
     which also says that some characters
     have @('Ideographic') and not @('Unified_Ideograph'):
     @(see ideographic-examples) has some.
     The second, with @('Lo') for @('Other_Letter'),
     is not stated there.
     Both are proved by evaluation on the tables, for each version:
     the ranges of the property are within other ranges."))

  (defrulel unified-ideograph-ranges-within-ideographic-ranges
    (ranges-within-ranges-p (unified-ideograph-ranges ver)
                            (ideographic-ranges ver))
    :enable (unified-ideograph-ranges
             ideographic-ranges))

  (defrule ideographic-p-when-unified-ideograph-p
    (implies (unified-ideograph-p cp ver)
             (ideographic-p cp ver))
    :enable (unified-ideograph-p
             ideographic-p
             code-point-in-ranges-p-when-ranges-within-ranges-p))

  (defrulel unified-ideograph-ranges-within-other-letter-ranges
    (ranges-within-ranges-p
     (unified-ideograph-ranges ver)
     (general-category-ranges (general-category-other-letter) ver))
    :enable (unified-ideograph-ranges
             general-category-ranges
             general-category-runs))

  (defruled code-point-general-category-when-unified-ideograph-p
    (implies (unified-ideograph-p cp ver)
             (equal (code-point-general-category cp ver)
                    (general-category-other-letter)))
    :enable (unified-ideograph-p
             equal-of-code-point-general-category
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-other-letter))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection ideographic-across-versions
  :short "A code point that is assigned in a version
          has the @('Ideographic') property in a later version
          exactly when it has it in that version,
          and the same holds for @('Unified_Ideograph')."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the code points that gain one of the properties in a later version
     are code points that the earlier version does not assign.
     The Unicode Standard does not promise this;
     the theorems are about the supported versions,
     and they are checked again when a version is added.
     They are disabled by default:
     they have a version in their hypotheses
     that is not in their left sides."))

  (defrulel ideographic-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (ideographic-ranges ver1)
                                     (ideographic-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             ideographic-ranges))

  (defrulel ideographic-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (ideographic-ranges ver2)
              (ranges-union
               (ideographic-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             ideographic-ranges
             general-category-ranges
             general-category-runs))

  (defruled ideographic-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (ideographic-p cp ver2)
                    (ideographic-p cp ver1)))
    :enable (ideographic-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (ideographic-ranges ver2))
                    (sups (ranges-union
                           (ideographic-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1)))))

  (defrulel unified-ideograph-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (unified-ideograph-ranges ver1)
                                     (unified-ideograph-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             unified-ideograph-ranges))

  (defrulel unified-ideograph-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (unified-ideograph-ranges ver2)
              (ranges-union
               (unified-ideograph-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             unified-ideograph-ranges
             general-category-ranges
             general-category-runs))

  (defruled unified-ideograph-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (unified-ideograph-p cp ver2)
                    (unified-ideograph-p cp ver1)))
    :enable (unified-ideograph-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (unified-ideograph-ranges ver2))
                    (sups (ranges-union
                           (unified-ideograph-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection ideographic-examples
  :short "Examples of the @('Ideographic')
          and @('Unified_Ideograph') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     The ideograph U+4E00, which stands for one,
     U+3007 IDEOGRAPHIC NUMBER ZERO
     and U+17000 TANGUT IDEOGRAPH-17000 have the property.
     U+3042 HIRAGANA LETTER A,
     U+AC00 HANGUL SYLLABLE GA,
     U+13000 EGYPTIAN HIEROGLYPH A001
     and U+0041 LATIN CAPITAL LETTER A do not.")
   (xdoc::p
    "U+4E00 has @('Unified_Ideograph'),
     and so does U+FA0E, which is in the block
     of the CJK compatibility ideographs and has no decomposition.
     U+F900, a CJK compatibility ideograph
     with a canonical decomposition,
     has @('Ideographic') and not @('Unified_Ideograph');
     so do U+3007 and U+17000.")
   (xdoc::p
    "@('Ideographic') has 106,477 code points in Unicode 16.0.0,
     110,943 in Unicode 17.0.0 and 123,244 in Unicode 18.0.0.
     @('Unified_Ideograph') has 97,680, 101,996 and 101,997."))

  (defrule ideographic-p-examples
    (and (ideographic-p #x4E00 ver)
         (ideographic-p #x3007 ver)
         (ideographic-p #x17000 ver)
         (not (ideographic-p #x3042 ver))
         (not (ideographic-p #xAC00 ver))
         (not (ideographic-p #x13000 ver))
         (not (ideographic-p #x0041 ver)))
    :rule-classes nil
    :enable (ideographic-p
             ideographic-ranges))

  (defrule unified-ideograph-p-examples
    (and (unified-ideograph-p #x4E00 ver)
         (unified-ideograph-p #xFA0E ver)
         (ideographic-p #xF900 ver)
         (not (unified-ideograph-p #xF900 ver))
         (not (unified-ideograph-p #x3007 ver))
         (not (unified-ideograph-p #x17000 ver)))
    :rule-classes nil
    :enable (unified-ideograph-p
             unified-ideograph-ranges
             ideographic-p
             ideographic-ranges))

  (defrule ideographic-ranges-sizes
    (and (equal (range-list-size (ideographic-ranges (version-v16.0.0)))
                106477)
         (equal (range-list-size (ideographic-ranges (version-v17.0.0)))
                110943)
         (equal (range-list-size (ideographic-ranges (version-v18.0.0)))
                123244)
         (equal (range-list-size
                 (unified-ideograph-ranges (version-v16.0.0)))
                97680)
         (equal (range-list-size
                 (unified-ideograph-ranges (version-v17.0.0)))
                101996)
         (equal (range-list-size
                 (unified-ideograph-ranges (version-v18.0.0)))
                101997))
    :rule-classes nil))
