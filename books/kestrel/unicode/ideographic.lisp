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
  :short "The @('Ideographic') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character has this property when it is considered
     an ideograph of Chinese, Japanese, Korean or Vietnamese,
     or another ideograph of a writing system related to Chinese,
     such as Tangut
     [UAX #44, Section 5.1, Table 9].
     An Egyptian hieroglyph, which is not of such a writing system,
     does not have it (see @(see ideographic-examples)).
     We take the property from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.")
   (xdoc::p
    "The property is informative.
     In the supported versions,
     a code point that has it in a version
     has it in the later versions:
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

(defsection ideographic-across-versions
  :short "A code point that is assigned in a version
          has the @('Ideographic') property in a later version
          exactly when it has it in that version."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the code points that gain the property in a later version
     are code points that the earlier version does not assign.
     The Unicode Standard does not promise this;
     the theorem is about the supported versions,
     and it is checked again when a version is added.
     It is disabled by default:
     it has a version in its hypotheses
     that is not in its left side."))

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
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection ideographic-examples
  :short "Examples of the @('Ideographic') property."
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
    "The property has 106,477 code points in Unicode 16.0.0,
     110,943 in Unicode 17.0.0 and 123,244 in Unicode 18.0.0."))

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

  (defrule ideographic-ranges-sizes
    (and (equal (range-list-size (ideographic-ranges (version-v16.0.0)))
                106477)
         (equal (range-list-size (ideographic-ranges (version-v17.0.0)))
                110943)
         (equal (range-list-size (ideographic-ranges (version-v18.0.0)))
                123244))
    :rule-classes nil))
