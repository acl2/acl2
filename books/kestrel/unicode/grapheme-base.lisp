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
(include-book "grapheme-extend")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-base
  :parents (unicode)
  :short "The @('Grapheme_Base') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard defines a grapheme base
     as a character with this property,
     or a standard Korean syllable block
     [Unicode, Section 3.6.3, D58]:
     it is what a nonspacing mark is applied to.
     The characters with the property are the assigned characters
     that are not controls, format characters, surrogates,
     private-use characters, line separators or paragraph separators,
     and that do not have the @('Grapheme_Extend') property
     (see @(see grapheme-extend)).
     So the letters, the digits, the punctuation, the symbols,
     the spaces and most spacing marks have it.")
   (xdoc::p
    "@('Grapheme_Base') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version.
     That file and [UAX #44, Section 5.1, Table 9]
     say what the property is generated from;
     a theorem here checks it (see @(see grapheme-base-derivation)).
     A code point that is assigned in a version
     has the property in a later supported version
     exactly when it has it in that version:
     see @(see grapheme-base-across-versions).")
   (xdoc::p
    "The rules for the grapheme clusters [UAX #29]
     do not use this property
     (see @(see grapheme-cluster-break-property))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-base-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Grapheme_Base') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *grapheme-base-v16.0.0*
                :v17.0.0 *grapheme-base-v17.0.0*
                :v18.0.0 *grapheme-base-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree grapheme-base-tree
  :ranges (grapheme-base-ranges ver)
  :enable (grapheme-base-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Grapheme_Base') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define grapheme-base-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Grapheme_Base') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (grapheme-base-ranges ver))
       :exec (code-point-in-range-tree-p cp (grapheme-base-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-base-derivation
  :short "@('Grapheme_Base') is all the code points
          without seven values of @('General_Category')
          and without @('Grapheme_Extend')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('DerivedCoreProperties.txt')
     and [UAX #44, Section 5.1, Table 9]
     say that the property is generated from
     the code points from U+0000 to U+10FFFF,
     without those whose @('General_Category') is
     @('Cc') (@('Control')), @('Cf') (@('Format')),
     @('Cs') (@('Surrogate')), @('Co') (@('Private_Use')),
     @('Cn') (@('Unassigned')), @('Zl') (@('Line_Separator'))
     or @('Zp') (@('Paragraph_Separator')),
     and without those that have @('Grapheme_Extend').
     It is proved by evaluation on the tables, for each version.
     The theorem is disabled by default:
     it rewrites the property to other properties."))

  (defrulel grapheme-base-ranges-in-terms-of-other-properties
    (equal
     (grapheme-base-ranges ver)
     (ranges-difference
      (ranges-complement
       (ranges-union
        (general-category-ranges (general-category-control) ver)
        (ranges-union
         (general-category-ranges (general-category-format) ver)
         (ranges-union
          (general-category-ranges (general-category-surrogate) ver)
          (ranges-union
           (general-category-ranges (general-category-private-use) ver)
           (ranges-union
            (general-category-ranges (general-category-unassigned) ver)
            (ranges-union
             (general-category-ranges (general-category-line-separator)
                                      ver)
             (general-category-ranges
              (general-category-paragraph-separator) ver))))))))
      (grapheme-extend-ranges ver)))
    :enable (grapheme-base-ranges
             grapheme-extend-ranges
             general-category-ranges
             general-category-runs))

  (defruled grapheme-base-p-in-terms-of-other-properties
    (equal (grapheme-base-p cp ver)
           (b* ((gc (code-point-general-category cp ver)))
             (and (not (equal gc (general-category-control)))
                  (not (equal gc (general-category-format)))
                  (not (equal gc (general-category-surrogate)))
                  (not (equal gc (general-category-private-use)))
                  (not (equal gc (general-category-unassigned)))
                  (not (equal gc (general-category-line-separator)))
                  (not (equal gc (general-category-paragraph-separator)))
                  (not (grapheme-extend-p cp ver)))))
    :enable (grapheme-base-p
             grapheme-extend-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-control)
              (:e general-category-format)
              (:e general-category-surrogate)
              (:e general-category-private-use)
              (:e general-category-unassigned)
              (:e general-category-line-separator)
              (:e general-category-paragraph-separator)))

  (defrule assigned-p-when-grapheme-base-p
    (implies (grapheme-base-p cp ver)
             (assigned-p cp ver))
    :enable (grapheme-base-p-in-terms-of-other-properties
             assigned-p)
    :disable ((:e general-category-unassigned)))

  (defrule not-grapheme-extend-p-when-grapheme-base-p
    (implies (grapheme-base-p cp ver)
             (not (grapheme-extend-p cp ver)))
    :enable grapheme-base-p-in-terms-of-other-properties))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-base-across-versions
  :short "A code point that is assigned in a version
          has the @('Grapheme_Base') property in a later version
          exactly when it has it in that version."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the code points that gain the property in a later version
     are code points that the earlier version does not assign,
     and none loses it.
     The Unicode Standard does not promise this:
     the property is derived from the @('General_Category'),
     which can change
     (see @(see general-category-across-versions)).
     The theorem is about the supported versions,
     and it is checked again when a version is added.
     It is disabled by default:
     it has a version in its hypotheses
     that is not in its left side."))

  (defrulel grapheme-base-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (grapheme-base-ranges ver1)
                                     (grapheme-base-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             grapheme-base-ranges))

  (defrulel grapheme-base-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (grapheme-base-ranges ver2)
              (ranges-union
               (grapheme-base-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             grapheme-base-ranges
             general-category-ranges
             general-category-runs))

  (defruled grapheme-base-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (grapheme-base-p cp ver2)
                    (grapheme-base-p cp ver1)))
    :enable (grapheme-base-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (grapheme-base-ranges ver2))
                    (sups (ranges-union
                           (grapheme-base-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-base-examples
  :short "Examples of the @('Grapheme_Base') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     The letter A, the digit 1, U+0020 SPACE
     and U+0903 DEVANAGARI SIGN VISARGA, a spacing mark,
     have the property.
     These do not:
     U+0300 COMBINING GRAVE ACCENT, a nonspacing mark;
     U+FF9E HALFWIDTH KATAKANA VOICED SOUND MARK,
     a letter that has @('Grapheme_Extend');
     U+000A, a control;
     U+200B ZERO WIDTH SPACE, a format character;
     U+2028 LINE SEPARATOR;
     the surrogate U+D800;
     the private-use code point U+E000;
     and U+0378, which is not assigned.")
   (xdoc::p
    "The property has 152,730 code points in Unicode 16.0.0,
     157,494 in Unicode 17.0.0 and 170,464 in Unicode 18.0.0."))

  (defrule grapheme-base-p-examples
    (and (grapheme-base-p #x0041 ver)
         (grapheme-base-p #x0031 ver)
         (grapheme-base-p #x0020 ver)
         (grapheme-base-p #x0903 ver)
         (not (grapheme-base-p #x0300 ver))
         (not (grapheme-base-p #xFF9E ver))
         (grapheme-extend-p #xFF9E ver)
         (not (grapheme-base-p #x000A ver))
         (not (grapheme-base-p #x200B ver))
         (not (grapheme-base-p #x2028 ver))
         (not (grapheme-base-p #xD800 ver))
         (not (grapheme-base-p #xE000 ver))
         (not (grapheme-base-p #x0378 ver)))
    :rule-classes nil
    :enable (grapheme-base-p
             grapheme-base-ranges
             grapheme-extend-p
             grapheme-extend-ranges))

  (defrule grapheme-base-ranges-sizes
    (and (equal (range-list-size (grapheme-base-ranges (version-v16.0.0)))
                152730)
         (equal (range-list-size (grapheme-base-ranges (version-v17.0.0)))
                157494)
         (equal (range-list-size (grapheme-base-ranges (version-v18.0.0)))
                170464))
    :rule-classes nil))
