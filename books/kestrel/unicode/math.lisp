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

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")
(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ math
  :parents (unicode)
  :short "The @('Math') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters with this property are those
     of mathematical notation
     [UAX #44, Section 5.1, Table 9]:
     the mathematical symbols, whose @('General_Category')
     is @('Sm') (@('Math_Symbol')),
     and the characters with the @('Other_Math') property,
     such as U+005E CIRCUMFLEX ACCENT,
     the Greek letter variants that mathematics uses,
     the mathematical alphanumeric symbols,
     the invisible operators such as U+2061 FUNCTION APPLICATION,
     and brackets such as U+2308 LEFT CEILING.
     The letter A, the digit 1 and U+0028 LEFT PARENTHESIS
     do not have it, and neither does U+002D HYPHEN-MINUS:
     see @(see math-examples).")
   (xdoc::p
    "@('Math') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version,
     and @('Other_Math') from the file @('PropList.txt').
     The first file says that the property is generated from
     @('Sm') and @('Other_Math');
     a theorem here checks it (see @(see math-derivation)).
     A code point that is assigned in a version
     has the property in a later supported version
     exactly when it has it in that version:
     see @(see math-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define math-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Math') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *math-v16.0.0*
                :v17.0.0 *math-v17.0.0*
                :v18.0.0 *math-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree math-tree
  :ranges (math-ranges ver)
  :enable (math-ranges)
  :short "The search tree of the ranges of the code points
          that have the @('Math') property,
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define math-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Math') property,
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (math-ranges ver))
       :exec (code-point-in-range-tree-p cp (math-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define other-math-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Other_Math') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *other-math-v16.0.0*
                :v17.0.0 *other-math-v17.0.0*
                :v18.0.0 *other-math-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define other-math-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Other_Math') property,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property is one of those
     from which @('Math') is derived:
     see @(see math)."))
  (code-point-in-ranges-p cp (other-math-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection math-derivation
  :short "@('Math') is the union of @('Sm') and @('Other_Math')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the derivation that the file @('DerivedCoreProperties.txt')
     and [UAX #44, Section 5.1, Table 9] state for the property.
     It is proved by evaluation on the tables, for each version:
     the ranges of the property are the union of the ranges
     of the value of @('General_Category')
     and of the ranges of @('Other_Math').
     No code point of @('Other_Math') has the @('General_Category')
     @('Sm'): the two parts of the union do not overlap."))

  (defrulel math-ranges-in-terms-of-other-properties
    (equal (math-ranges ver)
           (ranges-union
            (general-category-ranges (general-category-math-symbol) ver)
            (other-math-ranges ver)))
    :enable (math-ranges
             other-math-ranges
             general-category-ranges
             general-category-runs))

  (defruled math-p-in-terms-of-other-properties
    (equal (math-p cp ver)
           (or (equal (code-point-general-category cp ver)
                      (general-category-math-symbol))
               (other-math-p cp ver)))
    :enable (math-p
             other-math-p
             code-point-in-general-category-ranges)
    :disable ((:e general-category-math-symbol)))

  (defrulel other-math-ranges-disjoint-from-math-symbol-ranges
    (ranges-disjoint-from-ranges-p
     (other-math-ranges ver)
     (general-category-ranges (general-category-math-symbol) ver))
    :enable (other-math-ranges
             general-category-ranges
             general-category-runs))

  (defruled code-point-general-category-when-other-math-p
    (implies (other-math-p cp ver)
             (not (equal (code-point-general-category cp ver)
                         (general-category-math-symbol))))
    :enable (other-math-p
             equal-of-code-point-general-category
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p)
    :disable ((:e general-category-math-symbol))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection math-across-versions
  :short "A code point that is assigned in a version
          has the @('Math') property in a later version
          exactly when it has it in that version,
          and the same holds for @('Other_Math')."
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

  (defrulel math-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (math-ranges ver1)
                                     (math-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             math-ranges))

  (defrulel math-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (math-ranges ver2)
              (ranges-union
               (math-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             math-ranges
             general-category-ranges
             general-category-runs))

  (defruled math-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (math-p cp ver2)
                    (math-p cp ver1)))
    :enable (math-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (math-ranges ver2))
                    (sups (ranges-union
                           (math-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1)))))

  (defrulel other-math-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (other-math-ranges ver1)
                                     (other-math-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             other-math-ranges))

  (defrulel other-math-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (other-math-ranges ver2)
              (ranges-union
               (other-math-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             other-math-ranges
             general-category-ranges
             general-category-runs))

  (defruled other-math-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (other-math-p cp ver2)
                    (other-math-p cp ver1)))
    :enable (other-math-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (other-math-ranges ver2))
                    (sups (ranges-union
                           (other-math-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection math-examples
  :short "Examples of the @('Math') and @('Other_Math') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first examples hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "U+002B PLUS SIGN, U+003C LESS-THAN SIGN, U+2212 MINUS SIGN
      and U+221E INFINITY are mathematical symbols:
      they have @('Math') and not @('Other_Math').")
    (xdoc::li
     "U+005E CIRCUMFLEX ACCENT,
      U+03D5 GREEK PHI SYMBOL,
      U+1D400 MATHEMATICAL BOLD CAPITAL A,
      U+2061 FUNCTION APPLICATION
      and U+2308 LEFT CEILING have @('Other_Math'), and so @('Math').")
    (xdoc::li
     "The letter A, the digit 1, U+0028 LEFT PARENTHESIS,
      U+002A ASTERISK, U+002D HYPHEN-MINUS and U+002F SOLIDUS
      do not have @('Math')."))
   (xdoc::p
    "U+1D6A6 MATHEMATICAL ITALIC SMALL LIGATURE LONG S WITH DESCENDER S
     is added in Unicode 18.0.0, with @('Other_Math');
     in the earlier versions it is not assigned and does not have it.")
   (xdoc::p
    "@('Math') has 2,312 code points in Unicode 16.0.0,
     2,322 in Unicode 17.0.0 and 2,384 in Unicode 18.0.0."))

  (defrule math-p-examples
    (and (math-p #x002B ver)
         (not (other-math-p #x002B ver))
         (math-p #x003C ver)
         (not (other-math-p #x003C ver))
         (math-p #x2212 ver)
         (not (other-math-p #x2212 ver))
         (math-p #x221E ver)
         (not (other-math-p #x221E ver))
         (other-math-p #x005E ver)
         (other-math-p #x03D5 ver)
         (other-math-p #x1D400 ver)
         (other-math-p #x2061 ver)
         (other-math-p #x2308 ver)
         (math-p #x005E ver)
         (not (math-p #x0041 ver))
         (not (math-p #x0031 ver))
         (not (math-p #x0028 ver))
         (not (math-p #x002A ver))
         (not (math-p #x002D ver))
         (not (math-p #x002F ver)))
    :rule-classes nil
    :enable (math-p
             math-ranges
             other-math-p
             other-math-ranges))

  (defrule math-p-of-u+1d6a6-example
    (and (not (other-math-p #x1D6A6 (version-v17.0.0)))
         (not (assigned-p #x1D6A6 (version-v17.0.0)))
         (other-math-p #x1D6A6 (version-v18.0.0))
         (math-p #x1D6A6 (version-v18.0.0)))
    :rule-classes nil)

  (defrule math-ranges-sizes
    (and (equal (range-list-size (math-ranges (version-v16.0.0)))
                2312)
         (equal (range-list-size (math-ranges (version-v17.0.0)))
                2322)
         (equal (range-list-size (math-ranges (version-v18.0.0)))
                2384))
    :rule-classes nil))
