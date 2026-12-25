; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "numeric-type-tables")
(include-book "maps")
(include-book "map-value-ranges")
(include-book "decimal-digits")
(include-book "general-category")

(include-book "data/v16.0.0/numeric")
(include-book "data/v17.0.0/numeric")
(include-book "data/v18.0.0/numeric")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ numeric-properties
  :parents (unicode)
  :short "The @('Numeric_Type') and @('Numeric_Value') properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Numeric_Type') tells whether a character is used as a number,
     and in which of three ways:
     as a digit of a decimal system (@('Decimal')),
     as a variant of such a digit (@('Digit')),
     or in another way (@('Numeric')),
     as fractions, Roman numerals and some ideographs are
     [Unicode, Section 4.6] [UAX #44, Table 9].
     Every other code point has the value @('None').
     See @(see numeric-type-tables) for the values.
     @('Numeric_Value') is the number that the character stands for.
     It is a rational number:
     the value of U+00BD VULGAR FRACTION ONE HALF is 1/2,
     and the value of U+0F33 TIBETAN DIGIT HALF ZERO is -1/2.
     A code point has a @('Numeric_Value')
     exactly when its @('Numeric_Type') is not @('None').")
   (xdoc::p
    "We take the two properties from the files
     @('extracted/DerivedNumericType.txt')
     and @('extracted/DerivedNumericValues.txt')
     of the Unicode Character Database, for each supported version.
     These files have the values of fields 6 to 8
     of the file @('UnicodeData.txt')
     and those of the ideographs that stand for numbers,
     which come from the Unihan database.
     The tool that generates the tables checks,
     for each code point that @('UnicodeData.txt') lists,
     that the fields agree with the two files:
     field 6 has a value exactly when the type is @('Decimal'),
     field 7 exactly when it is @('Decimal') or @('Digit'),
     and field 8 is the value.")
   (xdoc::p
    "The decimal digits, with their values and the theorems about
     their systems of ten digits, are in @(see decimal-digits).
     The theorems here relate the two:
     see @(see numeric-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define numeric-type-runs ((ver versionp))
  :returns (runs numeric-type-run-listp)
  :short "The @('Numeric_Type') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *numeric-type-v16.0.0*
                :v17.0.0 *numeric-type-v17.0.0*
                :v18.0.0 *numeric-type-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule numeric-type-runs-cover-all-code-points
    (numeric-type-run-list-covers-p
     0 #x10FFFF (numeric-type-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree numeric-type-tree
  :runs (numeric-type-runs ver)
  :runs-name numeric-type
  :enable (numeric-type-runs)
  :short "The search tree of the runs of @('Numeric_Type'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-numeric-type ((cp code-point-p) (ver versionp))
  :returns (value numeric-type-p)
  :short "The @('Numeric_Type') of a code point,
          in a version of Unicode."
  (mbe :logic (numeric-type-run-list-lookup
               cp (numeric-type-runs ver))
       :exec (numeric-type-range-tree-lookup
              cp (numeric-type-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define numeric-type-ranges ((value numeric-type-p)
                             (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Numeric_Type'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (numeric-type-run-list-ranges value (numeric-type-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-numeric-type-ranges
    (equal (code-point-in-ranges-p cp (numeric-type-ranges value ver))
           (equal (code-point-numeric-type cp ver)
                  (numeric-type-fix value)))
    :enable (code-point-numeric-type
             code-point-in-numeric-type-run-list-ranges))

  (defruled equal-of-code-point-numeric-type
    (equal (equal (code-point-numeric-type cp ver) value)
           (and (numeric-type-p value)
                (code-point-in-ranges-p
                 cp (numeric-type-ranges value ver))))
    :enable code-point-in-numeric-type-ranges
    :disable numeric-type-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define numeric-values ((ver versionp))
  :returns (map numeric-value-mapp)
  :short "The map from the code points that have a @('Numeric_Value')
          to that value, in a version of Unicode."
  (version-case ver
                :v16.0.0 *numeric-value-v16.0.0*
                :v17.0.0 *numeric-value-v17.0.0*
                :v18.0.0 *numeric-value-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-point-numeric-value ((cp code-point-p) (ver versionp))
  :returns (value? rational-option-p)
  :short "The @('Numeric_Value') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is a rational number,
     or @('nil') for a code point that has no numeric value
     (the Unicode Character Database
     writes the value of such a code point as @('NaN')).
     The value 0 is not @('nil'):
     the result is not @('nil') exactly when
     the @('Numeric_Type') of the code point is not @('None')
     (see @(see numeric-theorems))."))
  (numeric-value-map-lookup cp (numeric-values ver))
  :hooks (:fix)

  ///

  (defrule rationalp-or-null-of-code-point-numeric-value
    (or (rationalp (code-point-numeric-value cp ver))
        (equal (code-point-numeric-value cp ver) nil))
    :rule-classes :type-prescription
    :disable (code-point-numeric-value
              rational-option-p-of-code-point-numeric-value)
    :enable rational-option-p
    :use rational-option-p-of-code-point-numeric-value))

;;;;;;;;;;;;;;;;;;;;

(define numeric-value-ranges ((value? rational-option-p) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Numeric_Value'), or that have none,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The argument is a number, or @('nil')
     for the code points that have no numeric value.
     The ranges are in normal form.
     They are computed from the whole map at each call
     (see @(tsee map-value-ranges)).
     The list is empty for a number that no code point has."))
  (map-value-ranges (rational-option-fix value?) nil (numeric-values ver))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-numeric-value-ranges
    (ranges-normalized-p ranges))

  (defruled code-point-in-numeric-value-ranges
    (equal (code-point-in-ranges-p cp (numeric-value-ranges value? ver))
           (equal (code-point-numeric-value cp ver)
                  (rational-option-fix value?)))
    :enable (code-point-numeric-value
             numeric-value-map-lookup)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection numeric-theorems
  :short "How @('Numeric_Type'), @('Numeric_Value'),
          the decimal digits and the @('General_Category') are related."
  :long
  (xdoc::topstring
   (xdoc::p
    "For every code point, in each supported version:")
   (xdoc::ul
    (xdoc::li
     "The code point has a @('Numeric_Value')
      exactly when its @('Numeric_Type') is not @('None').")
    (xdoc::li
     "Its @('Numeric_Type') is @('Decimal')
      exactly when it is a decimal digit
      (see @(tsee decimal-digit-p)),
      and then its @('Numeric_Value') is its value as a decimal digit.
      The two come from different files.
      With the theorems of @(see decimal-digit-theorems)
      and of @(see decimal-digit-relations),
      this gives two rows of the table of
      [Stability, Property Value Stability]:
      the code points of @('Decimal') are those
      whose @('General_Category') is @('Decimal_Number'),
      and they come in runs of ten with the values 0 to 9.")
    (xdoc::li
     "If its @('Numeric_Type') is @('Digit'),
      its @('Numeric_Value') is a whole number from 0 to 9.")
    (xdoc::li
     "If its @('General_Category') is @('Decimal_Number'),
      @('Letter_Number') or @('Other_Number')
      (abbreviated @('Nd'), @('Nl') and @('No')),
      its @('Numeric_Type') is not @('None').
      This is a row of the same table.
      The converse does not hold:
      the ideograph U+4E94, which stands for five,
      has the @('General_Category') @('Other_Letter').")
    (xdoc::li
     "If its @('Numeric_Type') is not @('None'), it is assigned."))
   (xdoc::p
    "We prove these by checking them on every code point,
     for each version;
     so adding a version checks them for that version.")
   (xdoc::p
    "One more row of that table says that
     no character is given the @('Numeric_Type') @('Digit') any more.
     In the supported versions,
     the code points of @('Digit') are the same in every version:
     128 code points, such as the superscript digits
     and the circled digits."))

  (local
   (define numeric-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((type (code-point-numeric-type cp ver))
          (value? (code-point-numeric-value cp ver))
          (category (code-point-general-category cp ver)))
       (and (iff value?
                 (not (equal type (numeric-type-none))))
            (equal (equal type (numeric-type-decimal))
                   (decimal-digit-p cp ver))
            (or (not (decimal-digit-p cp ver))
                (equal value? (decimal-digit-value cp ver)))
            (or (not (equal type (numeric-type-digit)))
                (digit-value-p value?))
            (or (not (member-equal category
                                   (list (general-category-decimal-number)
                                         (general-category-letter-number)
                                         (general-category-other-number))))
                (not (equal type (numeric-type-none))))
            (or (equal type (numeric-type-none))
                (assigned-p cp ver))))
     :hooks nil))

  (local
   (std::deflist numeric-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (numeric-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel numeric-ok-listp-of-all-code-points
    (numeric-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable numeric-ok-listp-of-cons)

  (defrulel numeric-ok-holds
    (numeric-ok cp ver)
    :rule-classes nil
    :use (:instance numeric-ok-when-member-equal-of-numeric-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable numeric-ok)

  (defrule code-point-numeric-value-iff-numeric-type-not-none
    (iff (code-point-numeric-value cp ver)
         (not (equal (code-point-numeric-type cp ver)
                     (numeric-type-none))))
    :enable numeric-ok
    :use numeric-ok-holds)

  (defruled decimal-digit-p-in-terms-of-code-point-numeric-type
    (equal (decimal-digit-p cp ver)
           (equal (code-point-numeric-type cp ver)
                  (numeric-type-decimal)))
    :enable numeric-ok
    :use numeric-ok-holds)

  (defruled code-point-numeric-value-when-decimal-digit-p
    (implies (decimal-digit-p cp ver)
             (equal (code-point-numeric-value cp ver)
                    (decimal-digit-value cp ver)))
    :enable numeric-ok
    :use numeric-ok-holds)

  (defrule digit-value-p-of-code-point-numeric-value-when-digit
    (implies (equal (code-point-numeric-type cp ver)
                    (numeric-type-digit))
             (digit-value-p (code-point-numeric-value cp ver)))
    :enable numeric-ok
    :use numeric-ok-holds)

  (defruled code-point-numeric-type-when-general-category-is-number
    (implies (member-equal (code-point-general-category cp ver)
                           (list (general-category-decimal-number)
                                 (general-category-letter-number)
                                 (general-category-other-number)))
             (not (equal (code-point-numeric-type cp ver)
                         (numeric-type-none))))
    :enable numeric-ok
    :use numeric-ok-holds)

  (defruled assigned-p-when-code-point-numeric-type-not-none
    (implies (not (equal (code-point-numeric-type cp ver)
                         (numeric-type-none)))
             (assigned-p cp ver))
    :enable numeric-ok
    :use numeric-ok-holds)

  (defrule numeric-type-digit-ranges-same-in-all-versions
    (equal (numeric-type-ranges (numeric-type-digit) ver1)
           (numeric-type-ranges (numeric-type-digit) ver2))
    :rule-classes nil
    :enable (numeric-type-ranges
             numeric-type-runs))

  (defrule range-list-size-of-numeric-type-digit-ranges
    (equal (range-list-size
            (numeric-type-ranges (numeric-type-digit) ver))
           128)
    :enable (numeric-type-ranges
             numeric-type-runs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection numeric-across-versions
  :short "A code point that has a @('Numeric_Type') other than @('None')
          in a version of Unicode
          has the same type and the same @('Numeric_Value')
          in every later version,
          with one exception for the value."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the supported versions, in the order of @(tsee version<=),
     the exception is the ideograph U+5146:
     its @('Numeric_Value') is one million in Unicode 16.0.0
     and a million millions in 17.0.0 and 18.0.0.
     This is a fact about these versions,
     not a promise of the Unicode Standard,
     whose stability policies do not speak of the @('Numeric_Value').
     We check it on every code point, for each pair of versions.
     So when a version is added
     that changes the type or the value of another character,
     the check fails,
     and the other character has to be added to the statement.")
   (xdoc::p
    "A character whose type is @('None') can be given another type
     in a later version, long after it is assigned.
     Eight cuneiform signs that are assigned in Unicode 16.0.0,
     of which U+12038 CUNEIFORM SIGN ASH is the first,
     have the type @('None') there
     and the type @('Numeric') from 17.0.0 on;
     and so do two ideographs, U+32403 and U+324DF, from 18.0.0 on.
     The last theorem has an example of each.")
   (xdoc::p
    "The first two rules are disabled by default:
     they have a version in their hypotheses
     that is not in their left sides."))

  (local
   (define stable-ok ((cp code-point-p) (ver1 versionp) (ver2 versionp))
     :returns (yes/no booleanp)
     (or (not (version<= ver1 ver2))
         (equal (code-point-numeric-type cp ver1) (numeric-type-none))
         (and (equal (code-point-numeric-type cp ver2)
                     (code-point-numeric-type cp ver1))
              (or (equal (code-point-numeric-value cp ver2)
                         (code-point-numeric-value cp ver1))
                  (equal (code-point-fix cp) #x5146))))
     :hooks nil))

  (local
   (std::deflist stable-ok-listp (x ver1 ver2)
     :guard (and (code-point-listp x)
                 (versionp ver1)
                 (versionp ver2))
     (stable-ok x ver1 ver2)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel stable-ok-listp-of-all-code-points
    (stable-ok-listp (all-code-points) (version-fix ver1) (version-fix ver2))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable stable-ok-listp-of-cons)

  (defrulel stable-ok-holds
    (stable-ok cp ver1 ver2)
    :enable stable-ok
    :use (:instance stable-ok-when-member-equal-of-stable-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver1 (version-fix ver1))
                    (ver2 (version-fix ver2))))

  (defruled code-point-numeric-type-of-later-version
    (implies (and (version<= ver1 ver2)
                  (not (equal (code-point-numeric-type cp ver1)
                              (numeric-type-none))))
             (equal (code-point-numeric-type cp ver2)
                    (code-point-numeric-type cp ver1)))
    :enable stable-ok
    :disable stable-ok-holds
    :use stable-ok-holds)

  (defruled code-point-numeric-value-of-later-version
    (implies (and (version<= ver1 ver2)
                  (code-point-numeric-value cp ver1)
                  (not (equal (code-point-fix cp) #x5146)))
             (equal (code-point-numeric-value cp ver2)
                    (code-point-numeric-value cp ver1)))
    :enable stable-ok
    :disable stable-ok-holds
    :use stable-ok-holds)

  (defrule numeric-changes-across-versions-examples
    (and (equal (code-point-numeric-value #x5146 (version-v16.0.0))
                1000000)
         (equal (code-point-numeric-value #x5146 (version-v17.0.0))
                1000000000000)
         (equal (code-point-numeric-value #x5146 (version-v18.0.0))
                1000000000000)
         (assigned-p #x12038 (version-v16.0.0))
         (equal (code-point-numeric-type #x12038 (version-v16.0.0))
                (numeric-type-none))
         (equal (code-point-numeric-type #x12038 (version-v17.0.0))
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x12038 (version-v17.0.0))
                1)
         (assigned-p #x32403 (version-v17.0.0))
         (equal (code-point-numeric-type #x32403 (version-v17.0.0))
                (numeric-type-none))
         (equal (code-point-numeric-type #x32403 (version-v18.0.0))
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x32403 (version-v18.0.0))
                200))
    :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection numeric-examples
  :short "Examples of the @('Numeric_Type')
          and of the @('Numeric_Value') of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+0041 LATIN CAPITAL LETTER A has the type @('None') and no value;
     U+0667 ARABIC-INDIC DIGIT SEVEN has the type @('Decimal')
     and the value 7;
     U+00B2 SUPERSCRIPT TWO has the type @('Digit') and the value 2;
     and these have the type @('Numeric'):
     U+00BD VULGAR FRACTION ONE HALF, with the value 1/2;
     U+0F33 TIBETAN DIGIT HALF ZERO, with the value -1/2,
     the only value below zero;
     U+2167 ROMAN NUMERAL EIGHT, with the value 8;
     U+3007 IDEOGRAPHIC NUMBER ZERO, with the value 0;
     the ideograph U+4E94, with the value 5;
     and the ideograph U+4EAC, with the value ten thousand million millions,
     the greatest value."))

  (defrulel numeric-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-numeric-type #x0041 ver)
                  (numeric-type-none))
           (equal (code-point-numeric-value #x0041 ver) nil)
           (equal (code-point-numeric-type #x0667 ver)
                  (numeric-type-decimal))
           (equal (code-point-numeric-value #x0667 ver) 7)
           (equal (code-point-numeric-type #x00B2 ver)
                  (numeric-type-digit))
           (equal (code-point-numeric-value #x00B2 ver) 2)
           (equal (code-point-numeric-type #x00BD ver)
                  (numeric-type-numeric))
           (equal (code-point-numeric-value #x00BD ver) 1/2)
           (equal (code-point-numeric-type #x0F33 ver)
                  (numeric-type-numeric))
           (equal (code-point-numeric-value #x0F33 ver) -1/2)
           (equal (code-point-numeric-type #x2167 ver)
                  (numeric-type-numeric))
           (equal (code-point-numeric-value #x2167 ver) 8)
           (equal (code-point-numeric-type #x3007 ver)
                  (numeric-type-numeric))
           (equal (code-point-numeric-value #x3007 ver) 0)
           (equal (code-point-numeric-type #x4E94 ver)
                  (numeric-type-numeric))
           (equal (code-point-numeric-value #x4E94 ver) 5)
           (equal (code-point-numeric-type #x4EAC ver)
                  (numeric-type-numeric))
           (equal (code-point-numeric-value #x4EAC ver)
                  10000000000000000)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule numeric-examples
    (and (equal (code-point-numeric-type #x0041 ver)
                (numeric-type-none))
         (equal (code-point-numeric-value #x0041 ver) nil)
         (equal (code-point-numeric-type #x0667 ver)
                (numeric-type-decimal))
         (equal (code-point-numeric-value #x0667 ver) 7)
         (equal (code-point-numeric-type #x00B2 ver)
                (numeric-type-digit))
         (equal (code-point-numeric-value #x00B2 ver) 2)
         (equal (code-point-numeric-type #x00BD ver)
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x00BD ver) 1/2)
         (equal (code-point-numeric-type #x0F33 ver)
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x0F33 ver) -1/2)
         (equal (code-point-numeric-type #x2167 ver)
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x2167 ver) 8)
         (equal (code-point-numeric-type #x3007 ver)
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x3007 ver) 0)
         (equal (code-point-numeric-type #x4E94 ver)
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x4E94 ver) 5)
         (equal (code-point-numeric-type #x4EAC ver)
                (numeric-type-numeric))
         (equal (code-point-numeric-value #x4EAC ver)
                10000000000000000))
    :rule-classes nil
    :use numeric-examples-at-version-fix))
