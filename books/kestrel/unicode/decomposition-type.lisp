; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "decomposition-type-tables")
(include-book "decompositions")
(include-book "general-category")

(include-book "data/v16.0.0/decomposition-type")
(include-book "data/v17.0.0/decomposition-type")
(include-book "data/v18.0.0/decomposition-type")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ decomposition-type-property
  :parents (unicode)
  :short "The @('Decomposition_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Decomposition_Type') tells of what kind
     the decomposition mapping of a character is
     [Unicode, Section 3.7] [UAX #44, Section 5.7.3 and Table 14]:
     @('None') if the character has no mapping,
     @('Canonical') if the mapping is a canonical one,
     and otherwise one of sixteen kinds of compatibility mapping,
     which tell what is lost when the character
     is replaced by its mapping.
     For example, the mapping of U+00B2 SUPERSCRIPT TWO
     to U+0032 DIGIT TWO has the kind @('Super'),
     and the mapping of U+2102 DOUBLE-STRUCK CAPITAL C
     to U+0043 LATIN CAPITAL LETTER C has the kind @('Font').
     See @(see decomposition-type-tables) for the values.")
   (xdoc::p
    "We take the property from the file
     @('extracted/DerivedDecompositionType.txt')
     of the Unicode Character Database, for each supported version.
     The mappings themselves come from the file @('UnicodeData.txt')
     (see @(tsee decomposition-mapping)),
     which writes the kind of a compatibility mapping
     as a tag before the mapping
     (see @(tsee decomposition-type-tag)).
     The tool that generates the tables checks,
     for each code point, that the tag is the one of the type.
     The theorems of @(see decomposition-type-theorems)
     relate the type to the mapping of this library.")
   (xdoc::p
    "Normalization does not use this property
     beyond whether a mapping is canonical:
     Normalization Forms KD and KC apply
     the compatibility mappings of every kind
     (see @(see normalization))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decomposition-type-runs ((ver versionp))
  :returns (runs decomposition-type-run-listp)
  :short "The @('Decomposition_Type') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *decomposition-type-v16.0.0*
                :v17.0.0 *decomposition-type-v17.0.0*
                :v18.0.0 *decomposition-type-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule decomposition-type-runs-cover-all-code-points
    (decomposition-type-run-list-covers-p
     0 #x10FFFF (decomposition-type-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree decomposition-type-tree
  :runs (decomposition-type-runs ver)
  :runs-name decomposition-type
  :enable (decomposition-type-runs)
  :short "The search tree of the runs of @('Decomposition_Type'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-decomposition-type ((cp code-point-p) (ver versionp))
  :returns (value decomposition-type-p)
  :short "The @('Decomposition_Type') of a code point,
          in a version of Unicode."
  (mbe :logic (decomposition-type-run-list-lookup
               cp (decomposition-type-runs ver))
       :exec (decomposition-type-range-tree-lookup
              cp (decomposition-type-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define decomposition-type-ranges ((value decomposition-type-p)
                                   (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Decomposition_Type'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (decomposition-type-run-list-ranges value (decomposition-type-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-decomposition-type-ranges
    (equal (code-point-in-ranges-p
            cp (decomposition-type-ranges value ver))
           (equal (code-point-decomposition-type cp ver)
                  (decomposition-type-fix value)))
    :enable (code-point-decomposition-type
             code-point-in-decomposition-type-run-list-ranges))

  (defruled equal-of-code-point-decomposition-type
    (equal (equal (code-point-decomposition-type cp ver) value)
           (and (decomposition-type-p value)
                (code-point-in-ranges-p
                 cp (decomposition-type-ranges value ver))))
    :enable code-point-in-decomposition-type-ranges
    :disable decomposition-type-ranges))

;;;;;;;;;;;;;;;;;;;;

(define decomposition-type-compatibility-p ((value decomposition-type-p))
  :returns (yes/no booleanp)
  :short "Check if a value of @('Decomposition_Type')
          is one of the sixteen kinds of compatibility mapping."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is neither @('None') nor @('Canonical')."))
  (not (member-eq (decomposition-type-kind value)
                  '(:none :canonical)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-type-theorems
  :short "The @('Decomposition_Type') of a code point
          tells whether it has a decomposition mapping
          and whether the mapping is canonical."
  :long
  (xdoc::topstring
   (xdoc::p
    "For every code point, in each supported version,
     with the two results of @(tsee decomposition-mapping):")
   (xdoc::ul
    (xdoc::li
     "The type is @('None') exactly when the code point has no mapping.")
    (xdoc::li
     "The type is @('Canonical') exactly when the mapping is canonical.")
    (xdoc::li
     "So the type is one of the sixteen kinds of compatibility mapping
      (see @(tsee decomposition-type-compatibility-p))
      exactly when the code point has a mapping that is not canonical.")
    (xdoc::li
     "If the type is not @('None'), the code point is assigned."))
   (xdoc::p
    "The type comes from one file and the mapping from another.
     We prove these by checking them on every code point,
     for each version;
     so adding a version checks them for that version."))

  (local
   (define type-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((type (code-point-decomposition-type cp ver))
          ((mv canonical mapping) (decomposition-mapping cp ver)))
       (and (equal (equal type (decomposition-type-none))
                   (not mapping))
            (equal (equal type (decomposition-type-canonical))
                   canonical)
            (or (equal type (decomposition-type-none))
                (assigned-p cp ver))))
     :hooks nil))

  (local
   (std::deflist type-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (type-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel type-ok-listp-of-all-code-points
    (type-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable type-ok-listp-of-cons)

  (defrulel type-ok-holds
    (type-ok cp ver)
    :rule-classes nil
    :use (:instance type-ok-when-member-equal-of-type-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable type-ok)

  (defruled code-point-decomposition-type-is-none
    (equal (equal (code-point-decomposition-type cp ver)
                  (decomposition-type-none))
           (not (mv-nth 1 (decomposition-mapping cp ver))))
    :enable type-ok
    :use type-ok-holds)

  (defruled code-point-decomposition-type-is-canonical
    (equal (equal (code-point-decomposition-type cp ver)
                  (decomposition-type-canonical))
           (mv-nth 0 (decomposition-mapping cp ver)))
    :enable type-ok
    :use type-ok-holds)

  (defruled decomposition-type-compatibility-p-of-code-point-decomposition-type
    (equal (decomposition-type-compatibility-p
            (code-point-decomposition-type cp ver))
           (and (not (mv-nth 0 (decomposition-mapping cp ver)))
                (mv-nth 1 (decomposition-mapping cp ver))
                t))
    :enable (type-ok
             decomposition-type-compatibility-p)
    :use (type-ok-holds
          (:instance lemma (x (code-point-decomposition-type cp ver))))
    :prep-lemmas
    ((defruled lemma
       (implies (decomposition-type-p x)
                (and (equal (equal (decomposition-type-kind x) :none)
                            (equal x (decomposition-type-none)))
                     (equal (equal (decomposition-type-kind x) :canonical)
                            (equal x (decomposition-type-canonical)))))
       :enable (decomposition-type-p
                decomposition-type-kind
                decomposition-type-none
                decomposition-type-canonical))))

  (defruled assigned-p-when-code-point-decomposition-type-not-none
    (implies (not (equal (code-point-decomposition-type cp ver)
                         (decomposition-type-none)))
             (assigned-p cp ver))
    :enable type-ok
    :use type-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-type-across-versions
  :short "The @('Decomposition_Type') and the decomposition mapping
          of a code point that is assigned in a version of Unicode
          are the same in every later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a row of the table of
     [Stability, Property Value Stability]:
     once a character is assigned,
     its decomposition mapping does not change.
     The theorem is about the supported versions,
     in the order of @(tsee version<=),
     and about both results of @(tsee decomposition-mapping).
     We check it on every code point, for each pair of versions;
     so adding a version checks it for that version.")
   (xdoc::p
    "The rules are disabled by default:
     they have a version in their hypotheses
     that is not in their left sides."))

  (local
   (define stable-ok ((cp code-point-p) (ver1 versionp) (ver2 versionp))
     :returns (yes/no booleanp)
     (or (not (version<= ver1 ver2))
         (and (equal (code-point-decomposition-type cp ver2)
                     (code-point-decomposition-type cp ver1))
              (equal (mv-list 2 (decomposition-mapping cp ver2))
                     (mv-list 2 (decomposition-mapping cp ver1))))
         (not (assigned-p cp ver1)))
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

  (defruled code-point-decomposition-type-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (code-point-decomposition-type cp ver2)
                    (code-point-decomposition-type cp ver1)))
    :enable stable-ok
    :disable stable-ok-holds
    :use stable-ok-holds)

  (defruled decomposition-mapping-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (and (equal (mv-nth 0 (decomposition-mapping cp ver2))
                         (mv-nth 0 (decomposition-mapping cp ver1)))
                  (equal (mv-nth 1 (decomposition-mapping cp ver2))
                         (mv-nth 1 (decomposition-mapping cp ver1)))))
    :enable stable-ok
    :disable stable-ok-holds
    :use stable-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-type-examples
  :short "Examples of the @('Decomposition_Type') of code points:
          one for each of the eighteen values."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:")
   (xdoc::ul
    (xdoc::li "U+0041 LATIN CAPITAL LETTER A: @('None').")
    (xdoc::li "U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE
               and the Hangul syllable U+AC00: @('Canonical').")
    (xdoc::li "U+FB01 LATIN SMALL LIGATURE FI: @('Compat').")
    (xdoc::li "U+2460 CIRCLED DIGIT ONE: @('Circle').")
    (xdoc::li "U+FB51 ARABIC LETTER ALEF WASLA FINAL FORM: @('Final').")
    (xdoc::li "U+2102 DOUBLE-STRUCK CAPITAL C: @('Font').")
    (xdoc::li "U+00BD VULGAR FRACTION ONE HALF: @('Fraction').")
    (xdoc::li "U+FB54 ARABIC LETTER BEEH INITIAL FORM: @('Initial').")
    (xdoc::li "U+FB50 ARABIC LETTER ALEF WASLA ISOLATED FORM:
               @('Isolated').")
    (xdoc::li "U+FB55 ARABIC LETTER BEEH MEDIAL FORM: @('Medial').")
    (xdoc::li "U+FF61 HALFWIDTH IDEOGRAPHIC FULL STOP: @('Narrow').")
    (xdoc::li "U+00A0 NO-BREAK SPACE: @('Nobreak').")
    (xdoc::li "U+FE50 SMALL COMMA: @('Small').")
    (xdoc::li "U+3300 SQUARE APAATO: @('Square').")
    (xdoc::li "U+2082 SUBSCRIPT TWO: @('Sub').")
    (xdoc::li "U+00B2 SUPERSCRIPT TWO: @('Super').")
    (xdoc::li "U+FE10 PRESENTATION FORM FOR VERTICAL COMMA:
               @('Vertical').")
    (xdoc::li "U+FF21 FULLWIDTH LATIN CAPITAL LETTER A: @('Wide').")))

  (defrulel decomposition-type-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-decomposition-type #x0041 ver)
                  (decomposition-type-none))
           (equal (code-point-decomposition-type #x00C5 ver)
                  (decomposition-type-canonical))
           (equal (code-point-decomposition-type #xAC00 ver)
                  (decomposition-type-canonical))
           (equal (code-point-decomposition-type #xFB01 ver)
                  (decomposition-type-compat))
           (equal (code-point-decomposition-type #x2460 ver)
                  (decomposition-type-circle))
           (equal (code-point-decomposition-type #xFB51 ver)
                  (decomposition-type-final))
           (equal (code-point-decomposition-type #x2102 ver)
                  (decomposition-type-font))
           (equal (code-point-decomposition-type #x00BD ver)
                  (decomposition-type-fraction))
           (equal (code-point-decomposition-type #xFB54 ver)
                  (decomposition-type-initial))
           (equal (code-point-decomposition-type #xFB50 ver)
                  (decomposition-type-isolated))
           (equal (code-point-decomposition-type #xFB55 ver)
                  (decomposition-type-medial))
           (equal (code-point-decomposition-type #xFF61 ver)
                  (decomposition-type-narrow))
           (equal (code-point-decomposition-type #x00A0 ver)
                  (decomposition-type-nobreak))
           (equal (code-point-decomposition-type #xFE50 ver)
                  (decomposition-type-small))
           (equal (code-point-decomposition-type #x3300 ver)
                  (decomposition-type-square))
           (equal (code-point-decomposition-type #x2082 ver)
                  (decomposition-type-sub))
           (equal (code-point-decomposition-type #x00B2 ver)
                  (decomposition-type-super))
           (equal (code-point-decomposition-type #xFE10 ver)
                  (decomposition-type-vertical))
           (equal (code-point-decomposition-type #xFF21 ver)
                  (decomposition-type-wide))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule decomposition-type-examples
    (and (equal (code-point-decomposition-type #x0041 ver)
                (decomposition-type-none))
         (equal (code-point-decomposition-type #x00C5 ver)
                (decomposition-type-canonical))
         (equal (code-point-decomposition-type #xAC00 ver)
                (decomposition-type-canonical))
         (equal (code-point-decomposition-type #xFB01 ver)
                (decomposition-type-compat))
         (equal (code-point-decomposition-type #x2460 ver)
                (decomposition-type-circle))
         (equal (code-point-decomposition-type #xFB51 ver)
                (decomposition-type-final))
         (equal (code-point-decomposition-type #x2102 ver)
                (decomposition-type-font))
         (equal (code-point-decomposition-type #x00BD ver)
                (decomposition-type-fraction))
         (equal (code-point-decomposition-type #xFB54 ver)
                (decomposition-type-initial))
         (equal (code-point-decomposition-type #xFB50 ver)
                (decomposition-type-isolated))
         (equal (code-point-decomposition-type #xFB55 ver)
                (decomposition-type-medial))
         (equal (code-point-decomposition-type #xFF61 ver)
                (decomposition-type-narrow))
         (equal (code-point-decomposition-type #x00A0 ver)
                (decomposition-type-nobreak))
         (equal (code-point-decomposition-type #xFE50 ver)
                (decomposition-type-small))
         (equal (code-point-decomposition-type #x3300 ver)
                (decomposition-type-square))
         (equal (code-point-decomposition-type #x2082 ver)
                (decomposition-type-sub))
         (equal (code-point-decomposition-type #x00B2 ver)
                (decomposition-type-super))
         (equal (code-point-decomposition-type #xFE10 ver)
                (decomposition-type-vertical))
         (equal (code-point-decomposition-type #xFF21 ver)
                (decomposition-type-wide)))
    :rule-classes nil
    :use decomposition-type-examples-at-version-fix))
