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
(include-book "ideographic")

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ ideographic-description
  :parents (unicode)
  :short "The @('Radical'), @('IDS_Unary_Operator'),
          @('IDS_Binary_Operator') and @('IDS_Trinary_Operator')
          properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "An Ideographic Description Sequence, IDS for short,
     describes an ideograph by its parts and by how they are laid out
     [Unicode, Section 18.2].
     It is made of ideographs, of radicals and of other parts,
     each group of parts preceded by an operator
     that says how the parts are put together:
     a unary operator is followed by one part,
     a binary operator by two and a trinary operator by three.
     These four properties give the radicals and the operators
     [UAX #44, Section 5.1, Table 9];
     the ideographs are those of the @('Ideographic') property
     (see @(see ideographic)).
     The sequences themselves are not modeled here.")
   (xdoc::p
    "We take the properties from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.
     @('Radical') has 329 code points:
     U+2E80 to U+2E99, U+2E9B to U+2EF3 and U+2F00 to U+2FD5.
     There are two unary operators, thirteen binary operators
     and two trinary operators.
     The four properties are the same in all the supported versions:
     see the theorems with names ending in @('alt-def'),
     which list their ranges.
     The Unicode Standard does not promise that;
     the theorems are checked again when a version is added.")
   (xdoc::p
    "No code point has two of the four properties,
     and none of them has @('Ideographic'):
     see @(see ideographic-description-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define radical-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Radical') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *radical-v16.0.0*
                :v17.0.0 *radical-v17.0.0*
                :v18.0.0 *radical-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled radical-ranges-alt-def
    (equal (radical-ranges ver)
           (list (range #x2E80 #x2E99) ; CJK RADICAL REPEAT to ... RAP
                 (range #x2E9B #x2EF3) ; ... CHOKE to ... C-SIMPLIFIED TURTLE
                 (range #x2F00 #x2FD5)))) ; KANGXI RADICAL ONE to ... FLUTE

  (defrule radical-ranges-same-in-all-versions
    (equal (radical-ranges ver1)
           (radical-ranges ver2))
    :rule-classes nil
    :enable radical-ranges-alt-def
    :disable radical-ranges))

;;;;;;;;;;;;;;;;;;;;

(define ids-unary-operator-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('IDS_Unary_Operator') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *ids-unary-operator-v16.0.0*
                :v17.0.0 *ids-unary-operator-v17.0.0*
                :v18.0.0 *ids-unary-operator-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled ids-unary-operator-ranges-alt-def
    (equal (ids-unary-operator-ranges ver)
           ;; IDEOGRAPHIC DESCRIPTION CHARACTER HORIZONTAL REFLECTION
           ;; and ... ROTATION:
           (list (range #x2FFE #x2FFF))))

  (defrule ids-unary-operator-ranges-same-in-all-versions
    (equal (ids-unary-operator-ranges ver1)
           (ids-unary-operator-ranges ver2))
    :rule-classes nil
    :enable ids-unary-operator-ranges-alt-def
    :disable ids-unary-operator-ranges))

;;;;;;;;;;;;;;;;;;;;

(define ids-binary-operator-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('IDS_Binary_Operator') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *ids-binary-operator-v16.0.0*
                :v17.0.0 *ids-binary-operator-v17.0.0*
                :v18.0.0 *ids-binary-operator-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled ids-binary-operator-ranges-alt-def
    (equal (ids-binary-operator-ranges ver)
           ;; IDEOGRAPHIC DESCRIPTION CHARACTER LEFT TO RIGHT
           ;; and ... ABOVE TO BELOW;
           ;; ... FULL SURROUND to ... SURROUND FROM LOWER RIGHT;
           ;; and ... SUBTRACTION:
           (list (range #x2FF0 #x2FF1)
                 (range #x2FF4 #x2FFD)
                 (range #x31EF #x31EF))))

  (defrule ids-binary-operator-ranges-same-in-all-versions
    (equal (ids-binary-operator-ranges ver1)
           (ids-binary-operator-ranges ver2))
    :rule-classes nil
    :enable ids-binary-operator-ranges-alt-def
    :disable ids-binary-operator-ranges))

;;;;;;;;;;;;;;;;;;;;

(define ids-trinary-operator-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('IDS_Trinary_Operator') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *ids-trinary-operator-v16.0.0*
                :v17.0.0 *ids-trinary-operator-v17.0.0*
                :v18.0.0 *ids-trinary-operator-v18.0.0*)
  :hooks (:fix)

  ///

  (defruled ids-trinary-operator-ranges-alt-def
    (equal (ids-trinary-operator-ranges ver)
           ;; IDEOGRAPHIC DESCRIPTION CHARACTER LEFT TO MIDDLE AND RIGHT
           ;; and ... ABOVE TO MIDDLE AND BELOW:
           (list (range #x2FF2 #x2FF3))))

  (defrule ids-trinary-operator-ranges-same-in-all-versions
    (equal (ids-trinary-operator-ranges ver1)
           (ids-trinary-operator-ranges ver2))
    :rule-classes nil
    :enable ids-trinary-operator-ranges-alt-def
    :disable ids-trinary-operator-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define radical-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Radical') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (radical-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ids-unary-operator-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('IDS_Unary_Operator') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (ids-unary-operator-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ids-binary-operator-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('IDS_Binary_Operator') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (ids-binary-operator-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ids-trinary-operator-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('IDS_Trinary_Operator') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (ids-trinary-operator-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection ideographic-description-theorems
  :short "No code point has two of the properties
          @('Radical'), @('IDS_Unary_Operator'),
          @('IDS_Binary_Operator') and @('IDS_Trinary_Operator'),
          and none of them has @('Ideographic')."
  :long
  (xdoc::topstring
   (xdoc::p
    "So a character of an Ideographic Description Sequence
     is of one kind only: an operator of one arity,
     a radical or an ideograph.
     The Unicode Standard does not state these facts as such.
     The first follows from the ranges of the four properties,
     and the second is proved by evaluation on the tables,
     for each version."))

  (defrule at-most-one-ideographic-description-property
    (and (not (and (radical-p cp ver)
                   (ids-unary-operator-p cp ver)))
         (not (and (radical-p cp ver)
                   (ids-binary-operator-p cp ver)))
         (not (and (radical-p cp ver)
                   (ids-trinary-operator-p cp ver)))
         (not (and (ids-unary-operator-p cp ver)
                   (ids-binary-operator-p cp ver)))
         (not (and (ids-unary-operator-p cp ver)
                   (ids-trinary-operator-p cp ver)))
         (not (and (ids-binary-operator-p cp ver)
                   (ids-trinary-operator-p cp ver))))
    :rule-classes nil
    :enable (radical-p
             ids-unary-operator-p
             ids-binary-operator-p
             ids-trinary-operator-p
             radical-ranges-alt-def
             ids-unary-operator-ranges-alt-def
             ids-binary-operator-ranges-alt-def
             ids-trinary-operator-ranges-alt-def
             code-point-in-range-p)
    :disable (radical-ranges
              ids-unary-operator-ranges
              ids-binary-operator-ranges
              ids-trinary-operator-ranges))

  (defrulel ideographic-description-ranges-disjoint-from-ideographic-ranges
    (and (ranges-disjoint-from-ranges-p (radical-ranges ver)
                                        (ideographic-ranges ver))
         (ranges-disjoint-from-ranges-p (ids-unary-operator-ranges ver)
                                        (ideographic-ranges ver))
         (ranges-disjoint-from-ranges-p (ids-binary-operator-ranges ver)
                                        (ideographic-ranges ver))
         (ranges-disjoint-from-ranges-p (ids-trinary-operator-ranges ver)
                                        (ideographic-ranges ver)))
    :enable (radical-ranges
             ids-unary-operator-ranges
             ids-binary-operator-ranges
             ids-trinary-operator-ranges
             ideographic-ranges))

  (defrule not-ideographic-p-when-radical-p
    (implies (radical-p cp ver)
             (not (ideographic-p cp ver)))
    :enable (radical-p
             ideographic-p
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p))

  (defrule not-ideographic-p-when-ids-operator-p
    (implies (or (ids-unary-operator-p cp ver)
                 (ids-binary-operator-p cp ver)
                 (ids-trinary-operator-p cp ver))
             (not (ideographic-p cp ver)))
    :enable (ids-unary-operator-p
             ids-binary-operator-p
             ids-trinary-operator-p
             ideographic-p
             not-code-point-in-ranges-p-when-ranges-disjoint-from-ranges-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection ideographic-description-examples
  :short "Examples of the properties
          of the Ideographic Description Sequences."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     U+2F00 KANGXI RADICAL ONE and U+2E80 CJK RADICAL REPEAT
     have @('Radical');
     the unified ideograph U+4E00,
     which is the compatibility decomposition mapping of U+2F00
     (see @(see ideograph-decompositions)), does not,
     and U+2E9A, which is between the ranges of the radicals, does not.
     U+2FFE IDEOGRAPHIC DESCRIPTION CHARACTER HORIZONTAL REFLECTION
     is a unary operator,
     U+2FF0 IDEOGRAPHIC DESCRIPTION CHARACTER LEFT TO RIGHT
     and U+31EF IDEOGRAPHIC DESCRIPTION CHARACTER SUBTRACTION
     are binary operators,
     and U+2FF2 IDEOGRAPHIC DESCRIPTION CHARACTER LEFT TO MIDDLE AND RIGHT
     is a trinary operator.
     U+303E IDEOGRAPHIC VARIATION INDICATOR has none of the four."))

  (defrule ideographic-description-examples
    (and (radical-p #x2F00 ver)
         (radical-p #x2E80 ver)
         (not (radical-p #x4E00 ver))
         (not (radical-p #x2E9A ver))
         (ids-unary-operator-p #x2FFE ver)
         (ids-binary-operator-p #x2FF0 ver)
         (ids-binary-operator-p #x31EF ver)
         (ids-trinary-operator-p #x2FF2 ver)
         (not (radical-p #x303E ver))
         (not (ids-unary-operator-p #x303E ver))
         (not (ids-binary-operator-p #x303E ver))
         (not (ids-trinary-operator-p #x303E ver)))
    :rule-classes nil
    :enable (radical-p
             ids-unary-operator-p
             ids-binary-operator-p
             ids-trinary-operator-p
             radical-ranges-alt-def
             ids-unary-operator-ranges-alt-def
             ids-binary-operator-ranges-alt-def
             ids-trinary-operator-ranges-alt-def)
    :disable (radical-ranges
              ids-unary-operator-ranges
              ids-binary-operator-ranges
              ids-trinary-operator-ranges)))
