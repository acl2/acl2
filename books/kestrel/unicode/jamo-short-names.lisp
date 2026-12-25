; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "name-tables")
(include-book "versions")
(include-book "map-value-ranges")

(include-book "data/v16.0.0/jamo")
(include-book "data/v17.0.0/jamo")
(include-book "data/v18.0.0/jamo")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ jamo-short-name-property
  :parents (names)
  :short "The @('Jamo_Short_Name') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Hangul syllables are composed of conjoining jamo,
     the letters of the Korean alphabet:
     19 leading consonants, 21 vowels and 27 trailing consonants
     [Unicode, Section 3.12].
     Each of these 67 jamo has a short name,
     of one to three capital letters or empty,
     from which the name of a Hangul syllable is made
     [Unicode, Section 4.8, rule NR1]
     (see @(see names)).
     The short name is the value of the property @('Jamo_Short_Name'),
     which we take from the file @('Jamo.txt')
     of the Unicode Character Database, for each supported version.
     The file @('PropertyValueAliases.txt') lists the short names
     that are not empty as the values of the property,
     so that a regular expression can have a class
     for the jamo with a given short name
     (see @(see property-classes))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define jamo-short-names ((ver versionp))
  :returns (map name-mapp)
  :short "The map from the conjoining jamo of the Hangul syllables
          to their short names, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard promises that
     the @('Jamo_Short_Name') of a character does not change
     [Stability, Property Value Stability].
     The theorem says that the map is the same
     in every supported version."))
  (version-case ver
                :v16.0.0 *jamo-short-names-v16.0.0*
                :v17.0.0 *jamo-short-names-v17.0.0*
                :v18.0.0 *jamo-short-names-v18.0.0*)
  :hooks (:fix)

  ///

  (defrule jamo-short-names-same-in-all-versions
    (equal (jamo-short-names ver1)
           (jamo-short-names ver2))
    :rule-classes nil))

;;;;;;;;;;;;;;;;;;;;

(define jamo-short-name ((cp code-point-p) (ver versionp))
  :returns (name stringp)
  :short "The @('Jamo_Short_Name') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The property has a value for the 67 conjoining jamo
     of which the Hangul syllables are composed:
     19 leading consonants, 21 vowels and 27 trailing consonants
     [Unicode, Section 3.12].
     The values are one to three capital letters,
     and for U+110B HANGUL CHOSEONG IEUNG the empty string.
     The result is the empty string for every other code point too."))
  (name-map-lookup cp (jamo-short-names ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define jamo-short-name-ranges ((name stringp) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Jamo_Short_Name'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in normal form.
     They are computed from the whole map at each call
     (see @(tsee map-value-ranges)).
     For the empty string they are every code point
     but the 66 jamo whose short name is not empty."))
  (map-value-ranges (acl2::str-fix name) "" (jamo-short-names ver))
  :hooks (:fix)

  ///

  (defret ranges-normalized-p-of-jamo-short-name-ranges
    (ranges-normalized-p ranges))

  (defruled code-point-in-jamo-short-name-ranges
    (equal (code-point-in-ranges-p cp (jamo-short-name-ranges name ver))
           (equal (jamo-short-name cp ver)
                  (acl2::str-fix name)))
    :enable (jamo-short-name
             name-map-lookup)))
