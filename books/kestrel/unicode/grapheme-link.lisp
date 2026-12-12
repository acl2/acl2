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
(include-book "combining-classes")

(include-book "data/v16.0.0/derived-core-properties")
(include-book "data/v17.0.0/derived-core-properties")
(include-book "data/v18.0.0/derived-core-properties")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ grapheme-link
  :parents (unicode)
  :short "The @('Grapheme_Link') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters with this property are those
     whose @('Canonical_Combining_Class') is 9,
     the class that [UAX #44, Table 15] names @('Virama'),
     such as U+094D DEVANAGARI SIGN VIRAMA.
     The property was once proposed
     for finding the boundaries of grapheme clusters [UAX #44, Table 9].
     It is deprecated since Unicode 5.0.0,
     because it says the same as a value
     of @('Canonical_Combining_Class') [UAX #44, Table 1].")
   (xdoc::p
    "@('Grapheme_Link') is a derived property.
     We take it from the file @('DerivedCoreProperties.txt')
     of the Unicode Character Database, for each supported version.
     That file says that the property is generated
     from that value of @('Canonical_Combining_Class'),
     which is to be used in its place;
     a theorem here checks it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define grapheme-link-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Grapheme_Link') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *grapheme-link-v16.0.0*
                :v17.0.0 *grapheme-link-v17.0.0*
                :v18.0.0 *grapheme-link-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define grapheme-link-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Grapheme_Link') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (grapheme-link-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-link-derivation
  :short "@('Grapheme_Link') is the set of the code points
          whose @('Canonical_Combining_Class') is 9."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the derivation that the file @('DerivedCoreProperties.txt')
     states for the property.
     We prove it by checking it on every code point, for each version;
     so adding a version checks it for that version."))

  (local
   (define grapheme-link-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (grapheme-link-p cp ver)
            (equal (canonical-combining-class cp ver) 9))
     :hooks nil))

  (local
   (std::deflist grapheme-link-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (grapheme-link-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel grapheme-link-ok-listp-of-all-code-points
    (grapheme-link-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable grapheme-link-ok-listp-of-cons)

  (defruled grapheme-link-p-in-terms-of-canonical-combining-class
    (equal (grapheme-link-p cp ver)
           (equal (canonical-combining-class cp ver) 9))
    :enable grapheme-link-ok
    :use (:instance
          grapheme-link-ok-when-member-equal-of-grapheme-link-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection grapheme-link-examples
  :short "Examples of code points with and without
          the @('Grapheme_Link') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+094D DEVANAGARI SIGN VIRAMA, U+0E3A THAI CHARACTER PHINTHU
     and U+1715 TAGALOG SIGN PAMUDPOD, which is a spacing mark,
     have the property;
     U+0915 DEVANAGARI LETTER KA, U+093C DEVANAGARI SIGN NUKTA,
     whose class is 7, and U+0301 COMBINING ACUTE ACCENT do not."))

  (defrulel grapheme-link-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (grapheme-link-p #x094D ver)
           (grapheme-link-p #x0E3A ver)
           (grapheme-link-p #x1715 ver)
           (not (grapheme-link-p #x0915 ver))
           (not (grapheme-link-p #x093C ver))
           (not (grapheme-link-p #x0301 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule grapheme-link-examples
    (and (grapheme-link-p #x094D ver)
         (grapheme-link-p #x0E3A ver)
         (grapheme-link-p #x1715 ver)
         (not (grapheme-link-p #x0915 ver))
         (not (grapheme-link-p #x093C ver))
         (not (grapheme-link-p #x0301 ver)))
    :rule-classes nil
    :use grapheme-link-examples-at-version-fix))
