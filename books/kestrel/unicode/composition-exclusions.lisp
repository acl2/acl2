; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "compositions")
(include-book "combining-classes")

(include-book "data/v16.0.0/composition-exclusions")
(include-book "data/v17.0.0/composition-exclusions")
(include-book "data/v18.0.0/composition-exclusions")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ composition-exclusions
  :parents (compositions)
  :short "The property @('Composition_Exclusion'),
          and the derivation of @('Full_Composition_Exclusion') from it."
  :long
  (xdoc::topstring
   (xdoc::p
    "A composition exclusion is a code point
     with a canonical decomposition mapping
     that the file @('CompositionExclusions.txt')
     of the Unicode Character Database lists [Unicode, D112]:
     these code points have the property @('Composition_Exclusion')
     [UAX #44, Section 5.1, Table 9].
     We take them from that file, for each supported version:
     see @(tsee composition-exclusion-p).
     In the supported versions, the file lists 81 code points.")
   (xdoc::p
    "The property that composition uses
     is @('Full_Composition_Exclusion')
     (see @(tsee full-composition-exclusion-p)),
     which the library takes from the file
     @('DerivedNormalizationProps.txt').
     A full composition exclusion is a composition exclusion,
     a code point with a singleton decomposition,
     or a code point with a non-starter decomposition [Unicode, D113].
     A singleton decomposition is a canonical decomposition mapping
     to one code point [Unicode, D110]:
     see @(tsee singleton-decomposition-p).
     A non-starter decomposition is a canonical decomposition mapping
     to more than one code point
     that is not a starter decomposition,
     that is, the code point or the first code point of its mapping
     is not a starter [Unicode, D110a, D110b, D111]:
     see @(tsee non-starter-decomposition-p).")
   (xdoc::p
    "The theorems of @(see full-composition-exclusion-derivation)
     check that derivation on every code point, for each version.
     They also show that the three kinds do not overlap:
     each composition exclusion has a starter decomposition
     of two code points,
     and the code points with a non-starter decomposition
     are U+0344 COMBINING GREEK DIALYTIKA TONOS
     and the Tibetan vowel signs U+0F73, U+0F75 and U+0F81."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define composition-exclusion-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Composition_Exclusion') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *composition-exclusion-v16.0.0*
                :v17.0.0 *composition-exclusion-v17.0.0*
                :v18.0.0 *composition-exclusion-v18.0.0*)
  :hooks (:fix)

  ///

  (defrule range-list-size-of-composition-exclusion-ranges
    (equal (range-list-size (composition-exclusion-ranges ver))
           81)
    :enable version-fix-in-terms-of-version-case))

;;;;;;;;;;;;;;;;;;;;

(define composition-exclusion-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the @('Composition_Exclusion') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (composition-exclusion-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define singleton-decomposition-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has a singleton decomposition,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if its canonical decomposition mapping
     is one code point [Unicode, D110]
     (see @(tsee decomposition-mapping)).
     A code point without a decomposition mapping maps to itself,
     which is not a singleton decomposition."))
  (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
    (and canonical
         (equal (len mapping) 1)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define non-starter-decomposition-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has a non-starter decomposition,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if its canonical decomposition mapping
     has more than one code point (an expanding canonical decomposition),
     and if the code point or the first code point of the mapping
     is not a starter (see @(tsee starter-p))
     [Unicode, D110a, D110b, D111]."))
  (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
    (and canonical
         (< 1 (len mapping))
         (not (and (starter-p cp ver)
                   (starter-p (car mapping) ver)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection full-composition-exclusion-derivation
  :short "@('Full_Composition_Exclusion') is @('Composition_Exclusion')
          with the singleton and the non-starter decompositions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is the definition of
     a full composition exclusion [Unicode, D113],
     for the property of the file @('DerivedNormalizationProps.txt').
     The other two say that a composition exclusion
     has a starter decomposition of two code points,
     and which code points have a non-starter decomposition.
     They are proved by checking them on every code point,
     for each version;
     so adding a version checks them for that version.
     The first theorem is disabled:
     it rewrites the property to the other ones."))

  (local
   (define exclusion-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (equal (full-composition-exclusion-p cp ver)
                 (or (composition-exclusion-p cp ver)
                     (singleton-decomposition-p cp ver)
                     (non-starter-decomposition-p cp ver)))
          (equal (non-starter-decomposition-p cp ver)
                 (and (member-equal (code-point-fix cp)
                                    '(#x0344 #x0F73 #x0F75 #x0F81))
                      t))
          (or (not (composition-exclusion-p cp ver))
              (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
                (and canonical
                     (equal (len mapping) 2)
                     (starter-p cp ver)
                     (starter-p (car mapping) ver)))))
     :hooks nil))

  (local
   (std::deflist exclusion-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (exclusion-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel exclusion-ok-listp-of-all-code-points
    (exclusion-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable exclusion-ok-listp-of-cons)

  (defrulel exclusion-ok-holds
    (exclusion-ok cp ver)
    :rule-classes nil
    :use (:instance exclusion-ok-when-member-equal-of-exclusion-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable exclusion-ok)

  (defruled full-composition-exclusion-p-in-terms-of-composition-exclusion-p
    (equal (full-composition-exclusion-p cp ver)
           (or (composition-exclusion-p cp ver)
               (singleton-decomposition-p cp ver)
               (non-starter-decomposition-p cp ver)))
    :enable exclusion-ok
    :use exclusion-ok-holds)

  (defrule decomposition-mapping-when-composition-exclusion-p
    (implies (composition-exclusion-p cp ver)
             (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
               (and canonical
                    (equal (len mapping) 2)
                    (starter-p cp ver)
                    (starter-p (car mapping) ver))))
    :enable exclusion-ok
    :use exclusion-ok-holds)

  (defruled non-starter-decomposition-p-in-terms-of-code-points
    (equal (non-starter-decomposition-p cp ver)
           (and (member-equal (code-point-fix cp)
                              '(#x0344 #x0F73 #x0F75 #x0F81))
                t))
    :enable exclusion-ok
    :use exclusion-ok-holds))
