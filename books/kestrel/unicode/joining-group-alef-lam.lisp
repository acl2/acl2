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

(include-book "data/v16.0.0/joining-group")
(include-book "data/v17.0.0/joining-group")
(include-book "data/v18.0.0/joining-group")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ joining-group-alef-and-lam
  :parents (unicode)
  :short "The code points whose @('Joining_Group') is @('Alef') or @('Lam')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Joining_Group') property puts the letters
     of the Arabic script, and of a few other scripts written like it,
     into groups of letters that join to their neighbors in the same way
     [Unicode, Section 9.2].
     The letters of the group @('Lam') and those of the group @('Alef')
     form a ligature when one of the second follows one of the first.
     These two groups have predicates of their own here
     because the widths of strings on a display
     of @(see display-width-of-strings) use them.
     We take them from the file @('ArabicShaping.txt')
     of the Unicode Character Database, for each supported version.
     They are the same in the three supported versions.
     The whole property, with all its groups,
     is in @(see joining-group-property),
     where theorems say that these predicates agree with it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define joining-group-alef-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('Joining_Group')
          is @('Alef'), in a version of Unicode."
  (version-case ver
                :v16.0.0 *joining-group-alef-v16.0.0*
                :v17.0.0 *joining-group-alef-v17.0.0*
                :v18.0.0 *joining-group-alef-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-group-alef-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Joining_Group') of a code point is @('Alef'),
          in a version of Unicode."
  (code-point-in-ranges-p cp (joining-group-alef-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define joining-group-lam-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('Joining_Group')
          is @('Lam'), in a version of Unicode."
  (version-case ver
                :v16.0.0 *joining-group-lam-v16.0.0*
                :v17.0.0 *joining-group-lam-v17.0.0*
                :v18.0.0 *joining-group-lam-v18.0.0*)
  :hooks (:fix)

  ///

  (defrule joining-group-lam-ranges-in-every-version
    (equal (joining-group-lam-ranges ver)
           (list (range #x0644 #x0644)    ; ARABIC LETTER LAM
                 (range #x06B5 #x06B8)
                 (range #x076A #x076A)
                 (range #x08A6 #x08A6)
                 (range #x08C7 #x08C7)))))

;;;;;;;;;;;;;;;;;;;;

(define joining-group-lam-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Joining_Group') of a code point is @('Lam'),
          in a version of Unicode."
  (code-point-in-ranges-p cp (joining-group-lam-ranges ver))
  :hooks (:fix))
