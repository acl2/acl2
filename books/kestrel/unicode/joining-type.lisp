; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "joining-type-tables")

(include-book "data/v16.0.0/joining-type")
(include-book "data/v17.0.0/joining-type")
(include-book "data/v18.0.0/joining-type")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ joining-type-property
  :parents (unicode)
  :short "The @('Joining_Type') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Joining_Type') classifies characters
     by how they join with their neighbors
     in the scripts that join their letters,
     such as Arabic, Syriac, N'Ko, Mongolian and Adlam
     [Unicode, Section 9.2]:
     right-joining (@('R')), left-joining (@('L')),
     dual-joining (@('D')), join-causing (@('C')),
     non-joining (@('U')), which is the default,
     and transparent (@('T')).
     See @(see joining-type-tables) for the values.
     We take the property from the file
     @('extracted/DerivedJoiningType.txt')
     of the Unicode Character Database, for each supported version.
     That file gives the values of the file @('ArabicShaping.txt'),
     together with the value @('T') for the code points
     that @('ArabicShaping.txt') does not list
     and whose @('General_Category') is @('Mn'), @('Me') or @('Cf'),
     which @('ArabicShaping.txt') says are transparent.")
   (xdoc::p
    "The conditions on the joining controls in identifiers
     use the property (see @(see joining-control-contexts))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define joining-type-runs ((ver versionp))
  :returns (runs joining-type-run-listp)
  :short "The @('Joining_Type') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *joining-type-v16.0.0*
                :v17.0.0 *joining-type-v17.0.0*
                :v18.0.0 *joining-type-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule joining-type-runs-cover-all-code-points
    (joining-type-run-list-covers-p
     0 #x10FFFF (joining-type-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree joining-type-tree
  :runs (joining-type-runs ver)
  :runs-name joining-type
  :enable (joining-type-runs)
  :short "The search tree of the runs of @('Joining_Type'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-joining-type ((cp code-point-p) (ver versionp))
  :returns (value joining-type-p)
  :short "The @('Joining_Type') of a code point,
          in a version of Unicode."
  (mbe :logic (joining-type-run-list-lookup
               cp (joining-type-runs ver))
       :exec (joining-type-range-tree-lookup
              cp (joining-type-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-type-ranges ((value joining-type-p)
                             (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Joining_Type'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (joining-type-run-list-ranges value (joining-type-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-joining-type-ranges
    (equal (code-point-in-ranges-p cp (joining-type-ranges value ver))
           (equal (code-point-joining-type cp ver)
                  (joining-type-fix value)))
    :enable (code-point-joining-type
             code-point-in-joining-type-run-list-ranges))

  (defruled equal-of-code-point-joining-type
    (equal (equal (code-point-joining-type cp ver) value)
           (and (joining-type-p value)
                (code-point-in-ranges-p
                 cp (joining-type-ranges value ver))))
    :enable code-point-in-joining-type-ranges
    :disable joining-type-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-type-examples
  :short "Examples of the @('Joining_Type') of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+0627 ARABIC LETTER ALEF is right-joining;
     U+A872 PHAGS-PA SUPERFIXED LETTER RA is left-joining;
     U+0628 ARABIC LETTER BEH is dual-joining;
     U+0640 ARABIC TATWEEL and U+200D ZERO WIDTH JOINER are join-causing;
     U+0041 LATIN CAPITAL LETTER A
     and U+200C ZERO WIDTH NON-JOINER are non-joining;
     and U+064E ARABIC FATHA and U+0301 COMBINING ACUTE ACCENT,
     which are nonspacing marks, are transparent."))

  (defrulel joining-type-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-joining-type #x0627 ver)
                  (joining-type-right-joining))
           (equal (code-point-joining-type #xA872 ver)
                  (joining-type-left-joining))
           (equal (code-point-joining-type #x0628 ver)
                  (joining-type-dual-joining))
           (equal (code-point-joining-type #x0640 ver)
                  (joining-type-join-causing))
           (equal (code-point-joining-type #x200D ver)
                  (joining-type-join-causing))
           (equal (code-point-joining-type #x0041 ver)
                  (joining-type-non-joining))
           (equal (code-point-joining-type #x200C ver)
                  (joining-type-non-joining))
           (equal (code-point-joining-type #x064E ver)
                  (joining-type-transparent))
           (equal (code-point-joining-type #x0301 ver)
                  (joining-type-transparent))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule joining-type-examples
    (and (equal (code-point-joining-type #x0627 ver)
                (joining-type-right-joining))
         (equal (code-point-joining-type #xA872 ver)
                (joining-type-left-joining))
         (equal (code-point-joining-type #x0628 ver)
                (joining-type-dual-joining))
         (equal (code-point-joining-type #x0640 ver)
                (joining-type-join-causing))
         (equal (code-point-joining-type #x200D ver)
                (joining-type-join-causing))
         (equal (code-point-joining-type #x0041 ver)
                (joining-type-non-joining))
         (equal (code-point-joining-type #x200C ver)
                (joining-type-non-joining))
         (equal (code-point-joining-type #x064E ver)
                (joining-type-transparent))
         (equal (code-point-joining-type #x0301 ver)
                (joining-type-transparent)))
    :rule-classes nil
    :use joining-type-examples-at-version-fix))
