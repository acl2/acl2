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
(include-book "range-operations")
(include-book "general-category")
(include-book "combining-classes")
(include-book "scripts")

(include-book "data/v16.0.0/prop-list")
(include-book "data/v17.0.0/prop-list")
(include-book "data/v18.0.0/prop-list")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ modifier-combining-marks
  :parents (unicode)
  :short "The @('Modifier_Combining_Mark') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points with this property are
     the Arabic combining marks
     that the Arabic Mark Transient Reordering Algorithm, AMTRA for short,
     may reorder for display
     [UAX #44, Section 5.1, Table 9].
     That algorithm is specified in [UAX #53]; it is not modeled here.")
   (xdoc::p
    "We take the property from the file @('PropList.txt')
     of the Unicode Character Database, for each supported version.
     It has 14 code points in Unicode 16.0.0 and in Unicode 17.0.0,
     and 17 in Unicode 18.0.0,
     which adds three characters that have the property.")
   (xdoc::p
    "Each of these code points is a nonspacing mark,
     its @('Canonical_Combining_Class') is 220 or 230,
     and its @('Script') is @('Arabic') or @('Inherited'):
     see @(see modifier-combining-mark-theorems).
     A code point that is assigned in a version
     has the property in a later supported version
     exactly when it has it in that version:
     see @(see modifier-combining-marks-across-versions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define modifier-combining-mark-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have the @('Modifier_Combining_Mark') property,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *modifier-combining-mark-v16.0.0*
                :v17.0.0 *modifier-combining-mark-v17.0.0*
                :v18.0.0 *modifier-combining-mark-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define modifier-combining-mark-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has
          the @('Modifier_Combining_Mark') property,
          in a version of Unicode."
  (code-point-in-ranges-p cp (modifier-combining-mark-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection modifier-combining-mark-theorems
  :short "A code point with the @('Modifier_Combining_Mark') property
          is a nonspacing mark of the Arabic script
          whose @('Canonical_Combining_Class') is 220 or 230."
  :long
  (xdoc::topstring
   (xdoc::p
    "More exactly, its @('General_Category') is
     @('Mn') (@('Nonspacing_Mark')),
     and its @('Script') is @('Arabic') or @('Inherited'):
     U+0654 ARABIC HAMZA ABOVE and U+0655 ARABIC HAMZA BELOW
     have the script @('Inherited').
     The classes 220 and 230 are those of the marks
     that are directly below and directly above
     [UAX #44, Section 5.7.4, Table 15].
     These are proved by evaluation on the tables, for each version;
     the fact about the classes is checked
     on each code point of the property."))

  (defrulel modifier-combining-mark-ranges-within-nonspacing-mark-ranges
    (ranges-within-ranges-p
     (modifier-combining-mark-ranges ver)
     (general-category-ranges (general-category-nonspacing-mark) ver))
    :enable (modifier-combining-mark-ranges
             general-category-ranges
             general-category-runs))

  (defrule code-point-general-category-when-modifier-combining-mark-p
    (implies (modifier-combining-mark-p cp ver)
             (equal (code-point-general-category cp ver)
                    (general-category-nonspacing-mark)))
    :enable (modifier-combining-mark-p
             equal-of-code-point-general-category
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-nonspacing-mark)))

  (defrulel modifier-combining-mark-ranges-within-script-ranges
    (ranges-within-ranges-p
     (modifier-combining-mark-ranges ver)
     (ranges-union (script-ranges (script-arabic) ver)
                   (script-ranges (script-inherited) ver)))
    :enable (modifier-combining-mark-ranges
             script-ranges
             script-runs))

  (defrule code-point-script-when-modifier-combining-mark-p
    (implies (modifier-combining-mark-p cp ver)
             (or (equal (code-point-script cp ver) (script-arabic))
                 (equal (code-point-script cp ver) (script-inherited))))
    :rule-classes nil
    :enable (modifier-combining-mark-p
             equal-of-code-point-script)
    :disable ((:e script-arabic)
              (:e script-inherited)
              code-point-in-ranges-p-when-ranges-within-ranges-p)
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (modifier-combining-mark-ranges ver))
                    (sups (ranges-union
                           (script-ranges (script-arabic) ver)
                           (script-ranges (script-inherited) ver)))))

  (local
   (define class-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (equal (canonical-combining-class cp ver) 220)
         (equal (canonical-combining-class cp ver) 230))
     :hooks nil))

  (local
   (std::deflist class-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (class-ok x ver)))

  (defrulel class-ok-listp-of-modifier-combining-marks
    (class-ok-listp
     (range-list-code-points
      (modifier-combining-mark-ranges (version-fix ver)))
     (version-fix ver))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case
    :disable class-ok-listp-of-cons)

  (defrule canonical-combining-class-when-modifier-combining-mark-p
    (implies (modifier-combining-mark-p cp ver)
             (or (equal (canonical-combining-class cp ver) 220)
                 (equal (canonical-combining-class cp ver) 230)))
    :rule-classes nil
    :enable (modifier-combining-mark-p
             class-ok)
    :disable class-ok-when-member-equal-of-class-ok-listp
    :use (class-ok-listp-of-modifier-combining-marks
          (:instance class-ok-when-member-equal-of-class-ok-listp
                     (acl2::a (code-point-fix cp))
                     (x (range-list-code-points
                         (modifier-combining-mark-ranges
                          (version-fix ver))))
                     (ver (version-fix ver)))))

  (defrule not-starter-p-when-modifier-combining-mark-p
    (implies (modifier-combining-mark-p cp ver)
             (not (starter-p cp ver)))
    :enable starter-p
    :use canonical-combining-class-when-modifier-combining-mark-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection modifier-combining-marks-across-versions
  :short "A code point that is assigned in a version
          has the @('Modifier_Combining_Mark') property in a later version
          exactly when it has it in that version."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the code points that gain the property in a later version
     are code points that the earlier version does not assign.
     The Unicode Standard does not promise this;
     the theorem is about the supported versions,
     and it is checked again when a version is added.
     It is disabled by default:
     it has a version in its hypotheses
     that is not in its left side."))

  (defrulel modifier-combining-mark-ranges-within-ranges-of-later-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p (modifier-combining-mark-ranges ver1)
                                     (modifier-combining-mark-ranges ver2)))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             modifier-combining-mark-ranges))

  (defrulel modifier-combining-mark-ranges-within-ranges-of-earlier-version
    (implies (version<= ver1 ver2)
             (ranges-within-ranges-p
              (modifier-combining-mark-ranges ver2)
              (ranges-union
               (modifier-combining-mark-ranges ver1)
               (general-category-ranges (general-category-unassigned)
                                        ver1))))
    :rule-classes :forward-chaining
    :enable (version<=
             version-rank
             modifier-combining-mark-ranges
             general-category-ranges
             general-category-runs))

  (defruled modifier-combining-mark-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p cp ver1))
             (equal (modifier-combining-mark-p cp ver2)
                    (modifier-combining-mark-p cp ver1)))
    :enable (modifier-combining-mark-p
             assigned-p-in-terms-of-ranges
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :disable ((:e general-category-unassigned))
    :use (:instance code-point-in-ranges-p-when-ranges-within-ranges-p
                    (subs (modifier-combining-mark-ranges ver2))
                    (sups (ranges-union
                           (modifier-combining-mark-ranges ver1)
                           (general-category-ranges
                            (general-category-unassigned) ver1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection modifier-combining-mark-examples
  :short "Examples of the @('Modifier_Combining_Mark') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+0654 ARABIC HAMZA ABOVE and U+06DC ARABIC SMALL HIGH SEEN
     have the property, in every supported version.
     U+064E ARABIC FATHA and U+0651 ARABIC SHADDA,
     which are also Arabic nonspacing marks, do not,
     and neither does U+0301 COMBINING ACUTE ACCENT.")
   (xdoc::p
    "U+10EF9 ARABIC MARK CROWN is added in Unicode 18.0.0,
     with the property;
     in Unicode 17.0.0 it is not assigned and does not have it."))

  (defrule modifier-combining-mark-p-examples
    (and (modifier-combining-mark-p #x0654 ver)
         (modifier-combining-mark-p #x06DC ver)
         (not (modifier-combining-mark-p #x064E ver))
         (not (modifier-combining-mark-p #x0651 ver))
         (not (modifier-combining-mark-p #x0301 ver)))
    :rule-classes nil
    :enable (modifier-combining-mark-p
             modifier-combining-mark-ranges))

  (defrule modifier-combining-mark-p-of-u+10ef9-example
    (and (not (modifier-combining-mark-p #x10EF9 (version-v17.0.0)))
         (not (assigned-p #x10EF9 (version-v17.0.0)))
         (modifier-combining-mark-p #x10EF9 (version-v18.0.0)))
    :rule-classes nil)

  (defrule modifier-combining-mark-ranges-sizes
    (and (equal (range-list-size
                 (modifier-combining-mark-ranges (version-v16.0.0)))
                14)
         (equal (range-list-size
                 (modifier-combining-mark-ranges (version-v17.0.0)))
                14)
         (equal (range-list-size
                 (modifier-combining-mark-ranges (version-v18.0.0)))
                17))
    :rule-classes nil))
