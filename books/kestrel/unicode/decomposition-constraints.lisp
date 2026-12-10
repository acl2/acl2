; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "normalization")
(include-book "general-category")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ decomposition-constraints
  :parents (normalization)
  :short "What the Unicode Standard promises
          of the decomposition mappings and of the combining classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table of [Stability, Property Value Stability]
     has rows about the form of the decomposition mappings
     and about which characters have a combining class other than 0.
     Normalization relies on them:
     for example, that the mappings are in canonical order
     and that a canonical mapping has at most two code points.
     Here they are theorems about the supported versions,
     checked on every code point for each version;
     so adding a version checks them for that version.")
   (xdoc::p
    "The rows that the decomposition mapping and the combining class
     of an assigned character do not change
     are in @(see decomposition-type-across-versions)
     and @(see properties-across-versions),
     and the row that the combining classes are at most 254
     is in @(see combining-classes)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection decomposition-mapping-constraints
  :short "The decomposition mappings and the full decompositions
          are in canonical order;
          a canonical mapping has one or two code points,
          the second of two has no canonical mapping,
          and the first of two is a starter, with four exceptions."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are four rows of the table of
     [Stability, Property Value Stability].
     See @(tsee decomposition-mapping) for the mapping of a code point,
     which is not expanded,
     @(tsee decomposition) for its full decomposition,
     canonical or compatibility,
     and @(tsee canonically-ordered-p) for canonical order.
     A starter is a code point whose combining class is 0
     (see @(tsee starter-p)).")
   (xdoc::p
    "That the second code point of a canonical mapping
     has no canonical mapping of its own
     means that a canonical mapping is expanded
     by expanding its first code point only.")
   (xdoc::p
    "The four exceptions are the ones that the table lists:
     U+0344 COMBINING GREEK DIALYTIKA TONOS,
     U+0F73 TIBETAN VOWEL SIGN II,
     U+0F75 TIBETAN VOWEL SIGN UU
     and U+0F81 TIBETAN VOWEL SIGN REVERSED II.
     Each is a combining mark
     whose canonical mapping is two combining marks.
     The last theorem has their mappings."))

  (local
   (define mapping-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
       (and (canonically-ordered-p mapping ver)
            (canonically-ordered-p (decomposition cp nil ver) ver)
            (canonically-ordered-p (decomposition cp t ver) ver)
            (or (not canonical)
                (and (consp mapping)
                     (<= (len mapping) 2)
                     (or (not (consp (cdr mapping)))
                         (b* (((mv canonical2 &)
                               (decomposition-mapping (cadr mapping) ver)))
                           (and (not canonical2)
                                (or (starter-p (car mapping) ver)
                                    (and (member-equal
                                          (code-point-fix cp)
                                          '(#x0344 #x0F73 #x0F75 #x0F81))
                                         t)))))))))
     :hooks nil))

  (local
   (std::deflist mapping-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (mapping-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel mapping-ok-listp-of-all-code-points
    (mapping-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable mapping-ok-listp-of-cons)

  (defrulel mapping-ok-holds
    (mapping-ok cp ver)
    :rule-classes nil
    :use (:instance mapping-ok-when-member-equal-of-mapping-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable mapping-ok)

  (defrule canonically-ordered-p-of-decomposition-mapping
    (canonically-ordered-p (mv-nth 1 (decomposition-mapping cp ver)) ver)
    :enable mapping-ok
    :use mapping-ok-holds)

  (defrule canonically-ordered-p-of-decomposition
    (canonically-ordered-p (decomposition cp compat ver) ver)
    :enable mapping-ok
    :cases (compat)
    :use mapping-ok-holds)

  (defrule len-of-canonical-decomposition-mapping
    (implies (mv-nth 0 (decomposition-mapping cp ver))
             (and (<= 1 (len (mv-nth 1 (decomposition-mapping cp ver))))
                  (<= (len (mv-nth 1 (decomposition-mapping cp ver))) 2)))
    :rule-classes :linear
    :enable mapping-ok
    :use mapping-ok-holds)

  (defrule no-canonical-mapping-of-second-of-canonical-decomposition-mapping
    (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
      (implies (and canonical
                    (consp (cdr mapping)))
               (not (mv-nth 0 (decomposition-mapping (cadr mapping) ver)))))
    :enable mapping-ok
    :use mapping-ok-holds)

  (defrule starter-p-of-first-of-canonical-decomposition-mapping
    (b* (((mv canonical mapping) (decomposition-mapping cp ver)))
      (implies (and canonical
                    (consp (cdr mapping))
                    (not (member-equal (code-point-fix cp)
                                       '(#x0344 #x0F73 #x0F75 #x0F81))))
               (starter-p (car mapping) ver)))
    :enable mapping-ok
    :use mapping-ok-holds)

  (defrulel canonical-mappings-of-two-marks-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (mv-list 2 (decomposition-mapping #x0344 ver))
                  '(t (#x0308 #x0301)))
           (equal (mv-list 2 (decomposition-mapping #x0F73 ver))
                  '(t (#x0F71 #x0F72)))
           (equal (mv-list 2 (decomposition-mapping #x0F75 ver))
                  '(t (#x0F71 #x0F74)))
           (equal (mv-list 2 (decomposition-mapping #x0F81 ver))
                  '(t (#x0F71 #x0F80)))
           (not (starter-p #x0308 ver))
           (not (starter-p #x0F71 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule canonical-mappings-of-two-marks
    (and (equal (mv-list 2 (decomposition-mapping #x0344 ver))
                '(t (#x0308 #x0301)))
         (equal (mv-list 2 (decomposition-mapping #x0F73 ver))
                '(t (#x0F71 #x0F72)))
         (equal (mv-list 2 (decomposition-mapping #x0F75 ver))
                '(t (#x0F71 #x0F74)))
         (equal (mv-list 2 (decomposition-mapping #x0F81 ver))
                '(t (#x0F71 #x0F80)))
         (not (starter-p #x0308 ver))
         (not (starter-p #x0F71 ver)))
    :rule-classes nil
    :use canonical-mappings-of-two-marks-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection combining-class-and-general-category
  :short "A code point whose combining class is not 0
          is a nonspacing mark or a spacing mark."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a row of the table of
     [Stability, Property Value Stability]:
     only characters whose @('General_Category') is
     @('Nonspacing_Mark') or @('Spacing_Mark')
     (abbreviated @('Mn') and @('Mc'))
     have a @('Canonical_Combining_Class') other than 0.
     No enclosing mark (@('Me')) has one.
     The converse does not hold:
     many marks of both categories have the class 0."))

  (local
   (define class-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (starter-p cp ver)
         (and (member-equal (code-point-general-category cp ver)
                            (list (general-category-nonspacing-mark)
                                  (general-category-spacing-mark)))
              t))
     :hooks nil))

  (local
   (std::deflist class-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (class-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel class-ok-listp-of-all-code-points
    (class-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable class-ok-listp-of-cons)

  (defrulel class-ok-holds
    (class-ok cp ver)
    :rule-classes nil
    :use (:instance class-ok-when-member-equal-of-class-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable class-ok)

  (defrule code-point-general-category-when-not-starter-p
    (implies (not (starter-p cp ver))
             (member-equal (code-point-general-category cp ver)
                           (list (general-category-nonspacing-mark)
                                 (general-category-spacing-mark))))
    :enable class-ok
    :use class-ok-holds))
