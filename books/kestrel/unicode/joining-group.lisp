; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "joining-group-tables")
(include-book "joining-group-alef-lam")
(include-book "joining-type")

(include-book "data/v16.0.0/joining-group")
(include-book "data/v17.0.0/joining-group")
(include-book "data/v18.0.0/joining-group")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ joining-group-property
  :parents (unicode)
  :short "The @('Joining_Group') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Joining_Group') puts the letters of the Arabic script,
     and of a few other scripts written like it,
     such as Syriac and Manichaean,
     into groups of letters that join to their neighbors in the same way
     [Unicode, Section 9.2].
     For example, U+0628 ARABIC LETTER BEH
     and U+062A ARABIC LETTER TEH are in the group @('Beh').
     The code points that are in no group
     have the value @('No_Joining_Group'), which is the default.
     See @(see joining-group-tables) for the values.
     We take the property from the file @('ArabicShaping.txt')
     of the Unicode Character Database, for each supported version,
     which also gives the @('Joining_Type')
     (see @(see joining-type-property)).")
   (xdoc::p
    "The code points of the groups @('Alef') and @('Lam')
     also have predicates of their own,
     in @(see joining-group-alef-and-lam);
     theorems here say that they agree with this property."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define joining-group-runs ((ver versionp))
  :returns (runs joining-group-run-listp)
  :short "The @('Joining_Group') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *joining-group-v16.0.0*
                :v17.0.0 *joining-group-v17.0.0*
                :v18.0.0 *joining-group-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule joining-group-runs-cover-all-code-points
    (joining-group-run-list-covers-p
     0 #x10FFFF (joining-group-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree joining-group-tree
  :runs (joining-group-runs ver)
  :runs-name joining-group
  :enable (joining-group-runs)
  :short "The search tree of the runs of @('Joining_Group'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-joining-group ((cp code-point-p) (ver versionp))
  :returns (group joining-group-p)
  :short "The @('Joining_Group') of a code point,
          in a version of Unicode."
  (mbe :logic (joining-group-run-list-lookup
               cp (joining-group-runs ver))
       :exec (joining-group-range-tree-lookup
              cp (joining-group-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-group-ranges ((group joining-group-p)
                      (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Joining_Group'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (joining-group-run-list-ranges group (joining-group-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-joining-group-ranges
    (equal (code-point-in-ranges-p cp (joining-group-ranges group ver))
           (equal (code-point-joining-group cp ver)
                  (joining-group-fix group)))
    :enable (code-point-joining-group
             code-point-in-joining-group-run-list-ranges))

  (defruled equal-of-code-point-joining-group
    (equal (equal (code-point-joining-group cp ver) group)
           (and (joining-group-p group)
                (code-point-in-ranges-p
                 cp (joining-group-ranges group ver))))
    :enable code-point-in-joining-group-ranges
    :disable joining-group-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-group-alef-and-lam-in-terms-of-joining-group
  :short "The code points of the groups @('Alef') and @('Lam')
          of @(see joining-group-alef-and-lam)
          are those that have these values of @('Joining_Group')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The generated tables have the ranges of these two groups
     apart from the runs of the property.
     Each table is checked against the runs when its book is certified;
     here the same is proved of the functions, for every version."))

  (defrulel joining-group-alef-ranges-in-terms-of-joining-group
    (equal (joining-group-alef-ranges ver)
           (joining-group-ranges (joining-group-alef) ver))
    :enable (joining-group-alef-ranges
             joining-group-ranges
             joining-group-runs))

  (defrulel joining-group-lam-ranges-in-terms-of-joining-group
    (equal (joining-group-lam-ranges ver)
           (joining-group-ranges (joining-group-lam) ver))
    :enable (joining-group-lam-ranges
             joining-group-ranges
             joining-group-runs))

  (defruled joining-group-alef-p-in-terms-of-joining-group
    (equal (joining-group-alef-p cp ver)
           (equal (code-point-joining-group cp ver)
                  (joining-group-alef)))
    :enable (joining-group-alef-p
             code-point-in-joining-group-ranges)
    :disable ((:e joining-group-alef)))

  (defruled joining-group-lam-p-in-terms-of-joining-group
    (equal (joining-group-lam-p cp ver)
           (equal (code-point-joining-group cp ver)
                  (joining-group-lam)))
    :enable (joining-group-lam-p
             code-point-in-joining-group-ranges)
    :disable ((:e joining-group-lam))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-group-and-joining-type
  :short "A code point that is join-causing or transparent
          is in no joining group."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if the @('Joining_Type') of a code point
     is @('C') or @('T'),
     its @('Joining_Group') is @('No_Joining_Group').
     We prove it by checking it on every code point, for each version;
     so adding a version checks it for that version.
     The same does not hold of the code points that are non-joining:
     U+0861 SYRIAC LETTER MALAYALAM JA is non-joining
     and is in the group @('Malayalam_Ja')
     (see @(see joining-group-examples))."))

  (local
   (define joining-group-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (not (member-equal (code-point-joining-type cp ver)
                            (list (joining-type-join-causing)
                                  (joining-type-transparent))))
         (equal (code-point-joining-group cp ver)
                (joining-group-no-joining-group)))
     :hooks nil))

  (local
   (std::deflist joining-group-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (joining-group-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel joining-group-ok-listp-of-all-code-points
    (joining-group-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable joining-group-ok-listp-of-cons)

  (defrulel joining-group-ok-holds
    (joining-group-ok cp ver)
    :rule-classes nil
    :use (:instance
          joining-group-ok-when-member-equal-of-joining-group-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable joining-group-ok)

  (defrule code-point-joining-group-when-join-causing-or-transparent
    (implies (or (equal (code-point-joining-type cp ver)
                        (joining-type-join-causing))
                 (equal (code-point-joining-type cp ver)
                        (joining-type-transparent)))
             (equal (code-point-joining-group cp ver)
                    (joining-group-no-joining-group)))
    :enable joining-group-ok
    :use joining-group-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-group-examples
  :short "Examples of the @('Joining_Group') of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+0627 ARABIC LETTER ALEF and
     U+0622 ARABIC LETTER ALEF WITH MADDA ABOVE are in the group @('Alef');
     U+0644 ARABIC LETTER LAM is in the group @('Lam');
     the letters U+0628 BEH, U+062D HAH, U+0633 SEEN, U+0646 NOON,
     U+0647 HEH, U+0648 WAW and U+064A YEH
     are in the groups of their names,
     and U+062A ARABIC LETTER TEH is in the group @('Beh');
     U+06CC ARABIC LETTER FARSI YEH is in the group @('Farsi_Yeh');
     U+06C3 ARABIC LETTER TEH MARBUTA GOAL
     is in the group @('Teh_Marbuta_Goal');
     U+0710 SYRIAC LETTER ALAPH is in the group @('Alaph');
     U+10AC0 MANICHAEAN LETTER ALEPH
     is in the group @('Manichaean_Aleph');
     U+08BD ARABIC LETTER AFRICAN NOON is in the group @('African_Noon');
     U+0861 SYRIAC LETTER MALAYALAM JA, which is non-joining,
     is in the group @('Malayalam_Ja');
     and U+0640 ARABIC TATWEEL, which is join-causing,
     and U+0041 LATIN CAPITAL LETTER A are in no group."))

  (defrulel joining-group-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-joining-group #x0627 ver) (joining-group-alef))
           (equal (code-point-joining-group #x0622 ver) (joining-group-alef))
           (equal (code-point-joining-group #x0644 ver) (joining-group-lam))
           (equal (code-point-joining-group #x0628 ver) (joining-group-beh))
           (equal (code-point-joining-group #x062D ver) (joining-group-hah))
           (equal (code-point-joining-group #x0633 ver) (joining-group-seen))
           (equal (code-point-joining-group #x0646 ver) (joining-group-noon))
           (equal (code-point-joining-group #x0647 ver) (joining-group-heh))
           (equal (code-point-joining-group #x0648 ver) (joining-group-waw))
           (equal (code-point-joining-group #x064A ver) (joining-group-yeh))
           (equal (code-point-joining-group #x06CC ver)
                  (joining-group-farsi-yeh))
           (equal (code-point-joining-group #x06C3 ver)
                  (joining-group-teh-marbuta-goal))
           (equal (code-point-joining-group #x0710 ver) (joining-group-alaph))
           (equal (code-point-joining-group #x10AC0 ver)
                  (joining-group-manichaean-aleph))
           (equal (code-point-joining-group #x08BD ver)
                  (joining-group-african-noon))
           (equal (code-point-joining-group #x0640 ver)
                  (joining-group-no-joining-group))
           (equal (code-point-joining-group #x0041 ver)
                  (joining-group-no-joining-group))
           (equal (code-point-joining-group #x062A ver)
                  (joining-group-beh))
           (equal (code-point-joining-group #x0861 ver)
                  (joining-group-malayalam-ja))
           (equal (code-point-joining-type #x0861 ver)
                  (joining-type-non-joining))
           (equal (code-point-joining-type #x0640 ver)
                  (joining-type-join-causing))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule joining-group-examples
    (and (equal (code-point-joining-group #x0627 ver) (joining-group-alef))
         (equal (code-point-joining-group #x0622 ver) (joining-group-alef))
         (equal (code-point-joining-group #x0644 ver) (joining-group-lam))
         (equal (code-point-joining-group #x0628 ver) (joining-group-beh))
         (equal (code-point-joining-group #x062D ver) (joining-group-hah))
         (equal (code-point-joining-group #x0633 ver) (joining-group-seen))
         (equal (code-point-joining-group #x0646 ver) (joining-group-noon))
         (equal (code-point-joining-group #x0647 ver) (joining-group-heh))
         (equal (code-point-joining-group #x0648 ver) (joining-group-waw))
         (equal (code-point-joining-group #x064A ver) (joining-group-yeh))
         (equal (code-point-joining-group #x06CC ver)
                (joining-group-farsi-yeh))
         (equal (code-point-joining-group #x06C3 ver)
                (joining-group-teh-marbuta-goal))
         (equal (code-point-joining-group #x0710 ver) (joining-group-alaph))
         (equal (code-point-joining-group #x10AC0 ver)
                (joining-group-manichaean-aleph))
         (equal (code-point-joining-group #x08BD ver)
                (joining-group-african-noon))
         (equal (code-point-joining-group #x0640 ver)
                (joining-group-no-joining-group))
         (equal (code-point-joining-group #x0041 ver)
                (joining-group-no-joining-group))
         (equal (code-point-joining-group #x062A ver)
                (joining-group-beh))
         (equal (code-point-joining-group #x0861 ver)
                (joining-group-malayalam-ja))
         (equal (code-point-joining-type #x0861 ver)
                (joining-type-non-joining))
         (equal (code-point-joining-type #x0640 ver)
                (joining-type-join-causing)))
    :rule-classes nil
    :use joining-group-examples-at-version-fix))
