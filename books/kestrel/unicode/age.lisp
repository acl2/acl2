; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "age-tables")
(include-book "general-category")
(include-book "noncharacters")

(include-book "data/v16.0.0/derived-age")
(include-book "data/v17.0.0/derived-age")
(include-book "data/v18.0.0/derived-age")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ age-property
  :parents (unicode)
  :short "The @('Age') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property tells, for each code point,
     the version of Unicode in which it was first assigned:
     to a character, to a surrogate, to private use,
     or as a noncharacter [UAX #44, Section 5.14].
     A code point that is still reserved has the value @('Unassigned').
     See @(see age-tables) for the values.
     We take the property from the file @('DerivedAge.txt')
     of the Unicode Character Database, for each supported version.")
   (xdoc::p
    "Each supported version has its own table,
     which has the ages up to that version:
     @(tsee code-point-age) gives the value of a code point in a version,
     and @(tsee age-ranges) the code points that have a value.
     A regular expression uses the property in another way
     [UAX #44, Section 5.14] [UTS #18, Section 1.2.7]:
     an expression that names a version stands for the code points
     that were assigned in that version or before it.
     Those are @(tsee age-at-most-p) and @(tsee age-at-most-ranges).")
   (xdoc::p
    "The theorems of @(see age-theorems) relate the property
     to @('General_Category') and to the noncharacters,
     and those of @(see age-across-versions)
     say that an age does not change from a version to a later one,
     and that the code points with the age of a supported version
     are the ones that the version assigns."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define age-runs ((ver versionp))
  :returns (runs age-run-listp)
  :short "The @('Age') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *age-v16.0.0*
                :v17.0.0 *age-v17.0.0*
                :v18.0.0 *age-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule age-runs-cover-all-code-points
    (age-run-list-covers-p 0 #x10FFFF (age-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree age-tree
  :runs (age-runs ver)
  :runs-name age
  :enable (age-runs)
  :short "The search tree of the runs of @('Age'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-age ((cp code-point-p) (ver versionp))
  :returns (value age-p)
  :short "The @('Age') of a code point, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the version of the table:
     a code point that Unicode 17.0.0 assigns
     has the value @('Unassigned') in 16.0.0
     and the value @('17.0') in 17.0.0 and in 18.0.0."))
  (mbe :logic (age-run-list-lookup cp (age-runs ver))
       :exec (age-range-tree-lookup cp (age-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define age-ranges ((value age-p) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that have a given @('Age'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (age-run-list-ranges value (age-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-age-ranges
    (equal (code-point-in-ranges-p cp (age-ranges value ver))
           (equal (code-point-age cp ver)
                  (age-fix value)))
    :enable (code-point-age
             code-point-in-age-run-list-ranges))

  (defruled equal-of-code-point-age
    (equal (equal (code-point-age cp ver) value)
           (and (age-p value)
                (code-point-in-ranges-p cp (age-ranges value ver))))
    :enable code-point-in-age-ranges
    :disable age-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define version-age ((ver versionp))
  :returns (value age-p)
  :short "The value of the @('Age') property
          that a supported version of Unicode is."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the age of the code points that the version assigns."))
  (version-case ver
                :v16.0.0 (age-v16-0)
                :v17.0.0 (age-v17-0)
                :v18.0.0 (age-v18-0))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define age-at-most-p ((cp code-point-p) (value age-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point was assigned in a given version
          or before it, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the given version,
     as a value of the @('Age') property,
     and the third is the supported version whose table is read.
     The result is true if the @('Age') of the code point is a version
     that is the given one or was released before it
     (see @(tsee age<=)).
     It is false if the code point is unassigned in the table,
     and if the second argument is @('Unassigned').")
   (xdoc::p
    "This is how [UTS #18, Section 1.2.7] reads the property
     in a regular expression:
     an expression for the age 3.0
     matches the code points whose @('Age') is 3.0 or less."))
  (age<= (code-point-age cp ver) value)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define age-list-at-most-ranges ((values age-listp)
                                 (bound age-p)
                                 (ver versionp))
  :returns (ranges range-listp
                   :hints (("Goal"
                            :induct (age-list-at-most-ranges values bound ver)
                            :in-theory (enable age-list-at-most-ranges))))
  :short "The ranges of the code points whose @('Age')
          is one of the values of a list
          that are versions up to a given one,
          in a version of Unicode."
  (cond ((endp values) nil)
        ((age<= (car values) bound)
         (ranges-union (age-ranges (car values) ver)
                       (age-list-at-most-ranges (cdr values) bound ver)))
        (t (age-list-at-most-ranges (cdr values) bound ver)))
  :verify-guards :after-returns
  :hooks nil ; done below

  ///

  (fty::deffixequiv age-list-at-most-ranges
    :hints (("Goal"
             :induct (age-list-at-most-ranges values bound ver)
             :expand ((:free (bound ver)
                       (age-list-at-most-ranges (age-list-fix values)
                                                bound ver))
                      (:free (bound ver)
                       (age-list-at-most-ranges values bound ver)))
             :in-theory (enable age-list-at-most-ranges))))

  (defruled code-point-in-age-list-at-most-ranges
    (equal (code-point-in-ranges-p
            cp (age-list-at-most-ranges values bound ver))
           (and (member-equal (code-point-age cp ver)
                              (age-list-fix values))
                (age<= (code-point-age cp ver) bound)
                t))
    :induct (age-list-at-most-ranges values bound ver)
    :enable (age-list-at-most-ranges
             code-point-in-age-ranges
             age-list-fix
             member-equal)
    :disable age-ranges))

;;;;;;;;;;;;;;;;;;;;

(define age-at-most-ranges ((value age-p) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that were assigned
          in a given version or before it, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points of @(tsee age-at-most-p).
     The ranges are in increasing order and do not overlap.
     They are computed at each call,
     from the ranges of each version up to the given one."))
  (age-list-at-most-ranges (age-versions) value ver)
  :hooks (:fix)

  ///

  (defruled code-point-in-age-at-most-ranges
    (equal (code-point-in-ranges-p cp (age-at-most-ranges value ver))
           (age-at-most-p cp value ver))
    :enable (age-at-most-p
             code-point-in-age-list-at-most-ranges
             age<=)
    :disable ((:e age-versions))
    :use (:instance member-equal-of-age-fix-and-age-versions
                    (value (code-point-age cp ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection age-theorems
  :short "Theorems about @('Age')
          that hold in every supported version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says which code points have the value
     @('Unassigned'): those whose @('General_Category')
     is @('Unassigned') and that are not noncharacters.
     A noncharacter has that @('General_Category') and has an age,
     since it was assigned as a noncharacter.
     The second theorem is the same for one code point
     (see @(tsee assigned-p) and @(tsee noncharacter-p)).")
   (xdoc::p
    "The third theorem says that the table of a version
     has no age after that version:
     the code points that were assigned in the version or before it
     (see @(tsee age-at-most-ranges) and @(tsee version-age))
     are all those whose @('Age') is not @('Unassigned').
     The fourth theorem is the same for one code point:
     its @('Age'), if it is not @('Unassigned'),
     is the version or an earlier one (see @(tsee age<=)).")
   (xdoc::p
    "These are proved by evaluation on the tables, for each version:
     so adding a version checks them for that version."))

  (defruled age-ranges-of-unassigned
    (equal (age-ranges (age-unassigned) ver)
           (ranges-difference
            (general-category-ranges (general-category-unassigned) ver)
            (noncharacter-ranges ver)))
    :enable (age-ranges
             age-runs
             general-category-ranges
             general-category-runs
             noncharacter-ranges))

  (defrulel age-kind-is-unassigned
    (implies (age-p value)
             (equal (equal (age-kind value) :unassigned)
                    (equal value (age-unassigned))))
    :enable equal-of-age-unassigned
    :disable ((:e age-unassigned)))

  (defruled code-point-age-is-unassigned
    (equal (equal (age-kind (code-point-age cp ver)) :unassigned)
           (and (not (assigned-p cp ver))
                (not (noncharacter-p cp ver))))
    :enable (equal-of-code-point-age
             age-ranges-of-unassigned
             assigned-p-in-terms-of-ranges
             noncharacter-p)
    :disable ((:e age-unassigned)
              (:e general-category-unassigned)))

  (defrulel age-at-most-ranges-of-version-age-at-version-fix
    (b* ((ver (version-fix ver)))
      (equal (age-at-most-ranges (version-age ver) ver)
             (ranges-complement (age-ranges (age-unassigned) ver))))
    :enable version-fix-in-terms-of-version-case)

  (defruled age-at-most-ranges-of-version-age
    (equal (age-at-most-ranges (version-age ver) ver)
           (ranges-complement (age-ranges (age-unassigned) ver)))
    :use age-at-most-ranges-of-version-age-at-version-fix)

  (defruled age<=-of-code-point-age-and-version-age
    (implies (not (equal (age-kind (code-point-age cp ver)) :unassigned))
             (age<= (code-point-age cp ver) (version-age ver)))
    :enable (age-at-most-ranges-of-version-age
             age-at-most-p
             code-point-in-age-ranges)
    :disable ((:e age-unassigned))
    :use (:instance code-point-in-age-at-most-ranges
                    (value (version-age ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection age-across-versions
  :short "The @('Age') of a code point does not change
          from a version of Unicode to a later one,
          and the code points with the age of a version
          are those that the version assigns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is about two supported versions,
     the first released before the second (see @(tsee version<=)):
     a code point whose @('Age') is not @('Unassigned')
     in the table of the first has the same @('Age')
     in the table of the second.
     [UAX #44, Section 5.14] says that the property is immutable;
     here that is a theorem about the tables,
     proved by evaluation, for each pair of versions and each value:
     each range of the value in the earlier version
     is within a range of the value in the later one.")
   (xdoc::p
    "The other two theorems are about the two supported versions
     that have a supported version before them.
     In the table of 17.0.0 or of a later version,
     the code points whose @('Age') is @('17.0')
     are those that are assigned in 17.0.0 and not in 16.0.0
     (see @(tsee assigned-p));
     and likewise for @('18.0'), with 18.0.0 and 17.0.0.
     [UAX #44, Section 5.14] says that the property is made
     by comparing the assigned characters of successive versions.
     No noncharacter is among these code points:
     the noncharacters are the same in every version."))

  (defrulel age-ranges-within-ranges-of-later-version-at-fix
    (b* ((ver1 (version-fix ver1))
         (ver2 (version-fix ver2))
         (value (age-fix value)))
      (implies (and (version<= ver1 ver2)
                    (not (equal (age-kind value) :unassigned)))
               (ranges-within-ranges-p (age-ranges value ver1)
                                       (age-ranges value ver2))))
    :enable (version-fix-in-terms-of-version-case
             age-fix-in-terms-of-age-case))

  (defrulel age-ranges-within-ranges-of-later-version
    (implies (and (version<= ver1 ver2)
                  (not (equal (age-kind value) :unassigned)))
             (ranges-within-ranges-p (age-ranges value ver1)
                                     (age-ranges value ver2)))
    :use age-ranges-within-ranges-of-later-version-at-fix)

  (defruled code-point-age-of-later-version
    (implies (and (version<= ver1 ver2)
                  (not (equal (age-kind (code-point-age cp ver1))
                              :unassigned)))
             (equal (code-point-age cp ver2)
                    (code-point-age cp ver1)))
    :enable (equal-of-code-point-age
             code-point-in-ranges-p-when-ranges-within-ranges-p)
    :use ((:instance code-point-in-age-ranges
                     (value (code-point-age cp ver1))
                     (ver ver1))
          (:instance age-ranges-within-ranges-of-later-version
                     (value (code-point-age cp ver1)))))

  (defruled age-ranges-of-v17-0
    (implies (version<= (version-v17.0.0) ver)
             (equal (age-ranges (age-v17-0) ver)
                    (ranges-difference
                     (general-category-ranges (general-category-unassigned)
                                              (version-v16.0.0))
                     (general-category-ranges (general-category-unassigned)
                                              (version-v17.0.0)))))
    :enable (version<=
             version-rank
             age-ranges
             age-runs
             general-category-ranges
             general-category-runs))

  (defruled age-ranges-of-v18-0
    (implies (version<= (version-v18.0.0) ver)
             (equal (age-ranges (age-v18-0) ver)
                    (ranges-difference
                     (general-category-ranges (general-category-unassigned)
                                              (version-v17.0.0))
                     (general-category-ranges (general-category-unassigned)
                                              (version-v18.0.0)))))
    :enable (version<=
             version-rank
             age-ranges
             age-runs
             general-category-ranges
             general-category-runs))

  (defruled code-point-age-is-v17-0
    (implies (version<= (version-v17.0.0) ver)
             (equal (equal (code-point-age cp ver) (age-v17-0))
                    (and (assigned-p cp (version-v17.0.0))
                         (not (assigned-p cp (version-v16.0.0))))))
    :enable (equal-of-code-point-age
             age-ranges-of-v17-0
             assigned-p-in-terms-of-ranges)
    :disable ((:e age-v17-0)
              (:e general-category-unassigned)))

  (defruled code-point-age-is-v18-0
    (implies (version<= (version-v18.0.0) ver)
             (equal (equal (code-point-age cp ver) (age-v18-0))
                    (and (assigned-p cp (version-v18.0.0))
                         (not (assigned-p cp (version-v17.0.0))))))
    :enable (equal-of-code-point-age
             age-ranges-of-v18-0
             assigned-p-in-terms-of-ranges)
    :disable ((:e age-v18-0)
              (:e general-category-unassigned))))
