; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "runs")

(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ age-tables
  :parents (tables)
  :short "The values of the @('Age') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Age') property tells, for each code point,
     the version of Unicode in which it was first assigned
     [UAX #44, Section 5.14].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum age
   (:v1-1 ())
   (:v2-0 ())
   (:v2-1 ())
   (:v3-0 ())
   (:v3-1 ())
   (:v3-2 ())
   (:v4-0 ())
   (:v4-1 ())
   (:v5-0 ())
   (:v5-1 ())
   (:v5-2 ())
   (:v6-0 ())
   (:v6-1 ())
   (:v6-2 ())
   (:v6-3 ())
   (:v7-0 ())
   (:v8-0 ())
   (:v9-0 ())
   (:v10-0 ())
   (:v11-0 ())
   (:v12-0 ())
   (:v12-1 ())
   (:v13-0 ())
   (:v14-0 ())
   (:v15-0 ())
   (:v15-1 ())
   (:v16-0 ())
   (:v17-0 ())
   (:v18-0 ())
   (:unassigned ())
   :pred age-p))

(defxdoc age
  :parents (age-tables)
  :short "Fixtype of the values of the @('Age') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "A value is a version of Unicode, given by its first two numbers,
     or @('Unassigned'), which is the default value.
     The twenty-nine versions, in the order in which they were released,
     with the short names that the file @('DerivedAge.txt')
     of the Unicode Character Database uses, are
     @('1.1'), @('2.0'), @('2.1'), @('3.0'), @('3.1'), @('3.2'), @('4.0'),
     @('4.1'), @('5.0'), @('5.1'), @('5.2'), @('6.0'), @('6.1'), @('6.2'),
     @('6.3'), @('7.0'), @('8.0'), @('9.0'), @('10.0'), @('11.0'), @('12.0'),
     @('12.1'), @('13.0'), @('14.0'), @('15.0'), @('15.1'), @('16.0'),
     @('17.0'), and @('18.0').
     Versions are tracked from 1.1 on, as that file says.
     The long name of a version is its short name after a @('V'),
     with a low line in the place of the full stop, such as @('V3_2'),
     and the short name of @('Unassigned') is @('NA')
     (see @(see property-aliases)).
     A version of Unicode adds its own value:
     the values here are those of the supported versions.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments:
     @('age-v') followed by the two numbers of the version
     with a hyphen between them, such as @('(age-v3-2)'),
     and @('(age-unassigned)').
     The recognizer of the type is @('age-p'),
     its fixer is @('age-fix'),
     and its equivalence is @('age-equiv').
     The function @('age-kind')
     returns the keyword of a value, such as @(':v3-2'),
     and the macro @('age-case')
     distinguishes the values by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 96 topics for this type,
     three of them for each value,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc age-p
  :parents (age)
  :short "Recognizer of the values of the type @(tsee age).")

;;;;;;;;;;;;;;;;;;;;

(defruled age-fix-in-terms-of-age-case
  :short "The fixing function of the values of the @('Age') property,
          as a choice among the values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This rule is disabled.
     When it is enabled,
     a term that takes a value of the property as an argument
     is split into one case for each value,
     and in each case the value is a constant."))
  (equal (age-fix value)
         (age-case value
                   :v1-1 (age-v1-1)
                   :v2-0 (age-v2-0)
                   :v2-1 (age-v2-1)
                   :v3-0 (age-v3-0)
                   :v3-1 (age-v3-1)
                   :v3-2 (age-v3-2)
                   :v4-0 (age-v4-0)
                   :v4-1 (age-v4-1)
                   :v5-0 (age-v5-0)
                   :v5-1 (age-v5-1)
                   :v5-2 (age-v5-2)
                   :v6-0 (age-v6-0)
                   :v6-1 (age-v6-1)
                   :v6-2 (age-v6-2)
                   :v6-3 (age-v6-3)
                   :v7-0 (age-v7-0)
                   :v8-0 (age-v8-0)
                   :v9-0 (age-v9-0)
                   :v10-0 (age-v10-0)
                   :v11-0 (age-v11-0)
                   :v12-0 (age-v12-0)
                   :v12-1 (age-v12-1)
                   :v13-0 (age-v13-0)
                   :v14-0 (age-v14-0)
                   :v15-0 (age-v15-0)
                   :v15-1 (age-v15-1)
                   :v16-0 (age-v16-0)
                   :v17-0 (age-v17-0)
                   :v18-0 (age-v18-0)
                   :unassigned (age-unassigned)))
  :enable (age-fix-when-v1-1
           age-fix-when-v2-0
           age-fix-when-v2-1
           age-fix-when-v3-0
           age-fix-when-v3-1
           age-fix-when-v3-2
           age-fix-when-v4-0
           age-fix-when-v4-1
           age-fix-when-v5-0
           age-fix-when-v5-1
           age-fix-when-v5-2
           age-fix-when-v6-0
           age-fix-when-v6-1
           age-fix-when-v6-2
           age-fix-when-v6-3
           age-fix-when-v7-0
           age-fix-when-v8-0
           age-fix-when-v9-0
           age-fix-when-v10-0
           age-fix-when-v11-0
           age-fix-when-v12-0
           age-fix-when-v12-1
           age-fix-when-v13-0
           age-fix-when-v14-0
           age-fix-when-v15-0
           age-fix-when-v15-1
           age-fix-when-v16-0
           age-fix-when-v17-0
           age-fix-when-v18-0
           age-fix-when-unassigned))

;;;;;;;;;;;;;;;;;;;;

(fty::deflist age-list
  :short "Fixtype of lists of values of the @('Age') property."
  :elt-type age
  :true-listp t
  :elementp-of-nil nil
  :pred age-listp)

;;;;;;;;;;;;;;;;;;;;

(define age-versions ()
  :returns (values age-listp)
  :short "The values of the @('Age') property that are versions,
          in the order in which the versions were released."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is every value but @('Unassigned')."))
  (list
   (age-v1-1)
   (age-v2-0)
   (age-v2-1)
   (age-v3-0)
   (age-v3-1)
   (age-v3-2)
   (age-v4-0)
   (age-v4-1)
   (age-v5-0)
   (age-v5-1)
   (age-v5-2)
   (age-v6-0)
   (age-v6-1)
   (age-v6-2)
   (age-v6-3)
   (age-v7-0)
   (age-v8-0)
   (age-v9-0)
   (age-v10-0)
   (age-v11-0)
   (age-v12-0)
   (age-v12-1)
   (age-v13-0)
   (age-v14-0)
   (age-v15-0)
   (age-v15-1)
   (age-v16-0)
   (age-v17-0)
   (age-v18-0))

  ///

  (defrule member-equal-of-age-fix-and-age-versions
    (iff (member-equal (age-fix value) (age-versions))
         (not (equal (age-kind value) :unassigned)))
    :enable age-fix-in-terms-of-age-case))

;;;;;;;;;;;;;;;;;;;;

(define age-name ((value age-p))
  :returns (name stringp)
  :short "The short name of a value of the @('Age') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the name of the value in the data lines
     of the file @('DerivedAge.txt') of the Unicode Character Database,
     such as @('3.2'), and @('NA') for @('Unassigned')."))
  (age-case
   value
   :v1-1 "1.1"
   :v2-0 "2.0"
   :v2-1 "2.1"
   :v3-0 "3.0"
   :v3-1 "3.1"
   :v3-2 "3.2"
   :v4-0 "4.0"
   :v4-1 "4.1"
   :v5-0 "5.0"
   :v5-1 "5.1"
   :v5-2 "5.2"
   :v6-0 "6.0"
   :v6-1 "6.1"
   :v6-2 "6.2"
   :v6-3 "6.3"
   :v7-0 "7.0"
   :v8-0 "8.0"
   :v9-0 "9.0"
   :v10-0 "10.0"
   :v11-0 "11.0"
   :v12-0 "12.0"
   :v12-1 "12.1"
   :v13-0 "13.0"
   :v14-0 "14.0"
   :v15-0 "15.0"
   :v15-1 "15.1"
   :v16-0 "16.0"
   :v17-0 "17.0"
   :v18-0 "18.0"
   :unassigned "NA")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define age-major ((value age-p))
  :returns (major natp :rule-classes (:rewrite :type-prescription))
  :short "The first number of the version that a value
          of the @('Age') property is."
  :long
  (xdoc::topstring
   (xdoc::p
    "For example, 3 for the value @('3.2').
     The result is 0 for @('Unassigned'), which is not a version."))
  (age-case
   value
   :v1-1 1
   :v2-0 2
   :v2-1 2
   :v3-0 3
   :v3-1 3
   :v3-2 3
   :v4-0 4
   :v4-1 4
   :v5-0 5
   :v5-1 5
   :v5-2 5
   :v6-0 6
   :v6-1 6
   :v6-2 6
   :v6-3 6
   :v7-0 7
   :v8-0 8
   :v9-0 9
   :v10-0 10
   :v11-0 11
   :v12-0 12
   :v12-1 12
   :v13-0 13
   :v14-0 14
   :v15-0 15
   :v15-1 15
   :v16-0 16
   :v17-0 17
   :v18-0 18
   :unassigned 0)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define age-minor ((value age-p))
  :returns (minor natp :rule-classes (:rewrite :type-prescription))
  :short "The second number of the version that a value
          of the @('Age') property is."
  :long
  (xdoc::topstring
   (xdoc::p
    "For example, 2 for the value @('3.2').
     The result is 0 for @('Unassigned'), which is not a version."))
  (age-case
   value
   :v1-1 1
   :v2-0 0
   :v2-1 1
   :v3-0 0
   :v3-1 1
   :v3-2 2
   :v4-0 0
   :v4-1 1
   :v5-0 0
   :v5-1 1
   :v5-2 2
   :v6-0 0
   :v6-1 1
   :v6-2 2
   :v6-3 3
   :v7-0 0
   :v8-0 0
   :v9-0 0
   :v10-0 0
   :v11-0 0
   :v12-0 0
   :v12-1 1
   :v13-0 0
   :v14-0 0
   :v15-0 0
   :v15-1 1
   :v16-0 0
   :v17-0 0
   :v18-0 0
   :unassigned 0)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define age<= ((value1 age-p) (value2 age-p))
  :returns (yes/no booleanp)
  :short "Check if a value of the @('Age') property is a version
          that is another such version or was released before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The versions are compared by their first numbers,
     and by their second numbers when the first are the same.
     The result is false when one of the two values is @('Unassigned'):
     that value is not a version.
     On the versions, the order is reflexive, transitive,
     antisymmetric and total."))
  (and (not (age-case value1 :unassigned))
       (not (age-case value2 :unassigned))
       (or (< (age-major value1) (age-major value2))
           (and (equal (age-major value1) (age-major value2))
                (<= (age-minor value1) (age-minor value2)))))
  :hooks (:fix)

  ///

  (defrule age<=-reflexive
    (equal (age<= value value)
           (not (equal (age-kind value) :unassigned))))

  (defruled age<=-transitive
    (implies (and (age<= value1 value2)
                  (age<= value2 value3))
             (age<= value1 value3)))

  (defruled age<=-antisymmetric
    (implies (and (age<= value1 value2)
                  (age<= value2 value1))
             (equal (age-fix value1)
                    (age-fix value2)))
    :enable (age-major
             age-minor
             age-fix-when-v1-1
             age-fix-when-v2-0
             age-fix-when-v2-1
             age-fix-when-v3-0
             age-fix-when-v3-1
             age-fix-when-v3-2
             age-fix-when-v4-0
             age-fix-when-v4-1
             age-fix-when-v5-0
             age-fix-when-v5-1
             age-fix-when-v5-2
             age-fix-when-v6-0
             age-fix-when-v6-1
             age-fix-when-v6-2
             age-fix-when-v6-3
             age-fix-when-v7-0
             age-fix-when-v8-0
             age-fix-when-v9-0
             age-fix-when-v10-0
             age-fix-when-v11-0
             age-fix-when-v12-0
             age-fix-when-v12-1
             age-fix-when-v13-0
             age-fix-when-v14-0
             age-fix-when-v15-0
             age-fix-when-v15-1
             age-fix-when-v16-0
             age-fix-when-v17-0
             age-fix-when-v18-0
             age-fix-when-unassigned))

  (defruled age<=-total
    (implies (and (not (equal (age-kind value1) :unassigned))
                  (not (equal (age-kind value2) :unassigned)))
             (or (age<= value1 value2)
                 (age<= value2 value1)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns age
  :property "Age"
  :value-type age
  :value-pred age-p
  :value-fix age-fix
  :default (age-unassigned))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection age-run-table
  :short "Write a list of runs of @('Age') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the short name of the value, as a string
     (see @(tsee age-name)):")
   (xdoc::codeblock
    "(age-run-table"
    " (#x0000 #x01F5 \"1.1\")"
    " (#x01F6 #x01F9 \"3.0\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *age-constructors*
    '(("1.1" . age-v1-1)
      ("2.0" . age-v2-0)
      ("2.1" . age-v2-1)
      ("3.0" . age-v3-0)
      ("3.1" . age-v3-1)
      ("3.2" . age-v3-2)
      ("4.0" . age-v4-0)
      ("4.1" . age-v4-1)
      ("5.0" . age-v5-0)
      ("5.1" . age-v5-1)
      ("5.2" . age-v5-2)
      ("6.0" . age-v6-0)
      ("6.1" . age-v6-1)
      ("6.2" . age-v6-2)
      ("6.3" . age-v6-3)
      ("7.0" . age-v7-0)
      ("8.0" . age-v8-0)
      ("9.0" . age-v9-0)
      ("10.0" . age-v10-0)
      ("11.0" . age-v11-0)
      ("12.0" . age-v12-0)
      ("12.1" . age-v12-1)
      ("13.0" . age-v13-0)
      ("14.0" . age-v14-0)
      ("15.0" . age-v15-0)
      ("15.1" . age-v15-1)
      ("16.0" . age-v16-0)
      ("17.0" . age-v17-0)
      ("18.0" . age-v18-0)
      ("NA" . age-unassigned)))

  (defmacro age-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *age-constructors*
                              'age-run
                              'age-run-table))))
