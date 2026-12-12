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

(defxdoc+ joining-group-tables
  :parents (tables)
  :short "The values of the @('Joining_Group') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Joining_Group') property tells,
     for each code point,
     which group of letters that join to their neighbors in the same way
     the character belongs to,
     in the Arabic script and in a few other scripts written like it
     [Unicode, Section 9.2].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-group-table
  :short "The names of the joining groups."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry of the table is the name of a joining group,
     as in the file @('PropertyValueAliases.txt')
     of the Unicode Character Database,
     in the order of that file, which is the order of the names.
     A joining group has one name there, but for @('Teh_Marbuta_Goal'),
     which that file also calls @('Hamza_On_Heh_Goal').
     The file @('ArabicShaping.txt'), which gives the property,
     writes the names in upper case and with spaces:
     @('AFRICAN FEH') for @('African_Feh').
     The table has the joining groups of Unicode 18.0.0;
     no joining group of an earlier supported version is missing from it.")
   (xdoc::p
    "The type @(tsee joining-group) has one value for each entry.
     The keyword of the value, and the name of its constructor,
     come from the name:
     the entry of @('African_Feh') gives the value
     @('(joining-group-african-feh)'), of kind @(':african-feh').
     The functions here compute those names from the table,
     for the macros that define the type and the functions on it."))

  (defconst *joining-group-table*
    '(("African_Feh")
      ("African_Noon")
      ("African_Qaf")
      ("Ain")
      ("Alaph")
      ("Alef")
      ("Beh")
      ("Beth")
      ("Burushaski_Yeh_Barree")
      ("Crown_Ain")
      ("Crown_Beh")
      ("Crown_Feh")
      ("Crown_Hah")
      ("Crown_Heh")
      ("Crown_Kaf")
      ("Crown_Meem")
      ("Crown_Sad")
      ("Crown_Seen")
      ("Crown_Tah")
      ("Dal")
      ("Dalath_Rish")
      ("E")
      ("Farsi_Yeh")
      ("Fe")
      ("Feh")
      ("Final_Semkath")
      ("Gaf")
      ("Gamal")
      ("Hah")
      ("Hanifi_Rohingya_Kinna_Ya")
      ("Hanifi_Rohingya_Pa")
      ("He")
      ("Heh")
      ("Heh_Goal")
      ("Heth")
      ("Kaf")
      ("Kaph")
      ("Kashmiri_Yeh")
      ("Khaph")
      ("Knotted_Heh")
      ("Lam")
      ("Lamadh")
      ("Malayalam_Bha")
      ("Malayalam_Ja")
      ("Malayalam_Lla")
      ("Malayalam_Llla")
      ("Malayalam_Nga")
      ("Malayalam_Nna")
      ("Malayalam_Nnna")
      ("Malayalam_Nya")
      ("Malayalam_Ra")
      ("Malayalam_Ssa")
      ("Malayalam_Tta")
      ("Manichaean_Aleph")
      ("Manichaean_Ayin")
      ("Manichaean_Beth")
      ("Manichaean_Daleth")
      ("Manichaean_Dhamedh")
      ("Manichaean_Five")
      ("Manichaean_Gimel")
      ("Manichaean_Heth")
      ("Manichaean_Hundred")
      ("Manichaean_Kaph")
      ("Manichaean_Lamedh")
      ("Manichaean_Mem")
      ("Manichaean_Nun")
      ("Manichaean_One")
      ("Manichaean_Pe")
      ("Manichaean_Qoph")
      ("Manichaean_Resh")
      ("Manichaean_Sadhe")
      ("Manichaean_Samekh")
      ("Manichaean_Taw")
      ("Manichaean_Ten")
      ("Manichaean_Teth")
      ("Manichaean_Thamedh")
      ("Manichaean_Twenty")
      ("Manichaean_Waw")
      ("Manichaean_Yodh")
      ("Manichaean_Zayin")
      ("Meem")
      ("Mim")
      ("No_Joining_Group")
      ("Noon")
      ("Nun")
      ("Nya")
      ("Pe")
      ("Qaf")
      ("Qaph")
      ("Reh")
      ("Reversed_Pe")
      ("Rohingya_Yeh")
      ("Sad")
      ("Sadhe")
      ("Seen")
      ("Semkath")
      ("Shin")
      ("Straight_Waw")
      ("Swash_Kaf")
      ("Syriac_Waw")
      ("Tah")
      ("Taw")
      ("Teh_Marbuta")
      ("Teh_Marbuta_Goal")
      ("Teth")
      ("Thin_Noon")
      ("Thin_Yeh")
      ("Vertical_Tail")
      ("Waw")
      ("Yeh")
      ("Yeh_Barree")
      ("Yeh_With_Tail")
      ("Yudh")
      ("Yudh_He")
      ("Zain")
      ("Zhain")))

  (defun joining-group-table-keyword (name)
    (declare (xargs :mode :program))
    (intern (acl2::string-upcase (acl2::substitute #\- #\_ name)) "KEYWORD"))

  (defun joining-group-table-constructor (name)
    (declare (xargs :mode :program))
    (intern-in-package-of-symbol
     (concatenate 'string
                  "JOINING-GROUP-"
                  (acl2::string-upcase (acl2::substitute #\- #\_ name)))
     'joining-group))

  (defun joining-group-table-sum-cases (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons (list (joining-group-table-keyword (first (car table))) nil)
            (joining-group-table-sum-cases (cdr table)))))

  (defun joining-group-table-case-args (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (list* (joining-group-table-keyword (first (car table)))
             (first (car table))
             (joining-group-table-case-args (cdr table)))))

  (defun joining-group-table-constructors (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons (cons (first (car table))
                  (joining-group-table-constructor (first (car table))))
            (joining-group-table-constructors (cdr table)))))

  (defun joining-group-table-items (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons `(xdoc::li ,(concatenate
                         'string
                         "@('" (first (car table)) "'): @('("
                         (acl2::string-downcase
                          (symbol-name
                           (joining-group-table-constructor
                            (first (car table)))))
                         ")')."))
            (joining-group-table-items (cdr table))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro def-joining-group-type ()
  `(xdoc::without-xdoc
    (fty::deftagsum joining-group
      ,@(joining-group-table-sum-cases *joining-group-table*)
      :pred joining-group-p)))

(def-joining-group-type)

(defmacro def-joining-group-topic ()
  `(defxdoc joining-group
     :parents (joining-group-tables)
     :short "Fixtype of the values of the @('Joining_Group') property."
     :long
     (xdoc::topstring
      (xdoc::p
       "There is one value for each entry of @('*joining-group-table*'):
        see @(see joining-group-table) for how the values are named.
        The values, with their names first
        and their constructors second, are:")
      (xdoc::ul ,@(joining-group-table-items *joining-group-table*))
      (xdoc::p
       "@('No_Joining_Group') is the value of the code points
        that are in no joining group, and the default.
        @('Thin_Noon') is a value from Unicode 17.0.0 on,
        and the ten values whose names start with @('Crown')
        are values from Unicode 18.0.0 on:
        no code point has them in the earlier supported versions.")
      (xdoc::p
       "The type is introduced with @(tsee fty::deftagsum).
        The constructors have no arguments.
        The recognizer of the type is @('joining-group-p'),
        its fixer is @('joining-group-fix'),
        and its equivalence is @('joining-group-equiv').
        The function @('joining-group-kind')
        returns the keyword of a value, such as @(':alef'),
        and the macro @('joining-group-case')
        distinguishes the values by their keywords.")
      (xdoc::p
       "Apart from the recognizer, which has a topic of one line
        so that the signatures of functions link to this type,
        these functions and macros
        have no documentation topics of their own.
        @(tsee fty::deftagsum) generates several topics for each value,
        and none of them would say more than this topic does.
        So we turn them off, with @('xdoc::without-xdoc')."))))

(def-joining-group-topic)

(defxdoc joining-group-p
  :parents (joining-group)
  :short "Recognizer of the values of the type @(tsee joining-group).")

;;;;;;;;;;;;;;;;;;;;

(defmacro def-joining-group-name ()
  `(define joining-group-name ((group joining-group-p))
     :returns (name stringp)
     :short "The name of a joining group."
     :long
     (xdoc::topstring
      (xdoc::p
       "This is the name of the value
        in the file @('PropertyValueAliases.txt')
        of the Unicode Character Database,
        with underscores between its words, as in that file."))
     (joining-group-case
      group ,@(joining-group-table-case-args *joining-group-table*))
     :hooks (:fix)))

(def-joining-group-name)

;;;;;;;;;;;;;;;;;;;;

(define joining-group-table-agrees-p ((entries true-listp))
  :returns (yes/no booleanp)
  :short "Check that each of the given names, each in a list of its own,
          is an entry of the table of the joining groups."
  :long
  (xdoc::topstring
   (xdoc::p
    "The book of each generated table calls this
     on the names of the file @('PropertyValueAliases.txt') of its version.
     So a joining group that is missing from @('*joining-group-table*'),
     or whose name is not written there as in the file,
     stops the certification of that book."))
  (or (endp entries)
      (and (member-equal (car entries) *joining-group-table*)
           (joining-group-table-agrees-p (cdr entries))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns joining-group
  :property "Joining_Group"
  :value-type joining-group
  :value-pred joining-group-p
  :value-fix joining-group-fix
  :default (joining-group-no-joining-group))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-group-run-table
  :short "Write a list of runs of @('Joining_Group') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the joining group, as a string
     (see @(tsee joining-group-name)):")
   (xdoc::codeblock
    "(joining-group-run-table"
    " (#x0000 #x061F \"No_Joining_Group\")"
    " (#x0620 #x0620 \"Yeh\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defmacro def-joining-group-constructors ()
    `(defconst *joining-group-constructors*
       ',(joining-group-table-constructors *joining-group-table*)))

  (def-joining-group-constructors)

  (defmacro joining-group-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *joining-group-constructors*
                              'joining-group-run
                              'joining-group-run-table))))
