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

(defxdoc+ line-break-tables
  :parents (tables)
  :short "The values of the @('Line_Break') property,
          and tables of runs of code points that have the same value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Line_Break') property gives each code point
     its line breaking class,
     for the Unicode Line Breaking Algorithm [UAX #14].
     The property is represented as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-break-table
  :short "The short names and the long names of the line breaking classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry of the table is the short name of a line breaking class
     and its long name,
     as in the file @('PropertyValueAliases.txt')
     of the Unicode Character Database,
     in the order of that file, which is the order of the short names.
     The short names are the names of the classes in [UAX #14],
     whose Table 1 describes each class,
     and in the file @('LineBreak.txt'), which gives the property.
     The table has the classes of Unicode 18.0.0;
     no class of an earlier supported version is missing from it.")
   (xdoc::p
    "The type @(tsee line-break) has one value for each entry.
     The keyword of the value, and the name of its constructor,
     come from the short name,
     because the rules of [UAX #14] are written with the short names:
     the entry of @('OP') gives the value
     @('(line-break-op)'), of kind @(':op').
     The functions here compute those names from the table,
     for the macros that define the type and the functions on it."))

  (defconst *line-break-table*
    '(("AI" "Ambiguous")
      ("AK" "Aksara")
      ("AL" "Alphabetic")
      ("AP" "Aksara_Prebase")
      ("AS" "Aksara_Start")
      ("B2" "Break_Both")
      ("BA" "Break_After")
      ("BB" "Break_Before")
      ("BK" "Mandatory_Break")
      ("CB" "Contingent_Break")
      ("CJ" "Conditional_Japanese_Starter")
      ("CL" "Close_Punctuation")
      ("CM" "Combining_Mark")
      ("CP" "Close_Parenthesis")
      ("CR" "Carriage_Return")
      ("EB" "E_Base")
      ("EM" "E_Modifier")
      ("EX" "Exclamation")
      ("GL" "Glue")
      ("H2" "H2")
      ("H3" "H3")
      ("HH" "Unambiguous_Hyphen")
      ("HL" "Hebrew_Letter")
      ("HY" "Hyphen")
      ("ID" "Ideographic")
      ("IN" "Inseparable")
      ("IS" "Infix_Numeric")
      ("JL" "JL")
      ("JT" "JT")
      ("JV" "JV")
      ("LF" "Line_Feed")
      ("NL" "Next_Line")
      ("NS" "Nonstarter")
      ("NU" "Numeric")
      ("OP" "Open_Punctuation")
      ("PO" "Postfix_Numeric")
      ("PR" "Prefix_Numeric")
      ("QU" "Quotation")
      ("RI" "Regional_Indicator")
      ("SA" "Complex_Context")
      ("SG" "Surrogate")
      ("SP" "Space")
      ("SY" "Break_Symbols")
      ("VF" "Virama_Final")
      ("VI" "Virama")
      ("WJ" "Word_Joiner")
      ("XX" "Unknown")
      ("ZW" "ZWSpace")
      ("ZWJ" "ZWJ")))

  (defun line-break-table-keyword (name)
    (declare (xargs :mode :program))
    (intern (acl2::string-upcase name) "KEYWORD"))

  (defun line-break-table-constructor (name)
    (declare (xargs :mode :program))
    (intern-in-package-of-symbol
     (concatenate 'string "LINE-BREAK-" (acl2::string-upcase name))
     'line-break))

  (defun line-break-table-sum-cases (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons (list (line-break-table-keyword (first (car table))) nil)
            (line-break-table-sum-cases (cdr table)))))

  (defun line-break-table-case-args (table longp)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (list* (line-break-table-keyword (first (car table)))
             (if longp (second (car table)) (first (car table)))
             (line-break-table-case-args (cdr table) longp))))

  (defun line-break-table-constructors (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons (cons (first (car table))
                  (line-break-table-constructor (first (car table))))
            (line-break-table-constructors (cdr table)))))

  (defun line-break-table-items (table)
    (declare (xargs :mode :program))
    (if (endp table)
        nil
      (cons `(xdoc::li ,(concatenate
                         'string
                         "@('" (first (car table)) "'), @('"
                         (second (car table)) "'): @('("
                         (acl2::string-downcase
                          (symbol-name
                           (line-break-table-constructor
                            (first (car table)))))
                         ")')."))
            (line-break-table-items (cdr table))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro def-line-break-type ()
  `(xdoc::without-xdoc
    (fty::deftagsum line-break
      ,@(line-break-table-sum-cases *line-break-table*)
      :pred line-break-p)))

(def-line-break-type)

(defmacro def-line-break-topic ()
  `(defxdoc line-break
     :parents (line-break-tables)
     :short "Fixtype of the values of the @('Line_Break') property."
     :long
     (xdoc::topstring
      (xdoc::p
       "There is one value for each entry of @('*line-break-table*'):
        see @(see line-break-table) for how the values are named.
        The values, with their short names first,
        their long names second, and their constructors third, are:")
      (xdoc::ul ,@(line-break-table-items *line-break-table*))
      (xdoc::p
       "@('XX') (@('Unknown')) is the default value.
        @('HH') (@('Unambiguous_Hyphen')) is a class from Unicode 17.0.0 on:
        no code point has it in Unicode 16.0.0.")
      (xdoc::p
       "The type is introduced with @(tsee fty::deftagsum).
        The constructors have no arguments.
        The recognizer of the type is @('line-break-p'),
        its fixer is @('line-break-fix'),
        and its equivalence is @('line-break-equiv').
        The function @('line-break-kind')
        returns the keyword of a value, such as @(':op'),
        and the macro @('line-break-case')
        distinguishes the values by their keywords.")
      (xdoc::p
       "Apart from the recognizer, which has a topic of one line
        so that the signatures of functions link to this type,
        these functions and macros
        have no documentation topics of their own.
        @(tsee fty::deftagsum) generates several topics for each value,
        and none of them would say more than this topic does.
        So we turn them off, with @('xdoc::without-xdoc')."))))

(def-line-break-topic)

(defxdoc line-break-p
  :parents (line-break)
  :short "Recognizer of the values of the type @(tsee line-break).")

;;;;;;;;;;;;;;;;;;;;

(defmacro def-line-break-name ()
  `(define line-break-name ((class line-break-p))
     :returns (name stringp)
     :short "The short name of a line breaking class."
     :long
     (xdoc::topstring
      (xdoc::p
       "This is the name of the class in [UAX #14]
        and in the data lines of the file @('LineBreak.txt')
        of the Unicode Character Database."))
     (line-break-case
      class ,@(line-break-table-case-args *line-break-table* nil))
     :hooks (:fix)))

(def-line-break-name)

;;;;;;;;;;;;;;;;;;;;

(defmacro def-line-break-long-name ()
  `(define line-break-long-name ((class line-break-p))
     :returns (name stringp)
     :short "The long name of a line breaking class."
     :long
     (xdoc::topstring
      (xdoc::p
       "This is the long name of the value
        in the file @('PropertyValueAliases.txt')
        of the Unicode Character Database,
        with underscores between its words, as in that file."))
     (line-break-case
      class ,@(line-break-table-case-args *line-break-table* t))
     :hooks (:fix)))

(def-line-break-long-name)

;;;;;;;;;;;;;;;;;;;;

(define line-break-table-agrees-p ((entries true-listp))
  :returns (yes/no booleanp)
  :short "Check that each of the given pairs of a short name and a long name
          is an entry of the table of the line breaking classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The book of each generated table calls this
     on the pairs of the file @('PropertyValueAliases.txt') of its version.
     So a class that is missing from @('*line-break-table*'),
     or whose names are not written there as in the file,
     stops the certification of that book."))
  (or (endp entries)
      (and (member-equal (car entries) *line-break-table*)
           (line-break-table-agrees-p (cdr entries))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns line-break
  :property "Line_Break"
  :value-type line-break
  :value-pred line-break-p
  :value-fix line-break-fix
  :default (line-break-xx))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-break-run-table
  :short "Write a list of runs of @('Line_Break') compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the short name of the class, as a string
     (see @(tsee line-break-name)):")
   (xdoc::codeblock
    "(line-break-run-table"
    " (#x0000 #x0008 \"CM\")"
    " (#x0009 #x0009 \"BA\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defmacro def-line-break-constructors ()
    `(defconst *line-break-constructors*
       ',(line-break-table-constructors *line-break-table*)))

  (def-line-break-constructors)

  (defmacro line-break-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *line-break-constructors*
                              'line-break-run
                              'line-break-run-table))))
