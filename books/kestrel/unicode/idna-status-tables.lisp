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

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ idna-status-tables
  :parents (tables)
  :short "The values of the Status field of the IDNA Mapping Table,
          and tables of runs of code points that have the same Status."
  :long
  (xdoc::topstring
   (xdoc::p
    "The IDNA Mapping Table of [UTS #46, Section 5]
     gives each code point a Status,
     which says what Unicode IDNA Compatibility Processing
     does with the code point (see @(see idna-mapping-table)).
     The Status of the code points is represented
     as a list of @(see runs)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum idna-status
  :short "Fixtype of the values of the Status field
          of the IDNA Mapping Table."
  :long
  (xdoc::topstring
   (xdoc::p
    "The five values, as [UTS #46, Section 5] lists them, are:")
   (xdoc::ul
    (xdoc::li "@('valid'): the code point is valid and is not changed,
               such as @('a').")
    (xdoc::li "@('ignored'): the code point is removed,
               such as U+00AD SOFT HYPHEN.")
    (xdoc::li "@('mapped'): the code point is replaced
               by the sequence of code points of its Mapping,
               such as @('A'), which is replaced by @('a').")
    (xdoc::li "@('deviation'): the code point is replaced by its Mapping
               or left as it is, depending on whether the processing
               is transitional or not,
               such as U+00DF LATIN SMALL LETTER SHARP S,
               whose Mapping is @('ss').")
    (xdoc::li "@('disallowed'): the code point is not allowed,
               such as U+0080, a control character."))
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each value has a constructor without arguments,
     named @('idna-status-') followed by the value:
     for example, @('(idna-status-mapped)').
     The recognizer of the type is @('idna-status-p'),
     its fixer is @('idna-status-fix'),
     and its equivalence is @('idna-status-equiv').
     The function @('idna-status-kind')
     returns the keyword of a value, such as @(':mapped'),
     and the macro @('idna-status-case')
     distinguishes the values by their keywords."))
  (:valid ())
  (:ignored ())
  (:mapped ())
  (:deviation ())
  (:disallowed ())
  :pred idna-status-p)

;;;;;;;;;;;;;;;;;;;;

(define idna-status-name ((value idna-status-p))
  :returns (name stringp)
  :short "The name of a value of the Status field
          of the IDNA Mapping Table."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is how the file @('IdnaMappingTable.txt') writes the value."))
  (idna-status-case value
                    :valid "valid"
                    :ignored "ignored"
                    :mapped "mapped"
                    :deviation "deviation"
                    :disallowed "disallowed")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruns idna-status
  :property "Status of the IDNA Mapping Table"
  :value-type idna-status
  :value-pred idna-status-p
  :value-fix idna-status-fix
  :default (idna-status-disallowed))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection idna-status-run-table
  :short "Write a list of runs of the Status of the IDNA Mapping Table
          compactly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each run is written as a triple
     of the minimum code point, the maximum code point,
     and the name of the Status, as a string
     (see @(tsee idna-status-name)):")
   (xdoc::codeblock
    "(idna-status-run-table"
    " (#x0000 #x002C \"valid\")"
    " (#x0041 #x0041 \"mapped\"))")
   (xdoc::p
    "See @(see run-tables) for what this expands to."))

  (defconst *idna-status-constructors*
    '(("valid" . idna-status-valid)
      ("ignored" . idna-status-ignored)
      ("mapped" . idna-status-mapped)
      ("deviation" . idna-status-deviation)
      ("disallowed" . idna-status-disallowed)))

  (defmacro idna-status-run-table (&rest triples)
    `(list ,@(run-table-forms triples
                              :value
                              *idna-status-constructors*
                              'idna-status-run
                              'idna-status-run-table))))
