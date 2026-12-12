; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "centaur/fty/top" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(include-book "std/basic/controlled-configuration" :dir :system)
(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ property-alias-tables
  :parents (property-aliases)
  :short "The types of the tables of the aliases of the properties
          and of their values."
  :long
  (xdoc::topstring
   (xdoc::p
    "The files @('PropertyAliases.txt') and @('PropertyValueAliases.txt')
     of the Unicode Character Database
     give the aliases of each property and of each of its values
     [UAX #44, Section 5.8].
     A line of the first file has the aliases of a property:
     its short name, its long name, and other aliases if it has any.
     A line of the second file has the short name of a property
     and then the aliases of one of its values, in the same order;
     for @('Canonical_Combining_Class') the number of the value
     comes before them.
     The tables are the lines of the two files, as lists of strings.
     These representations are this library's own."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist alias-line
  :short "Fixtype of the lines of the files of aliases: lists of strings."
  :elt-type string
  :true-listp t
  :elementp-of-nil nil
  :pred alias-line-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist alias-line-list
  :short "Fixtype of lists of lines of the files of aliases."
  :elt-type alias-line
  :true-listp t
  :elementp-of-nil t
  :pred alias-line-listp)
