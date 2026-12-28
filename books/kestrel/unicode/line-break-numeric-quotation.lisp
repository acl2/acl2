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
(include-book "range-trees")

(include-book "data/v16.0.0/line-break")
(include-book "data/v17.0.0/line-break")
(include-book "data/v18.0.0/line-break")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ line-break-numeric-and-quotation
  :parents (unicode)
  :short "The code points whose @('Line_Break') is @('NU') or @('QU')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Line_Break') property gives each code point
     a class for the Unicode Line Breaking Algorithm [UAX #14].
     The class @('NU'), Numeric, is that of the digits
     and of some signs that go with numbers,
     and the class @('QU'), Quotation, is that of the quotation marks
     that can open or close a quotation.
     The rules of the algorithm are in @(see line-breaking).
     These two classes have predicates of their own here
     because [UAX #29, Table 4]
     describes with them the values @('Numeric') and @('Close')
     of @('Sentence_Break')
     (see @(see sentence-break-derivation)).
     We take them from the file @('LineBreak.txt')
     of the Unicode Character Database, for each supported version.
     The whole property, with all its classes,
     is in @(see line-break-property),
     where theorems say that these predicates agree with it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-numeric-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('Line_Break') is @('NU'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *line-break-nu-v16.0.0*
                :v17.0.0 *line-break-nu-v17.0.0*
                :v18.0.0 *line-break-nu-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree line-break-numeric-tree
  :ranges (line-break-numeric-ranges ver)
  :enable (line-break-numeric-ranges)
  :short "The search tree of the ranges of the code points
          whose @('Line_Break') is @('NU'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define line-break-numeric-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Line_Break') of a code point is @('NU'),
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (line-break-numeric-ranges ver))
       :exec (code-point-in-range-tree-p cp (line-break-numeric-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-quotation-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('Line_Break') is @('QU'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *line-break-qu-v16.0.0*
                :v17.0.0 *line-break-qu-v17.0.0*
                :v18.0.0 *line-break-qu-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree line-break-quotation-tree
  :ranges (line-break-quotation-ranges ver)
  :enable (line-break-quotation-ranges)
  :short "The search tree of the ranges of the code points
          whose @('Line_Break') is @('QU'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define line-break-quotation-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Line_Break') of a code point is @('QU'),
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (line-break-quotation-ranges ver))
       :exec (code-point-in-range-tree-p cp
                                         (line-break-quotation-tree ver)))
  :hooks (:fix))
