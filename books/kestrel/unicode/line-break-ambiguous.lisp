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

(defxdoc+ line-break-ambiguous
  :parents (unicode)
  :short "The code points whose @('Line_Break') is @('AI')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('Line_Break') property gives each code point
     a class for the Unicode Line Breaking Algorithm [UAX #14].
     The class @('AI'), Ambiguous (Alphabetic or Ideographic),
     is that of characters that break like letters
     or like ideographs according to the context.
     The rules of the algorithm are in @(see line-breaking).
     The class @('AI') has a predicate of its own here
     because the widths on a display
     of @(see display-width) use it.
     We take it from the file @('LineBreak.txt')
     of the Unicode Character Database, for each supported version.
     The whole property, with all its classes,
     is in @(see line-break-property),
     where a theorem says that this predicate agrees with it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-ambiguous-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points whose @('Line_Break') is @('AI'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *line-break-ai-v16.0.0*
                :v17.0.0 *line-break-ai-v17.0.0*
                :v18.0.0 *line-break-ai-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree line-break-ambiguous-tree
  :ranges (line-break-ambiguous-ranges ver)
  :enable (line-break-ambiguous-ranges)
  :short "The search tree of the ranges of the code points
          whose @('Line_Break') is @('AI'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define line-break-ambiguous-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Line_Break') of a code point is @('AI'),
          in a version of Unicode."
  (mbe :logic (code-point-in-ranges-p cp (line-break-ambiguous-ranges ver))
       :exec (code-point-in-range-tree-p cp (line-break-ambiguous-tree ver)))
  :hooks (:fix))
