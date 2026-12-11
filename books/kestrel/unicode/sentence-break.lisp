; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "sentence-break-tables")
(include-book "versions")
(include-book "range-trees")

(include-book "data/v16.0.0/sentence-break-property")
(include-book "data/v17.0.0/sentence-break-property")
(include-book "data/v18.0.0/sentence-break-property")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ sentence-break-property
  :parents (unicode)
  :short "The @('Sentence_Break') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "This property gives, for each code point,
     the class that the rules of the default sentence boundaries
     [UAX #29, Section 5.1] use for it.
     See @(see sentence-break-tables) for its values.
     We take it from the file @('auxiliary/SentenceBreakProperty.txt')
     of the Unicode Character Database, for each supported version.
     The rules of the sentence boundaries
     are in @(see sentence-boundaries)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentence-break-runs ((ver versionp))
  :returns (runs sentence-break-run-listp)
  :short "The @('Sentence_Break') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *sentence-break-v16.0.0*
                :v17.0.0 *sentence-break-v17.0.0*
                :v18.0.0 *sentence-break-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule sentence-break-runs-cover-all-code-points
    (sentence-break-run-list-covers-p 0 #x10FFFF (sentence-break-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree sentence-break-tree
  :runs (sentence-break-runs ver)
  :runs-name sentence-break
  :enable (sentence-break-runs)
  :short "The search tree of the runs of @('Sentence_Break'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-sentence-break ((cp code-point-p) (ver versionp))
  :returns (value sentence-break-p)
  :short "The @('Sentence_Break') of a code point, in a version of Unicode."
  (mbe :logic (sentence-break-run-list-lookup cp (sentence-break-runs ver))
       :exec (sentence-break-range-tree-lookup cp (sentence-break-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sentence-break-ranges ((value sentence-break-p) (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Sentence_Break'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (sentence-break-run-list-ranges value (sentence-break-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-sentence-break-ranges
    (equal (code-point-in-ranges-p cp (sentence-break-ranges value ver))
           (equal (code-point-sentence-break cp ver)
                  (sentence-break-fix value)))
    :enable (code-point-sentence-break
             code-point-in-sentence-break-run-list-ranges))

  (defruled equal-of-code-point-sentence-break
    (equal (equal (code-point-sentence-break cp ver) value)
           (and (sentence-break-p value)
                (code-point-in-ranges-p cp (sentence-break-ranges value ver))))
    :enable code-point-in-sentence-break-ranges
    :disable sentence-break-ranges))
