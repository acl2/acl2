; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "line-breaking")
(include-book "grapheme-clusters")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-breaks-and-grapheme-clusters
  :parents (line-breaking)
  :short "Break opportunities inside grapheme clusters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules of [UAX #14] allow a break at some positions
     inside an extended grapheme cluster [UAX #29, Section 3]
     (see @(tsee grapheme-clusters)).
     [UAX #14, Section 8.2, Example 6] gives one:
     U+0020 SPACE followed by a combining mark,
     which rule LB18 breaks;
     the example tells how to tailor the rules
     so that they do not break grapheme clusters.
     The theorem here proves it with U+0301 COMBINING ACUTE ACCENT,
     and with two other texts of two code points
     that are one grapheme cluster:
     an ideograph followed by U+0E33 THAI CHARACTER SARA AM,
     which [UAX #29, Table 2] makes a @('SpacingMark')
     and whose class @('SA') rule LB1 resolves to @('AL'),
     because its general category is @('Lo'),
     so that rule LB31 allows the break;
     and the letter @('a') followed by
     U+1F3FB EMOJI MODIFIER FITZPATRICK TYPE-1-2,
     which [UAX #29, Table 2] makes @('Extend'), as an emoji modifier,
     and whose class is @('EM'),
     which rule LB30b keeps only after @('EB').")
   (xdoc::p
    "The examples are proved in every supported version."))

  (defrulel line-breaks-and-grapheme-clusters-examples-at-version-fix
    (b* ((ver (version-fix ver))
         ;; SPACE and U+0301 COMBINING ACUTE ACCENT
         (accent (list #x0020 #x0301))
         ;; an ideograph and U+0E33 THAI CHARACTER SARA AM
         (sara-am (list #x4E00 #x0E33))
         ;; a and U+1F3FB EMOJI MODIFIER FITZPATRICK TYPE-1-2
         (modifier (list #x0061 #x1F3FB)))
      (and (equal (grapheme-clusters accent ver) (list accent))
           (equal (line-break-opportunities accent ver) (list 1 2))
           (equal (grapheme-clusters sara-am ver) (list sara-am))
           (equal (line-break-opportunities sara-am ver) (list 1 2))
           (equal (grapheme-clusters modifier ver) (list modifier))
           (equal (line-break-opportunities modifier ver) (list 1 2))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule line-breaks-and-grapheme-clusters-examples
    (b* (;; SPACE and U+0301 COMBINING ACUTE ACCENT
         (accent (list #x0020 #x0301))
         ;; an ideograph and U+0E33 THAI CHARACTER SARA AM
         (sara-am (list #x4E00 #x0E33))
         ;; a and U+1F3FB EMOJI MODIFIER FITZPATRICK TYPE-1-2
         (modifier (list #x0061 #x1F3FB)))
      (and (equal (grapheme-clusters accent ver) (list accent))
           (equal (line-break-opportunities accent ver) (list 1 2))
           (equal (grapheme-clusters sara-am ver) (list sara-am))
           (equal (line-break-opportunities sara-am ver) (list 1 2))
           (equal (grapheme-clusters modifier ver) (list modifier))
           (equal (line-break-opportunities modifier ver) (list 1 2))))
    :rule-classes nil
    :use line-breaks-and-grapheme-clusters-examples-at-version-fix))
