; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The regular expressions of the grapheme clusters of UAX #29, Table 1b,
; on every line of GraphemeBreakTest.txt, in each supported version:
; the clusters that each regular expression determines
; are the clusters of the rules, for the legacy and the extended variant.
; That this holds for every list of code points
; is proved in ../grapheme-cluster-regex-equivalence.lisp.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../grapheme-cluster-regexes")
(include-book "../data/v16.0.0/grapheme-break-test")
(include-book "../data/v17.0.0/grapheme-break-test")
(include-book "../data/v18.0.0/grapheme-break-test")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The clusters that the two regular expressions determine
; are the legacy and the extended grapheme clusters of a list.

(define regex-clusters-ok-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  (and (equal (regex-clusters (legacy-grapheme-cluster-regex ver) cps ver)
              (legacy-grapheme-clusters cps ver))
       (equal (regex-clusters (extended-grapheme-cluster-regex ver) cps ver)
              (grapheme-clusters cps ver)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Every line of GraphemeBreakTest.txt.

(define regex-test-lines-ok-p ((tests true-listp) (ver versionp))
  :returns (yes/no booleanp)
  (b* (((when (endp tests)) t)
       (test (car tests)))
    (and (consp test)
         (code-point-listp (car test))
         (regex-clusters-ok-p (car test) ver)
         (regex-test-lines-ok-p (cdr tests) ver)))
  :hooks nil)

(assert-event
 (regex-test-lines-ok-p *grapheme-break-test-v16.0.0* (version-v16.0.0)))

(assert-event
 (regex-test-lines-ok-p *grapheme-break-test-v17.0.0* (version-v17.0.0)))

(assert-event
 (regex-test-lines-ok-p *grapheme-break-test-v18.0.0* (version-v18.0.0)))
