; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "normalization-test")

; (depends-on "../data/tests/normalization-test.tar.xz")


; Run all of the normalization conformance test of Unicode 16.0.0,
; NormalizationTest.txt, as the book normalization-test describes, on the
; file of ../data/tests/normalization-test.tar.xz.  The results are the
; numbers of the parts of the file, its number of lines, the lines that fail
; requirement 1, and the code points that Part 1 does not list and that fail
; requirement 2; there must be no failures.

(make-event
 (b* (((mv erp results state)
       (normalization-test-run "16.0.0" (version-v16.0.0) state))
      ((when erp) (er soft 'normalization-test "~@0" erp)))
   (value `(defconst *normalization-test-results-v16.0.0* ',results))))

(assert-event
 (equal *normalization-test-results-v16.0.0*
        '((0 1 2 3 4 5) 19965 nil nil)))
