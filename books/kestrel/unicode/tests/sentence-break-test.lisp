; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The test of the sentence boundaries, SentenceBreakTest.txt:
; every line of the file, for each supported version of Unicode.
; For each line, the rules that decide the positions inside its string
; are the rules that its comment gives,
; and the sentences of its string are the pieces between its breaks.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../sentence-boundaries")
(include-book "../data/v16.0.0/sentence-break-test")
(include-book "../data/v17.0.0/sentence-break-test")
(include-book "../data/v18.0.0/sentence-break-test")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The keywords of a list of rules, which are how the test data
; writes the rules.

(define sentence-boundary-rule-kinds ((rules sentence-boundary-rule-listp))
  :returns (kinds symbol-listp)
  (if (endp rules)
      nil
    (cons (sentence-boundary-rule-kind (car rules))
          (sentence-boundary-rule-kinds (cdr rules))))
  :hooks nil)

; The pieces of a list of code points between its breaks,
; where KINDS has the rule of each position inside the list,
; from left to right.

(define sentence-break-test-pieces ((cps code-point-listp)
                                    (kinds symbol-listp))
  :returns (pieces true-listp)
  (b* (((when (endp cps)) nil)
       ((when (endp (cdr cps))) (list (list (car cps))))
       (pieces (sentence-break-test-pieces (cdr cps) (cdr kinds))))
    (if (member-eq (car kinds) '(:sb4 :sb11))
        (cons (list (car cps)) pieces)
      (cons (cons (car cps) (car pieces)) (cdr pieces))))
  :hooks nil)

; Check every line of the test data of a version.

(define sentence-break-test-ok-p ((tests true-listp) (ver versionp))
  :returns (yes/no booleanp)
  (b* (((when (endp tests)) t)
       (test (car tests))
       ((unless (and (true-listp test)
                     (equal (len test) 2)
                     (code-point-listp (first test))
                     (symbol-listp (second test))))
        nil)
       (cps (first test))
       (kinds (second test)))
    (and (equal (sentence-boundary-rule-kinds
                 (sentence-boundary-rules cps ver))
                kinds)
         (equal (sentences cps ver)
                (sentence-break-test-pieces cps kinds))
         (sentence-break-test-ok-p (cdr tests) ver)))
  :hooks nil)

(assert-event
 (sentence-break-test-ok-p *sentence-break-test-v16.0.0* (version-v16.0.0)))

(assert-event
 (sentence-break-test-ok-p *sentence-break-test-v17.0.0* (version-v17.0.0)))

(assert-event
 (sentence-break-test-ok-p *sentence-break-test-v18.0.0* (version-v18.0.0)))
