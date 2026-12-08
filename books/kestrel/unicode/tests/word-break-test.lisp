; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The test of the word boundaries, WordBreakTest.txt:
; every line of the file, for each supported version of Unicode.
; For each line, the rules that decide the positions inside its string
; are the rules that its comment gives,
; and the words of its string are the pieces between its breaks.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../word-boundaries")
(include-book "../data/v16.0.0/word-break-test")
(include-book "../data/v17.0.0/word-break-test")
(include-book "../data/v18.0.0/word-break-test")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The keywords of a list of rules, which are how the test data
; writes the rules.

(define word-boundary-rule-kinds ((rules word-boundary-rule-listp))
  :returns (kinds symbol-listp)
  (if (endp rules)
      nil
    (cons (word-boundary-rule-kind (car rules))
          (word-boundary-rule-kinds (cdr rules))))
  :hooks nil)

; The pieces of a list of code points between its breaks,
; where KINDS has the rule of each position inside the list,
; from left to right.

(define word-break-test-pieces ((cps code-point-listp)
                                (kinds symbol-listp))
  :returns (pieces true-listp)
  (b* (((when (endp cps)) nil)
       ((when (endp (cdr cps))) (list (list (car cps))))
       (pieces (word-break-test-pieces (cdr cps) (cdr kinds))))
    (if (member-eq (car kinds) '(:wb3a :wb3b :wb999))
        (cons (list (car cps)) pieces)
      (cons (cons (car cps) (car pieces)) (cdr pieces))))
  :hooks nil)

; Check every line of the test data of a version.

(define word-break-test-ok-p ((tests true-listp) (ver versionp))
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
    (and (equal (word-boundary-rule-kinds
                 (word-boundary-rules cps ver))
                kinds)
         (equal (words cps ver)
                (word-break-test-pieces cps kinds))
         (word-break-test-ok-p (cdr tests) ver)))
  :hooks nil)

(assert-event
 (word-break-test-ok-p *word-break-test-v16.0.0* (version-v16.0.0)))

(assert-event
 (word-break-test-ok-p *word-break-test-v17.0.0* (version-v17.0.0)))

(assert-event
 (word-break-test-ok-p *word-break-test-v18.0.0* (version-v18.0.0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule WB4 does not ignore a code point after CR, LF or Newline,
; or at the start of the text: there, U+0308 COMBINING DIAERESIS
; is a word of its own, and the letter a after it is another one.

(assert-event
 (equal (words '(#x000D #x0308 #x0061) (version-v18.0.0))
        '((#x000D) (#x0308) (#x0061))))

(assert-event
 (equal (words '(#x0308 #x0061) (version-v18.0.0))
        '((#x0308) (#x0061))))

(assert-event
 (equal (words '(#x0061 #x0308 #x0061) (version-v18.0.0))
        '((#x0061 #x0308 #x0061))))

; Regional indicators are paired from the start, over the code points
; that rule WB4 ignores: the zero width joiner after the first one
; does not stop the count.

(assert-event
 (equal (word-boundary-rule-kinds
         (word-boundary-rules '(#x1F1E6 #x200D #x1F1E7 #x1F1E8)
                              (version-v18.0.0)))
        '(:wb4 :wb15 :wb999)))

(assert-event
 (equal (word-boundary-rule-kinds
         (word-boundary-rules '(#x0061 #x1F1E6 #x200D #x1F1E7 #x1F1E8)
                              (version-v18.0.0)))
        '(:wb999 :wb4 :wb16 :wb999)))

; CR LF is one word; the empty list has no words.

(assert-event
 (equal (words '(#x000D #x000A) (version-v16.0.0))
        '((#x000D #x000A))))

(assert-event
 (equal (words nil (version-v16.0.0))
        nil))
