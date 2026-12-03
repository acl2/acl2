; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The test of the extended grapheme clusters, GraphemeBreakTest.txt:
; every line of the file, for each supported version of Unicode.
; For each line, the rules that decide the positions inside its string
; are the rules that its comment gives,
; and the clusters of its string are the pieces between its breaks.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../grapheme-clusters")
(include-book "../data/v16.0.0/grapheme-break-test")
(include-book "../data/v17.0.0/grapheme-break-test")
(include-book "../data/v18.0.0/grapheme-break-test")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The keywords of a list of rules, which are how the test data
; writes the rules.

(define grapheme-boundary-rule-kinds ((rules grapheme-boundary-rule-listp))
  :returns (kinds symbol-listp)
  (if (endp rules)
      nil
    (cons (grapheme-boundary-rule-kind (car rules))
          (grapheme-boundary-rule-kinds (cdr rules))))
  :hooks nil)

; The pieces of a list of code points between its breaks,
; where KINDS has the rule of each position inside the list,
; from left to right.

(define grapheme-break-test-pieces ((cps code-point-listp)
                                    (kinds symbol-listp))
  :returns (pieces true-listp)
  (b* (((when (endp cps)) nil)
       ((when (endp (cdr cps))) (list (list (car cps))))
       (pieces (grapheme-break-test-pieces (cdr cps) (cdr kinds))))
    (if (member-eq (car kinds) '(:gb4 :gb5 :gb999))
        (cons (list (car cps)) pieces)
      (cons (cons (car cps) (car pieces)) (cdr pieces))))
  :hooks nil)

; Check every line of the test data of a version.

(define grapheme-break-test-ok-p ((tests true-listp) (ver versionp))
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
    (and (equal (grapheme-boundary-rule-kinds
                 (grapheme-boundary-rules cps ver))
                kinds)
         (equal (grapheme-clusters cps ver)
                (grapheme-break-test-pieces cps kinds))
         (grapheme-break-test-ok-p (cdr tests) ver)))
  :hooks nil)

(assert-event
 (grapheme-break-test-ok-p *grapheme-break-test-v16.0.0* (version-v16.0.0)))

(assert-event
 (grapheme-break-test-ok-p *grapheme-break-test-v17.0.0* (version-v17.0.0)))

(assert-event
 (grapheme-break-test-ok-p *grapheme-break-test-v18.0.0* (version-v18.0.0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule GB9c changed in Unicode 18.0.0: a linker that no consonant comes
; before keeps the consonant after it in its cluster only from 18.0.0 on.
; U+0915 DEVANAGARI LETTER KA is a consonant, and U+094D DEVANAGARI SIGN
; VIRAMA is a linker; U+0061 is the letter a.

(assert-event
 (equal (grapheme-clusters '(#x0061 #x094D #x0915) (version-v17.0.0))
        '((#x0061 #x094D) (#x0915))))

(assert-event
 (equal (grapheme-clusters '(#x0061 #x094D #x0915) (version-v18.0.0))
        '((#x0061 #x094D #x0915))))

(assert-event
 (equal (grapheme-clusters '(#x0915 #x094D #x0915) (version-v16.0.0))
        '((#x0915 #x094D #x0915))))

; Four regional indicators make two flags; three make a flag and a letter.

(assert-event
 (equal (grapheme-clusters '(#x1F1FA #x1F1F8 #x1F1EB #x1F1F7)
                           (version-v18.0.0))
        '((#x1F1FA #x1F1F8) (#x1F1EB #x1F1F7))))

(assert-event
 (equal (grapheme-boundary-rule-kinds
         (grapheme-boundary-rules '(#x0061 #x1F1FA #x1F1F8 #x1F1EB)
                                  (version-v18.0.0)))
        '(:gb999 :gb13 :gb999)))

; CR LF is one cluster; the empty list has no clusters.

(assert-event
 (equal (grapheme-clusters '(#x000D #x000A #x0041) (version-v16.0.0))
        '((#x000D #x000A) (#x0041))))

(assert-event (equal (grapheme-clusters nil (version-v18.0.0)) nil))
