; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The test of the line breaking algorithm, LineBreakTest.txt:
; every line of the file, for each supported version of Unicode.
; For each line, the rules that decide the positions inside its string
; are the rules that its comment gives,
; and the break opportunities of its string are its breaks
; and the end of the string.
; The first lines of the file test the pairs of a list of samples;
; the data books give the samples and the rules and the breaks of these
; lines, and this book makes their strings.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../line-breaking")
(include-book "../data/v16.0.0/line-break-test")
(include-book "../data/v17.0.0/line-break-test")
(include-book "../data/v18.0.0/line-break-test")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The keywords of the rules of a list of decisions, which are how the test
; data writes the rules.

(define line-break-rule-kinds ((decisions line-break-decision-listp))
  :returns (kinds symbol-listp)
  (if (endp decisions)
      nil
    (cons (line-break-rule-kind (line-break-decision->rule (car decisions)))
          (line-break-rule-kinds (cdr decisions))))
  :hooks nil)

; Check one line: its string, the rules of the positions inside the string,
; and the positions where it breaks.

(define line-break-test-line-ok-p (cps rules breaks (ver versionp))
  :returns (yes/no booleanp)
  (and (code-point-listp cps)
       (consp cps)
       (symbol-listp rules)
       (nat-listp breaks)
       (equal (line-break-rule-kinds (line-break-decisions cps ver))
              rules)
       (equal (line-break-opportunities cps ver)
              (append breaks (list (len cps)))))
  :hooks nil)

; Check the lines of a list, each with its string, its rules and its breaks.

(define line-break-test-lines-ok-p ((lines true-listp) (ver versionp))
  :returns (yes/no booleanp)
  (b* (((when (endp lines)) t)
       (line (car lines)))
    (and (true-listp line)
         (equal (len line) 3)
         (line-break-test-line-ok-p (first line) (second line) (third line)
                                    ver)
         (line-break-test-lines-ok-p (cdr lines) ver)))
  :hooks nil)

; The strings of the lines that test the pairs of samples, in file order:
; for X, then for each Y of YS, the strings X Y, X SP Y, X U+0308 Y and
; X U+0308 SP Y, where SP is U+0020 SPACE.

(define line-break-test-pair-strings-of (x (ys true-listp))
  :returns (strings true-listp)
  (if (endp ys)
      nil
    (b* ((y (car ys)))
      (list* (list x y)
             (list x #x20 y)
             (list x #x308 y)
             (list x #x308 #x20 y)
             (line-break-test-pair-strings-of x (cdr ys)))))
  :hooks nil)

(define line-break-test-pair-strings ((xs true-listp) (ys true-listp))
  :returns (strings true-listp)
  (if (endp xs)
      nil
    (append (line-break-test-pair-strings-of (car xs) ys)
            (line-break-test-pair-strings (cdr xs) ys)))
  :hooks nil)

; Check the lines that test the pairs: each string with the rules and the
; breaks of its line.  There must be as many lines as strings.

(define line-break-test-pair-lines-ok-p ((strings true-listp)
                                         (lines true-listp)
                                         (ver versionp))
  :returns (yes/no booleanp)
  (b* (((when (endp strings)) (endp lines))
       ((when (endp lines)) nil)
       (line (car lines)))
    (and (true-listp line)
         (equal (len line) 2)
         (line-break-test-line-ok-p (car strings) (first line) (second line)
                                    ver)
         (line-break-test-pair-lines-ok-p (cdr strings) (cdr lines) ver)))
  :hooks nil)

; Check all the lines of the test data of a version.

(define line-break-test-ok-p ((samples true-listp)
                              (pair-lines true-listp)
                              (other-lines true-listp)
                              (ver versionp))
  :returns (yes/no booleanp)
  (and (line-break-test-pair-lines-ok-p
        (line-break-test-pair-strings samples samples) pair-lines ver)
       (line-break-test-lines-ok-p other-lines ver))
  :hooks nil)

(local (comp t)) ; GCL needs compiled recursion for the full list.

(assert-event
 (line-break-test-ok-p *line-break-test-samples-v16.0.0*
                       *line-break-test-pair-lines-v16.0.0*
                       *line-break-test-other-lines-v16.0.0*
                       (version-v16.0.0)))

(assert-event
 (line-break-test-ok-p *line-break-test-samples-v17.0.0*
                       *line-break-test-pair-lines-v17.0.0*
                       *line-break-test-other-lines-v17.0.0*
                       (version-v17.0.0)))

(assert-event
 (line-break-test-ok-p *line-break-test-samples-v18.0.0*
                       *line-break-test-pair-lines-v18.0.0*
                       *line-break-test-other-lines-v18.0.0*
                       (version-v18.0.0)))
