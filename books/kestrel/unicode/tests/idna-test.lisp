; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The test of the processing of UTS #46, IdnaTestV2.txt: every line of the
; file, for each supported version of Unicode.
; For each line, toUnicode is idna-to-unicode, and toAsciiN and toAsciiT are
; idna-to-ascii, without and with Transitional Processing, all with the
; options of the file (idna-test-options).  The three strings must be those
; of the line, and the three lists of errors must have the codes of the line,
; but the codes X4_2 and V4: see the topic idna-test-file.
; The toUnicode of a line must have the code X4_2 exactly when the string of
; toUnicode has an empty label that is not its last label after a full stop;
; and the lines that have the code V4, and those that have only the code
; X4_2 for toUnicode, are counted.
; Also, for each line whose toUnicode has no errors, ToUnicode of the
; resulting string must give the same string without errors; these lines
; are counted too.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../idna")
(include-book "../data/v16.0.0/idna-test")
(include-book "../data/v17.0.0/idna-test")
(include-book "../data/v18.0.0/idna-test")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The code points of a string of the test data, which is a list of string
; literals and code points.

(define idna-test-code-points ((chunks true-listp))
  :returns (cps true-listp)
  (cond ((endp chunks) nil)
        ((stringp (car chunks))
         (append (acl2::string=>nats (car chunks))
                 (idna-test-code-points (cdr chunks))))
        (t (cons (car chunks) (idna-test-code-points (cdr chunks)))))
  :hooks nil)

; The field N of a line, or - if the line has fewer fields.

(define idna-test-field ((n natp) (line true-listp))
  (if (< n (len line))
      (nth n line)
    '-)
  :hooks nil)

; A string field: the string of the field before it if the field is -.

(define idna-test-string (field before)
  (if (eq field '-)
      before
    (and (true-listp field)
         (idna-test-code-points field)))
  :hooks nil)

; A status field without the codes X4_2 and V4: the status of the field
; before it if the field is -.

(define idna-test-status (field before)
  (if (eq field '-)
      before
    (and (true-listp field)
         (remove-equal :x4_2 (remove-equal :v4 field))))
  :hooks nil)

; Check if two lists have the same members.

(define idna-test-same-set-p ((x true-listp) (y true-listp))
  :returns (yes/no booleanp)
  (and (subsetp-equal x y)
       (subsetp-equal y x))
  :hooks nil)

; Check a result: the string and the errors of an operation, and those of
; the line.

(define idna-test-result-ok-p (cps errors expected-cps expected-errors)
  :returns (yes/no booleanp)
  (and (true-listp errors)
       (true-listp expected-errors)
       (equal cps expected-cps)
       (idna-test-same-set-p errors expected-errors))
  :hooks nil)

; Check a line.

(define idna-test-line-ok-p ((line true-listp) (ver versionp))
  :returns (yes/no booleanp)
  (b* ((source (idna-test-string (idna-test-field 0 line) nil))
       (unicode (idna-test-string (idna-test-field 1 line) source))
       (unicode-field (idna-test-field 2 line))
       (unicode-status (idna-test-status unicode-field nil))
       (ascii-n (idna-test-string (idna-test-field 3 line) unicode))
       (ascii-n-status (idna-test-status (idna-test-field 4 line)
                                         unicode-status))
       (ascii-t (idna-test-string (idna-test-field 5 line) ascii-n))
       (ascii-t-status (idna-test-status (idna-test-field 6 line)
                                         ascii-n-status))
       ((unless (code-point-listp source)) nil)
       ((mv cps1 errors1) (idna-to-unicode source (idna-test-options nil) ver))
       ((mv cps2 errors2) (idna-to-ascii source (idna-test-options nil) ver))
       ((mv cps3 errors3) (idna-to-ascii source (idna-test-options t) ver))
       ((mv cps4 errors4) (idna-to-unicode cps1 (idna-test-options nil) ver)))
    (and (<= (len line) 7)
         (idna-test-result-ok-p cps1 errors1 unicode unicode-status)
         (iff (and (true-listp unicode-field)
                   (member-equal :x4_2 unicode-field))
              (idna-x4_2-p cps1))
         (idna-test-result-ok-p cps2 errors2 ascii-n ascii-n-status)
         (idna-test-result-ok-p cps3 errors3 ascii-t ascii-t-status)
         (or (consp errors1)
             (and (equal cps4 cps1)
                  (atom errors4)))))
  :hooks nil)

; Check the lines of a list.

(define idna-test-lines-ok-p ((lines true-listp) (ver versionp))
  :returns (yes/no booleanp)
  (or (endp lines)
      (and (true-listp (car lines))
           (idna-test-line-ok-p (car lines) ver)
           (idna-test-lines-ok-p (cdr lines) ver)))
  :hooks nil)

; The sources of the lines of a list that have the code V4.

(define idna-test-v4-sources ((lines true-listp))
  :returns (sources true-listp)
  (b* (((when (endp lines)) nil)
       (line (car lines))
       (rest (idna-test-v4-sources (cdr lines)))
       ((unless (true-listp line)) rest)
       (v4 (or (and (true-listp (idna-test-field 2 line))
                    (member-equal :v4 (idna-test-field 2 line)))
               (and (true-listp (idna-test-field 4 line))
                    (member-equal :v4 (idna-test-field 4 line)))
               (and (true-listp (idna-test-field 6 line))
                    (member-equal :v4 (idna-test-field 6 line))))))
    (if v4
        (cons (idna-test-string (idna-test-field 0 line) nil) rest)
      rest))
  :hooks nil)

; The number of lines of a list whose toUnicode has the code X4_2, and the
; number of those whose toUnicode has no other code.

(define idna-test-x4_2-counts ((lines true-listp))
  :returns (mv (with natp :rule-classes (:rewrite :type-prescription))
               (only natp :rule-classes (:rewrite :type-prescription)))
  (b* (((when (endp lines)) (mv 0 0))
       ((mv with only) (idna-test-x4_2-counts (cdr lines)))
       (line (car lines))
       (field (and (true-listp line) (idna-test-field 2 line)))
       ((unless (and (true-listp field)
                     (member-equal :x4_2 field)))
        (mv with only)))
    (mv (+ 1 with)
        (if (equal field '(:x4_2)) (+ 1 only) only)))
  :verify-guards :after-returns
  :hooks nil)

; The number of lines of a list whose ToUnicode records no error.

(define idna-test-unicode-ok-count ((lines true-listp) (ver versionp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  (b* (((when (endp lines)) 0)
       (count (idna-test-unicode-ok-count (cdr lines) ver))
       (line (car lines))
       (source (and (true-listp line)
                    (idna-test-string (idna-test-field 0 line) nil)))
       ((unless (code-point-listp source)) count)
       ((mv & errors) (idna-to-unicode source (idna-test-options nil) ver)))
    (if (atom errors) (+ 1 count) count))
  :verify-guards :after-returns
  :hooks nil)

(local (comp t)) ; GCL needs compiled recursion for the full list.

(assert-event
 (idna-test-lines-ok-p *idna-test-v16.0.0* (version-v16.0.0)))

(assert-event
 (idna-test-lines-ok-p *idna-test-v17.0.0* (version-v17.0.0)))

(assert-event
 (idna-test-lines-ok-p *idna-test-v18.0.0* (version-v18.0.0)))

(defconst *idna-test-v4-sources*
  (list (acl2::string=>nats "xn--xn--a--gua.pt")
        (acl2::string=>nats "xn--xn---epa")))

(assert-event
 (and (equal (idna-test-v4-sources *idna-test-v16.0.0*)
             *idna-test-v4-sources*)
      (equal (idna-test-v4-sources *idna-test-v17.0.0*)
             *idna-test-v4-sources*)
      (equal (idna-test-v4-sources *idna-test-v18.0.0*)
             *idna-test-v4-sources*)))

(assert-event
 (and (equal (mv-list 2 (idna-test-x4_2-counts *idna-test-v16.0.0*))
             '(271 50))
      (equal (mv-list 2 (idna-test-x4_2-counts *idna-test-v17.0.0*))
             '(271 50))
      (equal (mv-list 2 (idna-test-x4_2-counts *idna-test-v18.0.0*))
             '(271 50))))

(assert-event
 (and (equal (idna-test-unicode-ok-count *idna-test-v16.0.0*
                                         (version-v16.0.0))
             706)
      (equal (idna-test-unicode-ok-count *idna-test-v17.0.0*
                                         (version-v17.0.0))
             711)
      (equal (idna-test-unicode-ok-count *idna-test-v18.0.0*
                                         (version-v18.0.0))
             720)))
