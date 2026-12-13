; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../line-breaking")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the break opportunities of this
; library (the function line-break-opportunities) with those that another
; implementation gives, on test cases that are read from a file.
; The program in the directory icu4x-lines writes such a file with ICU4X,
; and the script icu-lines.py writes one with ICU:
; see the section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points positions)  or  (code-points positions mandatory)
;
; where code-points is a string, positions is the list of the positions
; where a line may end, as the other implementation gives them,
; and mandatory is the list of the positions where a line must end.
; A position is the number of code points before it.
; The function counts the cases where the positions of this library
; are the same, and prints the others, up to ten of them, with the
; decisions of this library.
; The end of the string is left out of the comparison of the mandatory
; breaks: ICU before 79.1 gives it the status of a break that is not
; mandatory, unless the string ends with a hard line break, and rule LB3
; of UAX #14 makes it mandatory.
; It also counts, for each rule of the line breaking algorithm,
; the positions inside the strings that the rule decides.

(program)

; Add the rules of a list of decisions to an alist from their keywords to
; counts.

(defun compare-lines-count-rules (decisions counts)
  (if (endp decisions)
      counts
    (b* ((kind (line-break-rule-kind
                (line-break-decision->rule (car decisions))))
         (count (or (cdr (assoc-eq kind counts)) 0)))
      (compare-lines-count-rules (cdr decisions)
                                 (put-assoc-eq kind (+ 1 count) counts)))))

(defun compare-lines-cases (cases ver same different counts)
  (cond ((endp cases) (mv same different counts))
        (t (b* ((case (car cases))
                (cps (first case))
                (positions (second case))
                (mandatory (remove-equal (len cps)
                                         (and (consp (cddr case))
                                              (third case))))
                (decisions (line-break-decisions cps ver))
                (ours (line-break-opportunities cps ver))
                (ours-mandatory (remove-equal (len cps)
                                              (mandatory-line-breaks cps
                                                                     ver)))
                (counts (compare-lines-count-rules decisions counts)))
             (if (and (equal ours positions)
                      (or (not (consp (cddr case)))
                          (equal ours-mandatory mandatory)))
                 (compare-lines-cases (cdr cases) ver
                                      (+ 1 same) different counts)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0~%  here ~x1 and ~x2, there ~x3 ~
                          and ~x4~%  decisions here: ~x5~%"
                         cps ours ours-mandatory positions mandatory
                         decisions))
                (compare-lines-cases (cdr cases) ver
                                     same (+ 1 different) counts)))))))

; Compare the cases of a file.  For example:
;   (compare-lines (version-v17.0.0) "/tmp/lines-17.lsp" state)

(defun compare-lines (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-lines "Cannot read ~x0." filename)
                state))
       ((mv same different counts)
        (compare-lines-cases (car objects) ver 0 0 nil)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%~
                 Positions decided by each rule: ~x3~%"
                (+ same different) same different counts)
            state)))
