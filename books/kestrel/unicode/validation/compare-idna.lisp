; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../idna")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares ToUnicode and ToASCII of UTS #46
; in this library (the functions idna-to-unicode and idna-to-ascii) with
; those that another implementation gives, on test cases that are read from
; a file.  The script icu-idna.py writes such a file with ICU: see the
; section "Validation" of ../README.md.
;
; The file has one object, a list of cases, each of the form
;
;   (code-points unicode errors ascii-n errors ascii-t errors)
;
; where code-points is a domain name, unicode is what ToUnicode gives,
; ascii-n and ascii-t what ToASCII gives without and with Transitional
; Processing, and each errors is a number, which is 0 if there is no error.
; The options of this library are those of idna-test-options.
; For each operation, the result of a case is the same if both
; implementations record an error, or if neither does and the strings are
; the same.  Two kinds of differences are counted apart: ToUnicode of a
; string with an empty label that is not its last label after a full stop
; (see idna-x4_2-p), for which this library records no error and the other
; implementation records only the error 1, which is UIDNA_ERROR_EMPTY_LABEL
; in ICU; and ToASCII of a domain name that ends with a full stop, for which
; this library records only the error A4_2 of the empty last label and the
; other implementation records none.  The function prints the other
; differences, up to ten of them.

(program)

; The kind of the result of a case for an operation: :same, :empty-label,
; :root-label or :different.

(defun compare-idna-kind (unicodep cps errors other-cps other-errors)
  (cond ((and (iff (consp errors) (not (equal other-errors 0)))
              (or (consp errors) (equal cps other-cps)))
         :same)
        ((and unicodep
              (endp errors)
              (equal other-errors 1)
              (idna-x4_2-p cps))
         :empty-label)
        ((and (not unicodep)
              (equal errors '(:a4_2))
              (equal other-errors 0)
              (consp cps)
              (equal (car (last cps)) #x2E))
         :root-label)
        (t :different)))

; Add one to the count of a key in an alist.

(defun compare-idna-count (key counts)
  (put-assoc-equal key (+ 1 (or (cdr (assoc-equal key counts)) 0)) counts))

(defun compare-idna-cases (cases ver counts different)
  (if (endp cases)
      (mv counts different)
    (b* ((case (car cases))
         ((list cps unicode unicode-errors ascii-n ascii-n-errors
                ascii-t ascii-t-errors)
          case)
         ((mv cps1 errors1)
          (idna-to-unicode cps (idna-test-options nil) ver))
         ((mv cps2 errors2) (idna-to-ascii cps (idna-test-options nil) ver))
         ((mv cps3 errors3) (idna-to-ascii cps (idna-test-options t) ver))
         (kind1 (compare-idna-kind t cps1 errors1 unicode unicode-errors))
         (kind2 (compare-idna-kind nil cps2 errors2 ascii-n ascii-n-errors))
         (kind3 (compare-idna-kind nil cps3 errors3 ascii-t ascii-t-errors))
         (counts (compare-idna-count (cons :to-unicode kind1) counts))
         (counts (compare-idna-count (cons :to-ascii-n kind2) counts))
         (counts (compare-idna-count (cons :to-ascii-t kind3) counts))
         (differentp (or (eq kind1 :different)
                         (eq kind2 :different)
                         (eq kind3 :different))))
      (prog2$
       (and differentp
            (< different 10)
            (cw "Different: ~x0~%  here ~x1 ~x2, ~x3 ~x4, ~x5 ~x6~%  ~
                 there ~x7 ~x8, ~x9 ~x10, ~x11 ~x12~%"
                cps cps1 errors1 cps2 errors2 cps3 errors3
                unicode unicode-errors ascii-n ascii-n-errors
                ascii-t ascii-t-errors))
       (compare-idna-cases (cdr cases) ver counts
                           (if differentp (+ 1 different) different))))))

; Compare the cases of a file.  For example:
;   (compare-idna (version-v18.0.0) "/tmp/icu-idna-18.lsp" state)

(defun compare-idna (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-idna "Cannot read ~x0." filename)
                state))
       ((mv counts different)
        (compare-idna-cases (car objects) ver nil 0)))
    (prog2$ (cw "~x0 cases, ~x1 with a difference of another kind.~%~
                 Results by operation and kind: ~x2~%"
                (len (car objects)) different counts)
            state)))
