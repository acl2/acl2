; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; With :split-types t, the guard of a lambda$ is its :guard, which must
; include the expressions for its TYPE declarations as conjuncts, and the
; guards of those conjuncts are verified in the order of the :guard.  But the
; raw Lisp code that checks the guard before running a guard-verified lambda$
; evaluated the TYPE expressions first.  So it could call a guard-verified
; function outside its guard in raw Lisp.  Below, that lets aset1 write out of
; bounds and overwrite another array (in ACL2 built on SBCL).  This book is
; based on community book system/tests/check-sum-inc-invariant-risk.lisp.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; Two ACL2 arrays, allocated back-to-back so their raw simple-vectors are
; adjacent in the heap.
(defconst *ab*
  (list (compress1 'a '((:header :dimensions (4) :maximum-length 6
                                 :default 0 :name a)
                        (0 . 0) (1 . 0) (2 . 0) (3 . 0)))
        (compress1 'b '((:header :dimensions (4) :maximum-length 6
                                 :default 9 :name b)
                        (0 . 9) (1 . 9) (2 . 9) (3 . 9)))))
(defconst *b* (cadr *ab*))

; TRUE, and proved by evaluation before any corruption.
(defthm lemma
  (equal (aref1 'b *b* 0) 9)
  :rule-classes nil)

; A guard-verified function that writes into array a, which is safe within its
; guard.
(defun poke (i)
  (declare (xargs :guard (and (natp i) (< i 4))))
  (consp (aset1 'a (car *ab*) i 'boom)))

; The :guard of the lambda$ below checks (poke i) only after checking that i
; is in bounds.
(defun call-lambda (x)
  (declare (xargs :guard t))
  (apply$ (lambda$ (i)
                   (declare (type (satisfies poke) i)
                            (xargs :guard (and (natp i) (< i 4) (poke i))
                                   :split-types t))
                   i)
          (list x)))

; The guard of the lambda$ fails for 10, so this causes a guard violation.
; But before the fix, (poke 10) was evaluated first in raw Lisp, which
; overwrote the first element of array b (in ACL2 built on SBCL).

(must-fail
 (local (value-triple (call-lambda 10))))

; Before the fix, (aref1 'b *b* 0) *executed* to BOOM although it is logically
; 9, so this proof of nil succeeded.

(must-fail
 (defthm nil-proved
   nil
   :hints (("Goal" :use lemma))
   :rule-classes nil))

(assert-event (equal (aref1 'b *b* 0) 9))

; The lambda$ still runs normally on arguments that satisfy its guard.

(assert-event (equal (call-lambda 2) 2))
