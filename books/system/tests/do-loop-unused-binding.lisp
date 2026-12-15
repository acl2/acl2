; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The logical translation of a DO loop$ body dropped a LET binding whose
; variable is not used later, together with the expression it binds, which the
; raw Lisp LOOP still evaluates.  So the guard conjecture of a function did not
; include the guard of that expression.  Below, that lets a guard-verified
; function call poke outside its guard, so that aset1 writes out of bounds and
; overwrites another array (in ACL2 built on SBCL).  The same happened for an
; MV-LET whose variables are all ignored, for a LET whose variable is used only
; after a RETURN, and for a SETQ whose value is overwritten before it is used.
; This book is based on community book
; system/tests/check-sum-inc-invariant-risk.lisp.

(in-package "ACL2")

(include-book "projects/apply/top" :dir :system)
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

(defwarrant poke)

(defun poke2 (i)
  (declare (xargs :guard (and (natp i) (< i 4))))
  (mv (poke i) 0))

(defwarrant poke2)

; Before the fix, the guard conjecture for f did not mention (poke i), so f
; was guard-verified, and (f 10) called (poke 10) in raw Lisp, which overwrote
; the first element of array b (in ACL2 built on SBCL).  Then (aref1 'b *b* 0)
; *executed* to BOOM although it is logically 9, so the proof of nil below
; succeeded.

(must-fail
 (encapsulate
   ()
   (defun f (i)
     (declare (xargs :guard t))
     (loop$ with r = 0
            do
            (let ((v (poke i)))
              (declare (ignore v))
              (return r))))
   (value-triple (f 10))
   (defthm nil-proved
     nil
     :hints (("Goal" :use lemma))
     :rule-classes nil)))

(assert-event (equal (aref1 'b *b* 0) 9))

; Before the fix, each of the following guard-verified definitions was also
; accepted, though its loop$ body calls poke or poke2 on any i.

(must-fail
 (defun f2 (i)
   (declare (xargs :guard t))
   (loop$ with r = 0
          do
          (mv-let (x y)
            (poke2 i)
            (declare (ignore x y))
            (return r)))))

(must-fail
 (defun f3 (i)
   (declare (xargs :guard t))
   (loop$ with r = 0
          do
          (let ((v (poke i)))
            (progn (return r)
                   (setq r v))))))

(must-fail
 (defun f4 (i)
   (declare (xargs :guard t))
   (loop$ with r = 0
          do
          (progn (setq r (poke i))
                 (setq r 0)
                 (return r)))))

; These loop$ expressions are still guard-verified when their :guard implies
; the guard of poke.

(defun g (i)
  (declare (xargs :guard (and (natp i) (< i 4))))
  (loop$ with r = 0
         do
         :guard (and (natp i) (< i 4))
         (let ((v (poke i)))
           (declare (ignore v))
           (return r))))

(defun g4 (i)
  (declare (xargs :guard (and (natp i) (< i 4))))
  (loop$ with r = 0
         do
         :guard (and (natp i) (< i 4))
         (progn (setq r (poke i))
                (setq r 0)
                (return r))))

(assert-event (equal (g 2) 0))
