; This book, modified only as noted below by J Moore, was produced by
; Claude and passed along by Eric Smith.  It illustrates a soundness bug fixed
; before ACL2 Version 8.8.

; S-143, second reproducer (stage-2 batch G17): the mid-event world is that of
; a defun rejected by a theory invariant inside make-event (:or ...).  Proves
; nil and certifies on SBCL and CCL at 21aaad6 and 227bafe2d1.
(in-package "ACL2")
(defconst *L*
  '(lambda (x)
     (declare (xargs :guard (consp (g x)) :split-types t))
     (zp x)))

; Added by J Moore:
(include-book "std/testing/must-fail" :dir :system)

(must-fail ; must-fail wrapper added by J Moore
(defun p (x)
  (declare (xargs :guard t))
  (prog2$ (if (equal x 'c) (apply$ *L* (list 0)) nil)
          (consp x)))
)

; The rest of this book has been commented out by Moore since
; the defun of p has failed.

; (theory-invariant (not (active-runep '(:definition g))) :key inv1 :error t)
; (make-event '(:or (defun g (x)
;                     (declare (xargs :guard t))
;                     (or (p x) (equal x 'c)))
;                   (value-triple :g-failed)))
; (theory-invariant t :key inv1)
; (defun g (x) (declare (xargs :guard t)) (cons x x))
; (defevaluator evl evl-list ((if x y z)))
; (defun cp (cl)
;   (declare (xargs :guard t :verify-guards nil))
;   (if (equal (apply$-lambda *L* (list -1)) t)
;       (list cl)
;     nil))
; (defthm cp-correct
;   (implies (and (pseudo-term-listp cl) (alistp a)
;                 (evl (conjoin-clauses (cp cl)) a))
;            (evl (disjoin cl) a))
;   :rule-classes :clause-processor)
; (defthm bad nil
;   :hints (("Goal" :clause-processor (cp clause)))
;   :rule-classes nil)
; (value-triple (cw "~%NIL-PROVED~%"))
