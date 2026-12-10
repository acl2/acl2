; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The guard conjecture for a theorem is computed from its formula, in which a
; quoted lambda object is just a constant.  Yet verify-guards on a theorem
; recorded every well-formed lambda object in its formula as guard-verified.
; Then apply$ ran the compiled code for such a lambda object, checking only
; its own guard, even when the guards of the functions it calls did not hold.
; Below, the compiled code for (lambda (x) (zp x)) computes (zp -1) in raw
; Lisp, where it is nil, though logically it is t; and a clause processor,
; which is evaluated with attachments allowed (so apply$ can use compiled
; code), turns that discrepancy into a proof of nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defthm lam-thm
  (equal (apply$ '(lambda (x) (zp x)) (list x))
         (apply$ '(lambda (x) (zp x)) (list x)))
  :rule-classes nil)

(defevaluator evl evl-list
  ((if x y z)))

(defun cp (cl)
  (if (apply$ '(lambda (x) (zp x)) '(-1)) ; logically t
      (list cl)
    nil))

(defthm cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses (cp cl)) a))
           (evl (disjoin cl) a))
  :hints (("Goal" :expand ((apply$ '(lambda (x) (zp x)) '(-1)))))
  :rule-classes :clause-processor)

; Guard verification for lam-thm still succeeds, since the guard obligations
; of its formula are trivial.

(verify-guards lam-thm)

; Before the fix, the verify-guards event above put (lambda (x) (zp x)) on the
; list of guard-verified lambda objects, and the following was accepted.

(must-fail
 (defthm nil-proved
   nil
   :hints (("Goal" :clause-processor (cp clause)))
   :rule-classes nil))

(assert-event
 (not (member-equal '(lambda (x) (zp x))
                    (global-val 'common-lisp-compliant-lambdas (w state)))))

; Guard verification of a lambda object itself still records it as
; guard-verified, of course.

(verify-guards (lambda (x)
                 (declare (xargs :guard (natp x) :split-types t))
                 (zp x)))

(assert-event
 (member-equal '(lambda (x)
                  (declare (xargs :guard (natp x) :split-types t))
                  (zp x))
               (global-val 'common-lisp-compliant-lambdas (w state))))
