; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The logical definition of the macro acl2-unwind-protect ignores its first
; argument, expl, so that argument was never translated, but its raw Lisp
; definition evaluated that argument when state is live.  So a guard-verified
; function could run any raw Lisp form, for example a clause processor, which
; is called on the live state.  Now expl is not evaluated in raw Lisp either.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defevaluator evl evl-list ((if x y z)))

; Before the fix, the following was accepted.  Logically cp returns the input
; clause unchanged, but in raw Lisp the expl argument (common-lisp::setq
; clauses nil) was evaluated, so cp returned no clauses.

(must-fail
 (encapsulate
   ()
   (defun cp (cl hint state)
     (declare (xargs :stobjs state :guard t)
              (ignore hint))
     (let ((clauses (list cl)))
       (acl2-unwind-protect (common-lisp::setq clauses nil)
                            (mv nil clauses state)
                            state
                            state)))
   (defthm cp-correct
     (implies (and (pseudo-term-listp cl)
                   (alistp a)
                   (evl (conjoin-clauses (clauses-result (cp cl hint state)))
                        a))
              (evl (disjoin cl) a))
     :rule-classes :clause-processor)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp clause nil state)))
     :rule-classes nil)))

; Calls of acl2-unwind-protect still evaluate as specified by the logic.

(defun f (x state)
  (declare (xargs :stobjs state :guard t))
  (acl2-unwind-protect "f"
                       (mv nil x state)
                       (f-put-global 'acl2-unwind-protect-expl-test 1 state)
                       (f-put-global 'acl2-unwind-protect-expl-test 2 state)))

(defun g (x state)
  (declare (xargs :stobjs state :guard t))
  (acl2-unwind-protect (common-lisp::setq x 7) (mv nil x state) state state))

(make-event
 (er-let* ((f-val (f 3 state))
           (g-val (g 3 state)))
   (if (and (equal f-val 3)
            (equal (f-get-global 'acl2-unwind-protect-expl-test state) 2)
            (equal g-val 3))
       (value '(value-triple :ok))
     (er soft 'acl2-unwind-protect-expl
         "Unexpected values: ~x0."
         (list f-val g-val)))))
