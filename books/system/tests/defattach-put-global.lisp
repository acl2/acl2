; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; ACL2 checks the first argument of each call of put-global and
; makunbound-global, so that, for example, user code cannot set an untouchable
; state global or make a built-in state global unbound.  But defattach allowed
; put-global or makunbound-global to be attached to a function with the same
; signature, and a call of that function then bypassed those checks.  Below,
; that is used to violate properties of the ACL2 state that are guaranteed by
; state-p, which sound clause processors then exploit to prove nil.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defevaluator evl evl-list ((if x y z)))

(encapsulate
  (((my-put * * state) => state
    :formals (key val state)
    :guard (symbolp key)))
  (local (defun my-put (key val state)
           (declare (xargs :stobjs state :guard (symbolp key))
                    (ignore key val))
           state)))

(encapsulate
  (((my-unbind * state) => state
    :formals (key state)
    :guard (symbolp key)))
  (local (defun my-unbind (key state)
           (declare (xargs :stobjs state :guard (symbolp key))
                    (ignore key))
           state)))

; If (state-p state), then the value of state global timer-alist satisfies
; timer-alistp and the built-in state global pc-ss-alist is bound.  So the
; following clause processors are sound.

(defun timer-alist-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore hint))
  (if (and (state-p state)
           (not (timer-alistp (f-get-global 'timer-alist state))))
      (mv nil nil state)
    (mv nil (list cl) state)))

(defthm timer-alist-cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses
                      (clauses-result (timer-alist-cp cl hint state)))
                     a))
           (evl (disjoin cl) a))
  :hints (("Goal" :in-theory (enable state-p1)))
  :rule-classes :clause-processor)

(defun pc-ss-alist-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore hint))
  (if (and (state-p state)
           (not (boundp-global 'pc-ss-alist state)))
      (mv nil nil state)
    (mv nil (list cl) state)))

(defthm pc-ss-alist-cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses
                      (clauses-result (pc-ss-alist-cp cl hint state)))
                     a))
           (evl (disjoin cl) a))
  :hints (("Goal" :in-theory (enable state-p1)))
  :rule-classes :clause-processor)

; Before the fix, each of the following was accepted.  A call of my-put stored
; a bad entry in the untouchable state global timer-alist, and a call of
; my-unbind made the built-in state global pc-ss-alist unbound.

(must-fail
 (encapsulate
   ()
   (defattach my-put put-global)
   (make-event
    (let ((state (my-put 'timer-alist
                         (cons '(bad-timer a)
                               (f-get-global 'timer-alist state))
                         state)))
      (value '(value-triple :done))))
   (defthm nil-proved-1
     nil
     :hints (("Goal" :clause-processor (timer-alist-cp clause nil state)))
     :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (defattach my-unbind makunbound-global)
   (make-event
    (let ((state (my-unbind 'pc-ss-alist state)))
      (value '(value-triple :done))))
   (defthm nil-proved-2
     nil
     :hints (("Goal" :clause-processor (pc-ss-alist-cp clause nil state)))
     :rule-classes nil)))

; Attaching other functions that modify state is still fine.

(defun my-put-impl (key val state)
  (declare (xargs :stobjs state :guard (symbolp key))
           (ignore key))
  (f-put-global 'my-put-impl-var val state))

(defattach my-put my-put-impl)

(make-event
 (let ((state (my-put 'timer-alist 17 state)))
   (if (and (equal (f-get-global 'my-put-impl-var state) 17)
            (timer-alistp (f-get-global 'timer-alist state)))
       (value '(value-triple :ok))
     (er soft 'my-put "Unexpected result from my-put."))))
