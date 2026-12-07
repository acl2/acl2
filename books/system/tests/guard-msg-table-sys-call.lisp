; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The value stored in guard-msg-table for a function symbol is a term that is
; evaluated when a guard violation is reported for that function (see :DOC
; set-guard-msg).  Set-guard-msg translates that term, so it may not call an
; untouchable function, or sys-call unless a trust tag is active.  But the
; table's guard only checked that the value was a term, so a table event could
; store a call of sys-call with no trust tag.  Below, that is used to run shell
; commands from a clause processor, changing the file system between two calls
; of canonical-pathname on the same arguments, which logically must return the
; same value.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defevaluator evl evl-list ((if x y z)))

; The calls of magic-ev-fncall below cause guard violations for car and cdr,
; and reporting them evaluates the entries for car and cdr in guard-msg-table.
; Sys-call refuses to run inside the prover unless the (touchable) state global
; in-prove-flg is nil, so the clause processor sets it to nil.

(defun my-car (x)
  (declare (xargs :mode :program))
  (car x))

(defun my-cdr (x)
  (declare (xargs :mode :program))
  (cdr x))

(defun flag-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore hint))
  (let* ((state (f-put-global 'in-prove-flg nil state))
         (file (concatenate 'string (cbd) "guard-msg-table-sys-call.tmp"))
         (x (mv-list 2 (magic-ev-fncall 'my-cdr (list file) state t nil)))
         (a (canonical-pathname file nil state))
         (y (mv-list 2 (magic-ev-fncall 'my-car (list file) state t nil)))
         (b (canonical-pathname file nil state))
         (z (mv-list 2 (magic-ev-fncall 'my-cdr (list file) state t nil))))
    (declare (ignore x y z))
    (mv nil (if (equal a b) (list cl) nil) state)))

(defthm flag-cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses
                      (clauses-result (flag-cp cl hint state)))
                     a))
           (evl (disjoin cl) a))
  :rule-classes :clause-processor)

; Before the fix, the following was accepted (with no trust tag).

(must-fail
 (encapsulate
   ()
   (table guard-msg-table 'car '(sys-call '"touch" args))
   (table guard-msg-table 'cdr '(sys-call '"rm" (cons '"-f" args)))
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (flag-cp clause nil state)))
     :rule-classes nil)))

; Untouchable functions are not allowed either.

(must-fail
 (table guard-msg-table 'car '(ev-w 'nil 'nil world 'nil 'nil 't 't 't)))

; Set-guard-msg and table events storing ordinary terms still work.

(defun my-first (x)
  (declare (xargs :guard (consp x)))
  (car x))

(set-guard-msg my-first
               (mv-let (a b)
                 (mv (car args) 'my-first)
                 (msg "~x1 needs a cons, not ~x0." a b)))

(assert-event
 (equal (mv-list 2 (magic-ev-fncall 'my-first '(3) state t nil))
        '(t ("~x1 needs a cons, not ~x0." (#\0 . 3) (#\1 . my-first)))))

(table guard-msg-table 'my-first
       '(cons '"Bad argument for my-first: ~x0."
              (cons (cons '#\0 (car args)) 'nil)))

(assert-event
 (equal (mv-list 2 (magic-ev-fncall 'my-first '(3) state t nil))
        '(t ("Bad argument for my-first: ~x0." (#\0 . 3)))))
