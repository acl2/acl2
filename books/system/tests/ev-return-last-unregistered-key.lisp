; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When ACL2's evaluator met a call (return-last 'key arg2 arg3), it trusted
; translate to have checked that key is a key of return-last-table, and in raw
; Lisp it applied key.  But some system functions that users may call evaluate
; terms that were not translated, or that come from a world supplied by the
; caller.  Below, two of them evaluate the term
; (return-last 'set '*safe-mode-verified-p* zzz), which applied the Common Lisp
; function set to give the raw Lisp variable *safe-mode-verified-p* a non-nil
; value (the error flag from evaluating the unbound variable zzz).  Then
; ec-call ran raw Lisp code on arguments that violate the guard, and evaluation
; disagreed with the logic.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun f (x)
  (declare (xargs :guard (natp x)))
  (mbe :logic (nfix x) :exec x))

(defun g (x)
  (declare (xargs :guard t))
  (ec-call (f x)))

(defthm g-of-minus-1
  (not (equal (g -1) -1))
  :rule-classes nil)

; The term is evaluated in the current world, as a break condition.

(must-fail
 (encapsulate
   ()
   (make-event
    (mv-let (erp val state)
      (eval-break-condition 'my-rune
                            '(return-last 'set '*safe-mode-verified-p* zzz)
                            'top state)
      (declare (ignore erp val))
      (value '(value-triple :set))))
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; The term is the body of a macro in a world given to macroexpand1-cmp, where
; set is also a key of return-last-table.

(must-fail
 (encapsulate
   ()
   (make-event
    (let ((wrld (putprop 'return-last-table 'table-alist
                         (acons 'set 'prog2$
                                (table-alist 'return-last-table (w state)))
                         (putprop 'my-mac 'macro-body
                                  '(return-last 'set '*safe-mode-verified-p*
                                                zzz)
                                  (putprop 'my-mac 'macro-args nil
                                           (w state))))))
      (mv-let (erp val)
        (macroexpand1-cmp '(my-mac) 'top wrld (default-state-vars t))
        (declare (ignore erp val))
        (value '(value-triple :set)))))
   (defthm nil-proved-2
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; Evaluation of return-last calls on keys of return-last-table still works.

(assert-event (equal (prog2$ (g 3) (time$ (g 3) :mintime 1000)) 3))
