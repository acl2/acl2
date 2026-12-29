; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The system function ev-rec-return-last was not untouchable, yet its raw Lisp
; code applies whatever function symbol it is given as its first argument.
; Below, a call of it applies the Common Lisp function set, which sets the raw
; Lisp variable *safe-mode-verified-p* to a non-nil value (the error flag from
; evaluating an unbound variable).  Then ec-call runs raw Lisp code on
; arguments that violate the guard, and evaluation disagrees with the logic.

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

(must-fail
 (encapsulate
   ()
   (make-event
    (mv-let (erp val latches)
      (ev-rec-return-last 'set ''*safe-mode-verified-p* 'x
                          nil (w state) nil 100000 nil nil nil nil t)
      (declare (ignore erp val latches))
      '(value-triple :set)))
   (defthm nil-proved
     nil
     :hints (("Goal" :use g-of-minus-1))
     :rule-classes nil)))

; Evaluation of return-last calls, which uses ev-rec-return-last, still works.

(assert-event (equal (prog2$ (g 3) (time$ (g 3) :mintime 1000)) 3))
