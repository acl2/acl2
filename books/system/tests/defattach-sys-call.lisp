; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; ACL2 requires an active trust tag (see :DOC defttag) for calls of sys-call
; and the other functions in (strip-cars *ttag-fns*).  But defattach allowed
; such a function to be attached to a function with the same signature, even
; with no trust tag, and calls of the latter function then ran the former.
; Below, that is used to run shell commands from a clause processor, changing
; the file system between two calls of canonical-pathname on the same
; arguments, which logically must return the same value.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defevaluator evl evl-list ((if x y z)))

(encapsulate
  (((my-sys * *) => *
    :formals (command-string args)
    :guard (and (stringp command-string)
                (string-listp args))))
  (local (defun my-sys (command-string args)
           (declare (ignore command-string args))
           nil)))

; Sys-call refuses to run inside the prover unless the (touchable) state global
; in-prove-flg is nil, so the clause processor below sets it to nil.

(defun flag-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore hint))
  (let* ((state (f-put-global 'in-prove-flg nil state))
         (file (concatenate 'string (cbd) "defattach-sys-call-flag.tmp"))
         (x (my-sys "rm" (list "-f" file)))
         (a (canonical-pathname file nil state))
         (y (my-sys "touch" (list file)))
         (b (canonical-pathname file nil state))
         (z (my-sys "rm" (list "-f" file))))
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
   (defattach my-sys sys-call)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (flag-cp clause nil state)))
     :rule-classes nil)))

; Attaching other functions to my-sys is still fine.

(defun my-sys-impl (command-string args)
  (declare (xargs :guard (and (stringp command-string)
                              (string-listp args))))
  (list command-string args))

(defattach my-sys my-sys-impl)

(assert-event (equal (my-sys "touch" '("x")) '("touch" ("x"))))
