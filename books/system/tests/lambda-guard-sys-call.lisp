; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Apply$ may evaluate the :guard of a lambda object, either as compiled code or
; with ev-w (see :DOC print-cl-cache).  Translate refuses a lambda$ guard that
; calls sys-call when no trust tag is active, but the guard of a quoted LAMBDA
; object was only checked for being a term.  So a book with no trust tag could
; run shell commands by applying such an object.  Below, that is used to
; change the file system between two calls of canonical-pathname on the same
; arguments, which logically must return the same value.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; Before the fix, the following was accepted (with no trust tag).

(must-fail
 (defun touch-file (file)
   (apply$ '(lambda (x)
              (declare (xargs :guard (not (sys-call '"touch" (cons x 'nil)))
                              :split-types t))
              x)
           (list file))))

; Translate does not check a lambda object supplied by a constant, as below.
; The fix also keeps apply$ from evaluating the guard of such an object.

(defconst *touch*
  '(lambda (x)
     (declare (xargs :guard (if (stringp x)
                                (not (sys-call '"touch" (cons x 'nil)))
                              'nil)
                     :split-types t))
     x))

(defconst *rm*
  '(lambda (x)
     (declare (xargs :guard (if (stringp x)
                                (not (sys-call '"rm"
                                               (cons '"-f" (cons x 'nil))))
                              'nil)
                     :split-types t))
     x))

(defevaluator evl evl-list ((if x y z)))

; Sys-call refuses to run inside the prover unless the (touchable) state global
; in-prove-flg is nil, so the clause processor sets it to nil.  Hint is a pair
; of lambda objects, used to create and to delete a file.

(defun flag-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards nil)
           (irrelevant hint))
  (let* ((state (f-put-global 'in-prove-flg nil state))
         (file (concatenate 'string (cbd) "lambda-guard-sys-call.tmp"))
         (x (apply$ (cdr hint) (list file)))
         (a (canonical-pathname file nil state))
         (y (apply$ (car hint) (list file)))
         (b (canonical-pathname file nil state))
         (z (apply$ (cdr hint) (list file))))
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

; Before the fix, the guards of *touch* and *rm* were evaluated with ev-w.

(must-fail
 (defthm nil-proved-1
   nil
   :hints (("Goal" :clause-processor
            (flag-cp clause (cons *touch* *rm*) state)))
   :rule-classes nil))

; Verifying the guards of the following functions puts *touch* and *rm* on the
; list of guard-verified lambda objects.  Before the fix, their guards were
; then run as compiled code.

(defun touch-file (file)
  (declare (xargs :guard (stringp file)))
  (apply$ *touch* (list file)))

(defun rm-file (file)
  (declare (xargs :guard (stringp file)))
  (apply$ *rm* (list file)))

(must-fail
 (defthm nil-proved-2
   nil
   :hints (("Goal" :clause-processor
            (flag-cp clause (cons *touch* *rm*) state)))
   :rule-classes nil))

; Lambda objects with ordinary guards still work, including when their guards
; are verified.

(defun inc (x)
  (declare (xargs :guard t))
  (apply$ '(lambda (y)
             (declare (xargs :guard (acl2-numberp y) :split-types t))
             (binary-+ '1 y))
          (list x)))

(assert-event (equal (inc 3) 4))
