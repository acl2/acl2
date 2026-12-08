; This book was originally produced by Claude and passed along by Eric Smith,
; but its comments have been modified by Matt K..  It illustrates a soundness
; bug fixed before ACL2 Version 8.8.

; The function print-gv1 formerly installed (using set-w!) the world that was
; passed to save-ev-fncall-guard-er.  That world could cause problems when
; consulted by the call of trans-eval-no-warning in print-gv-conjunct (under
; print-gv1), as illustrated using forged-world below.  ACL2 no longer installs
; that world, so now we could perhaps see print-gv giving odd results when
; save-ev-fncall-guard-er and/or print-gv are called in odd ways.  But this
; presents no soundness issue and also no issue in common practice.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defconst *c* 0)

(defun f ()
  (declare (xargs :guard t))
  *c*)

(defthm f-is-0
  (equal (f) 0)
  :rule-classes nil)

(defun g (x)
  (declare (xargs :guard (consp x)))
  x)

(defun forged-world (wrld)
  (declare (xargs :mode :program))
  (let* ((wrld (putprop 'boot-strap-flg 'global-value t wrld))
         (wrld (putprop 'set 'formals '(sym val) wrld))
         (wrld (putprop 'set 'stobjs-in '(nil nil) wrld))
         (wrld (putprop 'set 'stobjs-out '(nil) wrld))
         (wrld (putprop 'set 'symbol-class :program wrld)))
    (putprop 'g 'guard '(set '*c* '1) wrld)))

; Route 1: record the violation directly.

(must-fail
 (encapsulate
   ()
   (make-event
    (er-progn (value (save-ev-fncall-guard-er 'g '(consp x) '(nil) '(3)
                                              (forged-world (w state))))
              (print-gv :conjunct t)
              (value '(value-triple :forged))))
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use f-is-0))
     :rule-classes nil)))

; Route 2: get an evaluator to record a guard violation of (g 3).

(must-fail
 (encapsulate
   ()
   (make-event
    (er-progn (mv-let (erp val)
                (ev-fncall-w! 'g '(3) (forged-world (w state))
                              nil nil nil t nil)
                (declare (ignore erp val))
                (value nil))
              (print-gv :conjunct t)
              (value '(value-triple :forged))))
   (defthm nil-proved-2
     nil
     :hints (("Goal" :use f-is-0))
     :rule-classes nil)))

(assert-event (equal (f) 0))

; Print-gv still works, here printing the guard conjunct (consp x) of g with x
; bound to 3.

(must-fail (value-triple (g 3)))

(make-event
 (er-progn (print-gv :conjunct t)
           (value '(value-triple :ok))))
