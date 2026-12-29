; This book's events were produced by Claude and passed along by Eric Smith
; (with one trivial changes as noted), illustrating a soundness bug fixed
; before ACL2 Version 8.8.

; Logically, get-persistent-whs just reads the ACL2 oracle, but on the live
; state it returns the persistent status of a wormhole, which raw Lisp
; evaluation of wormhole-eval can set to any value, and which was not checked
; to be an ACL2 object.  Below we get one such status: the record of a guard
; violation, which ACL2 stores with the actual arguments, here a live stobj.  A
; clause processor that is correct for every ACL2 object thus proved nil.

; cert_param: (non-acl2r)

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defevaluator evl evl-list ((if x y z)))

(defstobj st fld)

(defthm stp-forward-to-consp
  (implies (stp x)
           (consp x))
  :rule-classes :forward-chaining)

; No ACL2 object satisfies impossible-p.

(defun impossible-p (v)
  (declare (xargs :guard t))
  (or (and (atom v)
           (stp v))
      (and (acl2-numberp v)
           (not (rationalp v))
           (not (complex-rationalp v)))))

(defun get-status (name state)
  (declare (xargs :stobjs state :verify-guards t))
  (mv-let (erp whs state)
    (get-persistent-whs name state)
    (declare (ignore erp))
    (mv whs state)))

; For the record of a guard violation, the status is (:enter fn guard
; stobjs-in args world); see save-ev-fncall-guard-er.

(defun bad-value (hint state)
  (declare (xargs :stobjs state :verify-guards t))
  (if (eq hint :guard-violation)
      (mv-let (whs state)
        (get-status 'ev-fncall-guard-er-wormhole state)
        (let ((args (and (true-listp whs)
                         (nth 4 whs))))
          (mv (and (consp args) (car args))
              state)))
    (get-status hint state)))

(defun bad-cp (cl hint state)
  (declare (xargs :stobjs state :verify-guards t))
  (mv-let (v state)
    (bad-value hint state)
    (if (impossible-p v)
        (mv nil nil state)
      (mv nil (list cl) state))))

(defthm bad-cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses
                      (clauses-result (bad-cp cl hint state)))
                     a))
           (evl (disjoin cl) a))
  :rule-classes :clause-processor)

; Guard violation record

(defun f (st)
  (declare (xargs :stobjs st
                  :guard (consp (fld st))))
  (car (fld st)))

(must-fail
 (value-triple (f st)))

(must-fail ; Claude used :expected :any here, which is not needed.
 (defthm nil-from-guard-violation
   nil
   :hints (("Goal" :clause-processor
            (bad-cp clause :guard-violation state)))
   :rule-classes nil))

; Get-persistent-whs still returns statuses that are ACL2 objects.

(defun store-good-status (x)
  (declare (xargs :guard t))
  (wormhole-eval 'good-wormhole
                 '(lambda () (cons :enter x))
                 nil))

(value-triple (store-good-status 7))

(make-event
 (er-let* ((whs (get-persistent-whs 'good-wormhole state)))
   (if (equal whs '(:enter . 7))
       (value '(value-triple :ok))
     (er soft 'get-persistent-whs "Unexpected status: ~x0" whs))))
