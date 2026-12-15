; This book was produced by Claude and passed along by Eric Smith.  It is
; included by all-local-encapsulate-skip-proofs.lisp; see that book.

; The encapsulate below, whose events are all local, verifies the guards of
; put-a using skip-proofs and then calls put-a, whose raw Lisp code stores a
; symbol in the integer field of the live stobj st.  That value remains after
; the encapsulate, so a clause processor that reads it can prove nil.

(in-package "ACL2")

(defstobj st (fld :type integer :initially 0))

(defun put-a (st)
  (declare (xargs :stobjs st :verify-guards nil))
  (update-fld 'a st))

(encapsulate
  ()
  (local (skip-proofs (verify-guards put-a)))
  (local (value-triple (put-a st) :stobjs-out :auto)))

(defun fld-ok (st)
  (declare (xargs :stobjs st))
  (if (stp st) (integerp (fld st)) t))

(defthm fld-ok-holds
  (fld-ok st))

(in-theory (disable fld-ok))

(defevaluator st-ev st-ev-list ((if x y z)))

(defun st-cp (cl hint st)
  (declare (xargs :stobjs st)
           (ignore hint))
  (mv nil (if (fld-ok st) (list cl) nil) st))

(defthm st-cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (st-ev (conjoin-clauses (clauses-result (st-cp cl hint st)))
                       a))
           (st-ev (disjoin cl) a))
  :rule-classes :clause-processor)

; The following is proved because (fld-ok st) evaluates to nil on the live
; stobj.

(defthm nil-proved-in-sub
  nil
  :hints (("Goal" :clause-processor (st-cp clause nil st)))
  :rule-classes nil)
