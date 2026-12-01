; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When a stobj name is undone, its entries disappear from the stobj-tables of
; live stobjs (logically, by retract-stobj-tables).  But memo tables were not
; cleared, so a memoized function of a stobj with a stobj-table field could
; keep returning a value computed before the undo, which a clause processor
; could exploit to prove nil.  Below, a stobj name is undone at the end of the
; first pass of an encapsulate, which drops a local defstobj event, and at the
; end of a make-event expansion, which discards the world in which a stobj was
; introduced.  Undoing a stobj with ubt is similar.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defstobj top (tbl :type (stobj-table)))

; Two identical functions; we memoize only the first.

(defun top-count (top)
  (declare (xargs :stobjs top))
  (tbl-count top))

(defun top-count2 (top)
  (declare (xargs :stobjs top))
  (tbl-count top))

(memoize 'top-count)

; Logically (top-count top) = (top-count2 top), so cp just returns the input
; clause.  But if they disagree on the live top, then cp returns no clauses.

(defevaluator evl evl-list ((if x y z)))

(defun cp (cl hint top)
  (declare (xargs :stobjs top)
           (ignore hint))
  (mv nil
      (if (equal (top-count top) (top-count2 top))
          (list cl)
        nil)
      top))

(defthm cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses (clauses-result (cp cl hint top))) a))
           (evl (disjoin cl) a))
  :rule-classes :clause-processor)

; In the first pass of the following encapsulate, the stobj-table of top gets
; an entry for kid, and the memo table for top-count records a count of 1.
; Kid is undone at the end of that pass.

(encapsulate
  ()
  (local (defstobj kid (kfld :initially 0)))
  (local (defun add-kid (top)
           (declare (xargs :stobjs top))
           (stobj-let ((kid (tbl-get 'kid top (create-kid))))
                      (kid)
                      (update-kfld 1 kid)
                      top)))
  (local (make-event
          (er-progn (trans-eval '(add-kid top) 'top state nil)
                    (value '(value-triple :added)))))
  (local (assert-event (equal (top-count top) 1)))
  (defun h (x) (declare (xargs :guard t)) x))

; Before the fix, top-count still returned 1 here (from its memo table), but
; top-count2 returned 0.

(must-fail
 (thm nil :hints (("Goal" :clause-processor (cp clause nil top)))))

(assert-event (and (equal (top-count top) 0)
                   (equal (top-count2 top) 0)))

; Similarly, but now the stobj is introduced during make-event expansion.

(make-event
 (er-progn (defstobj kid2 (kfld2 :initially 0))
           (defun add-kid2 (top)
             (declare (xargs :stobjs top))
             (stobj-let ((kid2 (tbl-get 'kid2 top (create-kid2))))
                        (kid2)
                        (update-kfld2 1 kid2)
                        top))
           (trans-eval '(add-kid2 top) 'top state nil)
           (assert-event (equal (top-count top) 1))
           (value '(value-triple :added))))

(must-fail
 (thm nil :hints (("Goal" :clause-processor (cp clause nil top)))))

(assert-event (and (equal (top-count top) 0)
                   (equal (top-count2 top) 0)))
