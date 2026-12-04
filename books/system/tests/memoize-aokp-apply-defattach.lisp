; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A defattach event clears the memo table of a function memoized with :aokp t
; when the event changes the attachment of an extended ancestor of that
; function.  But a call of apply$ may call any badged function, and the
; extended ancestors of those functions were not considered.  Below, the memo
; table for m kept a value computed using the attachment of h1 to h after h
; was attached to h2 instead.

(in-package "ACL2")

(include-book "projects/apply/top" :dir :system)
(include-book "std/testing/must-fail" :dir :system)

(defstub h () t)

(defun h1 ()
  (declare (xargs :guard t))
  1)

(defun h2 ()
  (declare (xargs :guard t))
  2)

(defattach h h1)

(defun foo ()
  (declare (xargs :guard t))
  (h))

(defwarrant foo)

(defun m ()
  (declare (xargs :guard t))
  (apply$ 'foo nil))

(defun m2 ()
  (declare (xargs :guard t))
  (apply$ 'foo nil))

(memoize 'm :aokp t)

(assert-event (equal (m) 1)) ; stores 1 in the memo table for m

(defthm m-is-m2
  (equal (m) (m2))
  :hints (("Goal" :in-theory '(m m2))))

(in-theory (disable m m2))

(defevaluator evl evl-list
  ((if x y z)))

(defun cp (cl)
  (declare (xargs :guard t))
  (if (equal (m) (m2))
      (list cl)
    nil))

(defthm cp-correct
  (implies (and (pseudo-term-listp cl)
                (alistp a)
                (evl (conjoin-clauses (cp cl)) a))
           (evl (disjoin cl) a))
  :rule-classes :clause-processor)

; Before the fix, the following defattach event did not clear the memo table
; for m, because h is not an extended ancestor of m.  So (m) still returned 1
; while (m2) returned 2, and cp proved nil.

(must-fail
 (encapsulate
   ()
   (defattach h h2)
   (defthm nil-proved
     nil
     :hints (("Goal" :clause-processor (cp clause)))
     :rule-classes nil)))

; The memo table for m is now cleared when the attachment to h changes.

(defattach h h2)

(assert-event (and (equal (m) 2)
                   (equal (m2) 2)))
