; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When a bind-free hypothesis returned a list of alists and the remaining
; hypotheses failed for the first alist, the next alist was tried with the
; tag-tree from before the rule's first hypothesis.  So an assumption recorded
; for a forced hypothesis earlier in the rule was lost, and the rule could be
; applied with no forcing round.  This happened for both :rewrite and :linear
; rules.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defun f (x) (if (equal x 0) 1 2))

; Returns two alists, each binding y.  With the first, the last hypothesis of
; each rule below fails; with the second, it holds.
(defun bf (x)
  (declare (ignore x))
  (list (list (cons 'y ''bad))
        (list (cons 'y ''good))))

(defthm f-rule
  (implies (and (force (equal x 0))
                (bind-free (bf x) (y))
                (equal y 'good))
           (equal (f x) 1)))

(defthm f-linear
  (implies (and (force (equal x 0))
                (bind-free (bf x) (y))
                (equal y 'good))
           (< (f x) 2))
  :rule-classes :linear)

(in-theory (disable f f-linear))

; Before the fix, FALSE was proved with no forcing round, although (f 5) = 2.
; Now the forcing round, for (equal a 0), fails.
(must-fail
 (encapsulate
   ()
   (defthm false
     (equal (f a) 1)
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use ((:instance false (a 5)))))
     :rule-classes nil)))

; The same, using the :linear rule.
(must-fail
 (encapsulate
   ()
   (defthm false-linear
     (< (f a) 2)
     :hints (("Goal" :in-theory (e/d (f-linear) (f-rule))))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use ((:instance false-linear (a 5)))))
     :rule-classes nil)))

; The rules still apply, using the second alist, when the forced hypothesis
; can be proved in the forcing round.

(defund k (b) (if (natp b) 0 1))

(defthm f-rule-ok
  (implies (natp b)
           (equal (f (k b)) 1))
  :hints (("[1]Goal" :in-theory (enable k)))
  :rule-classes nil)

(defthm f-linear-ok
  (implies (natp b)
           (< (f (k b)) 2))
  :hints (("Goal" :in-theory (e/d (f-linear) (f-rule)))
          ("[1]Goal" :in-theory (enable k)))
  :rule-classes nil)
