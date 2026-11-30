; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When a hypothesis of a :type-prescription rule had a free variable with
; several possible bindings on the type-alist and the remaining hypotheses
; failed for the first binding, the next binding was tried with the tag-tree
; from before the rule's first hypothesis.  So an assumption recorded for a
; forced hypothesis earlier in the rule was lost, and the rule could be
; applied with no forcing round.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defund p1 (x) (integerp x))
(defund q (x y) (equal x y))
(defund r (y) (symbolp y))
(defund f (x) (if (integerp x) x nil))

(defthm f-type
  (implies (and (force (p1 x))
                (q x y)
                (r y))
           (integerp (f x)))
  :hints (("Goal" :in-theory (enable p1 f)))
  :rule-classes :type-prescription)

; Before the fix, FALSE was proved with no forcing round, although (f 'z) =
; nil: the binding of y to a fails on (r a), and the binding of y to b was
; tried without the assumption (p1 x).  Now the forcing round, for (p1 x),
; fails.
(must-fail
 (encapsulate
   ()
   (defthm false
     (implies (and (q x b) (q x a) (r b))
              (integerp (f x)))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal"
              :use ((:instance false (x 'z) (a 'z) (b 'z)))
              :in-theory (enable q r f)))
     :rule-classes nil)))

; The same, but with three bindings, so that the binding that succeeds is
; tried by a later retry.
(must-fail
 (encapsulate
   ()
   (defthm false-3
     (implies (and (q x c) (q x b) (q x a) (r c))
              (integerp (f x)))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal"
              :use ((:instance false-3 (x 'z) (a 'z) (b 'z) (c 'z)))
              :in-theory (enable q r f)))
     :rule-classes nil)))

; The rule still applies, using a later binding, when the forced hypothesis
; can be proved in the forcing round.
(defthm f-type-ok
  (implies (and (integerp x) (q x b) (q x a) (r b))
           (integerp (f x)))
  :hints (("[1]Goal" :in-theory (enable p1)))
  :rule-classes nil)
