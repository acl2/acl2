; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; When the prover rewrote the body of a quoted lambda object, it could force,
; or split on, a hypothesis about a formal of the lambda object.  That
; assumption was then treated as a statement about the variable of the same
; name in the goal: a case-split hypothesis was added to the goal, a hypothesis
; forced by type reasoning was later discharged using the goal's linear facts,
; and the proof-builder proved a forced hypothesis using the goal's
; hypotheses.  Now such a rewrite of a lambda body is rejected.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; A case-split hypothesis: the goal was split on (acl2-numberp x), where x was
; the goal's variable, not the formal of the lambda object.

(defthm fix-when-acl2-numberp-case-split
  (implies (case-split (acl2-numberp x))
           (equal (fix x) x)))

(in-theory (disable fix))

(must-fail
 (encapsulate
   ()
   (defthm false-1
     (implies (acl2-numberp x)
              (equal (collect$ (lambda$ (x) (fix x)) lst)
                     (collect$ (lambda$ (x) x) lst)))
     :hints (("Goal" :do-not-induct t))
     :rule-classes nil)
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use (:instance false-1 (x 1) (lst '(a)))))
     :rule-classes nil)))

; A hypothesis forced by type reasoning: (my-posp x) was later rewritten to t
; using the goal's hypothesis (< 0 x).

(defund my-posp (x)
  (< 0 x))

(defthm my-posp-when-positive
  (implies (< 0 x)
           (my-posp x)))

(defthm rfix-nonnegative
  (implies (force (my-posp x))
           (<= 0 (rfix x)))
  :hints (("Goal" :in-theory (enable my-posp rfix)))
  :rule-classes :type-prescription)

(in-theory (disable rfix))

(must-fail
 (encapsulate
   ()
   (defthm false-2
     (implies (< 0 x)
              (equal (collect$ (lambda$ (x) (if (< (rfix x) 0) 2 1)) lst)
                     (collect$ (lambda$ (x) 1) lst)))
     :hints (("Goal" :do-not-induct t))
     :rule-classes nil)
   (defthm nil-proved-2
     nil
     :hints (("Goal" :use (:instance false-2 (x 1) (lst '(-5)))))
     :rule-classes nil)))

; A forced hypothesis in the proof-builder: the new goal for (acl2-numberp x)
; kept the goal's hypothesis about its own x.

(defthm fix-when-acl2-numberp-force
  (implies (force (acl2-numberp x))
           (equal (fix x) x)))

(in-theory (disable fix-when-acl2-numberp-case-split))

(must-fail
 (encapsulate
   ()
   (defthm false-3
     (implies (acl2-numberp x)
              (equal (collect$ (lambda$ (x) (fix x)) lst)
                     (collect$ (lambda$ (x) x) lst)))
     :instructions (:promote :s :prove)
     :rule-classes nil)
   (defthm nil-proved-3
     nil
     :hints (("Goal" :use (:instance false-3 (x 1) (lst '(a)))))
     :rule-classes nil)))

; Lambda bodies are still rewritten when no such hypothesis is forced.

(defthm collect$-car-cons
  (equal (collect$ (lambda$ (x) (car (cons x x))) lst)
         (collect$ (lambda$ (x) x) lst))
  :hints (("Goal" :do-not-induct t))
  :rule-classes nil)
