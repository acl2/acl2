; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A function f defined with :loop$-recursion t could also call itself through
; a quoted reference to f outside the lambda objects of its loop$ statements,
; for example (apply$ 'f (list x)), (ev$ '(apply$ 'f (cons x 'nil)) ...), or
; (my-ap 'f x) for a user-defined scion my-ap.  Such a call generated no
; measure conjecture, yet defwarrant accepted f, and under the warrant the
; call is a call of f.  So below, the definition of f gives (f (list a)) =
; (+ 1 (f (list a))) under the warrant, making the warrant provably false; but
; warrants are true when a clause processor is evaluated, which gives a proof
; of nil.

(in-package "ACL2")

(include-book "projects/apply/top" :dir :system)
(include-book "std/testing/must-fail" :dir :system)

(defun$ my-ap (fn x)
  (apply$ fn (list x)))

; Below, call is a hidden recursive call of f on x.

(defmacro nil-from-hidden-call (call)
  `(encapsulate
     ()
     (defun f (x)
       (declare (xargs :loop$-recursion t
                       :measure (acl2-count x)))
       (if (consp x)
           (+ 1 (loop$ for e in (cdr x) sum (f e)) ,call)
         0))
     (defwarrant f)
     (defthm f-step
       (implies (warrant f)
                (equal (f (list a)) (+ 1 (f (list a)))))
       :hints (("Goal" :use ((:instance (:definition f) (x (list a))))
                :in-theory (disable f)))
       :rule-classes nil)
     (defthm warrant-f-false
       (not (warrant f))
       :hints (("Goal" :use f-step
                :in-theory (disable f)))
       :rule-classes nil)
     (defevaluator evl evl-list ((if x y z)))
     (defun cp (cl)
       (if (apply$-warrant-f) nil (list cl)))
     (defthm cp-correct
       (implies (and (pseudo-term-listp cl)
                     (alistp a)
                     (evl (conjoin-clauses (cp cl)) a))
                (evl (disjoin cl) a))
       :hints (("Goal" :use warrant-f-false))
       :rule-classes :clause-processor)
     (defthm contradiction
       nil
       :hints (("Goal" :clause-processor (cp clause)))
       :rule-classes nil)))

(must-fail (nil-from-hidden-call (apply$ 'f (list x))))

(must-fail (nil-from-hidden-call (let ((g 'f)) (apply$ g (list x)))))

(must-fail (nil-from-hidden-call
            (loop$ for e in (list x) sum (apply$ 'f (list e)))))

(must-fail (nil-from-hidden-call (my-ap 'f x)))

(must-fail (nil-from-hidden-call
            (my-ap '(lambda (y) (apply$ 'f (cons y 'nil))) x)))

(must-fail (nil-from-hidden-call
            (ev$ '(apply$ 'f (cons x 'nil)) (list (cons 'x x)))))

(must-fail (nil-from-hidden-call
            (ev$ '(apply$ '(lambda (e) (f e)) (cons x 'nil))
                 (list (cons 'x x)))))

; A quoted reference to the function that is not applied (here, used as the
; context of an error, as by define's binding of __function__) is still
; allowed.

(defun$ g (x)
  (declare (xargs :loop$-recursion t
                  :measure (acl2-count x)))
  (let ((ctx 'g))
    (cond ((consp x)
           (loop$ for e in (cdr x) sum (g e)))
          ((natp x) x)
          (t (prog2$ (er hard? ctx "Not a natural: ~x0" x)
                     0)))))

(assert-event (equal (g '(a 1 (b 2 3) 4)) 10))
