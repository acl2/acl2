; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; An encapsulate event rejects an exported guard-verified function whose guard
; proof obligation may depend on properties local to the encapsulate.  That
; check considered the guard and body of the function, but not its type
; declarations under :split-types t or the :guard of a loop$ expression in its
; body, although both are part of its guard proof obligation.  So below, the
; :guard-theorem of g mentions the signature function f, and it was proved
; using the local definition of f, which does not follow from the (trivial)
; constraint on f.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; A type declaration of g, which is defined with :split-types t, mentions f.

(must-fail
 (encapsulate
   ()
   (encapsulate
     ((f (x) t))
     (local (defun f (x) (declare (xargs :guard t) (ignore x)) t))
     (defun g (x)
       (declare (xargs :guard t :split-types t)
                (type (satisfies f) x))
       x))
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:functional-instance (:guard-theorem g)
                                                (f (lambda (x) nil)))))
     :rule-classes nil)))

; The :guard of a loop$ expression in the body of g mentions f.  The
; :guard-theorem of g uses the variable NEWV for a member of lst.

(must-fail
 (encapsulate
   ()
   (encapsulate
     ((f (x) t))
     (local (defun f (x) (declare (xargs :guard t) (ignore x)) t))
     (defun g (lst)
       (declare (xargs :guard (true-listp lst)))
       (loop$ for x in lst collect :guard (f x) x)))
   (defthm nil-proved
     nil
     :hints (("Goal" :use (:instance
                           (:functional-instance (:guard-theorem g)
                                                 (f (lambda (x) nil)))
                           (lst '(1))
                           (newv 1))))
     :rule-classes nil)))

; Still accepted: guard-verified functions whose type declarations and loop$
; :guard do not mention signature functions, and the function g above if its
; guards are not verified.

(encapsulate
  ((f (x) t))
  (local (defun f (x) (declare (xargs :guard t) (ignore x)) t))
  (defun g1 (x)
    (declare (xargs :guard (natp x) :split-types t)
             (type integer x))
    x)
  (defun g2 (lst)
    (declare (xargs :guard (nat-listp lst)))
    (loop$ for x in lst collect :guard (natp x) (+ 1 x)))
  (defun g (lst)
    (declare (xargs :guard (true-listp lst) :verify-guards nil))
    (loop$ for x in lst collect :guard (f x) x)))

(assert-event (and (eq (symbol-class 'g1 (w state)) :common-lisp-compliant)
                   (eq (symbol-class 'g2 (w state)) :common-lisp-compliant)
                   (eq (symbol-class 'g (w state)) :ideal)))
