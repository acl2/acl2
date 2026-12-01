; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Undoing a redefinition of a function as one that returns a double-float (see
; :DOC df) restored the function's previous definition but not its previous
; type in the host Lisp, which kept the double-float return type proclaimed for
; the undone definition.  So in SBCL, functions compiled later relied on that
; return type.  Since undoing also removes the record of the redefinition,
; certification was then allowed.  This book is certified after f is redefined
; from (if (rationalp x) x 0) to (to-df (if (rationalp x) x 0)) and that
; redefinition is undone; see undone-df-redefinition.acl2.  Before the fix, g
; below was compiled to return nil, so nil could be proved.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system) ; no_port

(defun g (x)
  (declare (xargs :guard t))
  (rationalp (f x)))

(defthm g-1-by-definition
  (g 1)
  :hints (("Goal" :in-theory (disable (:e g))))
  :rule-classes nil)

(must-fail
 (defthm nil-proved
   nil
   :hints (("Goal" :use g-1-by-definition))
   :rule-classes nil))

(assert-event (equal (g 1) t))
