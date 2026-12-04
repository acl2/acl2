; This book was produced by Claude (other than the no_port comment added by
; Matt Kaufmann) and passed along by Eric Smith.  It illustrates a soundness
; bug fixed before ACL2 Version 8.8.

; Undoing a redefinition of a function whose calls are inlined (here, because
; its name ends in "$INLINE") restored the function's previous definition but
; not the host Lisp's inline expansion of the function, so functions compiled
; later inlined the undone definition.  Since undoing also removes the record
; of the redefinition, certification was then allowed.  This book is certified
; after f$inline is redefined from (cons 'a x) to (cons 'b x) and that
; redefinition is undone; see undone-inline-redefinition.acl2.  Before the
; fix, g below was compiled as (cons 'b x), so nil could be proved.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system) ; no_port

(defun g (x)
  (declare (xargs :guard t))
  (f$inline x))

(defthm g-1-by-definition
  (equal (g 1) '(a . 1))
  :hints (("Goal" :in-theory (disable (:e g))))
  :rule-classes nil)

(must-fail
 (defthm nil-proved
   nil
   :hints (("Goal" :use g-1-by-definition))
   :rule-classes nil))

(assert-event (equal (g 1) '(a . 1)))
