; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The macros with-hcomp-bindings, with-hcomp-ht-bindings,
; with-hcomp-bindings-encapsulate, and switch-hcomp-status-encapsulate, which
; ACL2 uses when reusing compiled definitions, were available to users.  In the
; logic each of them simply returns its last argument, but in raw Lisp they
; bind internal variables, and switch-hcomp-status-encapsulate also evaluates
; its first argument, which is never translated.  These macros are now
; untouchable.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; Before the fix, the following was accepted.  The first argument of
; switch-hcomp-status-encapsulate is ignored in the logic but was evaluated in
; raw Lisp, so the evaluation of (f 3) returned 7.

(must-fail
 (encapsulate
   ()
   (defun f (x)
     (declare (xargs :guard t))
     (switch-hcomp-status-encapsulate (common-lisp::setq x 7) x))
   (defthm f-3-by-definition
     (equal (f 3) 3)
     :hints (("Goal" :in-theory (disable (:e f))))
     :rule-classes nil)
   (defthm f-3-by-evaluation
     (equal (f 3) 7)
     :rule-classes nil)
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use (f-3-by-definition f-3-by-evaluation)))
     :rule-classes nil)))

; Before the fix, including the following book made (k 0) evaluate to 2,
; although that book proves that k always returns 1; see that book.

(include-book "hcomp-macros-untouchable-sub")

(must-fail
 (defthm nil-proved-2
   nil
   :hints (("Goal" :use ((:instance k-is-1 (x 0)))))
   :rule-classes nil))

(assert-event (equal (k 0) 1))

; The remaining such macro is also untouchable now.

(must-fail
 (defun g (x)
   (declare (xargs :guard t))
   (with-hcomp-bindings x)))
