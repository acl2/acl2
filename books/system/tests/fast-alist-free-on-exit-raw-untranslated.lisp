; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; The macro fast-alist-free-on-exit-raw, which implements
; fast-alist-free-on-exit in raw Lisp, could be called directly.  Its logical
; definition ignored its alist argument, so that argument was never translated,
; but its raw Lisp definition evaluated that argument.  So a guard-verified
; function could run any raw Lisp form.  Now a call of
; fast-alist-free-on-exit-raw expands like a call of fast-alist-free-on-exit,
; so that its alist argument is translated.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

; Before the fix, the following was accepted.  Logically f is the identity
; function, but in raw Lisp the alist argument (common-lisp::return-from f 7)
; was evaluated, so the evaluation of (f 3) returned 7.

(must-fail
 (encapsulate
   ()
   (defun f (x)
     (declare (xargs :guard t))
     (fast-alist-free-on-exit-raw (common-lisp::return-from f 7) x))
   (defthm f-is-identity
     (equal (f x) x)
     :rule-classes nil)
   (defthm f-3-is-7
     (equal (f 3) 7)
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use ((:instance f-is-identity (x 3))
                           f-3-is-7)))
     :rule-classes nil)))

; A call of fast-alist-free-on-exit-raw whose alist argument is a term still
; works, as for fast-alist-free-on-exit.

(defun g (key al)
  (declare (xargs :guard t))
  (fast-alist-free-on-exit-raw al (hons-get key (make-fast-alist al))))

(assert-event (equal (g 'b '((a . 1) (b . 2))) '(b . 2)))

(defthm g-is-hons-assoc-equal
  (equal (g key al) (hons-assoc-equal key al))
  :rule-classes nil)
