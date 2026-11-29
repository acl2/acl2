; This book was produced by Claude and passed along by Eric Smith.  It is
; included (unsuccessfully) by failed-include-inline-expansion.lisp; see that
; book.

(in-package "ACL2")

(defun f$inline (x)
  (declare (xargs :guard t))
  (cons 'b x))
