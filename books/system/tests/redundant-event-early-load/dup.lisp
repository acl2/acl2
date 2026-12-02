; This book was produced by Claude and passed along by Eric Smith.  It
; supports ../redundant-event-early-load.lisp; see that book.

(in-package "ACL2")

(include-book "sub")

; The following two events are redundant.

(encapsulate
  ()
  (defun g1 ()
    (declare (xargs :guard t))
    7)
  (defattach c g1))

(defstobj ctr val)
