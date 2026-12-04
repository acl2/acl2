; This book was produced by Claude and passed along by Eric Smith.  It
; supports ../redundant-event-early-load.lisp; see that book.

(in-package "ACL2")

(defstub c () t)

(encapsulate
  ()
  (defun g1 ()
    (declare (xargs :guard t))
    7)
  (defattach c g1))

(defstobj ctr val)

(defun ctr-val (ctr)
  (declare (xargs :stobjs ctr))
  (val ctr))
