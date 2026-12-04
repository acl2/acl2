; This book was produced by Claude and passed along by Eric Smith.  It
; supports ../failed-include-stobj-discriminator.lisp; see that book.

(in-package "ACL2")

(defstobj kid-st (kfld :type integer :initially 3))

(defstobj par-st (child :type kid-st))

(defun read-child (par-st)
  (declare (xargs :stobjs par-st))
  (stobj-let ((kid-st (child par-st)))
             (val)
             (kfld kid-st)
             val))
