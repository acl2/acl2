; This book was produced by Claude and passed along by Eric Smith.  It
; supports ../failed-include-stobj-discriminator.lisp; see that book.

(in-package "ACL2")

(defstobj st (fld :type integer :initially 0)
  :renaming ((create-st c1)))
