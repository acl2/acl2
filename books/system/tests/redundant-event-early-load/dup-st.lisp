; This book was produced by Claude and passed along by Eric Smith.  It
; supports ../redundant-event-early-load.lisp; see that book.

(in-package "ACL2")

(include-book "../attachable-stobjs/include-include-sub")

; The following two events are redundant.

(defabsstobj st
  :exports ((lookup :exec mem$ci)
            (update :exec update-mem$ci)
            (misc :exec misc$c+)
            update-misc)
  :attachable t)

(defun f-sub (st)
  (declare (xargs :stobjs st))
  (misc st))
