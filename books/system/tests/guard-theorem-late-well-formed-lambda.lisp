; This book, modified only as noted below by J Moore, was produced by
; Claude and passed along by Eric Smith.  It illustrates a soundness bug fixed
; before ACL2 Version 8.8.

; H11 candidate (soundness), lead F6-158.
; (:guard-theorem fn) is recomputed in the current world, and its clauses
; include the guard obligations of every quoted LAMBDA object in fn that is
; well-formed NOW and not yet in common-lisp-compliant-lambdas.  A LAMBDA that
; was ill-formed when fn's guards were verified (its body calls h, which had no
; badge then) contributes nothing to that verification.  After (defbadge h) the
; LAMBDA is well-formed, so the guard theorem gains the never-proved
; obligation (implies (natp y) (consp y)), which is false for y = 1.
; The ill-formed LAMBDA reaches a :FN slot through a defconst, the bypass
; documented in :DOC gratuitous-lambda-object-restrictions.
; Proves NIL on ACL2 master 21aaad6 with SBCL and CCL, by ld and as a certified
; book (certify-book, then include-book); no trust tags.
(in-package "ACL2")
(include-book "projects/apply/top" :dir :system)
(defun h (x) (declare (xargs :guard (consp x))) (car x))
(defconst *L* '(lambda (y) (declare (xargs :guard (natp y) :split-types t)) (h y)))
; Added by J Moore:
(include-book "std/testing/must-fail" :dir :system)

(must-fail ; must-fail wrapper added by J Moore
(defun fn (x)
  (declare (xargs :guard t))
  (apply$ *L* (list x)))       ; guards verified; *L* is not well-formed yet
)

; Rest commented out by Moore since the defun above fails.

; (defbadge h)                   ; now *L* is well-formed
; (defthm bad nil
;   :hints (("Goal" :use ((:instance (:guard-theorem fn) (y 1)))))
;   :rule-classes nil)
; (value-triple (cw "~%NIL-PROVED~%"))
