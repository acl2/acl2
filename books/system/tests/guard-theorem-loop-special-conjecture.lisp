; This book, modified only as noted below by J Moore, was produced by
; Claude and passed along by Eric Smith.  It illustrates a soundness bug fixed
; before ACL2 Version 8.8.

; S-94 (lead F6-174, batch FU2): proof of NIL on ACL2 master 21aaad6 and 227bafe2d1, SBCL and CCL, plain ld
; and certify-book (no trust tags).
;
; (:guard-theorem fn) is recomputed in the current world.  Besides the LAMBDA
; obligations of S-94, guard-clauses add the loop$ "special conjectures"
; (history-management.lisp: special-conjectures) for every call of a loop$ scion
; whose quoted LAMBDA satisfies special-loop$-scion-callp, which tests
; well-formed-lambda-objectp in the CURRENT world.  When fn's guards were
; verified, the LAMBDA below was not well-formed (H had no badge), so no special
; conjecture was generated or proved.  After (defbadge h) the call (collect$ *lam*
; lst) qualifies, and the guard theorem gains special conjecture (a):
;   (implies (and (true-listp lst) (member-equal newv lst)) (natp newv)),
; which is false for lst = '(a).  H's guard is T, so the LAMBDA's own guard
; obligations (the S-94 part) are trivial here: the unproved conjunct comes only
; from special-conjectures.
(in-package "ACL2")
(include-book "projects/apply/top" :dir :system)
(defun h (y) (declare (xargs :guard t)) y)
; The LAMBDA is not well-formed yet (H has no badge); it is placed through a
; defconst, as in S-94 (see :DOC gratuitous-lambda-object-restrictions).
(defconst *lam* '(lambda (y) (declare (xargs :guard (natp y) :split-types t)) (h y)))
; Added by J Moore:
(include-book "std/testing/must-fail" :dir :system)

(must-fail ; must-fail wrapper added by J Moore
 (defun fn (lst)
  (declare (xargs :guard (true-listp lst)))
  (collect$ *lam* lst))
 )

; Rest deleted by Moore because defun fn fails now.

; (defbadge h)
; (:guard-theorem fn) now contains the loop$ special conjecture
; (implies (and (true-listp lst) (member-equal newv lst)) (natp newv)).
; (defthm bad nil
;   :hints (("Goal" :use ((:instance (:guard-theorem fn) (lst '(a)) (newv 'a)))))
;   :rule-classes nil)

; (value-triple (cw "~%NIL-PROVED~%"))
