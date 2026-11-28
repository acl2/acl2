; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Logically, search compares members of lists using EQUAL, and its default
; :test was EQUAL.  But guard-verified code calling search without a :test runs
; the Common Lisp function SEARCH, whose default :test is EQL.  So the function
; search-default below was guard-verified and its execution returned NIL,
; although logically it returns 0.  Now the default :test of search is EQL, as
; in Common Lisp, and for that test the guard requires that one of the two
; lists be suitable for EQL comparisons (see eqlable-listp).

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(must-fail
 (encapsulate
   ()
   (defun search-default (x y)
     (declare (xargs :guard (and (true-listp x) (true-listp y))))
     (search x y))
   (defthm search-default-is-0
     (equal (search-default (list (cons 1 2)) (list (cons 1 2))) 0)
     :hints (("Goal" :in-theory (disable (:e search-default))))
     :rule-classes nil)
   (defthm nil-proved
     nil
     :hints (("Goal" :use search-default-is-0))
     :rule-classes nil)))

; Guards are still verified for lists with :test 'equal, or when one of the
; lists is suitable for EQL, and for strings.

(defun search-equal (x y)
  (declare (xargs :guard (and (true-listp x) (true-listp y))))
  (search x y :test 'equal))

(assert-event (equal (search-equal (list (cons 1 2)) (list (cons 1 2))) 0))

(defun search-symbols (x y)
  (declare (xargs :guard (and (symbol-listp x) (true-listp y))))
  (search x y))

(assert-event (equal (search-symbols '(a b) '(9 8 a b 7 6)) 2))

(defun search-string (x y)
  (declare (xargs :guard (and (stringp x) (stringp y))))
  (search x y :from-end t))

(assert-event (equal (search-string "cd" "Cdabcdefcde") 8))
