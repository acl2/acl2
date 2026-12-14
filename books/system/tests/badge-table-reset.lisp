; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Verify-guards generates the guard obligations of the quoted LAMBDA objects
; of a loop$ (their own guard obligations and the special loop$ conjectures)
; only when those LAMBDA objects are well-formed in the current world, which
; requires the functions they call to have badges.  But the raw Lisp code for
; a loop$ runs the loop$ body directly.  Formerly, all badges could be removed
; from the badge-table, by setting its :badge-userfn-structure to nil or by a
; :clear operation; verify-guards then skipped those obligations, so a loop$
; body could run outside its guard.  Here an out-of-bounds aset1 thus wrote
; past one array into another (as seen with SBCL).

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)
(include-book "projects/apply/top" :dir :system)

; Two ACL2 arrays, allocated back-to-back so their raw simple-vectors are
; adjacent in the heap.

(defconst *ab*
  (list (compress1 'a '((:header :dimensions (4) :maximum-length 6
                                 :default 0 :name a)
                        (0 . 0) (1 . 0) (2 . 0) (3 . 0)))
        (compress1 'b '((:header :dimensions (4) :maximum-length 6
                                 :default 9 :name b)
                        (0 . 9) (1 . 9) (2 . 9) (3 . 9)))))

(defconst *b* (cadr *ab*))

(defthm lemma
  (equal (aref1 'b *b* 0) 9)
  :rule-classes nil)

(defun poke (i v)
  (declare (xargs :guard (and (natp i) (< i 4))))
  (aset1 'a (car *ab*) i v))

(defwarrant poke)

; The guard of the loop$ body in f1 implies the guard of poke, but the special
; loop$ conjecture, that every member of lst satisfies that guard, is false.

(defun f1 (lst)
  (declare (xargs :guard (true-listp lst) :verify-guards nil))
  (loop$ for i in lst collect :guard (and (natp i) (< i 4)) (poke i 'boom)))

; Here the guard obligation of the loop$ body itself is false.

(defun f2 (lst)
  (declare (xargs :guard (true-listp lst) :verify-guards nil))
  (loop$ for i in lst collect (poke i 'boom)))

(must-fail (verify-guards f1))
(must-fail (verify-guards f2))

; Before the fix, each of the following was accepted, and (f1 '(10)) or (f2
; '(10)) wrote boom into array b, so that (aref1 'b *b* 0) evaluated to boom.

(must-fail
 (encapsulate
   ()
   (table badge-table :badge-userfn-structure nil)
   (verify-guards f1)
   (value-triple (f1 '(10)))
   (defthm nil-proved-1
     nil
     :hints (("Goal" :use lemma))
     :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (table badge-table nil nil :clear)
   (verify-guards f2)
   (value-triple (f2 '(10)))
   (defthm nil-proved-2
     nil
     :hints (("Goal" :use lemma))
     :rule-classes nil)))

(must-fail
 (encapsulate
   ()
   (table badge-table nil '((:other-key . 3)) :clear)
   (verify-guards f1)
   (value-triple (f1 '(10)))
   (defthm nil-proved-3
     nil
     :hints (("Goal" :use lemma))
     :rule-classes nil)))

(assert-event (equal (aref1 'b *b* 0) 9))

; Badges may still be added, and loop$ statements whose guards are verified
; still run.

(defun double (x)
  (declare (xargs :guard (acl2-numberp x)))
  (* 2 x))

(defwarrant double)

(defun f3 (lst)
  (declare (xargs :guard (acl2-number-listp lst)))
  (loop$ for x in lst collect :guard (acl2-numberp x) (double x)))

(assert-event (equal (f3 '(1 2 3)) '(2 4 6)))
