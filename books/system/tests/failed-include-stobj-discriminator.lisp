; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; Include-book loads a book's compiled file before processing the book's
; events.  For each defstobj event in the book, that load records the stobj's
; recognizer and creator in raw Lisp, on the property list of a symbol
; determined by the stobj's name; defstobj uses that record for a field whose
; type is that stobj.  The record was not restored after the load.  So after a
; failed include-book of a book defining a stobj with the same name as an
; existing non-executable stobj, defstobj used the recognizer or creator from
; that book for such a field: in the logical definition of the field's
; recognizer, or in the raw Lisp code that creates the field.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defstobj st (fld :type integer :initially 0) :non-executable t)

; The following include-book fails because the book defines st differently,
; with recognizer r1.

(must-fail
 (include-book "failed-include-stobj-discriminator/renamed-recognizer"))

(defun r1 (x)
  (declare (xargs :guard t)
           (ignore x))
  nil)

; Before the fix, the recognizer kidp for the kid field below was defined to
; call r1 rather than stp, so parentp was false logically but true of the live
; stobj.

(defstobj parent (kid :type st))

(defun parent-live-p ()
  (declare (xargs :guard t))
  (with-local-stobj parent
    (mv-let (val parent)
      (mv (parentp parent) parent)
      val)))

(defthm parent-live-p-by-evaluation
  (equal (parent-live-p) t)
  :hints (("Goal" :in-theory (disable parent-live-p)))
  :rule-classes nil)

(must-fail
 (defthm nil-proved-1
   nil
   :hints (("Goal"
            :use parent-live-p-by-evaluation
            :in-theory (disable (:e parent-live-p))))
   :rule-classes nil))

; The following include-book fails because the book defines st differently,
; with creator c1.

(must-fail
 (include-book "failed-include-stobj-discriminator/renamed-creator"))

(defun c1 ()
  (declare (xargs :guard t))
  (list 'a))

; Before the fix, the raw Lisp creator for parent2 called c1 rather than
; create-st to create the kid2 field, so stp was false of that field.

(defstobj parent2 (kid2 :type st))

(defun kid2-stp ()
  (declare (xargs :guard t))
  (with-local-stobj parent2
    (mv-let (val parent2)
      (stobj-let ((st (kid2 parent2)))
                 (val)
                 (stp st)
                 (mv val parent2))
      val)))

(defthm kid2-stp-by-definition
  (equal (kid2-stp) t)
  :hints (("Goal" :in-theory (disable (:e kid2-stp))))
  :rule-classes nil)

(must-fail
 (defthm nil-proved-2
   nil
   :hints (("Goal" :use kid2-stp-by-definition))
   :rule-classes nil))

(assert-event (equal (body 'kidp nil (w state)) '(stp x)))

(assert-event (kid2-stp))

; Stobjs from a book that is included successfully still work.

(include-book "failed-include-stobj-discriminator/nested")

(assert-event (equal (read-child par-st) 3))

(defstobj par-st2 (child2 :type kid-st))

(assert-event (equal (body 'child2p nil (w state)) '(kid-stp x)))

(defun read-child2 (par-st2)
  (declare (xargs :stobjs par-st2))
  (stobj-let ((kid-st (child2 par-st2)))
             (val)
             (kfld kid-st)
             val))

(assert-event (equal (read-child2 par-st2) 3))
