; This book was produced by Claude and passed along by Eric Smith.  It
; illustrates a soundness bug fixed before ACL2 Version 8.8.

; A stobj whose only field is an array is represented in raw Lisp by that array
; alone, unless the array might be a string, which would not be recognized as a
; live stobj.  The check for that case was syntactic and missed element types
; such as the three below, which SBCL upgrades to a character type.  So in
; SBCL, the live stobj was a string, on which the stobj recognizer returned
; nil, although logically that recognizer holds of every stobj produced by the
; creator.  Now the array alone is not used when the initial element is a
; character.

(in-package "ACL2")

(include-book "std/testing/must-fail" :dir :system)

(defmacro string-stobj-nil (etype)
  `(encapsulate
     ()
     (defstobj st (fld :type (array ,etype (3)) :initially #\a))
     (defun st-live-p ()
       (declare (xargs :guard t))
       (with-local-stobj st
         (mv-let (val st)
           (mv (stp st) st)
           val)))
     (defthm st-live-p-t
       (equal (st-live-p) t)
       :hints (("Goal" :in-theory (disable (:e st-live-p))))
       :rule-classes nil)
     (defthm st-live-p-nil ; by evaluation
       (equal (st-live-p) nil)
       :hints (("Goal" :in-theory (disable st-live-p)))
       :rule-classes nil)
     (defthm nil-proved
       nil
       :hints (("Goal" :use (st-live-p-t st-live-p-nil)))
       :rule-classes nil)))

; Each of the following proved nil in SBCL before the fix.

(must-fail (string-stobj-nil (and (member #\a 1) (not integer))))

(must-fail (string-stobj-nil (or character (not t))))

(must-fail (string-stobj-nil (or character (integer 1 0))))

; Positive controls: such stobjs still work, and so do single-field stobjs whose
; array may hold characters along with other objects.

(defstobj st (fld :type (array (and (member #\a 1) (not integer)) (3))
                  :initially #\a))

(defun st-live-p ()
  (declare (xargs :guard t))
  (with-local-stobj st
    (mv-let (val st)
      (mv (stp st) st)
      val)))

(assert-event (st-live-p))

(defthm st-live-p-t
  (equal (st-live-p) t)
  :rule-classes nil)

(defstobj st2 (fld2 :type (array t (3)) :initially #\a :resizable t))

(defun st2-test (st2)
  (declare (xargs :stobjs st2))
  (let* ((st2 (resize-fld2 4 st2))
         (st2 (update-fld2i 3 'b st2)))
    (mv (list (st2p st2) (fld2i 0 st2) (fld2i 3 st2))
        st2)))

(make-event
 (mv-let (val st2)
   (st2-test st2)
   (if (equal val '(t #\a b))
       (mv nil '(value-triple :ok) state st2)
     (mv "Unexpected result" nil state st2))))
