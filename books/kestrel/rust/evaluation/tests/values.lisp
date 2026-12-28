; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../values")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the memory: reading and writing at paths,
; and the accesses that are undefined behavior or stuck.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defconst *one* (make-val-int :type (integer-type-u8) :value 1))
(defconst *two* (make-val-int :type (integer-type-u8) :value 2))
(defconst *three* (make-val-int :type (integer-type-u8) :value 3))

; The value of the allocation 0 is S { a: 1, b: [2, 3] },
; and that of the allocation 1 is E::B(1, true).

(defconst *struct*
  (make-val-struct :name "S"
                   :fields (list *one* (val-array (list *two* *three*)))))

(defconst *variant*
  (make-val-variant :enum "E"
                    :name "B"
                    :fields (list *one* (val-bool t))))

(defconst *mem*
  (b* (((mv & mem) (memory-allocate *struct* (memory-empty)))
       ((mv & mem) (memory-allocate *variant* mem)))
    mem))

(defun read-is-p (allocation path val)
  (b* (((mv stop? read) (memory-read (pointer allocation path) *mem*)))
    (and (not stop?)
         (equal read val))))

(defun read-stop (allocation path mem)
  (b* (((mv stop? &) (memory-read (pointer allocation path) mem)))
    stop?))

; Reads, whose paths have the innermost step first.

(assert! (read-is-p 0 nil *struct*))
(assert! (read-is-p 0 (list (pointer-step-field 0)) *one*))
(assert! (read-is-p 0
                    (list (pointer-step-element 1) (pointer-step-field 1))
                    *three*))
(assert! (read-is-p 1
                    (list (make-pointer-step-variant-field :variant "B"
                                                           :index 1))
                    (val-bool t)))

; A write replaces the part at the path, and nothing else.

(assert!
 (b* ((pointer (pointer 0 (list (pointer-step-element 0)
                                (pointer-step-field 1))))
      ((mv stop? mem) (memory-write pointer *three* *mem*))
      ((mv & struct) (memory-read (pointer 0 nil) mem))
      ((mv & variant) (memory-read (pointer 1 nil) mem)))
   (and (not stop?)
        (equal struct
               (make-val-struct :name "S"
                                :fields (list *one*
                                              (val-array
                                               (list *three* *three*)))))
        (equal variant *variant*))))

; A step to some consecutive elements of an array.

(defconst *array*
  (val-array (list *one* *two* *three*)))

(defun elements-step (start length)
  (make-pointer-step-elements :start start :length length))

(defun elements-read (start length)
  (b* (((mv stop? val) (val-step *array* (elements-step start length))))
    (if stop? (stop-kind stop?) val)))

(defun elements-written (start length vals)
  (b* (((mv stop? val) (val-step-update *array*
                                        (elements-step start length)
                                        (val-array vals))))
    (if stop? (stop-kind stop?) val)))

(assert! (equal (elements-read 1 2) (val-array (list *two* *three*))))
(assert! (equal (elements-read 0 3) *array*))
(assert! (equal (elements-read 1 0) (val-array nil)))
(assert! (equal (elements-read 3 0) (val-array nil)))
(assert! (equal (elements-read 2 2) :stuck))

(assert! (equal (elements-written 1 1 (list *one*))
                (val-array (list *one* *one* *three*))))
(assert! (equal (elements-written 0 2 (list *three* *one*))
                (val-array (list *three* *one* *three*))))
(assert! (equal (elements-written 1 0 nil) *array*))
(assert! (equal (elements-written 1 2 (list *one*)) :stuck))
(assert! (equal (elements-written 2 2 (list *one* *one*)) :stuck))

; Undefined behavior: an allocation that is freed,
; and a field of a variant that is not the active one.

(assert! (equal (read-stop 0 nil (memory-free 0 *mem*))
                (stop-undefined (undefined-reason-dangling 0))))
(assert! (equal (read-stop 1
                           (list (make-pointer-step-variant-field :variant "A"
                                                                  :index 0))
                           *mem*)
                (stop-undefined
                 (make-undefined-reason-inactive-variant :expected "A"
                                                         :active "B"))))

; A freed allocation is not made again.

(assert!
 (b* (((mv allocation mem) (memory-allocate *one* (memory-free 0 *mem*))))
   (and (equal allocation 2)
        (stop-case (read-stop 0 nil mem) :undefined))))

; Stuck: an allocation that was never made, a path that does not fit the value,
; and an element that the array does not have.

(assert! (stop-case (read-stop 2 nil *mem*) :stuck))
(assert! (stop-case (read-stop 0 (list (pointer-step-element 0)) *mem*)
                    :stuck))
(assert! (stop-case (read-stop 0
                               (list (pointer-step-element 2)
                                     (pointer-step-field 1))
                               *mem*)
                    :stuck))

; The constructors keep integers and characters in the ranges of their types.

(assert! (equal (val-int->value (val-int (integer-type-u8) 255)) 255))
(assert! (equal (val-char->code (val-char #xd7ff)) #xd7ff))

; The message of an index out of bounds.

(assert! (equal (panic-reason-message
                 (make-panic-reason-index-out-of-bounds :length 3 :index 5))
                "index out of bounds: the len is 3 but the index is 5"))
