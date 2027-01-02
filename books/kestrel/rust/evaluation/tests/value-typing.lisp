; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../value-typing")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the types of values, pointers, and memory.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The structs and the enumerations.

(defconst *declarations*
  (b* ((parsed (rust$::parse-utf-8-string
                "struct S { a: u8, b: [u8; 2] }
                 struct T(bool, E);
                 struct W(u8, Void);
                 enum E { A, B(u8, bool), C { z: S }, D(u8, Void) }
                 enum Void {}
                 fn main() {}"
                (edition-2021)
                (version-1.87.0)
                "test"))
       ((unless (rust$::parsed-unitp parsed)) nil)
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) nil)
       (sigs (crate-signatures crate))
       ((unless (signaturesp sigs)) nil))
    (crate-env crate sigs nil)))

(assert! (typing-envp *declarations*))

(defconst *sigs* (typing-env->sigs *declarations*))

; Types.

(defconst *u8* (type-integer (integer-type-u8)))
(defconst *i8* (type-integer (integer-type-i8)))
(defconst *pair-of-u8* (make-type-array :type *u8* :length 2))

(defun shared (type) (make-type-reference :mut nil :type type))
(defun mutable (type) (make-type-reference :mut t :type type))

; Types with values and types without.

(assert! (type-with-values-p *u8* *sigs*))
(assert! (type-with-values-p (type-struct "S") *sigs*))
(assert! (type-with-values-p (type-enum "E") *sigs*))
(assert! (type-with-values-p (make-type-array :type (type-never) :length 0)
                             *sigs*))
(assert! (not (type-with-values-p (type-never) *sigs*)))
(assert! (not (type-with-values-p (type-enum "Void") *sigs*)))
(assert! (not (type-with-values-p (type-struct "W") *sigs*)))
(assert! (not (type-with-values-p (type-tuple (list *u8* (type-never)))
                                  *sigs*)))
(assert! (not (type-with-values-p (make-type-array :type (type-enum "Void")
                                                   :length 2)
                                  *sigs*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A memory with four allocations:
; 0 is an S, 1 a T with the variant B, 2 a tuple of references,
; to the field b of 0 and to the bool in the variant of 1,
; and 3 a variant C, in which there is an S.

(defun u8 (n) (make-val-int :type (integer-type-u8) :value n))

(defconst *s*
  (make-val-struct :name "S"
                   :fields (list (u8 1) (val-array (list (u8 2) (u8 3))))))

(defconst *b*
  (make-val-variant :enum "E" :name "B" :fields (list (u8 4) (val-bool t))))

(defconst *c*
  (make-val-variant :enum "E" :name "C" :fields (list *s*)))

(defun at-field (index) (pointer-step-field index))
(defun at-element (index) (pointer-step-element index))
(defun in-variant (variant index)
  (make-pointer-step-variant-field :variant variant :index index))

(defconst *pointer-to-array* (pointer 0 (list (at-field 1))))
(defconst *pointer-to-bool* (pointer 1 (list (in-variant "B" 1) (at-field 1))))

(defconst *mem*
  (b* (((mv & mem) (memory-allocate *s* (memory-empty)))
       ((mv & mem) (memory-allocate
                    (make-val-struct :name "T" :fields (list (val-bool nil)
                                                             *b*))
                    mem))
       ((mv & mem) (memory-allocate
                    (val-tuple (list (val-pointer *pointer-to-array*)
                                     (val-pointer *pointer-to-bool*)))
                    mem))
       ((mv & mem) (memory-allocate *c* mem)))
    mem))

(defconst *types*
  (list (type-struct "S")
        (type-struct "T")
        (type-tuple (list (shared *pair-of-u8*) (mutable (type-bool))))
        (type-enum "E")))

(assert! (memory-of-types-p *mem* *types* *sigs*))

; Every allocation has its type, and there is a type for each.

(assert! (not (memory-of-types-p *mem* (cdr *types*) *sigs*)))
(assert! (not (memory-of-types-p *mem* (append *types* (list *u8*)) *sigs*)))
(assert! (not (memory-of-types-p *mem* (update-nth 3 *u8* *types*) *sigs*)))

; The mutability of the references does not matter.

(assert! (memory-of-types-p *mem*
                            (update-nth 2
                                        (type-tuple
                                         (list (mutable *pair-of-u8*)
                                               (shared (type-bool))))
                                        *types*)
                            *sigs*))

; Freeing allocations and overwriting a variant keep the types,
; although the references in 2 then dangle.

(defconst *mem-freed* (memory-free 0 *mem*))

(defconst *mem-overwritten*
  (b* (((mv & mem)
        (memory-write (pointer 1 (list (at-field 1)))
                      (make-val-variant :enum "E" :name "A" :fields nil)
                      *mem*)))
    mem))

(assert! (memory-of-types-p *mem-freed* *types* *sigs*))
(assert! (memory-of-types-p *mem-overwritten* *types* *sigs*))

(defun read-kind (pointer mem)
  (b* (((mv stop? val) (memory-read pointer mem)))
    (if stop? (stop-kind stop?) (val-kind val))))

(assert! (equal (read-kind *pointer-to-array* *mem*) :array))
(assert! (equal (read-kind *pointer-to-array* *mem-freed*) :undefined))
(assert! (equal (read-kind *pointer-to-bool* *mem*) :bool))
(assert! (equal (read-kind *pointer-to-bool* *mem-overwritten*) :undefined))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Values.

(defun of-type-p (val type) (val-of-type-p val type *types* *sigs*))

(assert! (of-type-p (u8 1) *u8*))
(assert! (not (of-type-p (u8 1) *i8*)))
(assert! (not (of-type-p (u8 1) (type-char))))
(assert! (of-type-p (val-unit) (type-tuple nil)))
(assert! (not (of-type-p (val-unit) (type-never))))
(assert! (of-type-p *s* (type-struct "S")))
(assert! (not (of-type-p *s* (type-struct "T"))))
(assert! (not (of-type-p *s* (type-enum "S"))))
(assert! (not (of-type-p (make-val-struct :name "S" :fields (list (u8 1)))
                         (type-struct "S"))))
(assert! (of-type-p *b* (type-enum "E")))
(assert! (not (of-type-p (make-val-variant :enum "E" :name "X" :fields nil)
                         (type-enum "E"))))
(assert! (of-type-p (val-array (list (u8 1) (u8 2))) *pair-of-u8*))
(assert! (not (of-type-p (val-array (list (u8 1))) *pair-of-u8*)))
(assert! (not (of-type-p (val-tuple (list (u8 1) (u8 2))) *pair-of-u8*)))

; Pointers: to an allocation, to an element, to some elements,
; and to a field of a variant that is not the active one.

(defun points-to-p (allocation path type)
  (pointer-of-type-p (pointer allocation path) type *types* *sigs*))

(defun at-elements (start length)
  (make-pointer-step-elements :start start :length length))

(assert! (points-to-p 0 nil (type-struct "S")))
(assert! (points-to-p 0 (list (at-element 1) (at-field 1)) *u8*))
(assert! (not (points-to-p 0 (list (at-element 2) (at-field 1)) *u8*)))
(assert! (points-to-p 0
                      (list (at-elements 1 1) (at-field 1))
                      (make-type-array :type *u8* :length 1)))
(assert! (points-to-p 0
                      (list (at-elements 2 0) (at-field 1))
                      (make-type-array :type *u8* :length 0)))
(assert! (not (points-to-p 0
                           (list (at-elements 1 2) (at-field 1))
                           *pair-of-u8*)))
(assert! (points-to-p 1
                      (list (in-variant "C" 0) (at-field 1))
                      (type-struct "S")))
(assert! (not (points-to-p 1
                           (list (in-variant "A" 0) (at-field 1))
                           (type-struct "S"))))
(assert! (not (points-to-p 4 nil (type-struct "S"))))

; No pointer points to a place of a type without values.
; The enumeration E has values, but not those of the variant D:
; a pointer to its first field, of type u8, has a type all the same.

(assert! (not (points-to-p 1
                           (list (in-variant "D" 1) (at-field 1))
                           (type-enum "Void"))))
(assert! (points-to-p 1 (list (in-variant "D" 0) (at-field 1)) *u8*))

; A value with a reference has the types with either mutability.

(assert! (of-type-p (val-pointer *pointer-to-array*) (shared *pair-of-u8*)))
(assert! (of-type-p (val-pointer *pointer-to-array*) (mutable *pair-of-u8*)))
(assert! (not (of-type-p (val-pointer *pointer-to-array*) (shared *u8*))))
(assert! (not (of-type-p (val-pointer *pointer-to-array*) *pair-of-u8*)))
(assert! (points-to-p 2 (list (at-field 1)) (shared (type-bool))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Reads and writes, on all paths of up to three steps among some,
; from each allocation and from one that was never made,
; in the three memories.
; Where the path has a type that has values,
; reading gives a value of the type or is undefined behavior,
; and writing a value of the type keeps the types of the memory
; or is undefined behavior.
; Where the path has no type, reading gives no value.

(defconst *steps*
  (list (at-field 0)
        (at-field 1)
        (at-field 2)
        (at-element 0)
        (at-element 2)
        (at-elements 0 2)
        (at-elements 1 1)
        (at-elements 1 2)
        (in-variant "B" 0)
        (in-variant "B" 1)
        (in-variant "C" 0)
        (in-variant "D" 1)
        (in-variant "X" 0)))

(defun paths-with-step (step paths)
  (if (endp paths)
      nil
    (cons (cons step (car paths))
          (paths-with-step step (cdr paths)))))

(defun paths-with-steps (steps paths)
  (if (endp steps)
      nil
    (append (paths-with-step (car steps) paths)
            (paths-with-steps (cdr steps) paths))))

(defconst *paths*
  (b* ((paths0 (list nil))
       (paths1 (paths-with-steps *steps* paths0))
       (paths2 (paths-with-steps *steps* paths1))
       (paths3 (paths-with-steps *steps* paths2)))
    (append paths0 paths1 paths2 paths3)))

(defconst *vals*
  (list (u8 9)
        (val-bool nil)
        (val-array (list (u8 7) (u8 8)))
        (val-array (list (u8 7)))
        (make-val-struct :name "S"
                         :fields (list (u8 5)
                                       (val-array (list (u8 6) (u8 7)))))
        (make-val-struct :name "T" :fields (list (val-bool t) *c*))
        (make-val-variant :enum "E" :name "A" :fields nil)
        *b*
        *c*
        (val-pointer *pointer-to-array*)
        (val-pointer *pointer-to-bool*)))

; The number of the values that are written and have the type,
; or nil if a write breaks the types of the memory.

(defun writes-ok (vals type pointer mem)
  (b* (((when (endp vals)) 0)
       (count (writes-ok (cdr vals) type pointer mem))
       ((unless count) nil)
       ((unless (of-type-p (car vals) type)) count)
       ((mv stop? mem) (memory-write pointer (car vals) mem)))
    (if stop?
        (and (stop-ends-run-p stop?) count)
      (and (memory-of-types-p mem *types* *sigs*)
           (1+ count)))))

; The number of the paths with a type and of the writes,
; or nil if something is wrong.

(defun accesses-ok (allocation paths mem)
  (b* (((when (endp paths)) (list 0 0))
       (counts (accesses-ok allocation (cdr paths) mem))
       ((unless counts) nil)
       (pointer (pointer allocation (car paths)))
       (type? (pointer-target-type pointer *types* *sigs*))
       ((mv stop? val) (memory-read pointer mem))
       ((unless type?) (and stop? counts))
       ((unless (if stop?
                    (stop-ends-run-p stop?)
                  (of-type-p val type?)))
        nil)
       ((unless (pointer-of-type-p pointer type? *types* *sigs*))
        (and stop? counts))
       (writes (writes-ok *vals* type? pointer mem))
       ((unless writes) nil))
    (list (1+ (first counts)) (+ writes (second counts)))))

(defun all-accesses-ok (allocations mem)
  (if (endp allocations)
      nil
    (cons (accesses-ok (car allocations) *paths* mem)
          (all-accesses-ok (cdr allocations) mem))))

(assert! (equal (all-accesses-ok '(0 1 2 3 4) *mem*)
                '((10 10) (8 7) (3 2) (9 9) (0 0))))
(assert! (equal (all-accesses-ok '(0 1 2 3 4) *mem-freed*)
                '((10 0) (8 7) (3 2) (9 9) (0 0))))
(assert! (equal (all-accesses-ok '(0 1 2 3 4) *mem-overwritten*)
                '((10 10) (8 5) (3 2) (9 9) (0 0))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places, whose dereferences are not done yet:
; with s, t, and r for the allocations 0, 1, and 2,
; these are s.b, (*r.0)[1], *r.1, s.x, and *s.b.

(defun place-is-p (allocation steps type)
  (place-of-type-p (make-deferred-place :start (pointer allocation nil)
                                        :steps steps)
                   type
                   *types*
                   *declarations*))

(defconst *named-b* (place-step-named-field "b"))
(defconst *named-x* (place-step-named-field "x"))
(defun part (step) (place-step-part step))

(assert! (place-is-p 0 (list *named-b*) *pair-of-u8*))
(assert! (place-is-p 2
                     (list (part (at-element 1))
                           (place-step-dereference)
                           (part (at-field 0)))
                     *u8*))
(assert! (place-is-p 2
                     (list (place-step-dereference) (part (at-field 1)))
                     (type-bool)))
(assert! (not (place-is-p 0 (list *named-x*) *u8*)))
(assert! (not (place-is-p 0
                          (list (place-step-dereference) *named-b*)
                          *pair-of-u8*)))
