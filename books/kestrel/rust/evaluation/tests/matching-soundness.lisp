; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../matching-soundness")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")
(include-book "../../types/elaborator")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the types of ways, of locals in scope,
; and of the locals and the candidates that matching makes.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The elaborated crate with a match on a parameter of a type.

(defun match-crate (type arms)
  (b* ((parsed (rust$::parse-utf-8-string
                (str::cat "struct S { a: u8, b: (u8, u8) }
                           enum E { A, B(u8, bool), C { z: S } }
                           fn f(p: " type ") { match p { " arms " } }
                           fn main() {}")
                (edition-2021)
                (version-1.87.0)
                "test"))
       ((unless (rust$::parsed-unitp parsed)) (mv :parse nil))
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) (mv erp nil)))
    (elaborate-crate crate (version-1.87.0) (edition-2021))))

; The arms of the first match in a tree.

(defun find-arms (x)
  (cond ((atom x) nil)
        ((and (consp (car x)) (rust$::match-arm-listp x)) x)
        (t (or (find-arms (car x)) (find-arms (cdr x))))))

; The arms of the match, the type of its scrutinee,
; and the environment of the crate.

(defun match-of-strings (type arms)
  (b* (((mv erp crate) (match-crate type arms))
       ((when erp) (mv erp nil nil nil))
       (env (crate-env crate (crate-signatures crate) nil))
       ((mv & sig) (env-function "f" env)))
    (mv nil
        (find-arms crate)
        (car (function-signature->parameters sig))
        env)))

(defconst *sigs*
  (b* (((mv & & & env) (match-of-strings "u8" "_ => {}")))
    (typing-env->sigs env)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A memory: 0 is a boolean, 1 a pair of numbers, 2 an array,
; 3 a pair of a reference to 1 and a boolean, and 4 a variant.

(defun u8 (n) (make-val-int :type (integer-type-u8) :value n))

(defconst *mem*
  (b* (((mv & mem) (memory-allocate (val-bool t) (memory-empty)))
       ((mv & mem) (memory-allocate (val-tuple (list (u8 7) (u8 8))) mem))
       ((mv & mem) (memory-allocate (val-array (list (u8 1) (u8 2) (u8 3)))
                                    mem))
       ((mv & mem) (memory-allocate (val-tuple
                                     (list (val-pointer (pointer 1 nil))
                                           (val-bool nil)))
                                    mem))
       ((mv & mem) (memory-allocate
                    (make-val-variant :enum "E"
                                      :name "B"
                                      :fields (list (u8 9) (val-bool t)))
                    mem)))
    mem))

(defconst *mem-dangling* (memory-free 1 *mem*))

(defconst *u8* (type-integer (integer-type-u8)))
(defconst *pair* (type-tuple (list *u8* *u8*)))
(defun shared (type) (make-type-reference :mut nil :type type))

(defconst *types*
  (list (type-bool)
        *pair*
        (make-type-array :type *u8* :length 3)
        (type-tuple (list (shared *pair*) (type-bool)))
        (type-enum "E")))

(assert! (memory-of-types-p *mem* *types* *sigs*))
(assert! (memory-of-types-p *mem-dangling* *types* *sigs*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Ways: all the locals, with their types, and no others.

(defun a-local (name type) (make-typed-local :name name :type type))

(defun a-binding (name ref allocation path)
  (make-pattern-binding :name name
                        :ref ref
                        :pointer (pointer allocation path)))

(defun at-field (index) (pointer-step-field index))

(defun way-ok-p (way locals)
  (pattern-way-of-types-p way locals *types* *sigs*))

(defconst *x* (a-binding "x" nil 1 (list (at-field 0))))
(defconst *y* (a-binding "y" t 1 (list (at-field 1))))
(defconst *x-and-y* (list (a-local "x" *u8*) (a-local "y" (shared *u8*))))

(assert! (way-ok-p (list *x* *y*) *x-and-y*))
(assert! (way-ok-p (list *y* *x*) *x-and-y*))
(assert! (not (way-ok-p (list *x*) *x-and-y*)))
(assert! (not (way-ok-p (list *x* *y*) (list (a-local "x" *u8*)))))
(assert! (not (way-ok-p (list *x* *y*)
                        (list (a-local "x" *u8*) (a-local "y" *u8*)))))
(assert! (not (way-ok-p (list *x* *y*)
                        (list (a-local "x" (type-bool))
                              (a-local "y" (shared *u8*))))))

; The mutability of a reference does not matter.

(assert! (way-ok-p (list *x* *y*)
                   (list (a-local "x" *u8*)
                         (a-local "y" (make-type-reference :mut t
                                                           :type *u8*)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The locals in scope: the innermost with a name counts.

(defun map-ok-p (map locals)
  (local-map-of-types-p map locals *types* *sigs*))

(defconst *map*
  (omap::update "b" (pointer 0 nil) (omap::update "p" (pointer 1 nil) nil)))

(defconst *outer* (list (a-local "b" (type-bool)) (a-local "p" *pair*)))

(assert! (map-ok-p *map* *outer*))
(assert! (map-ok-p *map* (append *outer* (list (a-local "b" *u8*)))))
(assert! (not (map-ok-p *map* (cons (a-local "b" *u8*) *outer*))))
(assert! (not (map-ok-p *map* (list (a-local "c" (type-bool))))))
(assert! (not (map-ok-p (omap::update "" (pointer 0 nil) nil) nil)))
(assert! (map-ok-p nil nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The first arm of a match on the value in an allocation:
; its ways, and the locals of the first of them.
; The result is the names that the first way binds, in its order,
; or :no-way, or the kind of the stop,
; or :wrong if something does not have its type.

(defun first-arm (allocation type arms mem)
  (b* (((mv erp arms type env) (match-of-strings type arms))
       ((when erp) erp)
       (pattern (rust$::match-arm->pattern (car arms)))
       (pointer (pointer allocation nil))
       ((unless (and (pattern-typing-p pattern type env)
                     (pointer-of-type-p pointer type *types* *sigs*)))
        :wrong-test)
       (locals (pattern-binding-types pattern type env))
       ((mv stop? ways) (pattern-ways pattern pointer mem env))
       ((unless (pattern-way-list-of-types-p ways locals *types* *sigs*))
        :wrong)
       ((when stop?) (stop-kind stop?))
       ((unless (pattern-way-exists-p ways)) :no-way)
       (way (pattern-ways-first ways))
       ((mv scope st) (eval-state-enter-scope (eval-state-initial)))
       (st (change-eval-state st :memory mem))
       ((mv stop? map st) (bindings-allocate way scope *map* st))
       ((when stop?) (stop-kind stop?))
       (types (bindings-alloc-types way locals *types*)))
    (if (and (eval-state-of-types-p st types *sigs*)
             (local-map-of-types-p map (append locals *outer*) types *sigs*))
        (pattern-binding-list-names way)
      :wrong)))

(assert! (equal (first-arm 1 "(u8, u8)" "(x, ref y) => {}" *mem*)
                '("x" "y")))

; The locals b and p hide those outside.

(assert! (equal (first-arm 1 "(u8, u8)" "(b, p) => {}" *mem*)
                '("b" "p")))

; After .., the last part comes first; the rest of an array is an array.

(assert! (equal (first-arm 2 "[u8; 3]" "[.., x, y] => {}" *mem*)
                '("y" "x")))
(assert! (equal (first-arm 2 "[u8; 3]" "[x, ref r @ ..] => {}" *mem*)
                '("x" "r")))
(assert! (equal (first-arm 2 "[u8; 3]" "[r @ .., _, _, _] => {}" *mem*)
                '("r")))

; Alternatives, literals, and ranges.

(assert! (equal (first-arm 1 "(u8, u8)" "(7, x) | (x, 7) => {}, _ => {}" *mem*)
                '("x")))
(assert! (equal (first-arm 1 "(u8, u8)" "(0..=6, x) => {}, _ => {}" *mem*)
                :no-way))

; Variants.

(assert! (equal (first-arm 4 "E" "E::B(n, true) => {}, _ => {}" *mem*)
                '("n")))
(assert! (equal (first-arm 4 "E" "E::C { z: S { a, .. } } => {}, _ => {}" *mem*)
                :no-way))

; References.  The default binding mode makes x a reference.
; Reading a dangling reference is undefined behavior,
; and a copy of it does not read it.

(assert! (equal (first-arm 3 "(&(u8, u8), bool)" "(&(x, _), c) => {}" *mem*)
                '("x" "c")))
(assert! (equal (first-arm 3 "(&(u8, u8), bool)" "((x, _), c) => {}" *mem*)
                '("x" "c")))
(assert! (equal (first-arm 3
                           "(&(u8, u8), bool)"
                           "((x, _), c) => {}"
                           *mem-dangling*)
                :undefined))
(assert! (equal (first-arm 3
                           "(&(u8, u8), bool)"
                           "(r, c) => {}"
                           *mem-dangling*)
                '("r" "c")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The candidates of a match: their number, and whether one has no guard.

(defun candidates-of (allocation type arms mem)
  (b* (((mv erp arms type env) (match-of-strings type arms))
       ((when erp) erp)
       ((mv & st) (eval-state-enter-scope (eval-state-initial)))
       (st (change-eval-state st :memory mem))
       (place (make-deferred-place :start (pointer allocation nil)
                                   :steps nil))
       ((mv stop? candidates) (match-candidates arms place st env))
       ((when stop?) (stop-kind stop?)))
    (if (match-candidate-list-of-types-p candidates arms type *types* env)
        (list (len candidates)
              (match-candidate-list-some-unguarded-p candidates))
      :wrong)))

(assert! (equal (candidates-of
                 1
                 "(u8, u8)"
                 "(x, _) | (_, x) if x == 8 => {}, _ => {}"
                 *mem*)
                '(3 t)))
(assert! (equal (candidates-of
                 1
                 "(u8, u8)"
                 "(x, _) | (_, x) if x == 8 => {}, (0, _) => {}, _ => {}"
                 *mem*)
                '(3 t)))
(assert! (equal (candidates-of 3
                               "(&(u8, u8), bool)"
                               "((0, _), _) => {}, _ => {}"
                               *mem-dangling*)
                :undefined))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The parameters of a function: the types of the allocations after them,
; two for the first parameter, which has one local, and three for the other,
; or the kind of the stop, or :wrong if something does not have its type.

(defconst *function-crate*
  (b* ((parsed (rust$::parse-utf-8-string
                "struct S { a: u8, b: (u8, u8) }
                 enum E { A, B(u8, bool), C { z: S } }
                 fn f(p: &(u8, u8), (x, &(y, _)): (bool, &(u8, u8))) {}
                 fn main() {}"
                (edition-2021)
                (version-1.87.0)
                "test"))
       ((mv & crate) (resolve-crate (rust$::parsed-unit->crate parsed))))
    crate))

(defun parameters-of (vals mem)
  (b* ((env (crate-env *function-crate*
                       (crate-signatures *function-crate*)
                       nil))
       ((mv & item) (item-list-function "f"
                                        (rust$::crate->items *function-crate*)))
       (params (rust$::function->parameters item))
       ((mv & sig) (env-function "f" env))
       (types (function-signature->parameters sig))
       ((mv okp new-env) (function-param-list-env params env))
       ((unless okp) :wrong-test)
       ((mv scope st) (eval-state-enter-scope (eval-state-initial)))
       (st (change-eval-state st :memory mem))
       (alloc-types
        (parameters-alloc-types params types vals scope nil st *types* env))
       ((mv stop? map st) (parameters-allocate params vals scope nil st env))
       ((when stop?) (stop-kind stop?)))
    (if (and (eval-state-of-types-p st alloc-types *sigs*)
             (local-map-of-types-p map
                                   (typing-env->locals new-env)
                                   alloc-types
                                   *sigs*))
        (nthcdr (len *types*) alloc-types)
      :wrong)))

(defconst *arguments*
  (b* ((reference (val-pointer (pointer 1 nil))))
    (list reference (val-tuple (list (val-bool t) reference)))))

(assert! (equal (parameters-of *arguments* *mem*)
                (list (shared *pair*)
                      (shared *pair*)
                      (type-tuple (list (type-bool) (shared *pair*)))
                      (type-bool)
                      *u8*)))
(assert! (equal (parameters-of *arguments* *mem-dangling*) :undefined))

; The fields of the crate are valid, since it is well typed.

(defruled signatures-fields-valid-p-of-function-crate
  (signatures-fields-valid-p (crate-signatures *function-crate*))
  :use (:instance signatures-fields-valid-p-when-crate-typing-p
                  (crate *function-crate*)
                  (typings (b* (((mv & typings) (check-crate *function-crate*)))
                             typings)))
  :disable signatures-fields-valid-p-when-crate-typing-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values for the check of exhaustiveness, through references.

(defun value-at (allocation type mem)
  (pointer-match-value (pointer allocation nil) type mem *sigs*))

(defun value-ok-p (allocation type mem)
  (b* ((v (value-at allocation type mem)))
    (and (value-of-type-p v type t *sigs*)
         (pointer-represents-p (pointer allocation nil) v mem))))

(assert! (equal (value-at 3 (nth 3 *types*) *mem*)
                (match-value-tuple
                 (list (match-value-reference
                        (match-value-tuple (list (match-value-integer 7)
                                                 (match-value-integer 8))))
                       (match-value-bool nil)))))

(assert! (value-ok-p 2 (nth 2 *types*) *mem*))
(assert! (value-ok-p 3 (nth 3 *types*) *mem*))
(assert! (value-ok-p 4 (nth 4 *types*) *mem*))

; A chain of references: 5 is a reference to 3.

(defconst *mem-chain*
  (b* (((mv & mem) (memory-allocate (val-pointer (pointer 3 nil)) *mem*)))
    mem))

(assert! (value-ok-p 5 (shared (nth 3 *types*)) *mem-chain*))
