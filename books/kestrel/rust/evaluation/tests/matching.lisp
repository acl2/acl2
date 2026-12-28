; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../matching")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of matching: the ways in which a pattern matches a value,
; and the matches that are undefined behavior or stuck.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The pattern of a let in a crate with some items.

(defun pattern-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string
                (str::cat "fn f() { let " string " = 0u8; }
                           struct S(u8, u8);
                           struct P { a: u8, b: u8 }
                           struct Q { a: (u8, u8), b: (u8, u8) }
                           struct U;
                           enum E { A, B(u8), C { a: u8, b: u8 } }
                           fn main() {}")
                (edition-2021)
                (version-1.87.0)
                "test"))
       ((unless (rust$::parsed-unitp parsed)) (mv nil nil))
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) (mv nil nil))
       (item (car (rust$::crate->items crate)))
       (block (rust$::block-expression-option-some->val
               (rust$::function->body item)))
       (stmt (car (rust$::block-expression->statements block))))
    (mv (rust$::let-statement->pattern stmt)
        (crate-env crate (crate-signatures crate) nil))))

; Values.

(defun u8 (n) (make-val-int :type (integer-type-u8) :value n))

(defun u8s (ns)
  (if (endp ns)
      nil
    (cons (u8 (car ns)) (u8s (cdr ns)))))

(defun pair (m n) (val-tuple (u8s (list m n))))

; A short form of values.

(mutual-recursion
 (defun short-val (val)
   (declare (xargs :measure (val-count val)))
   (val-case val
             :int val.value
             :tuple (short-val-list val.elements)
             :array (cons :array (short-val-list val.elements))
             :otherwise (val-fix val)))
 (defun short-val-list (vals)
   (declare (xargs :measure (val-list-count vals)))
   (if (endp vals)
       nil
     (cons (short-val (car vals)) (short-val-list (cdr vals))))))

; The bindings of a way: each has the name and the value there,
; after :ref if it is by reference.

(defun short-way (bindings mem)
  (b* (((when (endp bindings)) nil)
       ((pattern-binding binding) (car bindings))
       ((mv stop? val) (memory-read binding.pointer mem)))
    (list* binding.name
           (cond (stop? stop?)
                 (binding.ref (list :ref (short-val val)))
                 (t (short-val val)))
           (short-way (cdr bindings) mem))))

(defun short-ways (ways mem)
  (if (endp ways)
      nil
    (cons (short-way (car ways) mem)
          (short-ways (cdr ways) mem))))

; The value is in the allocation 1,
; and the allocation 0 has a pair to which it may point.

(defconst *mem*
  (b* (((mv & mem) (memory-allocate (pair 7 8) (memory-empty))))
    mem))

(defun ways-of (pattern val)
  (b* (((mv pattern env) (pattern-of-string pattern))
       ((unless pattern) :unparsed)
       ((mv allocation mem) (memory-allocate val *mem*))
       ((mv stop? ways)
        (pattern-no-top-alt-ways pattern (pointer allocation nil) mem env)))
    (if stop?
        (stop-kind stop?)
      (short-ways ways mem))))

(defmacro test-ways (pattern val ways)
  `(assert! (equal (ways-of ,pattern ,val) ,ways)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bindings.

(test-ways "x" (u8 1) '(("x" 1)))
(test-ways "ref x" (u8 1) '(("x" (:ref 1))))
(test-ways "_" (u8 1) '(()))
(test-ways "(x, y)" (pair 1 2) '(("x" 1 "y" 2)))
(test-ways "x @ (y, _)" (pair 1 2) '(("x" (1 2) "y" 1)))
(test-ways "(ref x, y)" (pair 1 2) '(("x" (:ref 1) "y" 2)))

; Literals and ranges.

(test-ways "1u8" (u8 1) '(()))
(test-ways "2u8" (u8 1) '())
(test-ways "257u8" (u8 1) '(()))
(test-ways "-1i8" (make-val-int :type (integer-type-i8) :value -1) '(()))
(test-ways "true" (val-bool t) '(()))
(test-ways "true" (val-bool nil) '())
(test-ways "'a'" (val-char 97) '(()))
(test-ways "'a'" (val-char 98) '())
(test-ways "1u8..=3u8" (u8 3) '(()))
(test-ways "1u8..3u8" (u8 3) '())
(test-ways "1u8..3u8" (u8 1) '(()))
(test-ways "3u8.." (u8 3) '(()))
(test-ways "3u8.." (u8 2) '())
(test-ways "..=3u8" (u8 3) '(()))
(test-ways "..3u8" (u8 3) '())
(test-ways "'a'..='z'" (val-char 98) '(()))

; Structs and variants.

(defconst *s* (make-val-struct :name "S" :fields (u8s '(1 2))))
(defconst *p* (make-val-struct :name "P" :fields (u8s '(1 2))))
(defconst *u* (make-val-struct :name "U" :fields nil))
(defconst *a* (make-val-variant :enum "E" :name "A" :fields nil))
(defconst *b* (make-val-variant :enum "E" :name "B" :fields (u8s '(1))))
(defconst *c* (make-val-variant :enum "E" :name "C" :fields (u8s '(1 2))))

(test-ways "S(x, y)" *s* '(("x" 1 "y" 2)))
(test-ways "S(.., y)" *s* '(("y" 2)))
(test-ways "S { 1: x, .. }" *s* '(("x" 2)))
(test-ways "P { b, a: x }" *p* '(("b" 2 "x" 1)))
(test-ways "P { ref a, .. }" *p* '(("a" (:ref 1))))
(test-ways "P { .. }" *p* '(()))
(test-ways "U" *u* '(()))
(test-ways "E::A" *a* '(()))
(test-ways "E::A" *b* '())
(test-ways "E::B(x)" *b* '(("x" 1)))
(test-ways "E::B(x)" *a* '())
(test-ways "E::B(2u8)" *b* '())
(test-ways "E::C { b, .. }" *c* '(("b" 2)))

; Items of tuples and of arrays, with the rest.

(test-ways "(.., y)" (pair 1 2) '(("y" 2)))
(test-ways "(x, ..)" (pair 1 2) '(("x" 1)))
(test-ways "(x, .., y)" (pair 1 2) '(("x" 1 "y" 2)))
(test-ways "(..)" (pair 1 2) '(()))
(test-ways "[a, r @ .., b]"
           (val-array (u8s '(1 2 3 4)))
           '(("a" 1 "r" (:array 2 3) "b" 4)))
(test-ways "[a, ref r @ ..]"
           (val-array (u8s '(1 2 3)))
           '(("a" 1 "r" (:ref (:array 2 3)))))
(test-ways "[_, r @ .., _]" (val-array (u8s '(1 2))) '(("r" (:array))))
(test-ways "[.., y]" (val-array (u8s '(1 2 3))) '(("y" 3)))
(test-ways "[1u8, ..]" (val-array (u8s '(1 2 3))) '(()))
(test-ways "[2u8, ..]" (val-array (u8s '(1 2 3))) '())

; References.

(defconst *ref* (val-pointer (pointer 0 nil)))

(test-ways "&(x, _)" *ref* '(("x" 7)))
(test-ways "&(_, ref x)" *ref* '(("x" (:ref 8))))
(test-ways "&(1u8, _)" *ref* '())

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Several ways, in the order in which rustc 1.87.0 and 1.100.0
; evaluate a guard for them.

(defconst *pairs* (val-tuple (list (pair 1 2) (pair 3 4))))

(test-ways "((x, _) | (_, x), (y, _) | (_, y))"
           *pairs*
           '(("x" 1 "y" 3) ("x" 1 "y" 4) ("x" 2 "y" 3) ("x" 2 "y" 4)))
(test-ways "[(x, _) | (_, x), (y, _) | (_, y)]"
           (val-array (list (pair 1 2) (pair 3 4)))
           '(("x" 1 "y" 3) ("x" 1 "y" 4) ("x" 2 "y" 3) ("x" 2 "y" 4)))
(test-ways "&((x, _) | (_, x))" *ref* '(("x" 7) ("x" 8)))
(test-ways "(((x, _) | (_, x), _) | (_, (x, _) | (_, x)))"
           *pairs*
           '(("x" 1) ("x" 2) ("x" 3) ("x" 4)))
(test-ways "w @ ((x, _) | (_, x), _)"
           *pairs*
           '(("w" ((1 2) (3 4)) "x" 1) ("w" ((1 2) (3 4)) "x" 2)))
(test-ways "((x, _) | (_, x), (3u8, y) | (y, 5u8))"
           *pairs*
           '(("x" 1 "y" 4) ("x" 2 "y" 4)))

; The order of the fields is that of the pattern.

(defconst *q*
  (make-val-struct :name "Q" :fields (list (pair 1 2) (pair 3 4))))

(test-ways "Q { b: ((x, _) | (_, x)), a: ((y, _) | (_, y)) }"
           *q*
           '(("x" 3 "y" 1) ("x" 3 "y" 2) ("x" 4 "y" 1) ("x" 4 "y" 2)))

; The patterns after the .. in a slice pattern, but not in a tuple pattern,
; are taken from the last to the first.

(defconst *triple* (list (pair 1 2) (pair 3 4) (pair 5 6)))

(test-ways "[.., (x, _) | (_, x), (y, _) | (_, y)]"
           (val-array *triple*)
           '(("y" 5 "x" 3) ("y" 5 "x" 4) ("y" 6 "x" 3) ("y" 6 "x" 4)))
(test-ways "[(x, _) | (_, x), .., (y, _) | (_, y)]"
           (val-array *triple*)
           '(("x" 1 "y" 5) ("x" 1 "y" 6) ("x" 2 "y" 5) ("x" 2 "y" 6)))
(test-ways "[(x, _) | (_, x), (y, _) | (_, y), ..]"
           (val-array *triple*)
           '(("x" 1 "y" 3) ("x" 1 "y" 4) ("x" 2 "y" 3) ("x" 2 "y" 4)))
(test-ways "(.., (x, _) | (_, x), (y, _) | (_, y))"
           (val-tuple *triple*)
           '(("x" 3 "y" 5) ("x" 3 "y" 6) ("x" 4 "y" 5) ("x" 4 "y" 6)))

; Alternatives without bindings, and equal ones, are ways of their own.

(test-ways "(1u8 | _, 2u8 | _)" (pair 1 2) '(() () () ()))
(test-ways "(1u8 | 1u8 | 2u8 | 0u8..=5u8)" (u8 1) '(() () ()))
(test-ways "(_ | _ | _)" (u8 1) '(() () ()))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Undefined behavior: a pointer to an allocation that has been freed.
; A pattern that does not read there has a way.

(defun dangling-ways-of (pattern)
  (b* (((mv pattern env) (pattern-of-string pattern))
       ((unless pattern) :unparsed)
       ((mv allocation mem) (memory-allocate *ref* *mem*))
       (mem (memory-free 0 mem))
       ((mv stop? ways)
        (pattern-no-top-alt-ways pattern (pointer allocation nil) mem env)))
    (if stop?
        (stop-kind stop?)
      (len ways))))

(assert! (equal (dangling-ways-of "&(x, _)") :undefined))
(assert! (equal (dangling-ways-of "&_") 1))
(assert! (equal (dangling-ways-of "&ref x") 1))
(assert! (equal (dangling-ways-of "_") 1))

; Any match value stands for what is in a freed allocation:
; matching a pair of a reference to it and true
; agrees with matching each match value for the pair,
; for the patterns that do not read there.
; The results are whether the match value stands for the pair,
; the number of the ways or the kind of the stop,
; and whether the pattern matches the match value.

(defun dangling-pair-test (pattern referent)
  (b* (((mv pattern env) (pattern-of-string pattern))
       ((unless pattern) :unparsed)
       ((mv allocation mem)
        (memory-allocate (val-tuple (list *ref* (val-bool t))) *mem*))
       (mem (memory-free 0 mem))
       (pointer (pointer allocation nil))
       (v (match-value-tuple (list (match-value-reference referent)
                                   (match-value-bool t))))
       ((mv stop? ways) (pattern-no-top-alt-ways pattern pointer mem env)))
    (list (pointer-represents-p pointer v mem)
          (if stop? (stop-kind stop?) (len ways))
          (pattern-no-top-alt-matches-p pattern v env))))

(assert! (equal (dangling-pair-test "(_, true)" (match-value-integer 5))
                '(t 1 t)))
(assert! (equal (dangling-pair-test "(&_, true)" (match-value-bool nil))
                '(t 1 t)))
(assert! (equal (dangling-pair-test "(_, false)" (match-value-integer 5))
                '(t 0 nil)))
(assert! (equal (dangling-pair-test "(&5u8, true)" (match-value-integer 5))
                '(t :undefined t)))

; Stuck: a pattern of another type than the value.

(test-ways "1u8" (val-bool t) :stuck)
(test-ways "1u8" (make-val-int :type (integer-type-i8) :value 1) :stuck)
(test-ways "false..=true" (val-bool t) :stuck)
(test-ways "(x, y)" (u8 1) :stuck)
(test-ways "(x, y, z)" (pair 1 2) :stuck)
(test-ways "(x,)" (pair 1 2) :stuck)
(test-ways "[x]" (pair 1 2) :stuck)
(test-ways "&x" (u8 1) :stuck)
(test-ways "S(x, y)" *p* :stuck)
(test-ways "E::A" *u* :stuck)
