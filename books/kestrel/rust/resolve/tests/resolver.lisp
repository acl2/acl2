; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../resolver")
(include-book "../../syntax/parser-entry-points")

; Tests of the resolver and of the judgment of name resolution.
; A test of a crate that resolves gives the resolved crate as Rust:
; the crate that the resolver returns is that crate,
; without node information,
; and the judgment relates the crate to it.
; A test of a crate that does not resolve gives
; the keyword and the description of the resolver's error.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun crate-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test")))
    (if (rust$::parsed-unitp parsed)
        (rust$::parsed-unit->crate parsed)
      :parse-error)))

(defun resolves-to-p (string resolved-string)
  (b* ((crate (crate-of-string string))
       (expected (crate-of-string resolved-string))
       ((when (or (eq crate :parse-error) (eq expected :parse-error))) nil)
       ((mv erp new) (resolve-crate crate)))
    (and (not erp)
         (equal (rust$::crate-erase-info new)
                (rust$::crate-erase-info expected))
         (crate-resolution-p crate new))))

(defun resolution-error (string)
  (b* ((crate (crate-of-string string))
       ((when (eq crate :parse-error)) :parse-error)
       ((mv erp &) (resolve-crate crate)))
    (and erp (list (first erp) (third erp)))))

(defmacro test-resolves-to (string resolved-string)
  `(assert-event (resolves-to-p ,string ,resolved-string)))

(defmacro test-resolution-error (string expected)
  `(assert-event (equal (resolution-error ,string) ',expected)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that resolve.

; References to items in types, expressions, and patterns;
; a unit struct as an identifier pattern;
; the shorthand of a field that names a local;
; a local that shadows a function.

(test-resolves-to
 "struct P { x: i32, y: E }
  enum E { A, B(u8), C { z: char } }
  struct U;
  struct T(u8);
  fn f(p: &P, e: E) -> i32 {
    match e { E::A => p.x, E::B(n) => n as i32, E::C { z } => z as i32 }
  }
  fn main() {
    let u = U; let U = u; let t = T(1); let T(a) = t;
    let p = P { x: 1, y: E::A }; let P { x, y } = p;
    f(&P { x, y: E::B(2) }, y); let f = 1; f; crate::main();
  }"
 "struct P { x: i32, y: crate::E }
  enum E { A, B(u8), C { z: char } }
  struct U;
  struct T(u8);
  fn f(p: &crate::P, e: crate::E) -> i32 {
    match e {
      crate::E::A => p.x,
      crate::E::B(n) => n as i32,
      crate::E::C { z } => z as i32
    }
  }
  fn main() {
    let u = crate::U; let crate::U = u; let t = crate::T(1);
    let crate::T(a) = t;
    let p = crate::P { x: 1, y: crate::E::A }; let crate::P { x, y } = p;
    crate::f(&crate::P { x, y: crate::E::B(2) }, y);
    let f = 1; f; crate::main();
  }")

; A struct can have the name of a primitive type, which it shadows.

(test-resolves-to
 "struct i32; fn main() { let x: i32 = i32; let y: u8 = 1; }"
 "struct i32;
  fn main() { let x: crate::i32 = crate::i32; let y: u8 = 1; }")

; The shorthand of a field that names a unit struct.

(test-resolves-to
 "struct U; struct S { U: U } fn main() { let s = S { U }; let S { U } = s; }"
 "struct U; struct S { U: crate::U }
  fn main() {
    let s = crate::S { U: crate::U }; let crate::S { U: crate::U } = s;
  }")

; The scopes of locals: a let, the pattern of an if let, a match arm;
; an inner binding shadows an outer one.

(test-resolves-to
 "fn main() {
    let x = 1;
    if let y = x { y; } else { x; }
    match x { z if z > 0 => z, _ => x };
    let x = x + 1;
    let v = { let w = x; w };
  }"
 "fn main() {
    let x = 1;
    if let y = x { y; } else { x; }
    match x { z if z > 0 => z, _ => x };
    let x = x + 1;
    let v = { let w = x; w };
  }")

; Labels, break, and continue.

(test-resolves-to
 "fn main() {
    'a: loop { 'b: loop { break 'a; } }
    let v = 'c: { break 'c 1; };
    'd: while true { 'e: { continue 'd; } }
    loop { while let x = 1 { break; } break; }
  }"
 "fn main() {
    'a: loop { 'b: loop { break 'a; } }
    let v = 'c: { break 'c 1; };
    'd: while true { 'e: { continue 'd; } }
    loop { while let x = 1 { break; } break; }
  }")

; A function and a struct with named fields with the same name.

(test-resolves-to
 "struct S {} fn S() {} fn main() { S(); let s = S {}; }"
 "struct S {} fn S() {} fn main() { crate::S(); let s = crate::S {}; }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that rustc rejects, with the codes of rustc's errors.

; E0425, E0412, E0433.

(test-resolution-error "fn main() { x; }"
                       (:invalid "a value that is not in scope"))

(test-resolution-error "fn main() { let a: T = 1; }"
                       (:invalid "a type that is not in scope"))

(test-resolution-error "fn main() { E::V; }"
                       (:invalid "an enumeration that is not in scope"))

(test-resolution-error "fn main() { if let x = 1 {} x; }"
                       (:invalid "a value that is not in scope"))

; E0428.

(test-resolution-error "struct S; fn S() {} fn main() {}"
                       (:invalid "a name that the items define twice"))

(test-resolution-error "enum E { A, A } fn main() {}"
                       (:invalid "a name that the items define twice"))

; E0423, E0574, E0422.

(test-resolution-error "struct S { x: u8 } fn main() { S; }"
                       (:invalid "a struct or an enumeration as a value"))

(test-resolution-error "enum E { A } fn main() { let e = E {}; }"
                       (:invalid "an enumeration as a struct"))

(test-resolution-error "fn main() { let s = S {}; }"
                       (:invalid "a struct that is not in scope"))

; E0530.

(test-resolution-error
 "struct S(u8); fn main() { let S = 1; }"
 (:invalid "a binding with the name of a struct with positional fields"))

(test-resolution-error "struct U; fn main() { let ref U = U; }"
                       (:invalid "a binding with the name of a unit struct"))

(test-resolution-error
 "fn main() { let Some = 1; }"
 (:invalid "a binding with the name of a variant of the prelude"))

; E0532.

(test-resolution-error
 "enum E { A(u8) } fn main() { let E::A = E::A(1); }"
 (:invalid "a path that is not a variant without fields"))

(test-resolution-error
 "struct U; fn main() { let U(x) = U; }"
 (:invalid "a path that is not a struct with positional fields"))

; E0416, E0415, E0408, E0409.

(test-resolution-error "fn main() { let (a, a) = (1, 2); }"
                       (:invalid "a pattern with invalid bindings"))

(test-resolution-error "fn f(a: u8, a: u8) {} fn main() {}"
                       (:invalid "parameters with invalid bindings"))

(test-resolution-error "fn main() { match 1 { 1 | x => {} } }"
                       (:invalid "a pattern with invalid bindings"))

(test-resolution-error
 "fn main() { match (1, 1) { (x, 1) | (1, ref x) => {} _ => {} } }"
 (:invalid "a pattern with invalid bindings"))

; E0268, E0695, E0696, E0571, E0590, E0426.

(test-resolution-error "fn main() { break; }"
                       (:invalid "break or continue outside a loop"))

(test-resolution-error
 "fn main() { loop { 'a: { break; } } }"
 (:invalid "break or continue without a label in a labeled block"))

(test-resolution-error "fn main() { 'a: { continue 'a; } }"
                       (:invalid "continue with the label of a block"))

(test-resolution-error "fn main() { while true { break 1; } }"
                       (:invalid "break with a value from a while"))

(test-resolution-error
 "fn main() { while break {} }"
 (:invalid "break or continue without a label in a while condition"))

(test-resolution-error "fn main() { loop { break 'a; } }"
                       (:invalid "a label that is not in scope"))

; E0449.

(test-resolution-error "enum E { pub A } fn main() {}"
                       (:invalid "a visibility on a variant"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates whose names are beyond R0 (see crate-names-beyond-r0-p).
; rustc accepts them, but the one with a function as the value of a field,
; which no type of a field of R0 can hold (E0308).
; The names of a crate are beyond R0 exactly when the resolver resolves it
; with the rules for the names beyond R0 and not without them
; (crate-names-beyond-r0-p-alt-def in resolver-correctness.lisp).

(defun names-beyond-r0-p (string)
  (b* ((crate (crate-of-string string))
       ((unless (rust$::cratep crate)) nil)
       ((mv erp-beyond &) (resolve-crate-mode crate t))
       ((mv erp &) (resolve-crate-mode crate nil)))
    (and (not erp-beyond) erp t)))

(defmacro test-names-beyond-r0 (string expected)
  `(progn (test-resolution-error ,string ,expected)
          (assert-event (names-beyond-r0-p ,string))))

; Names of the standard library.

(test-names-beyond-r0
 "fn main() { let x = Some(1); }"
 (:outside-r0 "a value of the standard library's prelude"))

(test-names-beyond-r0
 "fn main() { let a = i32::MAX; }"
 (:outside-r0 "a path into the standard library"))

(test-names-beyond-r0
 "enum E { A } fn main() { let x = E::from(E::A); }"
 (:outside-r0 "a function of the standard library"))

; None is a path pattern, which binds nothing.

(test-names-beyond-r0
 "fn main() { let x = Some(1u8); match x { None | Some(0u8) => {} _ => {} } }"
 (:outside-r0 "a value of the standard library's prelude"))

; Primitive types other than those of R0.

(test-names-beyond-r0
 "fn f(x: f64) {} fn main() {}"
 (:outside-r0 "a type other than an integer type, bool, and char"))

; A function, a struct with positional fields,
; and a variant with positional fields, used as values and not called.

(test-names-beyond-r0
 "fn g() {} fn main() { g; }"
 (:outside-r0 "a function used as a value"))

(test-names-beyond-r0
 "struct T(u8); fn main() { let f = T; }"
 (:outside-r0 "a function used as a value"))

(test-names-beyond-r0
 "enum E { A(u8) } fn main() { let f = E::A; }"
 (:outside-r0 "a function used as a value"))

(test-names-beyond-r0
 "fn g() {} struct S { g: u8 } fn main() { let s = S { g }; }"
 (:outside-r0 "a function used as a value"))

; Assignments to a unit struct and to a variant without fields,
; which are destructuring assignments.

(test-names-beyond-r0
 "struct U; fn main() { (U) = U; }"
 (:outside-r0 "a destructuring assignment"))

(test-names-beyond-r0
 "enum E { A } fn main() { E::A = E::A; }"
 (:outside-r0 "a destructuring assignment"))

; A crate with a name beyond R0 and a name that resolves to nothing
; is invalid: it does not resolve even with the rules beyond R0.

(test-resolution-error
 "fn main() { let x = Some(1); y; }"
 (:invalid "a value that is not in scope"))

(assert-event
 (not (names-beyond-r0-p "fn main() { let x = Some(1); y; }")))
