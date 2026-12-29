; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../type-checker")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

; Tests of the type checker and of the judgment of typing.
; Each test parses an elaborated crate and resolves its names,
; except those of the names and jumps that resolution rejects.
; A test of a crate that type-checks asserts that
; the judgment relates the crate to the typings
; that the type checker returns.
; A test of a crate that does not type-check gives
; the keyword and the description of the type checker's error,
; or of the resolver's, for a crate that does not resolve.
; rustc 1.87.0 and 1.100.0, in the editions 2021 and 2024,
; accept the crates that type-check and those outside R0 here,
; and reject the others, with three exceptions, noted where they are:
; rustc rejects a crate that type-checks, whose let has a ref binding,
; and one with a local that only one of two alternatives binds with ref,
; and accepts a crate that is not elaborated.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun resolved-crate-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error)
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed))))
    (if erp (list (first erp) (third erp)) crate)))

(defun typed-p (string)
  (b* ((crate (resolved-crate-of-string string))
       ((unless (rust$::cratep crate)) nil)
       ((mv erp typings) (check-crate crate)))
    (and (not erp)
         (crate-typing-p crate typings))))

(defun typing-error (string)
  (b* ((crate (resolved-crate-of-string string))
       ((unless (rust$::cratep crate)) crate)
       ((mv erp &) (check-crate crate)))
    (and erp (list (first erp) (third erp)))))

(defmacro test-typed (string)
  `(assert-event (typed-p ,string)))

(defmacro test-typing-error (string expected)
  `(assert-event (equal (typing-error ,string) ',expected)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that type-check.

; Literals, operators, and casts;
; a shift whose operands have different integer types.

(test-typed
 "fn f() -> u32 {
    let x: u8 = 1u8 + 2u8 * 3u8;
    let y: bool = x < 7u8 && !false || x == 7u8;
    let z: i64 = -(x as i64) >> 1u32;
    let c: char = 'a';
    let n: u32 = c as u32 + (y as u32) + (65u8 as char as u32);
    n + (z as u32)
  }
  fn main() {}")

; References: a compound assignment through a mutable reference;
; the coercion of a mutable reference to a shared one;
; the dereferences that coerce &&&i32 to &i32.

(test-typed
 "fn f(a: &i32, b: &mut i32) -> i32 {
    *b += *a;
    let c: &i32 = b;
    let d: &&i32 = &c;
    let e: &i32 = &&&5i32;
    **d + *e
  }
  fn main() {}")

; Structs, tuple structs, unit structs, and enumerations;
; a struct expression with a base;
; a match on an enumeration.

(test-typed
 "struct P { x: i32, y: i32 }
  struct T(u8, bool);
  struct U;
  enum E { A, B(u8), C { z: char } }
  fn f(p: &P, t: T, e: E) -> i32 {
    let q: P = P { x: p.y, ..P { x: 1i32, y: 2i32 } };
    let u: U = U;
    let v: T = T { 0: 1u8, 1: true };
    let n: u8 = match e { E::A => t.0, E::B(m) => m, E::C { z } => z as u8 };
    q.x + p.x + (n as i32)
  }
  fn main() {}")

; Arrays and tuples: a repeat, an empty array with an expected type,
; indexing through references, and tuple indexing.

(test-typed
 "fn f(a: [u8; 3], r: &&[u8; 3]) -> u8 {
    let b: [u8; 4] = [0u8; 4];
    let t: (u8, (bool, char)) = (a[0usize], (true, 'x'));
    let e: [bool; 0] = [];
    if (t.1).0 { b[1usize] + r[2usize] } else { t.0 }
  }
  fn main() {}")

; Loops: while, a loop with a break value, a labeled loop,
; a labeled block, and a return.

(test-typed
 "fn f(n: u32) -> u32 {
    let mut i: u32 = 0u32;
    let mut s: u32 = 0u32;
    while i < n { s += i; i += 1u32; }
    let v: u32 = loop { if s > 10u32 { break s; } s += 1u32; };
    let w: u32 = 'outer: loop { loop { break 'outer 5u32; } };
    let x: u32 = 'b: { if v > w { break 'b v; } w };
    if x == 0u32 { return 0u32; }
    x
  }
  fn main() {}")

; Divergence: a body that does not return,
; branches and an initializer of type !,
; a branch of type ! coerced to the type of the other one.

(test-typed
 "fn f() -> u8 { loop {} }
  fn g(c: bool) -> u8 { if c { return 1u8; } else { return 2u8; } }
  fn h() -> u8 { let x: u8 = return 3u8; }
  fn k(c: bool) -> u8 { let x: u8 = if c { 1u8 } else { loop {} }; x }
  fn m(c: bool) -> u8 {
    let x: u8 = match c { true => 1u8, false => return 0u8 };
    x
  }
  fn n() -> ! { loop {} }
  fn main() {}")

; Places of type !, here *r (see place-reads):
; a place that is read coerces to any type,
; and a block without a tail that reads it has any type;
; a place that is not read does not make its block diverge.

(test-typed
 "fn main() {
    match &(return) {
      r => {
        let a: u8 = *r;
        let b: u8 = { *r; };
        let c: u8 = { let d: u8 = *r; };
        let e: u8 = { match *r { g => {} }; };
        let h: u8 = { &{ *r }; };
        let i: () = { &*r; };
        match *r { _ => {} }
      }
    }
  }")

; Patterns: a reference pattern with a ref binding and a rest,
; tuple struct, tuple, and slice patterns,
; reference patterns in the arms of a match on a reference,
; range and or-patterns, and an if let.

(test-typed
 "struct P { x: u8, y: u8 }
  struct Q(u8, char);
  enum E { A, B(u8, u8), C { z: char } }
  fn f(p: &P, q: Q, e: &E, t: (u8, bool, char), a: [u8; 3], c: char) -> u8 {
    let &P { x: ref px, .. }: &P = p;
    let Q(n, _): Q = q;
    let (m, _, ..): (u8, bool, char) = t;
    let [first, .., last]: [u8; 3] = a;
    let r: u8 = match e {
      &E::A => 0u8,
      &E::B(ref i, _) => *i,
      &E::C { .. } => 1u8
    };
    let s: u8 = match c { 'a'..='z' => 2u8, 'A' | 'B' => 3u8, _ => 4u8 };
    if let 1u8..=9u8 = m { *px } else { n + first + last + r + s }
  }
  fn main() {}")

; Blocks and shadowing; calls, with a path from crate;
; a match arm with a guard; a while let.

(test-typed
 "fn g(a: u8, b: &mut u8) -> bool { *b = a; a > 3u8 }
  fn f(x: u8) -> u8 {
    let x: u16 = x as u16;
    let y: u16 = { let x: u16 = x + 1u16; x * 2u16 };
    let mut n: u8 = 0u8;
    let r: bool = g(5u8, &mut n) && crate::g(1u8, &mut n);
    let z: u8 = match n { k if r => k, _ => 0u8 };
    while let 0u8 = n { n = 1u8; }
    (y + x) as u8 + z
  }
  fn main() {}")

; An expression with a block that ends a block without a semicolon
; is the tail of the block (see block-tail).

(test-typed
 "fn f(c: bool) -> u8 { if c { 1u8 } else { 2u8 } }
  fn g(x: u8) -> u8 { let y: u8 = x; match y { 0u8 => 1u8, _ => y } }
  fn h() -> u8 { { 1u8 } }
  fn k() -> u8 { loop { break 1u8; } }
  fn m(c: bool) -> u8 { 'a: { if c { break 'a 1u8; } 2u8 } }
  fn main() {}")

; A library needs no main function.

(test-typed
 "#![crate_type = \"lib\"]
  fn f() {}")

; Tuple indices that are the decimal numerals of indices name fields;
; the length of an array [e; n] is that of the type [T; n],
; modulo 2^64.

(test-typed
 "struct S(u8, u16);
  fn main() {
    let s: S = S { 0: 1u8, 1: 2u16 };
    let S { 0: a, 1: b }: S = s;
    let c: u16 = s.1;
    let z: [u8; 0] = [0u8; 18446744073709551616];
  }")

; A let whose pattern has a ref binding,
; with an initializer that is coerced to the type of the let,
; which rustc rejects (E0308; see expression-typing).
; It is the elaboration of let (a, b): &(u8, u8) = &mut (1, 2);,
; which rustc accepts.

(test-typed
 "fn main() { let &(ref a, ref b): &(u8, u8) = &mut (1u8, 2u8); }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates whose operations are beyond R0
; (see crate-operations-beyond-r0-p).
; The operations of a crate are beyond R0
; exactly when the type checker checks it
; with the rules for the operations beyond R0 and not without them
; (crate-operations-beyond-r0-p-alt-def
; in type-checker-correctness.lisp).

(defun operations-beyond-r0-p (string)
  (b* ((crate (resolved-crate-of-string string))
       ((unless (rust$::cratep crate)) nil)
       ((mv erp-beyond &) (check-crate-mode crate t))
       ((mv erp &) (check-crate-mode crate nil)))
    (and (not erp-beyond) erp t)))

(defmacro test-operations-beyond-r0 (string expected)
  `(progn (test-typing-error ,string ,expected)
          (assert-event (operations-beyond-r0-p ,string))))

(test-operations-beyond-r0
 "fn main() { let b: bool = (1u8, 2u8) == (1u8, 2u8); }"
 (:outside-r0 "a comparison that the standard library defines"))

(test-operations-beyond-r0
 "fn main() { let b: bool = &1u8 == &mut 1u8; }"
 (:outside-r0 "a comparison that the standard library defines"))

(test-operations-beyond-r0
 "fn main() { let b: bool = 1u8 == return; }"
 (:outside-r0 "a comparison that the standard library defines"))

(test-operations-beyond-r0
 "fn main() { let x: u8 = &1u8 + 2u8; }"
 (:outside-r0 "an operation that the standard library defines"))

(test-operations-beyond-r0
 "fn main() { let mut x: u8 = 1u8; x += &1u8; }"
 (:outside-r0 "an operation that the standard library defines"))

(test-operations-beyond-r0
 "fn main() { let b: bool = !&true; }"
 (:outside-r0 "a negation that the standard library defines"))

(test-operations-beyond-r0
 "enum E { A } fn main() { let x: u8 = E::A as u8; }"
 (:outside-r0 "a cast of an enumeration"))

(test-operations-beyond-r0
 "enum G { A(), B {} } fn main() { let x: u8 = G::A() as u8; }"
 (:outside-r0 "a cast of an enumeration"))

; Names beyond R0, which the resolver reports.

(test-typing-error
 "fn g() {} fn main() { g; }"
 (:outside-r0 "a function used as a value"))

(test-typing-error
 "enum E { A { c: f64 } } fn main() {}"
 (:outside-r0 "a type other than an integer type, bool, and char"))

(test-typing-error
 "struct U; fn main() { (U) = U; }"
 (:outside-r0 "a destructuring assignment"))

; An empty array without an expected array type.

(test-typing-error
 "struct S(u8); fn main() { S([][0usize]); }"
 (:outside-r0 "an empty array without an expected array type"))

; Operations that rustc rejects even with the standard library:
; a compound assignment to a reference,
; and casts of enumerations to char and of enumerations with fields.

(test-typing-error
 "fn main() { let mut r: &u8 = &1u8; r += 1u8; }"
 (:invalid "an operation on operands of these types"))

(test-typing-error
 "enum E { A } fn main() { let c: char = E::A as char; }"
 (:invalid "a cast between these types"))

(test-typing-error
 "enum E { A(u8), B } fn main() { let x: u8 = E::B as u8; }"
 (:invalid "a cast between these types"))

; A crate with an operation beyond R0 and an invalid one is invalid:
; it has no typings even with the rules beyond R0.

(test-typing-error
 "fn main() { let b: bool = (1u8,) == (1u8,); let x: u8 = 1u8 + 'a'; }"
 (:invalid "an operation on operands of these types"))

(assert-event
 (not (operations-beyond-r0-p
       "fn main() { let b: bool = (1u8,) == (1u8,); let x: u8 = 1u8 + 'a'; }")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that do not type-check.

; A crate that is not elaborated: rustc infers the type of the literal.

(test-typing-error
 "fn main() { let x: u8 = 1; }"
 (:invalid "an integer literal without the suffix of a type"))

; Operators and casts.

(test-typing-error
 "fn main() { let x: u8 = 1u8 + 1u16; }"
 (:invalid "an operation on operands of these types"))

(test-typing-error
 "fn main() { 1u8 < 'a'; }"
 (:invalid "a comparison of operands of these types"))

(test-typing-error
 "fn main() { let b: bool = true && 1u8; }"
 (:invalid "a lazy operand that is not a bool"))

(test-typing-error
 "fn main() { let c: char = -'a'; }"
 (:invalid "a negation of an operand of this type"))

(test-typing-error
 "fn main() { let x: i8 = -&mut 1i8; }"
 (:invalid "a negation of an operand of this type"))

(test-typing-error
 "fn main() { let x: u8 = *1u8; }"
 (:invalid "a dereference of a value that is not a reference"))

(test-typing-error
 "fn main() { let x: u8 = 1u8 as bool as u8; }"
 (:invalid "a cast between these types"))

; Coercions, branches, and breaks.

(test-typing-error
 "fn main() { let x: &mut u8 = &1u8; }"
 (:invalid "an initializer of another type"))

(test-typing-error
 "fn main() { let x: u8 = if true { 1u8 } else { 'a' }; }"
 (:invalid "a block of another type"))

(test-typing-error
 "fn main() { if true { 1u8 } else { 'a' }; }"
 (:invalid "branches of different types"))

(test-typing-error
 "fn main() { let x: u8 = match 1u8 { 0u8 => 1u8, _ => true }; }"
 (:invalid "match arms of different types"))

(test-typing-error
 "fn main() { let x: u8 = loop { break 1u8; break 'a'; }; }"
 (:invalid "breaks of different types"))

(test-typing-error
 "fn main() { if 1u8 {} }"
 (:invalid "a condition that is not a bool"))

; Places of type ! that are not read (E0308; see place-reads):
; they do not coerce,

(test-typing-error
 "fn main() { let _: u8 = *&(return); }"
 (:invalid "an initializer of another type"))

(test-typing-error
 "fn main() { let (_ | 0u8..=255u8): u8 = (*&(return)); }"
 (:invalid "an initializer of another type"))

; and do not make a block diverge.

(test-typing-error
 "fn main() { match &(return) { r => { let a: u8 = { &*r; }; } } }"
 (:invalid "a block of another type"))

(test-typing-error
 "fn main() {
    match &(return) {
      r => { let a: u8 = { match *r { _ => {} b => {} }; }; }
    }
  }"
 (:invalid "a block of another type"))

(test-typing-error
 "fn main() {
    match &(return) { r => { let a: u8 = { if let _ = *r {}; }; } }
  }"
 (:invalid "a block of another type"))

; An expression with a block that is not the tail of its block
; is checked with the expected type ().

(test-typing-error
 "fn main() { if true { 1u8 } else { 2u8 } let x: u8 = 1u8; }"
 (:invalid "a block of another type"))

(test-typing-error
 "fn f() -> u8 { return; } fn main() {}"
 (:invalid "a return without a value that the function returns"))

; Places, arrays, tuples, fields, and calls.

(test-typing-error
 "fn main() { 1u8 = 2u8; }"
 (:invalid "an assignment to a value"))

(test-typing-error
 "fn main() { let a: [u8; 2] = [1u8, true]; }"
 (:invalid "array elements of different types"))

(test-typing-error
 "fn main() { let a: [u8; 2] = [1u8, 2u8]; let x: u8 = a[1u8]; }"
 (:invalid "an index that is not a usize"))

(test-typing-error
 "fn main() { let t: (u8, bool) = (1u8, true); let x: u8 = t.2; }"
 (:invalid "an index of no field"))

; A tuple index that is not the decimal numeral of an index
; names no field (E0609, E0560, E0026).

(test-typing-error
 "struct S(u8, u16);
  fn main() { let s: S = S(1u8, 2u16); let x: u16 = s.0x1; }"
 (:invalid "an index of no field"))

(test-typing-error
 "struct S(u8, u16); fn main() { let s: S = S { 0: 1u8, 0b1: 2u16 }; }"
 (:invalid "a field that is not one"))

(test-typing-error
 "struct S(u8, u16);
  fn main() { let s: S = S(1u8, 2u16); let S { 0: a, 0x1: b, .. }: S = s; }"
 (:invalid "a pattern of another type"))

; An integer literal of 2^128 or more (integer literal is too large).

(test-typing-error
 "fn main() { let x: u128 = 340282366920938463463374607431768211456u128; }"
 (:invalid "an integer literal too large for every integer type"))

(test-typing-error
 "fn main() {
    let a: [u8; 0] = [0u8; 340282366920938463463374607431768211456];
  }"
 (:invalid "an integer literal too large for every integer type"))

(test-typing-error
 "struct S { a: u8 } fn main() { let s: S = S { a: 1u8 }; let x: u8 = s.b; }"
 (:invalid "a field that the type lacks"))

(test-typing-error
 "struct S { a: u8 } fn main() { let s: S = S {}; }"
 (:invalid "a missing field"))

(test-typing-error
 "fn f(x: u8) {} fn main() { f(1u8, 2u8); }"
 (:invalid "arguments of other types or another number"))

; Patterns.

(test-typing-error
 "fn main() { let (a, b): (u8, u8, u8) = (1u8, 2u8, 3u8); }"
 (:invalid "a pattern of another type"))

(test-typing-error
 "fn main() { match 1u8 { 'a' => {} _ => {} } }"
 (:invalid "a pattern of a type other than the scrutinee's"))

; Repeated and empty names, and targets of continue,
; in crates that do not resolve or that are the parse of no text:
; the judgment of typing checks these without relying on the resolver.
; These tests have no resolution;
; the last ones replace a name, or the text of a literal,
; in the tree of a crate.

(defun replace-in-tree (new old tree)
  (cond ((equal tree old) new)
        ((atom tree) tree)
        (t (cons (replace-in-tree new old (car tree))
                 (replace-in-tree new old (cdr tree))))))

(defun unresolved-typing-error (string old new)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error)
       (crate (rust$::parsed-unit->crate parsed))
       (crate (if old (replace-in-tree new old crate) crate))
       ((unless (rust$::cratep crate)) :no-crate)
       ((mv erp typings) (check-crate crate)))
    (if erp
        (list (first erp) (third erp))
      (and (not (crate-typing-p crate typings))
           :no-typing))))

(defmacro test-unresolved-typing-error
  (string expected &optional old (new '""))
  `(assert-event
    (equal (unresolved-typing-error ,string ,old ,new) ',expected)))

(test-unresolved-typing-error
 "fn main() {
    'a: while true { 'b: { if true { continue 'a; } else { break 'b; } } }
    loop { if true { continue; } }
  }"
 nil)

(test-unresolved-typing-error
 "fn main() { continue; }"
 (:invalid "a continue outside a loop"))

(test-unresolved-typing-error
 "fn main() { loop { continue 'a; } }"
 (:invalid "a continue outside a loop"))

(test-unresolved-typing-error
 "fn main() { 'a: { continue; } }"
 (:invalid "a continue outside a loop"))

(test-unresolved-typing-error
 "fn main() { loop { 'a: { continue 'a; } } }"
 (:invalid "a continue of a block"))

(test-unresolved-typing-error
 "fn main() { let (x, x): (bool, char) = (true, 'a'); }"
 (:invalid "a pattern of another type"))

(test-unresolved-typing-error
 "fn main() { let x @ (_, x): (bool, char) = (true, 'a'); }"
 (:invalid "a pattern of another type"))

(test-unresolved-typing-error
 "fn main() { match (true, 'a') { (x, x) => {} } }"
 (:invalid "a pattern of a type other than the scrutinee's"))

(test-unresolved-typing-error
 "fn main() { if let (x, x) = (true, 'a') {} }"
 (:invalid "a pattern of a type other than the scrutinee's"))

(test-unresolved-typing-error
 "fn f((x, x): (bool, char)) {} fn main() {}"
 (:invalid "a parameter of another type"))

; Each alternative binds the same locals, each once:
; the second one here binds no y.

(test-unresolved-typing-error
 "fn main() { match (1u8, 2u8) { (x, y) | (x, x) => {} } }"
 (:invalid "a pattern of a type other than the scrutinee's"))

(test-unresolved-typing-error
 "fn main() { match ((1u8, 2u8), 3u8) { ((x, y) | (x, x), _) => {} } }"
 (:invalid "a pattern of a type other than the scrutinee's"))

(test-unresolved-typing-error
 "fn main() { match (1u8, 2u8) { (0u8, x) | (x, _) => {} } }"
 nil)

(test-unresolved-typing-error
 "fn main() { match (1u8, 2u8) { (x, y) | (y, x) => {} } }"
 nil)

; One alternative can bind a local with ref and another without it.
; This is the elaboration of ((x,), _) | (_, x), which rustc accepts;
; it rejects this crate itself (E0409).

(test-unresolved-typing-error
 "fn f(t: (&(u8,), &u8)) -> u8 {
    match t { (&(ref x,), _) | (_, x) => *x }
  }
  fn main() {}"
 nil)

; The empty name is no label and no local.

(test-unresolved-typing-error
 "fn main() { 'b: { break 'b; } }"
 (:invalid "a labeled block with no label")
 "b")

(test-unresolved-typing-error
 "fn main() { let b: u8 = 1u8; }"
 (:invalid "a pattern of another type")
 "b")

(test-unresolved-typing-error
 "fn f(b: u8) {} fn main() {}"
 (:invalid "a parameter of another type")
 "b")

; The fields of an enumeration are checked
; also if a struct has the same name (E0428).

(test-unresolved-typing-error
 "struct E; enum E { A(&u8) } fn main() {}"
 (:invalid "fields with one name, or with references"))

; A struct expression does not end with .. without a base (E0797),
; also if it has all the fields.

(test-unresolved-typing-error
 "struct S { a: u8 } fn main() { crate::S { a: 1u8 }; }"
 nil)

(test-unresolved-typing-error
 "struct S { a: u8 } fn main() { crate::S { a: 1u8, .. }; }"
 (:invalid "a struct expression with .. and no base"))

; The text of a character literal is that of a character.

(test-unresolved-typing-error
 "fn main() { match 'b' { 'b' => {} _ => {} } }"
 nil
 "b"
 "\\u{D7FF}")

(test-unresolved-typing-error
 "fn main() { 'b'; }"
 (:invalid "a literal without a type in R0")
 "b"
 "\\u{D800}")

(test-unresolved-typing-error
 "fn main() { match 'a' { 'b' => {} _ => {} } }"
 (:invalid "a pattern of a type other than the scrutinee's")
 "b"
 "\\u{110000}")

; Items and crates.

(test-typing-error
 "fn f() -> &u8 { loop {} } fn main() {}"
 (:invalid "a returned reference without one lifetime to take"))

(test-typing-error
 "struct S { a: u8, a: u8 } fn main() {}"
 (:invalid "fields with one name, or with references"))

(test-typing-error
 "struct S { s: S } fn main() {}"
 (:invalid "a type that contains itself"))

(test-typing-error
 "fn main() -> u8 { 0u8 }"
 (:invalid "no main function, or one of another type"))

(test-typing-error
 "#![crate_type = \"bin\"] fn f() {}"
 (:invalid "no main function, or one of another type"))
