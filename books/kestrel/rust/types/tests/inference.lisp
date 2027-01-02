; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../elaborator")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

; Tests of the types of inference, their unification, and the fallback;
; then tests of inference, of the judgment of inference,
; and of the elaborator on crates.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defconst *u8* (ity-integer (integer-type-u8)))

; A state with three variables: ?0 of an integer literal, ?1 general,
; and ?2 diverging.

(defconst *ist3*
  (b* ((ist (make-infer-state :vars nil :next 0))
       ((mv & ist) (fresh-var (var-kind-int) ist))
       ((mv & ist) (fresh-var (var-kind-general) ist))
       ((mv & ist) (fresh-var (var-kind-diverging) ist)))
    ist))

; Unifying two variables binds the first to the second;
; a binding of the second then reaches the first.

(assert-event
 (b* (((mv ok1 ist) (unify-types (ity-var 1) (ity-var 0) *ist3*))
      ((mv ok2 ist) (unify-types (ity-var 0) *u8* ist)))
   (and ok1
        ok2
        (equal (ity-resolve (ity-var 1) (infer-state->vars ist)) *u8*))))

; Variables on both sides of a tuple.

(assert-event
 (b* (((mv okp ist) (unify-types (ity-tuple (list (ity-var 0) (ity-bool)))
                                 (ity-tuple (list *u8* (ity-var 2)))
                                 *ist3*))
      (vars (infer-state->vars ist)))
   (and okp
        (equal (ity-resolve (ity-var 0) vars) *u8*)
        (equal (ity-resolve (ity-var 2) vars) (ity-bool)))))

; Failures, which leave the state as it was:
; a variable of an integer literal and bool,
; two integer types, tuples of different lengths,
; and a variable in the type that would replace it.

(defun unify-fails-p (a b ist)
  (b* (((mv okp new-ist) (unify-types a b ist)))
    (and (not okp)
         (equal new-ist ist))))

(assert-event (unify-fails-p (ity-var 0) (ity-bool) *ist3*))

(assert-event
 (unify-fails-p *u8* (ity-integer (integer-type-u16)) *ist3*))

(assert-event
 (unify-fails-p (ity-tuple (list (ity-var 1)))
                (ity-tuple (list (ity-bool) (ity-char)))
                *ist3*))

(assert-event
 (unify-fails-p (ity-var 1) (ity-tuple (list (ity-var 1))) *ist3*))

; A variable that the first elements of two tuples bind
; is replaced in the second ones, which may bind another variable,
; or fail: for a variable in the type that would replace it,
; and for the kind of a variable.

(assert-event
 (b* (((mv okp ist) (unify-types (ity-tuple (list (ity-var 1) (ity-var 1)))
                                 (ity-tuple (list (ity-var 2) (ity-bool)))
                                 *ist3*))
      (vars (infer-state->vars ist)))
   (and okp
        (equal (ity-resolve (ity-var 1) vars) (ity-bool))
        (equal (ity-resolve (ity-var 2) vars) (ity-bool)))))

(assert-event
 (unify-fails-p (ity-tuple (list (ity-var 1) (ity-var 1)))
                (ity-tuple (list (ity-var 2) (ity-tuple (list (ity-var 2)))))
                *ist3*))

(assert-event
 (unify-fails-p (ity-tuple (list (ity-var 1) (ity-var 1)))
                (ity-tuple (list (ity-var 0) (ity-bool)))
                *ist3*))

; The fallback: i32 for an integer literal;
; () or ! for a diverging expression;
; none for a general variable.

(assert-event
 (b* (((mv ok1 ist) (unify-types (ity-var 1) (ity-bool) *ist3*))
      (ist (infer-state-fallback
            (never-fallback (version-1.87.0) (edition-2021))
            ist))
      (vars (infer-state->vars ist)))
   (and ok1
        (equal (ity-resolve (ity-var 0) vars)
               (ity-integer (integer-type-i32)))
        (equal (ity-resolve (ity-var 2) vars) (ity-tuple nil)))))

(assert-event
 (b* (((mv ok1 ist) (unify-types (ity-var 1) (ity-bool) *ist3*))
      (ist (infer-state-fallback
            (never-fallback (version-1.100.0) (edition-2021))
            ist)))
   (and ok1
        (equal (ity-resolve (ity-var 2) (infer-state->vars ist))
               (ity-never)))))

(assert-event
 (b* ((ist (infer-state-fallback
            (never-fallback (version-1.87.0) (edition-2024))
            *ist3*)))
   (equal (ity-resolve (ity-var 1) (infer-state->vars ist))
          (ity-var 1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Each test of a crate parses it and resolves its names.
; A test of a crate that elaborates gives its elaboration as Rust:
; the elaborator returns that crate, without node information,
; and the judgment of inference relates the crate
; to the typings of inference.
; A test of a crate that inference rejects gives
; the keyword and the description of the error.
; A test of a crate that inference accepts and that does not elaborate,
; because its elaboration is not well typed, gives only the crate.
; A test is in the versions 1.87.0 and 1.100.0 and the editions 2021 and 2024,
; unless it gives some of them.
; rustc 1.87.0 and 1.100.0 accept the crates that elaborate,
; in the same versions and editions,
; and their elaborations, with the same types of the bindings
; and of the integer literals,
; with exceptions, noted where they are;
; they also accept the crates outside R0 here, and reject the others.

(defconst *versions-and-editions*
  (list (list (version-1.87.0) (edition-2021))
        (list (version-1.87.0) (edition-2024))
        (list (version-1.100.0) (edition-2021))
        (list (version-1.100.0) (edition-2024))))

(defun resolved-crate-of-string (string version edition)
  (b* ((parsed (rust$::parse-utf-8-string string edition version "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error)
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed))))
    (if erp :resolution-error crate)))

(defun elaborates-to-p (string elaborated version edition)
  (b* ((crate (resolved-crate-of-string string version edition))
       ((unless (rust$::cratep crate)) nil)
       ((mv erp typings) (infer-crate crate version edition))
       ((when erp) nil)
       ((mv erp new-crate) (elaborate-crate crate version edition))
       ((when erp) nil)
       (parsed (rust$::parse-utf-8-string elaborated edition version "test"))
       ((unless (rust$::parsed-unitp parsed)) nil))
    (and (crate-inference-p crate version edition typings)
         (equal (rust$::crate-erase-info new-crate)
                (rust$::crate-erase-info
                 (rust$::parsed-unit->crate parsed))))))

(defun ill-typed-elaboration-p (string version edition)
  (b* ((crate (resolved-crate-of-string string version edition))
       ((unless (rust$::cratep crate)) nil)
       ((mv erp typings) (infer-crate crate version edition))
       ((when erp) nil)
       ((mv erp &) (elaborate-crate crate version edition)))
    (and (crate-inference-p crate version edition typings)
         (equal (first erp) :outside-r0)
         (equal (third erp) "a type that the elaboration does not state"))))

(defun inference-error (string version edition)
  (b* ((crate (resolved-crate-of-string string version edition))
       ((unless (rust$::cratep crate)) crate)
       ((mv erp &) (infer-crate crate version edition)))
    (and erp (list (first erp) (third erp)))))

(defun elaborates-to-in-p (string elaborated combos)
  (or (endp combos)
      (and (elaborates-to-p string
                            elaborated
                            (first (car combos))
                            (second (car combos)))
           (elaborates-to-in-p string elaborated (cdr combos)))))

(defun inference-error-in-p (string expected combos)
  (or (endp combos)
      (and (equal (inference-error string
                                   (first (car combos))
                                   (second (car combos)))
                  expected)
           (inference-error-in-p string expected (cdr combos)))))

(defun ill-typed-elaboration-in-p (string combos)
  (or (endp combos)
      (and (ill-typed-elaboration-p string
                                    (first (car combos))
                                    (second (car combos)))
           (ill-typed-elaboration-in-p string (cdr combos)))))

(defmacro test-elaborates-to (string elaborated
                              &optional (combos '*versions-and-editions*))
  `(assert-event (elaborates-to-in-p ,string ,elaborated ,combos)))

(defmacro test-inference-error (string expected
                                &optional (combos '*versions-and-editions*))
  `(assert-event (inference-error-in-p ,string ',expected ,combos)))

(defmacro test-ill-typed-elaboration
  (string &optional (combos '*versions-and-editions*))
  `(assert-event (ill-typed-elaboration-in-p ,string ,combos)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that elaborate.

; Literals: a literal that nothing fixes falls back to i32.
; Operators: the operands of an operator unify,
; except those of a shift, as in its compound assignment.
; A literal under a cast to char is a u8.

(test-elaborates-to
 "fn main() {
    let x = 200;
    let y = x + 1;
    let s = 1u8 << 2;
    let mut z = 1u8;
    z += 2;
    z <<= 3;
    let b = y > 2 && 1 < 2;
    let c = 65 as char;
    let n = -x;
  }"
 "fn main() {
    let x: i32 = 200i32;
    let y: i32 = x + 1i32;
    let s: u8 = 1u8 << 2i32;
    let mut z: u8 = 1u8;
    z += 2u8;
    z <<= 3i32;
    let b: bool = y > 2i32 && 1i32 < 2i32;
    let c: char = 65u8 as char;
    let n: i32 = -x;
  }")

; Arrays: the elements are coerced to a common type.
; Tuples: the elements have the types of an expected tuple type,
; which a later coercion fixes.
; An index is a usize.

(test-elaborates-to
 "fn main() {
    let a = [1, 2u8, 3];
    let t = (1, 2);
    let u: (u8, i64) = t;
    let r = [0; 3];
    let i = 1;
    let v = r[i];
    let e: [u8; 0] = [];
  }"
 "fn main() {
    let a: [u8; 3] = [1u8, 2u8, 3u8];
    let t: (u8, i64) = (1u8, 2i64);
    let u: (u8, i64) = t;
    let r: [i32; 3] = [0i32; 3];
    let i: usize = 1usize;
    let v: i32 = r[i];
    let e: [u8; 0] = [];
  }")

; Empty arrays: the type of the elements may come from the expected type,
; from the first element of an array of arrays,
; or, if a let states it in the elaboration, from a later use.

(test-elaborates-to
 "fn f(a: [u8; 0]) -> [u8; 0] { [] }
  fn main() {
    let mut a: [u8; 0] = [];
    a = [];
    f([]);
    let b = [f(a), []];
    let c: ([u8; 0], i64) = ([], 1);
    let d = [];
    let e: [u16; 0] = d;
    let ref g: [u8; 0] = [];
  }"
 "fn f(a: [u8; 0]) -> [u8; 0] { [] }
  fn main() {
    let mut a: [u8; 0] = [];
    a = [];
    crate::f([]);
    let b: [[u8; 0]; 2] = [crate::f(a), []];
    let c: ([u8; 0], i64) = ([], 1i64);
    let d: [u16; 0] = [];
    let e: [u16; 0] = d;
    let ref g: [u8; 0] = [];
  }")

; Branches, loops, and labeled blocks:
; the branches of an if and a match, and the values of the breaks
; that leave a loop or a labeled block, are coerced to a common type;
; a while has type ().

(test-elaborates-to
 "fn main() {
    let x = if true { 1 } else { 2u32 };
    let y = match x { 1 | 2 => 10, _ => 20u16 };
    let z = loop { break 5; };
    let w: i16 = z;
    let l = 'a: { if true { break 'a 1; } 2u8 };
    let mut i = 0;
    while i < 10 { i += 1; if i < 3 { continue; } }
    let j: u16 = i;
    let o = 'outer: loop { loop { break 'outer 7; } };
    let p: u64 = o;
  }"
 "fn main() {
    let x: u32 = if true { 1u32 } else { 2u32 };
    let y: u16 = match x { 1u32 | 2u32 => 10u16, _ => 20u16 };
    let z: i16 = loop { break 5i16; };
    let w: i16 = z;
    let l: u8 = 'a: { if true { break 'a 1u8; } 2u8 };
    let mut i: u16 = 0u16;
    while i < 10u16 { i += 1u16; if i < 3u16 { continue; } }
    let j: u16 = i;
    let o: u64 = 'outer: loop { loop { break 'outer 7u64; } };
    let p: u64 = o;
  }")

; The default binding modes, which the elaboration writes
; as reference patterns and bindings with ref or ref mut:
; in a let, a match with alternatives, a struct pattern, and an if let.

(test-elaborates-to
 "fn f(o: &(u8, u8)) -> u8 { let (a, b) = o; *a + *b }
  fn g(o: &mut (u8, u8)) { let (a, b) = o; *a = *b; }
  fn h(o: &(u8, u8)) -> u8 { match o { (0, a) | (a, 0) => *a, _ => 1 } }
  struct S { a: u8 }
  fn k(s: &S) -> u8 { let S { a } = s; *a }
  fn m(p: &(u8, u8)) -> u8 { if let (1, b) = p { *b } else { 0 } }
  fn main() {}"
 "fn f(o: &(u8, u8)) -> u8 { let &(ref a, ref b): &(u8, u8) = o; *a + *b }
  fn g(o: &mut (u8, u8)) {
    let &mut (ref mut a, ref mut b): &mut (u8, u8) = o;
    *a = *b;
  }
  fn h(o: &(u8, u8)) -> u8 {
    match o { &(0u8, ref a) | &(ref a, 0u8) => *a, _ => 1u8 }
  }
  struct S { a: u8 }
  fn k(s: &crate::S) -> u8 { let &crate::S { ref a }: &crate::S = s; *a }
  fn m(p: &(u8, u8)) -> u8 { if let &(1u8, ref b) = p { *b } else { 0u8 } }
  fn main() {}")

; One alternative that binds a local by reference, and another by value,
; with the same type.
; rustc rejects the elaboration (E0409), but not for its types.

(test-elaborates-to
 "fn f(t: (&(u8,), &u8)) -> u8 { match t { ((x,), _) | (_, x) => *x } }
  fn main() {}"
 "fn f(t: (&(u8,), &u8)) -> u8 {
    match t { (&(ref x,), _) | (_, x) => *x }
  }
  fn main() {}")

; mut under a default binding mode by reference
; binds by value in the edition 2021, and is an error in the edition 2024.

(test-elaborates-to
 "fn f(o: &mut (u8, u8)) { let (a, mut b) = o; *a = b; }
  fn main() {}"
 "fn f(o: &mut (u8, u8)) {
    let &mut (ref mut a, mut b): &mut (u8, u8) = o;
    *a = b;
  }
  fn main() {}"
 (list (list (version-1.87.0) (edition-2021))
       (list (version-1.100.0) (edition-2021))))

(test-inference-error
 "fn f(o: &mut (u8, u8)) { let (a, mut b) = o; *a = b; }
  fn main() {}"
 (:invalid "a pattern of another type")
 (list (list (version-1.87.0) (edition-2024))
       (list (version-1.100.0) (edition-2024))))

; The type of a diverging expression falls back to ()
; in 1.87.0 with the edition 2021, and to ! otherwise.
; rustc 1.87.0 rejects the elaboration with the edition 2024 (E0658):
; ! is unstable there as a type.

(test-elaborates-to
 "fn main() { let x = return; }"
 "fn main() { let x: () = return; }"
 (list (list (version-1.87.0) (edition-2021))))

(test-elaborates-to
 "fn main() { let x = return; }"
 "fn main() { let x: ! = return; }"
 (list (list (version-1.87.0) (edition-2024))
       (list (version-1.100.0) (edition-2021))
       (list (version-1.100.0) (edition-2024))))

; Places of type !, here *r (see place-reads):
; a place that is read coerces to any type,
; and a block without a tail that reads it has any type;
; a place that is not read does not make its block diverge.

(test-elaborates-to
 "fn f() {
    match &(return) {
      r => {
        let a: u8 = *r;
        let b: u8 = { *r; };
        let c: u8 = { let d: u8 = *r; };
        let e: u8 = { match *r { g => {} }; };
        let h: u8 = { &{ *r }; };
        let i = { &*r; };
        match *r { _ => {} }
      }
    }
  }
  fn main() {}"
 "fn f() {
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
  }
  fn main() {}")

; The pattern _ of a let does not read a place of type !, so its type is !.
; rustc 1.87.0 rejects the elaboration (E0658).

(test-elaborates-to
 "fn main() { let _ = *&(return); }"
 "fn main() { let _: ! = *&(return); }")

; A let or a match whose pattern has a binding written with ref
; checks its initializer or its scrutinee with no expected type.

(test-elaborates-to
 "fn main() {
    let ref a = 1;
    let (ref b, c) = (1, 2u8);
    let x = 5;
    match x { ref r => {} }
  }"
 "fn main() {
    let ref a: i32 = 1i32;
    let (ref b, c): (i32, u8) = (1i32, 2u8);
    let x: i32 = 5i32;
    match x { ref r => {} }
  }")

; A binding of the rest of an array: it has the type of an array
; with the length that the other items leave.
; The edition 2024 rejects ref and mut on it
; under a default binding mode that is not by value.

(test-elaborates-to
 "fn main() {
    let v = [1u8, 2, 3, 4];
    let [a, r @ .., b] = v;
    let [_, ref s @ ..] = v;
    let [_, t @ ..] = &v;
    let [u @ ..] = v;
    let w: [u8; 2] = r;
    let x: &[u8; 3] = s;
    let y: &[u8; 3] = t;
    let z: [u8; 4] = u;
  }"
 "fn main() {
    let v: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let [a, r @ .., b]: [u8; 4] = v;
    let [_, ref s @ ..]: [u8; 4] = v;
    let &[_, ref t @ ..]: &[u8; 4] = &v;
    let [u @ ..]: [u8; 4] = v;
    let w: [u8; 2] = r;
    let x: &[u8; 3] = s;
    let y: &[u8; 3] = t;
    let z: [u8; 4] = u;
  }")

(test-elaborates-to
 "fn main() { let v = [1u8, 2]; let [_, ref t @ ..] = &v; }"
 "fn main() {
    let v: [u8; 2] = [1u8, 2u8];
    let &[_, ref t @ ..]: &[u8; 2] = &v;
  }"
 (list (list (version-1.87.0) (edition-2021))
       (list (version-1.100.0) (edition-2021))))

(test-inference-error
 "fn main() { let v = [1u8, 2]; let [_, ref t @ ..] = &v; }"
 (:invalid "a pattern of another type")
 (list (list (version-1.87.0) (edition-2024))
       (list (version-1.100.0) (edition-2024))))

(test-inference-error
 "fn main() { let v = [1u8, 2]; let [_, mut t @ ..] = &v; }"
 (:invalid "a pattern of another type")
 (list (list (version-1.87.0) (edition-2024))
       (list (version-1.100.0) (edition-2024))))

(test-inference-error
 "fn main() { let [_, t @ ..] = [1u8, 2]; let y: [u8; 2] = t; }"
 (:invalid "an initializer of another type"))

; The placeholder _ in the type of a let:
; the elaboration writes the whole type,
; and keeps a type without a placeholder as it is.
; The initializer is coerced to the type,
; and a later use may give the type that a placeholder stands for.

(test-elaborates-to
 "struct S(u8);
  fn f(x: &&u8, y: &mut u8, z: bool) {
    let a: _ = 1;
    let b: u8 = a;
    let c: [_; 2] = [1u8, 2];
    let d: (_, (_,), u8) = (1, (true,), 2);
    let e: ((_), &&_) = (S(1), &&'a');
    let g: &(_, u8) = &mut (1u16, 2);
    let h: &_ = x;
    let i: &u8 = x;
    let j: &mut _ = y;
    let k: &_ = if z { &1u8 } else { &mut 2u8 };
    let l: [_; 0] = [];
    let m: [bool; 0] = l;
    let n: (_, u8) = (return, 1);
    let o: u8 = n.0;
    let p: (u8) = 1;
  }
  fn main() {}"
 "struct S(u8);
  fn f(x: &&u8, y: &mut u8, z: bool) {
    let a: u8 = 1u8;
    let b: u8 = a;
    let c: [u8; 2] = [1u8, 2u8];
    let d: (i32, (bool,), u8) = (1i32, (true,), 2u8);
    let e: (crate::S, & &char) = (crate::S(1u8), &&'a');
    let g: &(u16, u8) = &mut (1u16, 2u8);
    let h: & &u8 = x;
    let i: &u8 = x;
    let j: &mut u8 = &mut *y;
    let k: &u8 = if z { &1u8 } else { &mut 2u8 };
    let l: [bool; 0] = [];
    let m: [bool; 0] = l;
    let n: (u8, u8) = (return, 1u8);
    let o: u8 = n.0;
    let p: (u8) = 1u8;
  }
  fn main() {}")

; The placeholder _ with patterns: a tuple pattern, a struct pattern,
; bindings with ref, a default binding mode, and _.

(test-elaborates-to
 "struct S(u8);
  fn main() {
    let (a, b): (_, u8) = (1, 2);
    let S(c): _ = S(1);
    let ref d: &_ = &1u8;
    let ref e: _ = 1u8;
    let (f, g): &(_, _) = &(1u8, true);
    let _: (_, _) = (1u8, 2);
  }"
 "struct S(u8);
  fn main() {
    let (a, b): (i32, u8) = (1i32, 2u8);
    let crate::S(c): crate::S = crate::S(1u8);
    let ref d: &u8 = &1u8;
    let ref e: u8 = 1u8;
    let &(ref f, ref g): &(u8, bool) = &(1u8, true);
    let _: (u8, i32) = (1u8, 2i32);
  }")

; Structs, the base of a struct expression,
; fields through references, and assignments to fields.

(test-elaborates-to
 "struct P { x: u8, y: i64 }
  fn f(p: &&P) -> u8 { p.x }
  fn main() {
    let p = P { x: 1, y: 2 };
    let mut q = P { x: 3, ..p };
    q.x = 4;
    let t = (1, 2u8);
    let a = t.0;
    let b: i64 = a;
  }"
 "struct P { x: u8, y: i64 }
  fn f(p: &&crate::P) -> u8 { p.x }
  fn main() {
    let p: crate::P = crate::P { x: 1u8, y: 2i64 };
    let mut q: crate::P = crate::P { x: 3u8, ..p };
    q.x = 4u8;
    let t: (i64, u8) = (1i64, 2u8);
    let a: i64 = t.0;
    let b: i64 = a;
  }")

; Calls, returns, and the bodies of functions,
; coerced to the types of the parameters and the return types.

(test-elaborates-to
 "fn f() -> i64 { if true { return 1; } 2 }
  fn g(a: u32) -> u32 { a }
  fn main() { let x = 1; g(x); let e = f(); }"
 "fn f() -> i64 { if true { return 1i64; } 2i64 }
  fn g(a: u32) -> u32 { a }
  fn main() { let x: u32 = 1u32; crate::g(x); let e: i64 = crate::f(); }")

; A match without arms, and a while let with a range pattern.

(test-elaborates-to
 "enum Void {}
  fn f(v: Void) -> u8 { match v {} }
  fn main() { let mut x = 3; while let 1..=5 = x { x += 1u8; } }"
 "enum Void {}
  fn f(v: crate::Void) -> u8 { match v {} }
  fn main() { let mut x: u8 = 3u8; while let 1u8..=5u8 = x { x += 1u8; } }")

; Tuple indices that are the decimal numerals of indices name fields;
; the length of an array [e; n] is that of the type [T; n],
; modulo 2^64.

(test-elaborates-to
 "struct S(u8, u16);
  fn main() {
    let s = S { 0: 1, 1: 2 };
    let S { 0: a, 1: b } = s;
    let c = s.1;
    let z = [0u8; 18446744073709551616];
    let y: [u8; 0] = z;
  }"
 "struct S(u8, u16);
  fn main() {
    let s: crate::S = crate::S { 0: 1u8, 1: 2u16 };
    let crate::S { 0: a, 1: b }: crate::S = s;
    let c: u16 = s.1;
    let z: [u8; 0] = [0u8; 18446744073709551616];
    let y: [u8; 0] = z;
  }")

; Reborrows: a place of type &mut T is reborrowed
; where the type that it is coerced to is known to be a reference,
; and moved otherwise, as the a of each group here.
; A let, with a type or without one; also where only a part of it is known.

(test-elaborates-to
 "fn f(q: &mut u8, r: &mut u8, s: &mut u8) {
    let b: &mut u8 = q;
    let b: &mut _ = q;
    let b: &u8 = q;
    let b: &mut u8 = (q);
    let b: (&mut _, u8) = (q, 1);
    let b: ((&u8,), _) = ((q,), 1);
    let b: [&mut u8; 1] = [q; 1];
    let ref b: &mut u8 = q;
    let a = q;
    let a: _ = r;
    let a: (_, u8) = (s, 1);
  }
  fn main() {}"
 "fn f(q: &mut u8, r: &mut u8, s: &mut u8) {
    let b: &mut u8 = &mut *q;
    let b: &mut u8 = &mut *q;
    let b: &u8 = &*q;
    let b: &mut u8 = &mut *(q);
    let b: (&mut u8, u8) = (&mut *q, 1u8);
    let b: ((&u8,), i32) = ((&*q,), 1i32);
    let b: [&mut u8; 1] = [&mut *q; 1];
    let ref b: &mut u8 = q;
    let a: &mut u8 = q;
    let a: &mut u8 = r;
    let a: (&mut u8, u8) = (s, 1u8);
  }
  fn main() {}")

; The tail of a block, and the branches of an if and a match,
; with the type of a let; and without one,
; where each block moves its tail.

(test-elaborates-to
 "fn f(c: bool, q: &mut u8, r: &mut u8) {
    let b: &mut u8 = { q };
    let b: &mut u8 = if c { q } else { r };
    let b: &u8 = match c { true => q, false => { r } };
    let b: &mut u8 = 'l: { if c { break 'l q; } r };
    let a = if c { q } else { r };
  }
  fn main() {}"
 "fn f(c: bool, q: &mut u8, r: &mut u8) {
    let b: &mut u8 = { &mut *q };
    let b: &mut u8 = if c { &mut *q } else { &mut *r };
    let b: &u8 = match c { true => &*q, false => { &*r } };
    let b: &mut u8 = 'l: { if c { break 'l &mut *q; } &mut *r };
    let a: &mut u8 = if c { q } else { r };
  }
  fn main() {}")

; Values with a common type: the first is moved, and the later ones,
; whose type is then known, are reborrowed.
; A shared reference among them makes each value a shared one,
; also those before it, but not in the blocks of an if.

(test-elaborates-to
 "fn f(c: bool, q: &mut u8, r: &mut u8, s: &mut u8, t: &mut u8) {
    let b = [&1u8, q];
    let b = [q, &1u8];
    let b = [q, r, &1u8];
    let a = [q, r];
    let a = match c { true => r, false => s };
    let a = loop { if c { break s; } break t; };
  }
  fn g(c: bool, q: &mut u8) {
    let a = if c { q } else { &1u8 };
  }
  fn main() {}"
 "fn f(c: bool, q: &mut u8, r: &mut u8, s: &mut u8, t: &mut u8) {
    let b: [&u8; 2] = [&1u8, &*q];
    let b: [&u8; 2] = [&*q, &1u8];
    let b: [&u8; 3] = [&*q, &*r, &1u8];
    let a: [&mut u8; 2] = [q, &mut *r];
    let a: &mut u8 = match c { true => r, false => &mut *s };
    let a: &mut u8 = loop { if c { break s; } break &mut *t; };
  }
  fn g(c: bool, q: &mut u8) {
    let a: &u8 = if c { q } else { &1u8 };
  }
  fn main() {}")

; Assignments, arguments, a return, the body of a function, and casts.
; An argument that is the borrow of a place has a reborrow too
; (see expression-reborrow), but not that of a value, or a call.
; rustc rejects the elaboration (E0503), for the call f(r, *r):
; if the reborrow of an argument is in the text, it is no two-phase borrow.

(test-elaborates-to
 "struct S { x: u8 }
  fn f(r: &mut u8, n: u8) -> &mut u8 { r }
  fn g(r: &mut u8) -> &u8 { return r; }
  fn h(r: (&mut u8, &u8)) {}
  fn main() {
    let (mut x, mut y) = (1u8, 2u8);
    let mut s = S { x: 3 };
    let r = &mut x;
    let mut t = (&mut y, 4u8);
    f(r, *r);
    f({ r }, 1);
    f(&mut *r, 1);
    f(&mut s.x, 1);
    f(&mut 5, 1);
    f(f(r, 1), 1);
    g(r);
    h((r, t.0));
    t.0 = r;
    t = (r, 1);
    let b = t.0 as &mut u8;
    let b = t.0 as &u8;
  }"
 "struct S { x: u8 }
  fn f(r: &mut u8, n: u8) -> &mut u8 { &mut *r }
  fn g(r: &mut u8) -> &u8 { return &*r; }
  fn h(r: (&mut u8, &u8)) {}
  fn main() {
    let (mut x, mut y): (u8, u8) = (1u8, 2u8);
    let mut s: crate::S = crate::S { x: 3u8 };
    let r: &mut u8 = &mut x;
    let mut t: (&mut u8, u8) = (&mut y, 4u8);
    crate::f(&mut *r, *r);
    crate::f({ &mut *r }, 1u8);
    crate::f(&mut *&mut *r, 1u8);
    crate::f(&mut *&mut s.x, 1u8);
    crate::f(&mut 5u8, 1u8);
    crate::f(crate::f(&mut *r, 1u8), 1u8);
    crate::g(&mut *r);
    crate::h((&mut *r, &*t.0));
    t.0 = &mut *r;
    t = (&mut *r, 1u8);
    let b: &mut u8 = &mut *t.0 as &mut u8;
    let b: &u8 = &*t.0 as &u8;
  }")

; What is not coerced: the value of a statement, and the operand of a *,
; whose blocks move their tails, and the scrutinee of a match.

(test-elaborates-to
 "fn f(q: &mut u8, r: &mut u8, s: &mut u8) {
    *{ q } = 1;
    match { r } { _ => {} }
    s;
  }
  fn main() {}"
 "fn f(q: &mut u8, r: &mut u8, s: &mut u8) {
    *{ q } = 1u8;
    match { r } { _ => {} }
    s;
  }
  fn main() {}")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates outside R0, whose elaborations are not well typed.
; Only a use gives the type of the elements of an empty array.

(test-ill-typed-elaboration "struct S(u8); fn main() { S([][0]); }")

(test-ill-typed-elaboration
 "fn f() -> [u8; 0] { ([], 1u8).0 } fn main() {}")

; Only a use gives the type of an expression all of whose values diverge.
; In 1.100.0 this includes the elements of a tuple.

(test-ill-typed-elaboration
 "fn main() { match (return) { 1u8 => {}, _ => {} } }")

(test-ill-typed-elaboration "fn main() { [return][0] = 1u8; }")

(test-ill-typed-elaboration "fn main() { let _: u8 = [return][0]; }")

(test-ill-typed-elaboration
 "fn main() { (return, 1u8).0 = 2u8; }"
 (list (list (version-1.100.0) (edition-2021))
       (list (version-1.100.0) (edition-2024))))

; The value of a break is checked with the type of the one before it,
; and the elements of an array with those of the type of a cast.

(test-ill-typed-elaboration
 "fn main() {
    let mut x = 1u8;
    loop { if true { break (&1u8, 1u8); } break (&mut x, 1u8); };
  }")

(test-ill-typed-elaboration
 "fn main() { let mut x = 1u8; [&mut x] as [&u8; 1]; }")

; An arm is checked with the type of a mutable reference,
; and then reborrowed as a shared reference, because of the next arm.

(test-ill-typed-elaboration
 "fn f(c: bool, r: &mut u8, s: &mut u8) {
    [{ r }, match c { true => s, false => &1u8 }];
  }
  fn main() {}")

; Crates outside R0: operations that the standard library defines.

(test-inference-error
 "fn main() { 1u8 + &2; }"
 (:outside-r0 "an operation that the standard library defines"))

(test-inference-error
 "fn main() { let mut x = 1u8; x += &2; }"
 (:outside-r0 "an operation that the standard library defines"))

(test-inference-error
 "fn main() { &1u8 == &2; }"
 (:outside-r0 "a comparison that the standard library defines"))

(test-inference-error
 "fn main() { (1, 2u8) < (3, 4); }"
 (:outside-r0 "a comparison that the standard library defines"))

(test-inference-error
 "fn main() { -&1i8; }"
 (:outside-r0 "a negation that the standard library defines"))

(test-inference-error
 "fn main() { !return; }"
 (:outside-r0 "a negation that the standard library defines"))

; Crates outside R0: casts that give the types of their operands.

(test-inference-error
 "fn main() { let a = [] as [u8; 0]; }"
 (:outside-r0 "a cast of a value whose type is not known"))

(test-inference-error
 "fn main() { let a = [[]; 2] as [[u8; 0]; 2]; }"
 (:outside-r0 "a cast of a value whose type is not known"))

; Crates outside R0: casts of enumerations without fields to integer types.

(test-inference-error
 "enum E { A, B } fn main() { let e = E::A; let a = e as u8; }"
 (:outside-r0 "a cast of an enumeration"))

(test-inference-error
 "enum G { A(), B {} } fn main() { G::A() as u8; [] as [u8; 0]; }"
 (:outside-r0 "a cast of an enumeration"))

; Crates outside R0: a cast to a type with the placeholder _.

(test-inference-error
 "fn main() { let a: u8 = 1u16 as _; }"
 (:outside-r0 "a cast to a type with the placeholder _"))

(test-inference-error
 "fn main() { let a = [1u8] as [(_); 1]; }"
 (:outside-r0 "a cast to a type with the placeholder _"))

; Crates outside R0: operations with two operands,
; the type of one of which is not known yet.

(test-inference-error
 "fn main() { 1u8 == return; }"
 (:outside-r0 "an operation on an operand whose type is not known yet"))

(test-inference-error
 "fn main() { let x = return; x + 1u8; let y: u8 = x; }"
 (:outside-r0 "an operation on an operand whose type is not known yet"))

(test-inference-error
 "fn main() { let x = return; x += 1u8; let y: u8 = x; }"
 (:outside-r0 "an operation on an operand whose type is not known yet"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that inference rejects.

; A let whose pattern has a binding written with ref
; does not coerce its initializer (rustc's E0308).

(test-inference-error
 "fn main() { let ref a: &u8 = &mut 1u8; }"
 (:invalid "an initializer of another type"))

; The checks after the fallback: a cast of an i32 to char (E0604),
; the negation of a u8 (E0277), and an array [e; n] with n above 1
; whose elements are not Copy (E0277).

(test-inference-error
 "fn main() { let a = 65; let c = a as char; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

(test-inference-error
 "fn main() { let x = 1; let y = -x; let z: u8 = y; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

(test-inference-error
 "struct S; fn main() { let a = [S; 2]; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

; A cast from a type that is not an array type
; to the type of an empty array (E0605).

(test-inference-error
 "fn main() { let a = 1u8 as [u8; 0]; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

; Casts of enumerations to char (E0604),
; and of enumerations with fields (E0605);
; a crate that also has a cast outside R0 is invalid.

(test-inference-error
 "enum E { A, B } fn main() { E::A as char; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

(test-inference-error
 "enum E { A, B } enum F { A(u8), B } fn main() { E::A as u8; F::B as u8; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

(test-inference-error
 "fn main() { [] as [u8; 0]; let a = 65; a as char; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

; Operations that the standard library does not define (E0277, E0369),
; and a negation of an operand whose type is not known yet (E0282).

(test-inference-error
 "fn main() { 1u8 + &true; }"
 (:invalid "an operation on operands of these types"))

(test-inference-error
 "struct S; fn main() { S == S; }"
 (:invalid "a comparison of operands of these types"))

(test-inference-error
 "fn main() { let x = return; !x; let y: u8 = x; }"
 (:invalid "a negation of a value of this type"))

; An index that is not a usize (E0277).

(test-inference-error
 "fn main() { let a = [1, 2]; let i = 0u8; a[i]; }"
 (:invalid "an index that is not a usize"))

; A type that inference leaves unknown (E0282).

(test-inference-error
 "fn main() { let a = []; }"
 (:invalid "a type that inference leaves unknown"))

(test-inference-error
 "fn main() { let a = [[]; 2]; }"
 (:invalid "a cast, negation, index, or repeat of another type"))

; Lets with the placeholder _ in their types:
; initializers that do not coerce to the type (E0308);
; and placeholders for types that nothing gives (E0282),
; as when the initializer diverges and _ is only a part of the type.

(test-inference-error
 "fn main() { let a: &mut _ = &1u8; }"
 (:invalid "an initializer of another type"))

(test-inference-error
 "fn main() { let ref a: &_ = &mut 1u8; }"
 (:invalid "an initializer of another type"))

(test-inference-error
 "fn main() { let a: (_, u8) = (1u8, true); }"
 (:invalid "an element of another type"))

(test-inference-error
 "fn main() { let a: [_; 0] = []; }"
 (:invalid "a type that inference leaves unknown"))

(test-inference-error
 "fn main() { let a: (_, u8) = return; }"
 (:invalid "a type that inference leaves unknown"))

; Places of type ! that are not read (E0308; see place-reads):
; they do not coerce,

(test-inference-error
 "fn main() { let _: u8 = *&(return); }"
 (:invalid "an initializer of another type"))

(test-inference-error
 "fn main() { let (_ | 0..=255): u8 = (*&(return)); }"
 (:invalid "an initializer of another type"))

; and do not make a block diverge:
; the operand of a borrow, the initializer of a let,
; the scrutinees of a match and of an if let,
; and the left side of an assignment.

(test-inference-error
 "fn main() { match &(return) { r => { let a: u8 = { &*r; }; } } }"
 (:invalid "a block of another type"))

(test-inference-error
 "fn main() { match &(return) { r => { let a: u8 = { let _ = *r; }; } } }"
 (:invalid "a block of another type"))

(test-inference-error
 "fn main() {
    match &(return) {
      r => { let a: u8 = { match *r { _ => {} b => {} }; }; }
    }
  }"
 (:invalid "a block of another type"))

(test-inference-error
 "fn main() {
    match &(return) { r => { let a: u8 = { if let _ = *r {}; }; } }
  }"
 (:invalid "a block of another type"))

(test-inference-error
 "fn main() {
    match &mut (return) {
      r => { let y = return; let a: u8 = { *r = y; }; }
    }
  }"
 (:invalid "a block of another type"))

; The placeholder _ in the type of a parameter or of a result (E0121).

(test-inference-error
 "fn f(a: &_) {} fn main() {}"
 (:invalid "the placeholder _ as a type"))

(test-inference-error
 "fn f() -> (u8, _) { (1u8, 2u8) } fn main() {}"
 (:invalid "the placeholder _ as a type"))

; The first coercion of a value of type ! unifies its type (E0308).

(test-inference-error
 "fn main() { let x = loop {}; let y: u8 = x; let z: u16 = x; }"
 (:invalid "an initializer of another type"))

; A tuple index that is not the decimal numeral of an index
; names no field (E0609, E0560, E0026).

(test-inference-error
 "struct S(u8, u16); fn main() { let s = S(1, 2); let x = s.0x1; }"
 (:invalid "an index of no field"))

(test-inference-error
 "struct S(u8, u16); fn main() { let s = S { 0: 1, 0b1: 2 }; }"
 (:invalid "a field that the struct lacks"))

(test-inference-error
 "struct S(u8, u16);
  fn main() { let s = S(1, 2); let S { 0: a, 0x1: b, .. } = s; }"
 (:invalid "a pattern of another type"))

; An integer literal of 2^128 or more (integer literal is too large),
; in an expression, a pattern, and the length of an array [e; n].

(test-inference-error
 "fn main() { let x = 340282366920938463463374607431768211456; }"
 (:invalid "an integer literal too large for every integer type"))

(test-inference-error
 "fn main() {
    match 1 { 340282366920938463463374607431768211456 => {} _ => {} }
  }"
 (:invalid "a pattern of a type other than the scrutinee's"))

(test-inference-error
 "fn main() { let a = [0u8; 340282366920938463463374607431768211456]; }"
 (:invalid "an integer literal too large for every integer type"))
