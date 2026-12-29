; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../adjustments")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

; Tests of the adjustment of crates.
; Each test gives an elaborated crate and the crate that it adjusts to,
; and also checks that the latter type-checks and adjusts to itself,
; so that no dereference in it is implicit.
; rustc 1.87.0 and 1.100.0, in the editions 2021 and 2024,
; make the same MIR of the two crates, up to reborrows,
; or reject both for as many temporaries that are used
; after they are dropped (E0716), which is borrow checking.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun resolved-crate-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error)
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed))))
    (if erp (list (first erp) (third erp)) crate)))

(defun adjusts-to-p (string adjusted)
  (b* ((crate (resolved-crate-of-string string))
       ((unless (rust$::cratep crate)) nil)
       (expected (resolved-crate-of-string adjusted))
       ((unless (rust$::cratep expected)) nil)
       ((mv erp new-crate) (adjust-crate crate))
       ((when erp) nil)
       ((mv erp again) (adjust-crate new-crate))
       ((when erp) nil))
    (and (equal (rust$::crate-erase-info new-crate)
                (rust$::crate-erase-info expected))
         (equal again new-crate))))

(defmacro test-adjusts-to (string adjusted)
  `(assert-event (adjusts-to-p ,string ,adjusted)))

(defmacro test-adjusts-to-itself (string)
  `(assert-event (adjusts-to-p ,string ,string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Nothing to write: explicit dereferences;
; a mutable reference used as a shared one, or reborrowed;
; values that diverge.

(test-adjusts-to-itself
 "struct S { x: u8 }
  fn f(r: &u8) -> u8 { *r }
  fn g(p: &mut S, q: &&u8) -> u8 {
    let a: &mut S = p;
    let b: &S = a;
    (*b).x + **q + f(*q)
  }
  fn h(c: bool) -> u8 {
    let x: u8 = if c { return 1u8; } else { loop {} };
    x
  }
  fn main() {}")

; A let, whose references are dereferenced once, or more often;
; to a mutable reference; and through a mix of the two.

(test-adjusts-to
 "fn main() {
    let mut a: u8 = 1u8;
    let b: &u8 = &&a;
    let c: &u8 = &&&&a;
    let d: &&u8 = &&&&a;
    let e: &u8 = &&mut 2u8;
    let f: &mut u8 = &mut &mut a;
  }"
 "fn main() {
    let mut a: u8 = 1u8;
    let b: &u8 = &**&&a;
    let c: &u8 = &****&&&&a;
    let d: &&u8 = &***&&&&a;
    let e: &u8 = &**&&mut 2u8;
    let f: &mut u8 = &mut **&mut &mut a;
  }")

; Arguments of a function; the value of a return, and the body of a function;
; an assignment.

(test-adjusts-to
 "fn f(x: &u8, y: u8, z: &bool) -> u8 { *x }
  fn g(x: &u8) -> &u8 { return &x; }
  fn h(x: &u8) -> &u8 { &x }
  fn main() {
    let a: u8 = 1u8;
    f(&&a, a, &&&true);
    let mut r: &u8 = &a;
    r = &&a;
  }"
 "fn f(x: &u8, y: u8, z: &bool) -> u8 { *x }
  fn g(x: &u8) -> &u8 { return &**&x; }
  fn h(x: &u8) -> &u8 { &**&x }
  fn main() {
    let a: u8 = 1u8;
    f(&**&&a, a, &***&&&true);
    let mut r: &u8 = &a;
    r = &**&&a;
  }")

; Field accesses, tuple indices, and indexing,
; read, assigned, and borrowed, also in one another.

(test-adjusts-to
 "struct S { x: (u8, [u8; 2]) }
  struct T(u8);
  fn f(r: &S, q: &&S, t: &T) -> u8 {
    r.x.0 + q.x.1[0usize] + t.0
  }
  fn g(r: &mut S, i: &mut [u8; 2], j: &[usize; 1]) {
    r.x.0 = 1u8;
    i[j[0usize]] += 1u8;
    let a: &u8 = &r.x.1[1usize];
    let b: u8 = (&&(1u8, true)).0;
  }
  fn main() {}"
 "struct S { x: (u8, [u8; 2]) }
  struct T(u8);
  fn f(r: &S, q: &&S, t: &T) -> u8 {
    (*r).x.0 + (**q).x.1[0usize] + (*t).0
  }
  fn g(r: &mut S, i: &mut [u8; 2], j: &[usize; 1]) {
    (*r).x.0 = 1u8;
    (*i)[(*j)[0usize]] += 1u8;
    let a: &u8 = &(*r).x.1[1usize];
    let b: u8 = (**(&&(1u8, true))).0;
  }
  fn main() {}")

; A cast, whose operand is coerced, and which is itself dereferenced.

(test-adjusts-to
 "fn main() {
    let a: u8 = 1u8;
    let b: &u8 = &&a as &u8;
    let c: &u8 = &&a as &&u8;
  }"
 "fn main() {
    let a: u8 = 1u8;
    let b: &u8 = &**&&a as &u8;
    let c: &u8 = &**(&&a as &&u8);
  }")

; The elements of tuples and arrays, with and without an expected type.
; Without one, the elements of an array after the first
; are checked with the type of the first,
; so the coercion of a block after it is within the block.

(test-adjusts-to
 "fn main() {
    let a: u8 = 1u8;
    let b: (&u8, u8) = (&&a, a);
    let c: [&u8; 2] = [&&a, { &&a }];
    [&&a, &a];
    [&a, { &&a }];
    [{ &&a }, &a];
    [&a; 2];
    let d: [&u8; 2] = [&&a; 2];
  }"
 "fn main() {
    let a: u8 = 1u8;
    let b: (&u8, u8) = (&**&&a, a);
    let c: [&u8; 2] = [&**&&a, { &**&&a }];
    [&**&&a, &a];
    [&a, { &**&&a }];
    [&**{ &&a }, &a];
    [&a; 2];
    let d: [&u8; 2] = [&**&&a; 2];
  }")

; A block, an if, and a match with an expected type: within the blocks.

(test-adjusts-to
 "fn main() {
    let a: u8 = 1u8;
    let b: &u8 = { &&a };
    let c: &u8 = if true { &&a } else if false { &a } else { &&&a };
    let d: &u8 = match a { 1u8 => &&a, 2u8 if true => { &&a } _ => ({ &&a }) };
    let e: &u8 = 'l: { if true { break 'l &&a; } &&a };
  }"
 "fn main() {
    let a: u8 = 1u8;
    let b: &u8 = { &**&&a };
    let c: &u8 = if true { &**&&a } else if false { &a } else { &***&&&a };
    let d: &u8 = match a {
      1u8 => &**&&a, 2u8 if true => { &**&&a } _ => ({ &**&&a }) };
    let e: &u8 = 'l: { if true { break 'l &**&&a; } &**&&a };
  }")

; The same without an expected type: the whole branch or arm.

(test-adjusts-to
 "fn main() {
    let a: u8 = 1u8;
    *if true { &&a } else { &a };
    *if true { &a } else { &&a };
    *if true { &a } else if false { &&a } else { &&a };
    *match a { 1u8 => { &&a } 2u8 => &&a, _ => &a };
  }"
 "fn main() {
    let a: u8 = 1u8;
    *if true { &**{ &&a } } else { &a };
    *if true { &a } else { &**{ &&a } };
    *if true { &a } else { &**if false { &&a } else { &&a } };
    *match a { 1u8 => &**{ &&a }, 2u8 => &**&&a, _ => &a };
  }")

; The values of breaks: with an expected type;
; without one, where a value is checked with the type of the first,
; through an if and through a borrow;
; and where the first is itself coerced to the type of a later one.
; A labeled block, whose tail is checked without the hint,
; and becomes its final operand when it is coerced.

(test-adjusts-to
 "fn main() {
    let a: u8 = 1u8;
    let b: &u8 = loop { if true { break &&a; } break { &&a }; };
    *loop { if true { break &a; } break { &&a }; };
    *loop { if true { break &a; } break if false { &&a } else { &a }; };
    **loop { if true { break &&a; } break &{ &&a }; };
    *loop { if true { break { &&a }; } break &a; };
    *loop { loop { break; } if true { break &a; } break &&a; };
    *'l: { loop { if true { break 'l &a; } } };
    *'l: { if true { break 'l &a; } if false { &&a } else { &&a } };
  }"
 "fn main() {
    let a: u8 = 1u8;
    let b: &u8 = loop { if true { break &**&&a; } break { &**&&a }; };
    *loop { if true { break &a; } break { &**&&a }; };
    *loop { if true { break &a; } break if false { &**&&a } else { &a }; };
    **loop { if true { break &&a; } break &{ &**&&a }; };
    *loop { if true { break &**{ &&a }; } break &a; };
    *loop { loop { break; } if true { break &a; } break &**&&a; };
    *'l: { loop { if true { break 'l &a; } } };
    *'l: { if true { break 'l &a; } &**if false { &&a } else { &&a } };
  }")

; The values of breaks that do not fit the hint of the first value,
; and are adjusted without it: through the borrows of a block,
; and in the branch of an if whose type does not coerce to the hint.
; The judgment of typing accepts these crates; rustc rejects them,
; since it checks these values with the type of the first (E0308).

(test-adjusts-to
 "fn main() {
    let a: u8 = 1u8;
    ***loop { if true { break &&&a; } break & &mut { &&&a }; };
    ***loop { if true { break &&&a; } break { & &mut { &&&a } }; };
  }"
 "fn main() {
    let a: u8 = 1u8;
    ***loop { if true { break &&&a; } break &***& &mut { &&&a }; };
    ***loop { if true { break &&&a; } break { &***& &mut { &&&a } }; };
  }")

(test-adjusts-to
 "fn main() {
    let mut a: u8 = 1u8;
    let b: u8 = 2u8;
    *loop {
      if true { break &mut a; }
      if true { break &b; }
      break if true { &mut &mut 3u8 } else { & &mut 4u8 };
    };
  }"
 "fn main() {
    let mut a: u8 = 1u8;
    let b: u8 = 2u8;
    *loop {
      if true { break &mut a; }
      if true { break &b; }
      break &**if true { &mut &mut 3u8 } else { & &mut 4u8 };
    };
  }")

; Struct expressions, with a shorthand, a tuple index, and a base,
; and constructors that are called.
; R0 has no lifetimes, so no struct or variant has a field
; of a reference type, and the only coercions here are from the type !.

(test-adjusts-to-itself
 "struct S { x: u8, y: bool }
  struct T(u8, bool);
  fn main() {
    let x: u8 = 1u8;
    let s: S = S { x, y: loop {} };
    let t: T = T { 0: x, 1: true };
    let u: S = S { x: 2u8, ..s };
    let v: T = T(x, loop {});
  }")

; Conditions, scrutinees, guards, and the statements of loops.

(test-adjusts-to
 "fn f(r: &(bool, u8)) {
    if r.0 {}
    while r.0 { r.1; continue; }
    if let 1u8 = r.1 {}
    while let 1u8 = r.1 { break; }
    match r.1 { 1u8 if r.0 => {} _ => {} }
    r.0 && r.0 || !r.0;
    r.1 + r.1 < r.1;
    [r.1, r.1][r.1 as usize];
  }
  fn main() {}"
 "fn f(r: &(bool, u8)) {
    if (*r).0 {}
    while (*r).0 { (*r).1; continue; }
    if let 1u8 = (*r).1 {}
    while let 1u8 = (*r).1 { break; }
    match (*r).1 { 1u8 if (*r).0 => {} _ => {} }
    (*r).0 && (*r).0 || !(*r).0;
    (*r).1 + (*r).1 < (*r).1;
    [(*r).1, (*r).1][(*r).1 as usize];
  }
  fn main() {}")
