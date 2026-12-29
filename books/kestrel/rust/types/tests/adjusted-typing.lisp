; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../adjusted-typing")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

; Tests of the judgment of typing for adjusted crates,
; and of the function that computes the typings of an adjusted crate.
; Most tests give an elaborated crate, which is adjusted here:
; the judgment accepts the adjusted crate with the typings that are computed.
; Others change the crate or the typings, and the judgment rejects them.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Coercions that an adjusted crate does not write.

(defconst *u8* (type-integer (integer-type-u8)))
(defconst *&u8* (make-type-reference :mut nil :type *u8*))
(defconst *&mut-u8* (make-type-reference :mut t :type *u8*))
(defconst *&&u8* (make-type-reference :mut nil :type *&u8*))
(defconst *&&mut-u8* (make-type-reference :mut nil :type *&mut-u8*))

(assert-event (implicitly-coercible-p *u8* *u8*))
(assert-event (implicitly-coercible-p (type-never) *u8*))
(assert-event (implicitly-coercible-p (type-never) *&u8*))
(assert-event (implicitly-coercible-p *&mut-u8* *&u8*))

(assert-event (not (implicitly-coercible-p *u8* (type-never))))
(assert-event (not (implicitly-coercible-p *u8* (type-bool))))
(assert-event (not (implicitly-coercible-p *&u8* *&mut-u8*)))
(assert-event (not (implicitly-coercible-p *&&u8* *&u8*)))
(assert-event (not (implicitly-coercible-p *&&mut-u8* *&u8*)))
(assert-event (not (implicitly-coercible-p *&&mut-u8* *&&u8*)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The crate of a text, whose names are resolved, and its typings;
; no crate if it is not well typed, or has patterns that are not valid.

(defun typed-crate-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test"))
       ((unless (rust$::parsed-unitp parsed)) (mv nil nil))
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) (mv nil nil))
       ((mv erp typings) (check-crate crate))
       ((when erp) (mv nil nil))
       ((when (check-crate-patterns crate typings)) (mv nil nil)))
    (mv crate typings)))

(defun adjusted-typed-p (string)
  (b* (((mv crate typings) (typed-crate-of-string string)))
    (and crate
         (adjusted-crate-typing-p (crate-adjust crate typings)
                                  (crate-adjusted-typings crate typings)))))

(defmacro test-adjusted-typed (string)
  `(assert-event (adjusted-typed-p ,string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The typings of a small crate, in full:
; the initializer &&a of b becomes &**&&a.
; The typing of a block has that of its tail first,
; or the default one if it has none.

(defmacro typing-node (type &rest parts)
  `(make-adjusted-typing :type ,type :diverges nil :parts (list ,@parts)))

(defconst *typing-of-&&a*
  (typing-node *&&u8* (typing-node *u8*)))

(defconst *typing-of-&**&&a*
  (typing-node *&u8* (typing-node *u8* (typing-node *&u8* *typing-of-&&a*))))

(assert-event
 (b* (((mv crate typings)
       (typed-crate-of-string
        "fn main() { let a: u8 = 1u8; let b: &u8 = &&a; }")))
   (equal (crate-adjusted-typings crate typings)
          (list (typing-node (type-unit)
                             (default-adjusted-typing)
                             (typing-node (type-unit) (typing-node *u8*))
                             (typing-node (type-unit) *typing-of-&**&&a*))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Each kind of expression.

(test-adjusted-typed
 "fn f() -> u32 {
    let x: u8 = 1u8 + 2u8 * 3u8;
    let y: bool = x < 7u8 && !false || x == 7u8;
    let z: i64 = -(x as i64) >> 1u32;
    let c: char = 'a';
    let n: u32 = c as u32 + (y as u32) + (65u8 as char as u32);
    n + (z as u32)
  }
  fn main() {}")

(test-adjusted-typed
 "struct P { x: i32, y: i32 }
  struct T(u8, bool);
  struct U;
  enum E { A, B(u8), C { z: char } }
  fn f(p: &P, t: T, e: E) -> i32 {
    let q: P = P { x: p.y, ..P { x: 1i32, y: 2i32 } };
    let u: U = U;
    let v: T = T { 0: 1u8, 1: true };
    let n: u8 = match e { E::A => t.0, E::B(m) => m, E::C { z } => z as u8 };
    let x: i32 = 1i32;
    let r: P = P { y: 2i32, x };
    q.x + p.x + (n as i32)
  }
  fn main() {}")

(test-adjusted-typed
 "fn f(a: [u8; 3], r: &&[u8; 3]) -> u8 {
    let b: [u8; 4] = [0u8; 4];
    let t: (u8, (bool, char)) = (a[0usize], (true, 'x'));
    let e: [bool; 0] = [];
    if (t.1).0 { b[1usize] + r[2usize] } else { t.0 }
  }
  fn main() {}")

(test-adjusted-typed
 "fn f(n: u32) -> u32 {
    let mut i: u32 = 0u32;
    let mut s: u32 = 0u32;
    while i < n { s += i; i += 1u32; if s == 9u32 { continue; } }
    let v: u32 = loop { if s > 10u32 { break s; } s += 1u32; };
    let w: u32 = 'outer: loop { loop { break 'outer 5u32; } };
    let x: u32 = 'b: { if v > w { break 'b v; } w };
    if x == 0u32 { return 0u32; }
    x
  }
  fn main() {}")

; A mutable reference used as a shared one.

(test-adjusted-typed
 "fn f(c: bool, a: &mut u8, b: &u8) -> u8 {
    let r: &u8 = if c { a } else { b };
    let s: (&u8, [&u8; 2]) = (&mut 1u8, [&mut 2u8, b]);
    *r + *s.0
  }
  fn main() {}")

; Dereferences written by adjusting, in each place that coerces.

(test-adjusted-typed
 "struct S { x: (u8, [u8; 2]) }
  fn f(x: &u8, y: u8) -> u8 { *x }
  fn g(x: &u8) -> &u8 { return &x; }
  fn h(x: &u8) -> &u8 { &x }
  fn i(r: &mut S, q: &&S, i: &mut [u8; 2], j: &[usize; 1]) -> u8 {
    r.x.0 = 1u8;
    i[j[0usize]] += 1u8;
    q.x.1[0usize]
  }
  fn main() {
    let a: u8 = 1u8;
    f(&&a, a);
    let mut r: &u8 = &a;
    r = &&a;
    let b: &u8 = &&a as &u8;
    let c: &u8 = &&a as &&u8;
    let d: (&u8, [&u8; 2]) = (&&a, [&&a, { &&a }]);
    let e: [&u8; 2] = [&&a; 2];
    let g: &u8 = if true { &&a } else if false { &a } else { &&&a };
    let h: &u8 = match a { 1u8 => &&a, 2u8 if true => { &&a } _ => &&&a };
    let i: &u8 = 'l: { if true { break 'l &&a; } &&a };
  }")

(test-adjusted-typed
 "fn main() {
    let a: u8 = 1u8;
    *if true { &&a } else { &a };
    *if true { &a } else if false { &&a } else { &&a };
    *match a { 1u8 => { &&a } 2u8 => &&a, _ => &a };
    *loop { if true { break &a; } break if false { &&a } else { &a }; };
    **loop { if true { break &&a; } break &{ &&a }; };
    *loop { if true { break { &&a }; } break &a; };
    *'l: { if true { break 'l &a; } if false { &&a } else { &&a } };
  }")

; Values of breaks that do not fit the hint of the first one.

(test-adjusted-typed
 "fn f(c: bool) {
    let mut a: u8 = 1u8;
    ***loop { if c { break &&&a; } break & &mut { &&&a }; };
    *loop {
      if c { break &mut a; }
      if c { break &2u8; }
      break if c { &mut &mut 3u8 } else { & &mut 4u8 };
    };
  }
  fn main() {}")

; Patterns: of a let, of parameters, of arms with and without a guard,
; and of an if let and a while let.

(test-adjusted-typed
 "enum E { A(u8), B }
  fn f((a, b): (u8, bool), &c: &u8) -> u8 {
    let [d, .., e]: [u8; 4] = [a, c, c, a];
    let r: &E = &E::A(1u8);
    if let &E::A(ref x) = r { let y: &u8 = x; }
    while let E::B = *r {}
    match (*r, b) {
      (E::A(x), true) if x == d => x,
      (E::A(x), _) => x,
      (E::B, true | false) => e
    }
  }
  fn main() {}")

; Divergence: after a jump, a block has any type;
; a call that does not return; a loop without a break;
; and a place of the type !, which is matched without arms.

(test-adjusted-typed
 "enum Void {}
  fn f() -> ! { loop {} }
  fn g(c: bool) -> u8 {
    let x: u8 = if c { return 1u8; } else { f() };
    let y: (u8, bool) = (x, return 2u8);
  }
  fn h(r: &!, v: &Void) -> u8 { let x: u8 = *r; }
  fn i(r: &!, v: &Void) -> u8 { match *v {} }
  fn j(r: &!) -> u8 { match *r {} }
  fn k(c: bool) -> u8 { while { if c { return 1u8; } true } {} 2u8 }
  fn l() -> u8 { loop { (return 1u8, 2u8); } }
  fn main() {}")

; A labeled block that diverges, since no break leaves it,
; one that a break leaves, and one with a break of the type !.

(test-adjusted-typed
 "fn f() -> u8 { 'a: { return 1u8; 2u8 }; }
  fn g(c: bool) -> u8 { 'a: { if c { break 'a 1u8; } return 2u8; } }
  fn h() -> u8 { 'a: { break 'a return 1u8; } }
  fn main() {}")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates that are not adjusted: the typings that are computed
; are those of the adjusted crate, and the elaborated crate is rejected.

(defun not-adjusted-rejected-p (string)
  (b* (((mv crate typings) (typed-crate-of-string string)))
    (and crate
         (not (adjusted-crate-typing-p crate
                                       (crate-adjusted-typings crate
                                                               typings))))))

(assert-event
 (not-adjusted-rejected-p
  "fn main() { let a: u8 = 1u8; let b: &u8 = &&a; }"))

(assert-event
 (not-adjusted-rejected-p
  "struct S { a: u8 } fn f(s: &S) -> u8 { s.a } fn main() {}"))

; A crate with the typings of another one.

(defun other-typings-rejected-p (string other)
  (b* (((mv crate1 typings1) (typed-crate-of-string string))
       ((mv crate2 typings2) (typed-crate-of-string other)))
    (and crate1
         crate2
         (not (adjusted-crate-typing-p (crate-adjust crate1 typings1)
                                       (crate-adjusted-typings crate2
                                                               typings2))))))

(defmacro test-other-typings-rejected (string other)
  `(assert-event (other-typings-rejected-p ,string ,other)))

(test-other-typings-rejected
 "fn main() { let a: u8 = 1u8; }"
 "fn main() { let a: u16 = 1u16; }")

(test-other-typings-rejected
 "fn main() { let a: u8 = 1u8; }"
 "fn main() { let a: u8 = 1u8; let b: u8 = 1u8; }")

(test-other-typings-rejected
 "fn main() { (1u8, 2u8); }"
 "fn main() { (1u8,); }")

(test-other-typings-rejected
 "fn main() { [1u8, 2u8]; }"
 "fn main() { [1u8]; }")

(test-other-typings-rejected
 "fn f() -> u8 { loop { break 1u8; } } fn main() {}"
 "fn f() -> u8 { loop {} } fn main() {}")

(test-other-typings-rejected
 "fn f() -> u8 { 'a: { break 'a 1u8; } } fn main() {}"
 "fn f() -> u8 { 'a: { return 1u8; } } fn main() {}")

(test-other-typings-rejected
 "fn f(c: bool) -> u8 { if c { 1u8 } else { return 2u8; } } fn main() {}"
 "fn f(c: bool) -> u8 { if c { return 1u8; } else { return 2u8; } }
  fn main() {}")

(test-other-typings-rejected
 "fn f() -> u8 { match 1u8 { x => x } } fn main() {}"
 "fn f() -> u8 { match 1u8 { x => return x } } fn main() {}")

; A typing of an array with a part that is not one of its elements,
; which would say that the array diverges, is rejected.
; Otherwise the blocks { []; } and { [1u8; 2]; } would have any type.

(defun array-with-other-part-rejected-p (string)
  ; The first function of the crate returns the array.
  (b* (((mv crate typings) (typed-crate-of-string string))
       ((unless crate) nil)
       (env (crate-env crate (crate-signatures crate) nil))
       (body (rust$::block-expression-option-some->val
              (rust$::function->body
               (car (rust$::crate->items (crate-adjust crate typings))))))
       (array (rust$::expression-option-some->val (block-tail body)))
       (body-typing (car (crate-adjusted-typings crate typings)))
       (typing (adjusted-part 0 (adjusted-typing->parts body-typing)))
       (never (make-adjusted-typing :type (type-never)
                                    :diverges t
                                    :parts nil))
       (other (change-adjusted-typing
               typing
               :diverges t
               :parts (append (adjusted-typing->parts typing)
                              (list never)))))
    (and (rust$::expression-case array :array-expression)
         (adjusted-expression-typing-p array typing env)
         (not (adjusted-expression-typing-p array other env)))))

(assert-event
 (array-with-other-part-rejected-p
  "fn f() -> [u8; 1] { [1u8] } fn main() {}"))

(assert-event
 (array-with-other-part-rejected-p
  "fn f() -> [u8; 2] { [1u8; 2] } fn main() {}"))

(assert-event
 (array-with-other-part-rejected-p
  "fn f() -> [u8; 0] { [] } fn main() {}"))
