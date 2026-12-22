; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../rustc100-abstract-syntax-spans")
(include-book "../parser-entry-points")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The spans of rustc's tree of a text in ASCII, as a crate,
; mapped to the shape of rustc 1.100.0
; with the spans that rustc 1.100.0's parser gives it,
; in order; or :fail.
; The text is parsed in rustc 1.100.0.

(defun spans-of (string)
  (b* ((parsed (parse-bytes (acl2::string=>nats string)
                            (rust::edition-2024)
                            (rust::version-1.100.0)
                            "t"))
       ((when (reserrp parsed)) :fail)
       ((mv erp crate) (crate-to-rustc100-with-spans
                        (parsed-unit->crate parsed)
                        (parsed-unit->unit parsed)))
       ((when erp) :fail))
    (rustc100-crate-collect-spans crate)))

(defun offsets-list (pairs)
  (if (atom pairs)
      nil
    (cons (rustc100-span-offsets (first (car pairs)) (second (car pairs)))
          (offsets-list (cdr pairs)))))

; The spans given by their start and end, which rustc 1.100.0 gives,
; are among the spans of the text.

(defmacro test-has-spans (string &rest pairs)
  `(assert-event (b* ((spans (spans-of ,string)))
                   (and (rustc100-span-listp spans)
                        (subsetp-equal (offsets-list ',pairs) spans)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;   fn f(self: Box<Self>) -> u8 { a.b() + c }
;   0    5    10   15   20   25   30   35   40

(test-has-spans "fn f(self: Box<Self>) -> u8 { a.b() + c }"
                (0 27)    ; the signature, to the token before the body
                (4 4)     ; the generic parameters, which are not written
                (5 9)     ; the parameter self: Box<Self>, without its type
                (32 35)   ; the method call, from the name of the method
                (36 37))  ; the operator +

;   unsafe fn g() { unsafe { h() } }
;   0    5    10   15   20   25   30

(test-has-spans "unsafe fn g() { unsafe { h() } }"
                (0 13)    ; the signature, with the qualifier
                (16 30))  ; the block of unsafe, with the keyword

;   impl<T> S<T> { fn m(&self) {} }
;   0    5    10   15   20   25

(test-has-spans "impl<T> S<T> { fn m(&self) {} }"
                (4 7)     ; the generic parameters of the implementation
                (20 25)   ; the parameter &self, and its type
                (21 25))  ; the identifier self, and its type ImplicitSelf

;   fn f(x: u8) { let y = [x][0]; z = |a| a; }
;   0    5    10   15   20   25   30   35   40

(test-has-spans "fn f(x: u8) { let y = [x][0]; z = |a| a; }"
                (11 11)   ; the where clause and the return type, not written
                (25 28)   ; the brackets of the index
                (32 33)   ; the = of the assignment
                (35 36))  ; the inferred type of the parameter a

;   struct S { x: u8 }
;   0    5    10   15

(test-has-spans "struct S { x: u8 }"
                (8 8)     ; the generic parameters and the where clause
                (11 11))  ; the inherited visibility of the field

;   type F = dyn Fn(u8) -> u8;
;   0    5    10   15   20   25

(test-has-spans "type F = dyn Fn(u8) -> u8;"
                (13 25)   ; the parenthesized arguments, from the name
                (15 19))  ; their inputs

;   pub(crate) fn f<T: ?Sized, const N: usize>(x: &&T) {}
;   0    5    10   15   20   25   30   35   40   45   50

(test-has-spans "pub(crate) fn f<T: ?Sized, const N: usize>(x: &&T) {}"
                (4 9)     ; the path crate of the visibility
                (17 18)   ; the : of the parameter T
                (19 20)   ; the ? of the bound
                (27 41)   ; the parameter N, in its kind
                (47 49))  ; the inner reference of &&T

;   fn g() { let s: u8 = 0; s += 1; let c = async move || s; }
;   0    5    10   15   20   25   30   35   40   45   50   55

(test-has-spans "fn g() { let s: u8 = 0; s += 1; let c = async move || s; }"
                (14 15)   ; the : of the let statement
                (26 28)   ; the operator +=
                (40 45)   ; the async of the closure
                (46 50)   ; its move
                (51 53)   ; its parameters
                (40 53)   ; its declaration
                (53 53))  ; its return type, which is not written

;   fn g(c: u8) { if let Some(z) = c { loop {} } }
;   0    5    10   15   20   25   30   35   40   45

(test-has-spans "fn g(c: u8) { if let Some(z) = c { loop {} } }"
                (17 32)   ; the let of the condition
                (35 39))  ; the keyword loop

;   #![allow(x)] use a::{b, c}; mod m { #![allow(y)] fn f() {} }
;   0    5    10   15   20   25   30   35   40   45   50   55

(test-has-spans "#![allow(x)] use a::{b, c}; mod m { #![allow(y)] fn f() {} }"
                (0 60)    ; the text of the crate
                (13 13)   ; where the prelude goes, after the inner attributes
                (20 26)   ; the trees in braces
                (36 60)   ; the text of the module m
                (49 49))  ; where its prelude goes

;   extern "C" fn e() {} type T = <u8>::X; type U = ::a::B;
;   0    5    10   15   20   25   30   35   40   45   50

(test-has-spans "extern \"C\" fn e() {} type T = <u8>::X; type U = ::a::B;"
                (0 10)    ; extern with its ABI
                (27 27)   ; the where clause of T before =, not written
                (33 34)   ; the > of the qualified self type
                (37 37)   ; the where clause of T after the type, not written
                (48 48))  ; the segment {{root}} of ::a::B

;   unsafe impl Send for S {} trait Tr: Copy { type A; const C: u8; }
;   0    5    10   15   20   25   30   35   40   45   50   55   60

(test-has-spans
 "unsafe impl Send for S {} trait Tr: Copy { type A; const C: u8; }"
 (0 6)     ; the unsafe of the implementation
 (40 40)   ; the where clause of the trait, after its bounds
 (49 49)   ; the where clauses of the type A
 (62 62))  ; the where clause of the constant C, after its type

;   unsafe extern "C" { safe fn h(); unsafe static mut X: u8; }
;   0    5    10   15   20   25   30   35   40   45   50   55

(test-has-spans "unsafe extern \"C\" { safe fn h(); unsafe static mut X: u8; }"
                (0 6)     ; the unsafe of the block
                (7 13)    ; its extern
                (20 24)   ; the safe of the function h
                (33 39))  ; the unsafe of the static X

;   const fn k(x: u8) -> u8 { match x { 1 | -2 => 0, 3..=5 => 1, _ => 2 } }
;   0    5    10   15   20   25   30   35   40   45   50   55   60   65   70

(test-has-spans
 "const fn k(x: u8) -> u8 { match x { 1 | -2 => 0, 3..=5 => 1, _ => 2 } }"
 (0 5)     ; the const of the function
 (36 37)   ; the literal of the pattern 1
 (40 42)   ; the negation of the pattern -2
 (41 42)   ; its literal
 (50 53))  ; the ..= of the range pattern

;   #[path = "x"] #[unsafe(no_mangle)] fn p(f: unsafe fn(u8)) {}
;   0    5    10   15   20   25   30   35   40   45   50   55

(test-has-spans "#[path = \"x\"] #[unsafe(no_mangle)] fn p(f: unsafe fn(u8)) {}"
                (7 8)     ; the = of the attribute
                (16 22)   ; the unsafe of the attribute
                (43 56)   ; the declaration of the function type
                (43 49)   ; its unsafe
                (53 55)   ; the pattern of its parameter, which has no name
                (56 56))  ; its return type, which is not written

;   fn q(S { a }: S) { a.await; }
;   0    5    10   15   20   25

(test-has-spans "fn q(S { a }: S) { a.await; }"
                (9 10)    ; the pattern of the field a, in the shorthand
                (21 26))  ; the keyword await

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Spans that rustc 1.100.0's tree has and rustc 1.87.0's does not.

;   fn f(x: u8) { match x { a if a > 1 => {} _ => {} } }
;   0    5    10   15   20   25   30   35   40   45   50

(test-has-spans "fn f(x: u8) { match x { a if a > 1 => {} _ => {} } }"
                (26 34))  ; the guard, from if

;   fn g(s: S) { match s { S { a, .. } if let Some(b) = a && b => {} _ => {} } }
;   0    5    10   15   20   25   30   35   40   45   50   55   60   65   70

(test-has-spans
 "fn g(s: S) { match s { S { a, .. } if let Some(b) = a && b => {} _ => {} } }"
 (30 32)   ; the .. of the struct pattern
 (35 58))  ; the guard, a let chain, from if

;   trait T {} pub unsafe trait U {} pub(crate) trait V {}
;   0    5    10   15   20   25   30   35   40   45   50

(test-has-spans "trait T {} pub unsafe trait U {} pub(crate) trait V {}"
                (15 15)   ; the impl restriction of U, at unsafe
                (44 44))  ; the impl restriction of V, at trait

;   use a::*; use ::{b, c::*}; use {d, e};
;   0    5    10   15   20   25   30   35

(test-has-spans "use a::*; use ::{b, c::*}; use {d, e};"
                (7 8)     ; the * of a::*
                (14 14)   ; the prefix of ::{b, c::*}, at ::
                (16 25)   ; its trees in braces
                (23 24)   ; the * of c::*
                (31 37))  ; the trees in braces of {d, e}

;   unsafe impl !Tr for S {} impl S {}
;   0    5    10   15   20   25   30

(test-has-spans "unsafe impl !Tr for S {} impl S {}"
                (0 6)     ; the unsafe of the header of the implementation
                (12 13))  ; its !

;   type A<T> where T: Copy = u8 where T: Clone; type B = u8;
;   0    5    10   15   20   25   30   35   40   45   50   55

(test-has-spans "type A<T> where T: Copy = u8 where T: Clone; type B = u8;"
                (10 23)   ; the where clause of A before =
                (29 43)   ; the where clause of A after its type
                (51 51)   ; the where clause of B before =, not written
                (56 56))  ; the where clause of B after its type, not written

;   async fn h() {} type F = dyn Fn(u8, u16) -> u8;
;   0    5    10   15   20   25   30   35   40   45

(test-has-spans "async fn h() {} type F = dyn Fn(u8, u16) -> u8;"
                (0 5)     ; the marker async of the function
                (32 34)   ; the parameter u8 of Fn, and its missing pattern
                (36 39))  ; the parameter u16

;   type G = (?Sized) + Sync; type H = (for<'a> Fn(&'a u8)) + Send;
;   0    5    10   15   20   25   30   35   40   45   50   55   60

(test-has-spans
 "type G = (?Sized) + Sync; type H = (for<'a> Fn(&'a u8)) + Send;"
 (10 16)   ; the first bound of G, without its parentheses
 (36 54))  ; the first bound of H, without its parentheses

;   fn k<const N: usize = 3>() { let x = 1; x += 2; }
;   0    5    10   15   20   25   30   35   40   45

(test-has-spans "fn k<const N: usize = 3>() { let x = 1; x += 2; }"
                (5 23)    ; the parameter N, with its default, in its kind
                (42 44))  ; the operator +=
