; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../pattern-checker")
(include-book "../inference")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

; Tests of the values of the types and of the literals in patterns;
; then tests of the checker of patterns on crates.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A literal in a pattern has its value modulo the range of its type.

(assert-event (equal (integer-wrap 256 (integer-type-u8)) 0))
(assert-event (equal (integer-wrap -129 (integer-type-i8)) 127))
(assert-event (equal (integer-wrap -128 (integer-type-i8)) -128))
(assert-event
 (equal (integer-wrap 18446744073709551616 (integer-type-usize)) 0))

; The code points of character literals, escaped or not,
; with the text in UTF-8.

(defun char-lit-of-text (text)
  (rust$::make-char-lit :byte nil :text text :suffix ""))

(assert-event (equal (char-lit-code (char-lit-of-text "a")) 97))
(assert-event (equal (char-lit-code (char-lit-of-text "\\n")) 10))
(assert-event (equal (char-lit-code (char-lit-of-text "\\x7F")) 127))
(assert-event (equal (char-lit-code (char-lit-of-text "\\u{1F600}")) #x1f600))
(assert-event (equal (char-lit-code (char-lit-of-text "\\u{10_FFFF}"))
                     #x10ffff))
(assert-event
 (equal (char-lit-code
         (char-lit-of-text (coerce (list (code-char #xc3) (code-char #xa9))
                                   'string)))
        #xe9))

; The values of usize and isize are unbounded;
; char has no surrogates.

(defconst *no-sigs*
  (make-signatures :functions nil :structs nil :enums nil))

(assert-event
 (value-of-type-p (match-value-integer 18446744073709551616)
                  (type-integer (integer-type-usize))
                  t
                  *no-sigs*))

(assert-event
 (not (value-of-type-p (match-value-integer 256)
                       (type-integer (integer-type-u8))
                       t
                       *no-sigs*)))

(assert-event
 (not (value-of-type-p (match-value-integer #xd800) (type-char) t *no-sigs*)))

; ! has no values at a valid place, and the invalid value at another,
; which a reference refers to.

(assert-event
 (not (value-of-type-p (match-value-invalid) (type-never) t *no-sigs*)))

(assert-event
 (value-of-type-p (match-value-reference (match-value-invalid))
                  (make-type-reference :mut nil :type (type-never))
                  t
                  *no-sigs*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Each test of a crate parses it, resolves its names, infers its types,
; and checks its elaboration with the type checker
; and then with the checker of patterns,
; in the versions 1.87.0 and 1.100.0 and the editions 2021 and 2024,
; unless it gives some of them.
; A test gives :ok, or the keyword and the description of the error
; of the checker of patterns, which for a missing pattern
; names a witness (e0004 and e0005 below).
; rustc 1.87.0 and 1.100.0 accept the crates of the tests with :ok,
; and reject the others with the error codes of their descriptions
; (or a literal out of range), in the same versions and editions.

(defconst *versions-and-editions*
  (list (list (version-1.87.0) (edition-2021))
        (list (version-1.87.0) (edition-2024))
        (list (version-1.100.0) (edition-2021))
        (list (version-1.100.0) (edition-2024))))

(defun patterns-test-result (string version edition)
  (b* ((parsed (rust$::parse-utf-8-string string edition version "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error)
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) :resolution-error)
       ((mv erp itypings) (infer-crate crate version edition))
       ((when erp) :inference-error)
       (elaborated (crate-elaborate crate itypings))
       ((mv erp typings) (check-crate elaborated))
       ((when erp) :typing-error)
       (erp (check-crate-patterns elaborated typings)))
    (if erp
        (list (first erp) (third erp))
      :ok)))

(defun patterns-test-in-p (string expected combos)
  (or (endp combos)
      (and (equal (patterns-test-result string
                                        (first (car combos))
                                        (second (car combos)))
                  expected)
           (patterns-test-in-p string expected (cdr combos)))))

(defmacro test-patterns (string expected
                         &optional (combos '*versions-and-editions*))
  `(assert-event (patterns-test-in-p ,string ,expected ,combos)))

(defun e0004 (witness)
  (list :invalid
        (str::cat "a match whose arms are not exhaustive (E0004): "
                  "pattern " witness " not covered")))

(defun e0005-let (witness)
  (list :invalid
        (str::cat "a refutable pattern in a local binding (E0005): "
                  "pattern " witness " not covered")))

(defun e0005-param (witness)
  (list :invalid
        (str::cat "a refutable pattern in a function argument (E0005): "
                  "pattern " witness " not covered")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Exhaustive matches and irrefutable patterns.

; The variants of an enumeration, with patterns of structs and tuples
; within them; bindings and wildcards match anything.

(test-patterns
 "enum E { A(u8, bool), B { x: char }, C }
  fn f(e: E) -> u8 {
    match e {
      E::A(0, _) => 0,
      E::A(_, true) => 1,
      E::A(n, false) => n,
      E::B { x: 'a' } => 2,
      E::B { .. } => 3,
      E::C => 4,
    }
  }
  fn main() {}"
 :ok)

; Integers over their ranges; usize and isize as if unbounded.

(test-patterns
 "fn f(x: u8, y: i8, z: usize, w: isize) {
    match x { 0..=9 => {} 10..=255 => {} }
    match y { -128..=-1 => {} 0 => {} 1..=127 => {} }
    match z { 0..=9 => {} 10.. => {} }
    match w { ..=0 => {} 1.. => {} }
  }
  fn main() {}"
 :ok)

(test-patterns
 "fn f(x: u8) { match x { 0..=254 => {} } }
  fn main() {}"
 (e0004 "255_u8"))

(test-patterns
 "fn f(x: usize) { match x { 0..=18446744073709551615 => {} } }
  fn main() {}"
 (e0004 "usize::MAX.."))

(test-patterns
 "fn f(x: isize) {
    match x { -9223372036854775808..=9223372036854775807 => {} }
  }
  fn main() {}"
 (e0004 "..isize::MIN"))

; char without the surrogates.

(test-patterns
 "fn f(c: char) {
    match c { '\\0'..='\\u{D7FF}' => {} '\\u{E000}'..='\\u{10FFFF}' => {} }
  }
  fn main() {}"
 :ok)

(test-patterns
 "fn f(c: char) {
    match c { '\\0'..='\\u{D7FE}' => {} '\\u{E000}'..='\\u{10FFFF}' => {} }
  }
  fn main() {}"
 (e0004 "'\\u{D7FF}'"))

; The witness of a missing variant has the fields of the variant,
; and those of a struct are named.

(test-patterns
 "enum Foo { Bar { bar: Bar, id: usize } }
  enum Bar { A, B, C }
  fn f(f: Foo) {
    match f {
      Foo::Bar { bar: Bar::A, .. } => (),
      Foo::Bar { bar: Bar::B, .. } => (),
    }
  }
  fn main() {}"
 (e0004 "Foo::Bar { bar: Bar::C, id: _ }"))

(test-patterns
 "struct P { x: u8, y: bool }
  fn f(p: P) { match p { P { x: 0, y } => {} P { y: true, .. } => {} } }
  fn main() {}"
 (e0004 "P { x: 1_u8, y: false }"))

; Tuples, nested.

(test-patterns
 "fn f(x: (u8, (bool, char))) {
    match x { (_, (true, _)) => {} (0..=9, (false, _)) => {} }
  }
  fn main() {}"
 (e0004 "(10_u8, (false, _))"))

; Alternatives.

(test-patterns
 "fn f(x: (bool, bool)) {
    match x { (true, _) | (_, true) => {} (false, false) => {} }
  }
  fn main() {}"
 :ok)

(test-patterns
 "fn main() { let (0 | (1 | 2)) = 0; }"
 (e0005-let "-2147483648_i32"))

; Arrays, by their prefixes and suffixes, even of a large length.

(test-patterns
 "fn f(a: [bool; 3]) {
    match a { [true, ..] => {} [.., false] => {} [false, _, true] => {} }
  }
  fn main() {}"
 :ok)

(test-patterns
 "fn f(a: [bool; 3]) { match a { [true, ..] => {} [.., false] => {} } }
  fn main() {}"
 (e0004 "[false, .., true]"))

(test-patterns
 "fn f(a: [u8; 2]) { match a { [0, _] => {} [_, 0] => {} } }
  fn main() {}"
 (e0004 "[1_u8, 1_u8]"))

(test-patterns
 "fn f(a: &[u8; 18446744073709551615]) {
    match a { &[0, .., 0] => {} &[_, ..] => {} }
  }
  fn main() {}"
 :ok)

; References, and the default binding modes,
; which the elaborated crate writes as reference patterns.

(test-patterns
 "enum O { S(u8), N }
  fn f(o: &O, x: &&u8) {
    match o { O::S(n) => {} O::N => {} }
    match x { &&0 => {} &&(1..) => {} }
  }
  fn main() {}"
 :ok)

(test-patterns
 "enum O { S(u8), N }
  fn f(o: &O) { match o { O::S(0) => {} O::N => {} } }
  fn main() {}"
 (e0004 "&O::S(1_u8)"))

; The arms with guards do not count.

(test-patterns
 "fn f(x: bool) { match x { _ if x => {} } }
  fn main() {}"
 (e0004 "_"))

(test-patterns
 "fn f(x: bool) { match x { _ if x => {} _ => {} } }
  fn main() {}"
 :ok)

; The patterns of let and of parameters are irrefutable;
; those of if let and while let need not be.

(test-patterns
 "enum Thing { Foo(u8), Bar, Baz }
  fn main() { let Thing::Foo(y) = Thing::Foo(1); }"
 (e0005-let "Thing::Bar"))

(test-patterns
 "fn f((a, 0): (u8, u8)) {}
  fn main() {}"
 (e0005-param "(_, 1_u8)"))

(test-patterns
 "struct P(u8, bool);
  fn f(P(a, b): P, x: u8) {
    let P(c, d) = P(a, b);
    if let 0..=9 = x {}
    while let 10.. = x { break; }
  }
  fn main() {}"
 :ok)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types without values, at places known to be valid and at others.

; At a valid place, a type without values needs no patterns,
; nor does a variant with a field of such a type.

(test-patterns
 "enum Void {}
  enum E { A(Void), B }
  struct S { v: Void }
  fn f(x: (u8, Void), e: E, s: S, a: [Void; 1]) {
    match x {}
    let E::B = e;
    match s {}
    match a {}
  }
  fn g(E::B: E) {}
  fn main() {}"
 :ok)

; Behind a reference, the place may hold invalid data,
; and the empty variants need patterns:
; *r, a field or an index through an automatic dereference,
; and the inside of a reference pattern.

(test-patterns
 "enum Void {}
  enum E { A(Void), B }
  fn f(r: &E) { let E::B = *r; }
  fn main() {}"
 (e0005-let "E::A(_)"))

(test-patterns
 "enum Void {}
  enum E { A(Void), B }
  struct S { e: E }
  fn f(r: &S) { match r.e { E::B => {} } }
  fn main() {}"
 (e0004 "E::A(_)"))

(test-patterns
 "enum Void {}
  enum E { A(Void), B }
  fn f(r: &[E; 2]) { match r[0] { E::B => {} } }
  fn main() {}"
 (e0004 "E::A(_)"))

(test-patterns
 "enum Void {}
  enum E { A(Void), B }
  fn f(r: &E) { match r { &E::B => {} } }
  fn main() {}"
 (e0004 "&E::A(_)"))

(test-patterns
 "enum Void {}
  fn f(r: &Void) { match r {} }
  fn main() {}"
 (e0004 "&_"))

; A scrutinee of a type without constructors needs no arms,
; even behind a reference.

(test-patterns
 "enum Void {}
  fn g() -> ! { loop {} }
  fn f(r: &Void, s: &(Void, u8)) {
    match *r {}
    match s.0 {}
    match g() {}
  }
  fn main() {}"
 :ok)

; A local of the type that the never type falls back to:
; () in 1.87.0 with the edition 2021, ! otherwise.

(test-patterns
 "fn main() { let x = return; match x {} }"
 (e0004 "()")
 (list (list (version-1.87.0) (edition-2021))))

(test-patterns
 "fn main() { let x = return; match x {} }"
 :ok
 (list (list (version-1.87.0) (edition-2024))
       (list (version-1.100.0) (edition-2021))
       (list (version-1.100.0) (edition-2024))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Range patterns without values.

(test-patterns
 "fn main() { match 5 { 6..=1 => {} _ => {} } }"
 '(:invalid "a range a..=b with a above b (E0030)"))

(test-patterns
 "fn main() { match 5 { 0..0 => {} _ => {} } }"
 '(:invalid "a range a..b with a not below b (E0579)"))

(test-patterns
 "fn f(x: i8) { match x { ..-128 => {} _ => {} } }
  fn main() {}"
 '(:invalid "a range ..b with b the least value of its type (E0579)"))

(test-patterns
 "fn f(c: char) { match c { 'b'..'a' => {} _ => {} } }
  fn main() {}"
 '(:invalid "a range a..b with a not below b (E0579)"))

; A literal outside the range of its type is reported
; when the range has no values.

(test-patterns
 "fn main() { match 0u8 { 251..257 => {} _ => {} } }"
 '(:invalid "a literal out of range for `u8` in a range pattern"))

(test-patterns
 "fn f(x: i8) { match x { -130i8..2 => {} _ => {} } }
  fn main() {}"
 '(:invalid "a literal out of range for `i8` in a range pattern"))

; Otherwise, its value is modulo the range:
; 256 is 0, and -130 is 126.

(test-patterns
 "fn f(x: u8, y: i8) {
    match x { 0..=256 => {} _ => {} }
    match y { 2..=-130 => {} _ => {} }
  }
  fn main() {}"
 :ok)

(test-patterns
 "fn f(x: u8) { match x { 0..=256 => {} 2..=255 => {} } }
  fn main() {}"
 (e0004 "1_u8"))

; Range patterns are checked in if let and in let too.

(test-patterns
 "fn f(x: u8) { if let 6..=1 = x {} }
  fn main() {}"
 '(:invalid "a range a..=b with a above b (E0030)"))
