; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../r0")
(include-book "../../syntax/parser-entry-points")

; Tests of the predicate of R0.
; Each test parses a crate and lists the descriptions of its constructs
; that are outside R0: none for a crate in R0.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun construct-outside-r0-list-descriptions (constructs)
  (if (atom constructs)
      nil
    (cons (construct-outside-r0->description (car constructs))
          (construct-outside-r0-list-descriptions (cdr constructs)))))

; The descriptions of the constructs outside R0 of the crate in a string,
; or :parse-error.

(defun outside-r0-descriptions (string edition version)
  (b* ((parsed (rust$::parse-utf-8-string string edition version "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error))
    (construct-outside-r0-list-descriptions
     (crate-outside-r0 (rust$::parsed-unit->crate parsed)))))

(defmacro test-r0 (string &key
                          (edition '(rust::edition-2021))
                          (version '(rust::version-1.87.0))
                          (expected 'nil))
  `(assert-event
    (equal (outside-r0-descriptions ,string ,edition ,version)
           ',expected)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates in R0.

(test-r0 "fn main() { let a = 200; let b: u8 = 3; let c = a + 1;
                      if c > 2 { return; } }")

(test-r0 "struct P { x: i32, y: i32 }
          enum E { A, B(u8), C { z: char } }
          fn f(p: &P, e: E) -> i32 {
            match e { E::A => p.x, E::B(n) => n as i32, E::C { z } => z as i32 }
          }")

(test-r0 "struct U;
          fn g(a: [u8; 3], r: &mut i64) -> ! {
            let t = (1, true, 'c');
            *r += t.0;
            loop { if let 1 = t.0 { break; } }
          }")

(test-r0 "#![allow(unused)]
          /// A function.
          fn h() -> crate::P {
            let x = crate::E::A;
            while x == 1 {}
            'a: loop { break 'a; }
          }")

; Crates with constructs outside R0.

(test-r0 "fn f<T>(x: T) where T: Copy {}"
         :expected ("generic parameters" "a where clause"))

(test-r0 "fn f() { x.len(); let s = \"a\"; let f = 1.5; let c = |y| y;
                   for i in 0..3 {} m!(); a?; }"
         :expected ("a method call" "a string literal"
                    "a floating-point literal" "a closure" "a for loop"
                    "a macro invocation" "the ? operator"))

(test-r0 "use std::mem; mod m {} impl S {} const C: u8 = 1; static S: u8 = 2;
          trait T {} type A = u8;"
         :expected ("a use declaration" "a module" "an implementation"
                    "a constant" "a static" "a trait" "a type alias"))

(test-r0 "fn f() { let x; let Some(y) = z else { return; }; fn g() {} }"
         :expected ("a let without an initializer" "a let with else"
                    "an item in a block"))

(test-r0 "fn f(r: &'static u8, s: &[u8], p: *const u8, q: fn(u8), d: dyn T) {
            std::mem::swap(a, b);
          }"
         :expected ("a lifetime" "a slice type" "a raw pointer type"
                    "a function pointer type" "a trait object type"
                    "a path other than x, E::V, crate::x, and crate::E::V"))

(test-r0 "enum E { A = 1 } pub(super) fn f() {} #[derive(Debug)] struct S;
          unsafe fn g() {} const fn h() {}"
         :expected ("an explicit discriminant" "pub(super)"
                    "an attribute that R0 does not have"
                    "a function with a qualifier"
                    "a function with a qualifier"))

(test-r0 "fn f() { (a, b) = (1, 2); }"
         :expected ("a destructuring assignment"))

(test-r0 "fn f() { let s = S { .. }; }"
         :expected ("a struct expression with .. and no base"))

(test-r0 "fn f() { [0; N]; let a: [u8; N] = x; }"
         :expected ("a repeat whose length is not an integer literal"
                    "an array type whose length is not an integer literal"))

; The placeholder _ is in R0 in the type of a let, and not in a cast.

(test-r0 "fn f() { let a: _ = 1u8; let b: &(_, [(_); 2]) = &(a, [1, 2]); }")

(test-r0 "fn f() { let a: u8 = 1u16 as _; &b as &_; (c, 1) as (_, u8);
                   [d] as [(_); 1]; 1 as u8; }"
         :expected ("a cast to a type with the placeholder _"
                    "a cast to a type with the placeholder _"
                    "a cast to a type with the placeholder _"
                    "a cast to a type with the placeholder _"))

(test-r0 "fn f() { b'a'; 1px; 'a'x; }"
         :expected ("a byte literal, or a character literal with a suffix"
                    "an integer literal whose suffix is not an integer type"
                    "a byte literal, or a character literal with a suffix"))

(test-r0 "fn f() { if let Some(x) = y && z {} }"
         :edition (rust::edition-2024)
         :version (rust::version-1.100.0)
         :expected ("a let chain"))

(test-r0 "fn f() { match q { _ if let 1 = w => {} } }"
         :edition (rust::edition-2024)
         :version (rust::version-1.100.0)
         :expected ("a let in a match guard"))

; rustc puts X.. and x @ X.. as elements of slice patterns behind a feature
; (E0658), but not (X..), x @ (X..), or X.. | Y.

(test-r0 "fn f(x: [u8; 2]) {
            match x { [a @ 3.., _] => {} [3.., _] => {} [(3..), _] => {}
                      [b @ (3..), _] => {} [3.. | 0, _] => {} _ => {} }
          }"
         :expected ("a range X.. as an element of a slice pattern"
                    "a range X.. as an element of a slice pattern"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Attributes (see r0-attributes).

; Each kind of attribute in its places.

(test-r0 "#![crate_type = \"lib\"]
          #![crate_name = \"my_crate\"]
          #![doc = \"A crate.\"]
          #![allow(unused, clippy::all, reason = \"tests\")]
          //! More of its documentation.
          /// A function.
          #[inline]
          #[deprecated(since = \"1.0\", note = \"use g\")]
          fn f(#[allow(unused)] x: u8) -> u8 {
            #![warn(unused)]
            #[allow(unused)] let y = x;
            #[deny(unused)] y
          }
          #[inline(always)]
          fn g() {
            let t = (#[allow(unused)] 1, 2);
            let a = [#[allow(unused)] 1];
            f(#[allow(unused)] 1);
            #[expect(unused)] loop { #![allow(unused)] break; }
            match 1 { #![allow(unused)] #[allow(unused)] _ => {} }
            let s = S { #[allow(unused)] a: 1, b: 2 };
            let S { #[allow(unused)] a, .. } = s;
          }
          #[deprecated = \"old\"]
          struct S { #[deprecated] a: u8, #[doc = r\"b\"] b: u8 }
          #[deprecated()]
          struct T(#[deprecated(note = \"n\",)] u8);
          enum E { #[deprecated] A, B(#[deprecated] u8),
                   C { #[forbid(unused)] c: u8 } }")

; Attributes that R0 does not have, or not in that shape.

(test-r0 "#[derive(Debug)] #[repr(C)] struct S;
          #[inline = \"x\"] fn f() {}
          #[allow] #[allow(1)] #[allow(reason = \"r\", unused)] fn g() {}
          #[deprecated(reason = \"r\")] #[doc(hidden)] fn h() {}"
         :expected ("an attribute that R0 does not have"
                    "an attribute that R0 does not have"
                    "a malformed attribute"
                    "a malformed attribute" "a malformed attribute"
                    "a malformed attribute"
                    "a malformed attribute" "a malformed attribute"))

(test-r0 "#![crate_type = \"dylib\"] #![crate_name = \"my-crate\"] fn f() {}"
         :expected ("a malformed attribute" "a malformed attribute"))

; Attributes out of place.

(test-r0 "#[inline] struct S; #[crate_type = \"lib\"] fn f(/// x
                                                       x: u8) {}"
         :expected ("an attribute out of place"
                    "an attribute out of place"
                    "an attribute out of place"))

(test-r0 "fn f() { let x = #[allow(unused)] 1; #[allow(unused)] x + 1;
                   let y = loop { #![allow(unused)] break 1; };
                   match x { _ => #[allow(unused)] {} } }"
         :expected ("an attribute out of place"
                    "an attribute out of place"
                    "an attribute out of place"
                    "an attribute out of place"))

; Attributes repeated.

(test-r0 "#![crate_type = \"lib\"] #![crate_type = \"bin\"]
          #[deprecated] #[deprecated] fn f() {}"
         :expected ("an attribute repeated" "an attribute repeated"))
