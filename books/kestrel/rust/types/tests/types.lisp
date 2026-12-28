; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../types")
(include-book "../../syntax/parser-entry-points")

; Tests of the types of R0 and of the signatures of the items of crates.
; Each test parses a crate and gives the signatures of its items,
; or the keyword and the description of the error
; that the innermost function reports.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun error-keyword-and-description (err)
  (b* ((frames (fty::reserr->info err))
       (info (cadr (car (last frames)))))
    (list (first info) (third info))))

(defun signatures-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test"))
       ((unless (rust$::parsed-unitp parsed)) :parse-error)
       (sigs (crate-signatures (rust$::parsed-unit->crate parsed))))
    (if (fty::reserrp sigs)
        (error-keyword-and-description sigs)
      sigs)))

; The types of the parameters and the return type of the function f.

(defun signature-of-f (string)
  (b* ((sigs (signatures-of-string string))
       ((unless (signaturesp sigs)) sigs)
       (sig (omap::lookup "f" (signatures->functions sigs))))
    (list (function-signature->parameters sig)
          (function-signature->return-type sig))))

(defmacro test-signatures (string expected)
  `(assert-event (equal (signatures-of-string ,string) ,expected)))

(defmacro test-signature-of-f (string expected)
  `(assert-event (equal (signature-of-f ,string) ,expected)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Integer types.

(assert-event (equal (integer-type-from-name "u128") (integer-type-u128)))

(assert-event (equal (integer-type-from-name "f32") nil))

(assert-event (equal (integer-type-name (integer-type-isize)) "isize"))

(assert-event (and (integer-type-signedp (integer-type-i8))
                   (not (integer-type-signedp (integer-type-usize)))))

(assert-event (equal (integer-type-bits (integer-type-usize)) 64))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types that syntactic types denote.

(test-signature-of-f
 "fn f(a: i32, b: bool, c: char, d: (u8, (i64,)), e: (), g: ((u16)),
       h: &usize, i: &mut i128, j: &&mut u8, k: [char; 3],
       l: [u8; 18446744073709551617usize]) -> ! { loop {} }"
 (list (list (type-integer (integer-type-i32))
             (type-bool)
             (type-char)
             (type-tuple (list (type-integer (integer-type-u8))
                               (type-tuple
                                (list (type-integer (integer-type-i64))))))
             (type-unit)
             (type-integer (integer-type-u16))
             (make-type-reference :mut nil
                                  :type (type-integer (integer-type-usize)))
             (make-type-reference :mut t
                                  :type (type-integer (integer-type-i128)))
             (make-type-reference
              :mut nil
              :type (make-type-reference :mut t
                                         :type (type-integer
                                                (integer-type-u8))))
             (make-type-array :type (type-char) :length 3)
             (make-type-array :type (type-integer (integer-type-u8))
                              :length 1))
       (type-never)))

; A struct can have the name of a primitive type:
; crate::i32 is the struct, and i32 the primitive type.

(test-signature-of-f
 "struct i32; enum E {} fn f(a: i32, b: crate::i32, c: crate::E) {}"
 (list (list (type-integer (integer-type-i32))
             (type-struct "i32")
             (type-enum "E"))
       (type-unit)))

(test-signatures "fn f(a: f64) {}"
                 '(:outside-r0
                   "a type other than an integer type, bool, and char"))

(test-signatures "fn f(a: crate::T) {}"
                 '(:invalid "a path that names no struct or enumeration"))

(test-signatures "fn f(a: Vec<u8>) {}"
                 '(:outside-r0 "a type path other than T and crate::T"))

(test-signatures "fn f(a: m::T) {}"
                 '(:outside-r0 "a type path other than T and crate::T"))

(test-signatures "fn f(a: &'static u8) {}"
                 '(:outside-r0 "a lifetime"))

(test-signatures
 "fn f(a: [u8; 340282366920938463463374607431768211456]) {}"
 '(:invalid "an integer literal too large for every integer type"))

(test-signatures
 "fn f(a: [u8; 3u8]) {}"
 '(:outside-r0 "an array type whose length is not an integer literal"))

(test-signatures
 "fn f(a: [u8; N]) {}"
 '(:outside-r0 "an array type whose length is not an integer literal"))

(test-signatures "fn f(a: _) {}"
                 '(:invalid "the placeholder _ as a type"))

(test-signatures "fn f(a: *const u8) {}"
                 '(:outside-r0 "a raw pointer type"))

(test-signatures "fn f(a: &[u8]) {}"
                 '(:outside-r0 "a slice type"))

(test-signatures "fn f(a: impl Copy) {}"
                 '(:outside-r0 "an impl trait type"))

(test-signatures "fn f(a: fn(u8)) {}"
                 '(:outside-r0 "a function pointer type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The signatures of the items of crates.

(test-signatures
 "struct P { x: i32, y: crate::E }
  struct U;
  struct T(u8, [char; 2]);
  struct N {}
  enum E { A, B(u8), C { z: &crate::P } }
  enum Void {}
  fn f(p: &crate::P, e: crate::E) -> i32 { 0 }
  fn g() {}"
 (make-signatures
  :functions
  (omap::update
   "f"
   (make-function-signature
    :parameters (list (make-type-reference :mut nil :type (type-struct "P"))
                      (type-enum "E"))
    :return-type (type-integer (integer-type-i32)))
   (omap::update
    "g"
    (make-function-signature :parameters nil :return-type (type-unit))
    nil))
  :structs
  (omap::update
   "P"
   (fields-named
    (list (make-field :name "x" :type (type-integer (integer-type-i32)))
          (make-field :name "y" :type (type-enum "E"))))
   (omap::update
    "U"
    (fields-unit)
    (omap::update
     "T"
     (fields-tuple (list (type-integer (integer-type-u8))
                         (make-type-array :type (type-char) :length 2)))
     (omap::update "N" (fields-named nil) nil))))
  :enums
  (omap::update
   "E"
   (list (make-enum-variant :name "A" :fields (fields-unit))
         (make-enum-variant
          :name "B"
          :fields (fields-tuple (list (type-integer (integer-type-u8)))))
         (make-enum-variant
          :name "C"
          :fields (fields-named
                   (list (make-field
                          :name "z"
                          :type (make-type-reference
                                 :mut nil
                                 :type (type-struct "P")))))))
   (omap::update "Void" nil nil))))

; A function and a struct with named fields can have the same name.
; Of two functions with the same name, the table has the first.

(test-signatures
 "struct S { a: u8 } fn S() {} fn S(x: u8) -> bool {}"
 (make-signatures
  :functions
  (omap::update "S"
                (make-function-signature :parameters nil
                                         :return-type (type-unit))
                nil)
  :structs
  (omap::update "S"
                (fields-named
                 (list (make-field :name "a"
                                   :type (type-integer (integer-type-u8)))))
                nil)))

(test-signatures "fn f<T>(x: T) {}"
                 '(:outside-r0 "generic parameters"))

(test-signatures "fn f() where i32: Copy {}"
                 '(:outside-r0 "a where clause"))

(test-signatures "const fn f() {}"
                 '(:outside-r0 "a function with a qualifier"))

(test-signatures "fn f(self) {}"
                 '(:outside-r0 "a self parameter"))

(test-signatures "fn f(...) {}"
                 '(:outside-r0 "a variadic parameter"))

(test-signatures "fn f(x: ...) {}"
                 '(:outside-r0 "a parameter without a type"))

(test-signatures "struct S<T>(T);"
                 '(:outside-r0 "generic parameters"))

(test-signatures "enum E { A = 1 }"
                 '(:outside-r0 "an explicit discriminant"))

(test-signatures
 "mod m {}"
 '(:outside-r0 "an item other than a function, a struct, and an enumeration"))
