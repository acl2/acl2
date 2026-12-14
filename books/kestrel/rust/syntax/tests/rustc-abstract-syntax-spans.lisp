; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../rustc-abstract-syntax-spans")
(include-book "../parser-entry-points")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The spans of rustc's tree of a text in ASCII, as a crate,
; mapped to rustc's shape with the spans that rustc's parser gives it,
; in order; or :fail.

(defun spans-of (string)
  (b* ((parsed (parse-bytes (acl2::string=>nats string)
                            (rust::edition-2024)
                            "t"))
       ((when (reserrp parsed)) :fail)
       ((mv erp crate) (crate-to-rustc-with-spans
                        (parsed-unit->crate parsed)
                        (parsed-unit->unit parsed)))
       ((when erp) :fail))
    (rustc-crate-collect-spans crate)))

(defun offsets-list (pairs)
  (if (atom pairs)
      nil
    (cons (rustc-span-offsets (first (car pairs)) (second (car pairs)))
          (offsets-list (cdr pairs)))))

; The spans given by their start and end, which rustc 1.87.0 gives,
; are among the spans of the text.

(defmacro test-has-spans (string &rest pairs)
  `(assert-event (b* ((spans (spans-of ,string)))
                   (and (rustc-span-listp spans)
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

;   type F = dyn Fn(u8) -> u8;
;   0    5    10   15   20   25

(test-has-spans "type F = dyn Fn(u8) -> u8;"
                (13 25))  ; the parenthesized arguments, from the name
