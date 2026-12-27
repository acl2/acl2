; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../operations")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the operators, the literals, and the casts.
; Programs compiled by rustc 1.87.0 and 1.100.0,
; with and without overflow checks,
; give each value and each panic message here.
; A test that is stuck is of values
; that the static semantics keeps from the operation.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A value or a stop, in short: an integer or a boolean for a value,
; a string for the message of a panic, and :stuck.
; A character is the list of its code point.

(defun summary (stop? val)
  (cond ((not stop?) (val-case val
                               :int val.value
                               :bool val.value
                               :char (list val.code)
                               :otherwise :other))
        ((stop-case stop? :panic)
         (panic-reason-message (stop-panic->reason stop?)))
        ((stop-case stop? :stuck) :stuck)
        (t :other)))

(defun int (name n)
  (int-val-wrap (integer-type-from-name name) n))

; The operators are given by their keywords.

(defun binary (op left right checks)
  (b* (((mv stop? val)
        (eval-arithmetic-or-logical
         (case op
           (:add (rust$::arithmetic-or-logical-operator-add))
           (:sub (rust$::arithmetic-or-logical-operator-sub))
           (:mul (rust$::arithmetic-or-logical-operator-mul))
           (:div (rust$::arithmetic-or-logical-operator-div))
           (:rem (rust$::arithmetic-or-logical-operator-rem))
           (:and (rust$::arithmetic-or-logical-operator-bit-and))
           (:or (rust$::arithmetic-or-logical-operator-bit-or))
           (:xor (rust$::arithmetic-or-logical-operator-bit-xor))
           (:shl (rust$::arithmetic-or-logical-operator-shl))
           (t (rust$::arithmetic-or-logical-operator-shr)))
         left
         right
         checks)))
    (summary stop? val)))

(defun negation (op operand checks)
  (b* (((mv stop? val)
        (eval-negation (if (eq op :neg)
                           (rust$::negation-operator-neg)
                         (rust$::negation-operator-not))
                       operand
                       checks)))
    (summary stop? val)))

(defun comparison (op left right)
  (b* (((mv stop? val)
        (eval-comparison (case op
                           (:eq (rust$::comparison-operator-eq))
                           (:ne (rust$::comparison-operator-ne))
                           (:gt (rust$::comparison-operator-gt))
                           (:lt (rust$::comparison-operator-lt))
                           (:ge (rust$::comparison-operator-ge))
                           (t (rust$::comparison-operator-le)))
                         left
                         right)))
    (summary stop? val)))

(defun cast (val type)
  (b* (((mv stop? val) (eval-cast val type)))
    (summary stop? val)))

(defun int-type (name)
  (type-integer (integer-type-from-name name)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Overflow with and without the checks.

(assert! (equal (binary :add (int "u8" 200) (int "u8" 55) t) 255))
(assert! (equal (binary :add (int "u8" 200) (int "u8" 56) t)
                "attempt to add with overflow"))
(assert! (equal (binary :add (int "u8" 200) (int "u8" 56) nil) 0))
(assert! (equal (binary :sub (int "usize" 0) (int "usize" 1) t)
                "attempt to subtract with overflow"))
(assert! (equal (binary :sub (int "usize" 0) (int "usize" 1) nil)
                18446744073709551615))
(assert! (equal (binary :mul (int "i8" -128) (int "i8" -1) t)
                "attempt to multiply with overflow"))
(assert! (equal (binary :mul (int "i8" 100) (int "i8" 2) nil) -56))
(assert! (equal (negation :neg (int "i8" -128) t)
                "attempt to negate with overflow"))
(assert! (equal (negation :neg (int "i8" -128) nil) -128))

; Division and remainder, which do not depend on the checks.

(assert! (equal (binary :div (int "i8" -7) (int "i8" 2) t) -3))
(assert! (equal (binary :rem (int "i8" -7) (int "i8" 2) t) -1))
(assert! (equal (binary :rem (int "i8" 7) (int "i8" -2) t) 1))
(assert! (equal (binary :div (int "u8" 1) (int "u8" 0) nil)
                "attempt to divide by zero"))
(assert! (equal (binary :rem (int "u8" 1) (int "u8" 0) nil)
                "attempt to calculate the remainder with a divisor of zero"))
(assert! (equal (binary :div (int "i8" -128) (int "i8" -1) nil)
                "attempt to divide with overflow"))
(assert! (equal (binary :rem (int "i8" -128) (int "i8" -1) nil)
                "attempt to calculate the remainder with overflow"))

; Shifts: the operands may have different types;
; an amount out of the width of the left operand;
; bits that are lost; and a shift to the right of a negative integer.

(assert! (equal (binary :shl (int "u8" 1) (int "i64" 7) t) 128))
(assert! (equal (binary :shl (int "u8" 1) (int "i64" 8) t)
                "attempt to shift left with overflow"))
(assert! (equal (binary :shl (int "u8" 1) (int "i64" 9) nil) 2))
(assert! (equal (binary :shr (int "u8" 128) (int "i8" -1) t)
                "attempt to shift right with overflow"))
(assert! (equal (binary :shr (int "u8" 128) (int "i8" -1) nil) 1))
(assert! (equal (binary :shl (int "u8" 255) (int "u8" 4) t) 240))
(assert! (equal (binary :shl (int "i8" 64) (int "u8" 1) t) -128))
(assert! (equal (binary :shr (int "i8" -7) (int "u8" 1) t) -4))

; Bitwise operators, on integers and on booleans.

(assert! (equal (binary :and (int "i8" -2) (int "i8" 7) t) 6))
(assert! (equal (binary :or (int "i8" -128) (int "i8" 1) t) -127))
(assert! (equal (binary :xor (int "u8" 255) (int "u8" 1) t) 254))
(assert! (equal (binary :xor (val-bool t) (val-bool t) t) nil))
(assert! (equal (negation :not (int "u8" 1) t) 254))
(assert! (equal (negation :not (int "i8" 1) t) -2))
(assert! (equal (negation :not (val-bool nil) t) t))

; Comparisons.

(assert! (equal (comparison :lt (int "i8" -1) (int "i8" 0)) t))
(assert! (equal (comparison :ge (int "u8" 3) (int "u8" 3)) t))
(assert! (equal (comparison :lt (val-bool nil) (val-bool t)) t))
(assert! (equal (comparison :gt (val-char 65) (val-char 97)) nil))
(assert! (equal (comparison :ne (val-char 65) (val-char 97)) t))

; Casts.

(assert! (equal (cast (int "i8" -1) (int-type "u32")) 4294967295))
(assert! (equal (cast (int "u8" 200) (int-type "i8")) -56))
(assert! (equal (cast (int "i32" 300) (int-type "u8")) 44))
(assert! (equal (cast (val-bool t) (int-type "i64")) 1))
(assert! (equal (cast (val-char #x1f600) (int-type "u32")) #x1f600))
(assert! (equal (cast (val-char #x1f600) (int-type "u8")) 0))
(assert! (equal (cast (int "u8" 233) (type-char)) '(233)))
(assert! (equal (cast (val-char 65) (type-char)) '(65)))
(assert! (equal (cast (val-bool t) (type-bool)) t))

; No rule: operands of two types, an operator that a type does not have,
; and a cast that R0 does not have.

(assert! (equal (binary :add (int "u8" 1) (int "u16" 1) t) :stuck))
(assert! (equal (binary :add (int "u8" 1) (val-bool t) t) :stuck))
(assert! (equal (binary :add (val-bool t) (val-bool t) t) :stuck))
(assert! (equal (negation :neg (int "u8" 1) t) :stuck))
(assert! (equal (negation :not (val-char 65) t) :stuck))
(assert! (equal (comparison :eq (int "u8" 1) (int "i8" 1)) :stuck))
(assert! (equal (comparison :eq (val-unit) (val-unit)) :stuck))
(assert! (equal (cast (int "u16" 65) (type-char)) :stuck))
(assert! (equal (cast (int "u8" 1) (type-bool)) :stuck))
(assert! (equal (cast (val-unit) (int-type "u8")) :stuck))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals.

(defun int-literal (digits suffix)
  (rust$::literal-lit
   (rust$::lit-int
    (rust$::make-int-lit :radix (rust$::radix-dec)
                         :digits digits
                         :suffix suffix))))

(defun literal (negative literal)
  (b* (((mv stop? val) (literal-val negative literal)))
    (summary stop? val)))

(assert! (equal (literal nil (int-literal "200" "u8")) 200))
(assert! (equal (literal t (int-literal "128" "i8")) -128))

; Literals out of the range of their types.

(assert! (equal (literal nil (int-literal "128" "i8")) -128))
(assert! (equal (literal nil (int-literal "300" "u8")) 44))
(assert! (equal (literal t (int-literal "129" "i8")) 127))

; No value: a literal without a suffix, or as large as 2^128.

(assert! (equal (literal nil (int-literal "1" "")) :stuck))
(assert! (equal (literal nil (int-literal
                              "340282366920938463463374607431768211456"
                              "u128"))
                :stuck))
(assert! (equal (literal nil (rust$::literal-bool t)) t))
(assert! (equal (literal t (rust$::literal-bool t)) :stuck))
