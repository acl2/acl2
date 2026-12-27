; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "values")

(local (include-book "kestrel/arithmetic-light/expt" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (include-book "kestrel/arithmetic-light/rem" :dir :system))
(local (include-book "kestrel/arithmetic-light/types" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ evaluation-operations
  :parents (dynamic-semantics)
  :short "The operators, the literals, and the casts of R0, on values."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the built-in operators on the integer types,
     @('bool'), and @('char') ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.87.0/reference/expressions/operator-expr.html"
     "Reference: Operator expressions")
    "].
     Each takes values and returns a value or a stop:
     a panic, or stuck, on values of types that the operator does not take
     (see @(tsee arithmetic-or-logical-type),
     @(tsee comparison-operands-p), @(tsee negation-type),
     and @(tsee cast-allowed-p) for those that it takes).")
   (xdoc::p
    "Rust leaves open whether an overflow panics or wraps,
     which rustc's option @('overflow-checks') chooses
     for a whole crate.
     So the operators that can overflow take a boolean @('checks'):
     if it is true, an overflow panics;
     otherwise the result is modulo the range of the type.
     This is for the operators @('+'), @('-'), @('*'), @('<<'), and @('>>'),
     and for the negation @('-').
     A shift overflows when its amount is negative
     or not less than the width of the type of its left operand;
     without the checks, the amount is modulo that width.")
   (xdoc::p
    "The operators @('/') and @('%') do not depend on the checks:
     they panic when the divisor is zero, and when they overflow,
     which is when they divide the least value of a signed type by -1."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Arithmetic.

(define int-val-wrap ((type integer-typep) (n integerp))
  :returns (val valp)
  :short "The value of an integer type
          that is an integer modulo the range of the type."
  (make-val-int :type type :value (integer-wrap n type)))

(define stop-overflow ((operation overflow-operationp))
  :returns (stop stopp)
  :short "The panic of an overflow."
  (stop-panic (panic-reason-overflow operation)))

(define int-val-checked ((type integer-typep)
                         (n integerp)
                         (operation overflow-operationp)
                         (checks booleanp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The value of an operation, given its exact result @('n')."
  (if (or (integer-in-range-p n type)
          (not checks))
      (mv nil (int-val-wrap type n))
    (mv (stop-overflow operation) (val-unit))))

(define divide-integers ((type integer-typep)
                         (x integerp)
                         (y integerp)
                         (remainder booleanp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The quotient or the remainder of two integers of a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The quotient is truncated toward zero,
     and the remainder has the sign of the dividend.
     The overflow of the least value divided by -1
     is that of its quotient, also for the remainder,
     which would be 0."))
  (b* ((x (lifix x))
       (y (lifix y))
       ((when (= y 0))
        (mv (stop-panic (if remainder
                            (panic-reason-remainder-by-zero)
                          (panic-reason-division-by-zero)))
            (val-unit)))
       (operation (if remainder
                      (overflow-operation-rem)
                    (overflow-operation-div)))
       ((unless (integer-in-range-p (truncate x y) type))
        (mv (stop-overflow operation) (val-unit))))
    (mv nil (int-val-wrap type (if remainder (rem x y) (truncate x y))))))

(define shift-integer ((type integer-typep)
                       (x integerp)
                       (amount integerp)
                       (right booleanp)
                       (checks booleanp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "An integer of a type, shifted to the left or to the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "A shift to the left loses the bits that leave the width of the type,
     which is not an overflow.
     A shift to the right is arithmetic for a signed type,
     so it rounds toward the negative infinity."))
  (b* ((x (lifix x))
       (amount (lifix amount))
       (bits (integer-type-bits type))
       ((when (and checks
                   (or (< amount 0)
                       (<= bits amount))))
        (mv (stop-overflow (if right
                               (overflow-operation-shr)
                             (overflow-operation-shl)))
            (val-unit)))
       (power (expt 2 (mod amount bits))))
    (mv nil (int-val-wrap type (if right
                                   (floor x power)
                                 (* x power))))))

(define eval-arithmetic-or-logical ((op rust$::arithmetic-or-logical-operatorp)
                                    (left valp)
                                    (right valp)
                                    (checks booleanp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The value of an arithmetic or logical operation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The operands of a shift may have different integer types;
     the result has that of the left operand.
     The other operators take two operands of one type.
     The bitwise operators on integers are those on
     their representations in two's complement."))
  (b* ((stuck (stop-stuck "an operator on values that it does not take"))
       ((when (and (val-case left :bool)
                   (val-case right :bool)))
        (b* ((a (val-bool->value left))
             (b (val-bool->value right)))
          (rust$::arithmetic-or-logical-operator-case
           op
           :bit-and (mv nil (val-bool (and a b)))
           :bit-or (mv nil (val-bool (or a b)))
           :bit-xor (mv nil (val-bool (not (equal a b))))
           :otherwise (mv stuck (val-unit)))))
       ((unless (and (val-case left :int)
                     (val-case right :int)))
        (mv stuck (val-unit)))
       (type (val-int->type left))
       (x (val-int->value left))
       (y (val-int->value right))
       ((when (rust$::arithmetic-or-logical-operator-case op :shl))
        (shift-integer type x y nil checks))
       ((when (rust$::arithmetic-or-logical-operator-case op :shr))
        (shift-integer type x y t checks))
       ((unless (equal type (val-int->type right)))
        (mv stuck (val-unit))))
    (rust$::arithmetic-or-logical-operator-case
     op
     :add (int-val-checked type (+ x y) (overflow-operation-add) checks)
     :sub (int-val-checked type (- x y) (overflow-operation-sub) checks)
     :mul (int-val-checked type (* x y) (overflow-operation-mul) checks)
     :div (divide-integers type x y nil)
     :rem (divide-integers type x y t)
     :bit-and (mv nil (int-val-wrap type (logand x y)))
     :bit-or (mv nil (int-val-wrap type (logior x y)))
     :bit-xor (mv nil (int-val-wrap type (logxor x y)))
     :otherwise (mv stuck (val-unit)))))

(define eval-negation ((op rust$::negation-operatorp)
                       (operand valp)
                       (checks booleanp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The value of a negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The negation @('-') is on the signed integer types;
     it overflows on the least value.
     The negation @('!') inverts the bits of an integer,
     and a boolean.")
   (xdoc::p
    "The negation of an integer literal, as in @('-128i8'),
     is not this operation, but a literal (see @(tsee literal-val))."))
  (b* ((stuck (stop-stuck "a negation of a value that it does not take")))
    (rust$::negation-operator-case
     op
     :neg (if (and (val-case operand :int)
                   (integer-type-signedp (val-int->type operand)))
              (int-val-checked (val-int->type operand)
                               (- (val-int->value operand))
                               (overflow-operation-neg)
                               checks)
            (mv stuck (val-unit)))
     :not (val-case operand
                    :int (mv nil (int-val-wrap operand.type
                                               (lognot operand.value)))
                    :bool (mv nil (val-bool (not operand.value)))
                    :otherwise (mv stuck (val-unit))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comparisons.

(define val-ordinal ((val valp))
  :returns (ordinal? integer-optionp)
  :short "The integer by which a value is compared, if it can be compared:
          that of an integer, the code point of a character,
          or 0 for @('false') and 1 for @('true')."
  (val-case val
            :int val.value
            :bool (if val.value 1 0)
            :char val.code
            :otherwise nil))

(define eval-comparison ((op rust$::comparison-operatorp)
                         (left valp)
                         (right valp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The value of a comparison."
  :long
  (xdoc::topstring
   (xdoc::p
    "The operands are of one integer type,
     or both of @('bool') or of @('char')."))
  (b* ((x? (val-ordinal left))
       (y? (val-ordinal right))
       ((unless (and x?
                     y?
                     (eq (val-kind left) (val-kind right))
                     (or (not (val-case left :int))
                         (equal (val-int->type left)
                                (val-int->type right)))))
        (mv (stop-stuck "a comparison of values that it does not take")
            (val-unit))))
    (mv nil (val-bool (rust$::comparison-operator-case op
                                                       :eq (= x? y?)
                                                       :ne (/= x? y?)
                                                       :gt (> x? y?)
                                                       :lt (< x? y?)
                                                       :ge (>= x? y?)
                                                       :le (<= x? y?))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals.

(define literal-val ((negative booleanp) (literal rust$::literalp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The value of a literal, or of its negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The literals are those of an elaborated crate,
     whose integer literals have the suffix of their type.
     A @('-') before an integer literal, also with parentheses between,
     is a part of the literal:
     @('-128i8') is the least value of @('i8'), and does not overflow,
     although @('128') is not a value of @('i8') ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.87.0/reference/expressions/operator-expr.html"
     "Reference: Operator expressions, Overflow")
    "].
     A literal that is out of the range of its type,
     which rustc accepts when the lint @('overflowing_literals') is allowed,
     has the value modulo that range,
     as in a pattern (see @(tsee literal-pattern-value))."))
  (b* ((stuck (stop-stuck "a literal without a value in R0")))
    (rust$::literal-case
     literal
     :bool (if negative
               (mv stuck (val-unit))
             (mv nil (val-bool literal.value)))
     :lit (b* ((lit literal.lit))
            (rust$::lit-case
             lit
             :int (b* ((type? (integer-type-from-name
                               (rust$::int-lit->suffix lit.int)))
                       (n (rust$::int-lit-value lit.int))
                       ((unless (and type?
                                     (not (literal-value-too-large-p n))))
                        (mv stuck (val-unit))))
                    (mv nil (int-val-wrap type? (if negative (- n) n))))
             :char (b* ((code (char-lit-code lit.char))
                        ((unless (and (not negative)
                                      (char-code-value-p code)))
                         (mv stuck (val-unit))))
                     (mv nil (val-char code)))
             :otherwise (mv stuck (val-unit)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Casts.

(defrulel char-code-value-p-of-u8
  (implies (and (val-case val :int)
                (integer-type-case (val-int->type val) :u8))
           (and (natp (val-int->value val))
                (char-code-value-p (val-int->value val))))
  :use (:instance val-int-requirements (x val))
  :enable (integer-in-range-p
           integer-type-min
           integer-type-max
           integer-type-bits
           integer-type-signedp
           char-code-value-p
           natp
           ifix)
  :disable val-int-requirements)

(define eval-cast ((val valp) (type typep))
  :returns (mv (stop? stop-optionp) (new-val valp))
  :short "The value of a cast to a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cast to an integer type gives the value modulo the range of the type,
     for an integer, the code point of a character,
     or 0 for @('false') and 1 for @('true').
     So a cast to a narrower type truncates,
     and one to a wider type extends by the sign of the type that it is from.
     A cast from @('u8') to @('char') gives the character
     with that code point.
     A cast of a type to itself, or a coercion that is written as a cast,
     does not change the value:
     the dereferences of the coercion are written in an adjusted crate
     (see @(see adjustments))."))
  (b* ((stuck (stop-stuck "a cast that R0 does not have"))
       ((when (type-case type :integer))
        (b* ((ordinal? (val-ordinal val))
             ((unless ordinal?) (mv stuck (val-unit))))
          (mv nil (int-val-wrap (type-integer->type type) ordinal?))))
       ((when (and (type-case type :char)
                   (val-case val :int)
                   (integer-type-case (val-int->type val) :u8)))
        (mv nil (val-char (val-int->value val))))
       ((unless (type-case
                 type
                 :integer nil
                 :bool (val-case val :bool)
                 :char (val-case val :char)
                 :tuple (val-case val :tuple)
                 :array (val-case val :array)
                 :reference (val-case val :pointer)
                 :struct (and (val-case val :struct)
                              (equal (val-struct->name val) type.name))
                 :enum (and (val-case val :variant)
                            (equal (val-variant->enum val) type.name))
                 :never nil))
        (mv stuck (val-unit))))
    (mv nil (val-fix val))))
