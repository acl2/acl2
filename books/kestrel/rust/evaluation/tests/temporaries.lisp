; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../temporaries")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of scopes, of extension, and of promotion.
; rustc 1.87.0 and 1.100.0, in the editions 2021 and 2024,
; agree with each test of a pattern or an expression, by its borrow checker:
; it accepts or rejects the use of a reference to the temporary.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Scopes: an allocation in the outer scope, one in the inner scope,
; one in the outer scope made while the inner is open, and one in none.

(defconst *states*
  (b* ((st (make-eval-state :memory (memory-empty) :scopes nil))
       ((mv outer st) (eval-state-enter-scope st))
       ((mv a st) (eval-state-allocate (val-bool t) outer st))
       ((mv inner st) (eval-state-enter-scope st))
       ((mv b st) (eval-state-allocate (val-bool t) inner st))
       ((mv c st) (eval-state-allocate (val-bool t) outer st))
       ((mv d st) (eval-state-allocate (val-bool t) nil st))
       (st1 (eval-state-exit-scope st))
       (st2 (eval-state-exit-scope st1)))
    (list (list a b c d) st st1 st2)))

(defun live-allocations (allocations st)
  (if (endp allocations)
      nil
    (b* (((mv stop? &) (memory-allocation (car allocations)
                                          (eval-state->memory st)))
         (rest (live-allocations (cdr allocations) st)))
      (if stop? rest (cons (car allocations) rest)))))

(assert! (equal (first *states*) '(0 1 2 3)))
(assert! (equal (live-allocations '(0 1 2 3) (second *states*)) '(0 1 2 3)))
(assert! (equal (live-allocations '(0 1 2 3) (third *states*)) '(0 2 3)))
(assert! (equal (live-allocations '(0 1 2 3) (fourth *states*)) '(3)))
(assert! (equal (eval-state->scopes (fourth *states*)) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The pattern and the initializer of the first let of a function f,
; in a crate with some items.

(defun let-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string
                (str::cat "fn f() { let " string "; }
                           struct S(u8);
                           struct P { a: u8, b: u8 }
                           struct U;
                           enum E { A, B(u8) }
                           fn g() -> u8 { 1u8 }
                           fn never() -> ! { loop {} }
                           fn main() {}")
                (edition-2021)
                (version-1.87.0)
                "test"))
       ((unless (rust$::parsed-unitp parsed)) (mv nil nil nil))
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) (mv nil nil nil))
       (item (car (rust$::crate->items crate)))
       (block (rust$::block-expression-option-some->val
               (rust$::function->body item)))
       (stmt (car (rust$::block-expression->statements block))))
    (mv (rust$::let-statement->pattern stmt)
        (rust$::expression-option-some->val
         (rust$::let-statement->expression stmt))
        (crate-env crate (crate-signatures crate) nil))))

; Extending patterns.

(defmacro test-extending (pattern yes/no)
  `(assert! (b* (((mv pattern & &)
                  (let-of-string ,(str::cat pattern " = 0u8"))))
              (and pattern
                   (equal (pattern-no-top-alt-extending-p pattern) ,yes/no)))))

(test-extending "ref x" t)
(test-extending "ref mut x" t)
(test-extending "x" nil)
(test-extending "_" nil)
(test-extending "(ref x, _)" t)
(test-extending "S(ref x)" t)
(test-extending "P { ref a, .. }" t)
(test-extending "P { a: (ref x), .. }" t)
(test-extending "[_, ref x]" t)
(test-extending "((ref x, _) | (_, ref x))" t)
(test-extending "&ref x" nil)
(test-extending "&(ref x, _)" nil)
(test-extending "x @ (ref y, _)" nil)

; The extension of the parts of an initializer.

(defconst *extending*
  (make-extension :scope 3 :extending t :extended nil))

(assert! (equal (extension-temporary-scope *extending* 7) 7))
(assert! (equal (extension-temporary-scope (extension-of-borrowed *extending*)
                                           7)
                3))
(assert! (equal (extension-temporary-scope
                 (extension-of-base (extension-of-borrowed *extending*))
                 7)
                3))
(assert! (equal (extension-temporary-scope
                 (extension-of-borrowed (extension-of-base *extending*))
                 7)
                7))
(assert! (equal (extension-temporary-scope
                 (extension-of-borrowed (extension-of-part *extending*))
                 7)
                3))
(assert! (equal (extension-temporary-scope
                 (extension-of-borrowed
                  (extension-of-constructor-argument *extending*
                                                     (version-1.87.0)))
                 7)
                7))
(assert! (equal (extension-temporary-scope
                 (extension-of-borrowed
                  (extension-of-constructor-argument *extending*
                                                     (version-1.100.0)))
                 7)
                3))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Promotion: is a borrow of an expression promoted?
; In &&e, which is one expression in our abstract syntax,
; it is the outer borrow, whose temporary is for &e.

(defun promoted (string)
  (b* (((mv & expr env) (let-of-string (str::cat "x = " string)))
       ((unless (and expr (rust$::expression-case expr :borrow-expression)))
        :error)
       (mut (rust$::borrow-expression->mut expr))
       (operand (rust$::borrow-expression->expression expr)))
    (if (rust$::borrow-expression->and-and expr)
        (borrow-constant-p mut operand env)
      (borrow-promoted-p mut operand (val-array nil) env))))

(defmacro test-promoted (string)
  `(assert! (equal (promoted ,string) t)))

(defmacro test-not-promoted (string)
  `(assert! (equal (promoted ,string) nil)))

; Constants: literals, operators, constructors, casts, and parts.

(test-promoted "&1u8")
(test-promoted "&(-1i8)")
(test-promoted "&(1u8 + 2u8)")
(test-promoted "&(200u8 + 100u8)")
(test-promoted "&(1u8 < 2u8)")
(test-promoted "&(1u8, 'a', [true; 3])")
(test-promoted "&S(1u8)")
(test-promoted "&P { a: 1u8, ..P { a: 1u8, b: 2u8 } }")
(test-promoted "&U")
(test-promoted "&E::A")
(test-promoted "&E::B(1u8)")
(test-promoted "&('a' as u32)")
(test-promoted "&(1u8, 2u8).0")
(test-promoted "&{ (1u8, 2u8).0 }")
(test-promoted "&&1u8")
(test-promoted "&&*&1u8")
(test-not-promoted "&&**&&1u8")
(test-not-promoted "&&g()")
(test-promoted "&()")

; Not constants: calls, locals, copies through a reference.

(test-not-promoted "&g()")
(test-not-promoted "&(1u8, g())")
(test-not-promoted "&(1u8, g()).0")
(test-not-promoted "&{ *&1u8 }")
(test-not-promoted "&{ let a: u8 = 1u8; a }")
(test-not-promoted "&P { a: 1u8, ..P { a: 1u8, b: g() } }")

; An unused base of a struct expression does not matter,
; nor does the operand of an array of length 0.

(test-promoted "&P { a: 1u8, b: 2u8, ..P { a: g(), b: g() } }")
(test-promoted "&[g(); 0]")

; Divisions, and indexes.

(test-promoted "&(4u8 / 2u8)")
(test-promoted "&(4i8 % -(1i8))")
(test-not-promoted "&(4u8 / (1u8 + 1u8))")
(test-not-promoted "&(4u8 / { 2u8 })")
(test-not-promoted "&(4u8 / 0u8)")
(test-not-promoted "&(4u8 / 256u8)")
(test-not-promoted "&(-128i8 / -1i8)")
(test-not-promoted "&((1i8 + 1i8) / -1i8)")
(test-promoted "&[1u8, 2u8][g() as usize]")
(test-promoted "&{ [1u8, 2u8][{ 1usize }] }")
(test-promoted "&{ [1u8, 2u8][1usize as usize] }")
(test-not-promoted "&{ [1u8, 2u8][g() as usize] }")
(test-not-promoted "&{ [1u8, 2u8][1u8 as usize] }")

; One source, of those that control can reach.

(test-not-promoted "&if g() == 1u8 { 1u8 } else { 2u8 }")
(test-not-promoted "&if g() == 1u8 { 1u8 } else { 1u8 }")
(test-promoted "&if g() == 1u8 { 1u8 } else { return; }")
(test-promoted "&if g() == 1u8 { 1u8 } else { never() }")
(test-promoted "&match g() { 1u8 => 1u8, _ => { return; g() } }")
(test-promoted "&match g() { _ => 1u8 }")
(test-not-promoted "&match g() { _ => 1u8, 2u8 => 3u8 }")
(test-promoted "&loop { break 1u8; }")
(test-promoted "&loop { loop { break; } break 1u8; }")
(test-promoted "&loop { break 1u8; break g(); }")
(test-not-promoted "&loop { if g() == 1u8 { break 1u8; } break 2u8; }")
(test-promoted "&'l: { loop { break 'l 1u8; } }")
(test-not-promoted "&'l: { break 'l g(); 1u8 }")
(test-promoted "&if g() == 1u8 { 1u8 } else { loop {} }")
(test-promoted "&if g() == 1u8 { g(); } else { return; }")
(test-not-promoted "&if g() == 1u8 {}")

; The outcomes of && and ||, as values and in conditions.

(test-not-promoted "&(true && true)")
(test-promoted "&(g() == 1u8 || never())")
(test-promoted "&if g() == 1u8 && (return) { g() } else { 1u8 }")
(test-promoted "&if !(g() == 1u8 && return) { 1u8 } else { g() }")
(test-not-promoted "&if g() == 1u8 || (return) { g() } else { 1u8 }")
(test-promoted
 "&if g() == 1u8 { 1u8 } else { while true || never() {} g() }")
(test-not-promoted
 "&if g() == 1u8 { 1u8 } else { while true && never() {} g() }")

; Mutable borrows.

(test-promoted "&mut []")
(test-promoted "&mut [1u8; 0]")
(test-promoted "&&mut []")
(test-not-promoted "&mut g()")
(test-not-promoted "&&mut 1u8")

; Bindings by reference: the patterns of the arms of a match.

(defun arm-patterns (arms)
  (if (endp arms)
      nil
    (cons (rust$::match-arm->pattern (car arms))
          (arm-patterns (cdr arms)))))

(defun match-promoted (string val)
  (b* (((mv & expr env) (let-of-string (str::cat "x = " string)))
       ((unless (and expr (rust$::expression-case expr :match-expression)))
        :error))
    (match-promoted-p (arm-patterns (rust$::match-expression->arms expr))
                      (rust$::match-expression->scrutinee expr)
                      val
                      env)))

(defmacro test-match-promoted (string yes/no &key (val '(val-unit)))
  `(assert! (equal (match-promoted ,string ,val) ,yes/no)))

(test-match-promoted "match 1u8 { ref z => 0u8 }" t)
(test-match-promoted "match (1u8, 2u8) { (ref z, _) => 0u8 }" t)
(test-match-promoted "match (1u8, 2u8).0 { ref z => 0u8 }" t)
(test-match-promoted "match (1u8, g()) { (ref z, _) => 0u8 }" nil)
(test-match-promoted "match g() { ref z => 0u8 }" nil)

; A binding by ref mut: to a part of the value, or to all of it.

(test-match-promoted "match (1u8, 2u8) { (ref y, ref mut z) => 0u8 }" nil)
(test-match-promoted "match 1u8 { ref z if true => 0u8, ref mut z => 0u8 }" t)
(test-match-promoted
 "match (1u8, 2u8).0 { ref z if true => 0u8, ref mut z => 0u8 }" nil)
(test-match-promoted "match 1u8 { ref mut z => 0u8 }" nil)
(test-match-promoted "match [] { ref mut z => 0u8 }" t :val (val-array nil))
