; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../printer")

(include-book "std/testing/assert-equal" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define printer-test-render-expr ((expr exprp))
  :returns (string stringp)
  :verify-guards nil
  (b* ((dialect (c::make-dialect :std (c::standard-c17)))
       (pstate (init-pristate (default-priopt) dialect))
       (pstate (print-expr expr (expr-priority-expr) pstate)))
    (acl2::nats=>string (rev (pristate->bytes-rev pstate)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defconst *printer-test-ident*
  (make-expr-ident :ident (ident "x") :info nil))

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary
   :op (unop-plus)
   :arg (make-expr-unary
         :op (unop-plus)
         :arg *printer-test-ident*
         :info nil)
   :info nil))
 "+ +x")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary
   :op (unop-plus)
   :arg (make-expr-unary
         :op (unop-preinc)
         :arg *printer-test-ident*
         :info nil)
   :info nil))
 "+ ++x")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary
   :op (unop-minus)
   :arg (make-expr-unary
         :op (unop-minus)
         :arg *printer-test-ident*
         :info nil)
   :info nil))
 "- -x")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary
   :op (unop-minus)
   :arg (make-expr-unary
         :op (unop-predec)
         :arg *printer-test-ident*
         :info nil)
   :info nil))
 "- --x")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; __extension__ has unary priority and takes a cast expression as operand.

(acl2::assert-equal
 (printer-test-render-expr
  (expr-extension
   (make-expr-unary :op (unop-minus) :arg *printer-test-ident*)))
 "__extension__ -x")

(acl2::assert-equal
 (printer-test-render-expr
  (expr-extension
   (make-expr-cast
    :type (make-tyname :specquals (list (spec/qual-typespec (type-spec-int))))
    :arg *printer-test-ident*)))
 "__extension__ (int) x")

(acl2::assert-equal
 (printer-test-render-expr
  (expr-extension
   (make-expr-binary :op (binop-add)
                     :arg1 *printer-test-ident*
                     :arg2 *printer-test-ident*)))
 "__extension__ (x + x)")

(acl2::assert-equal
 (printer-test-render-expr
  (expr-extension
   (make-expr-funcall :fun *printer-test-ident* :args nil)))
 "__extension__ x()")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-funcall :fun (expr-extension *printer-test-ident*) :args nil))
 "(__extension__ x)()")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-arrsub :arg1 (expr-extension *printer-test-ident*)
                    :arg2 *printer-test-ident*))
 "(__extension__ x)[x]")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary :op (unop-postinc)
                   :arg (expr-extension *printer-test-ident*)))
 "(__extension__ x)++")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The index of an array member designator is followed by a closing bracket.

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-offsetof
   :type (make-tyname :specquals (list (spec/qual-typespec (type-spec-int))))
   :member (make-member-designor-sub
            :member (make-member-designor-ident :ident (ident "a"))
            :index *printer-test-ident*)))
 "__builtin_offsetof(int, a[x])")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The second argument of __builtin_bit_cast is an expression,
; so a comma expression there is not parenthesized.

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-bit-cast
   :type (make-tyname :specquals (list (spec/qual-typespec (type-spec-int))))
   :arg (make-expr-comma :first *printer-test-ident*
                         :next *printer-test-ident*)))
 "__builtin_bit_cast(int, x, x)")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define printer-test-render-hash-if/elif-expr ((expr hash-if/elif-exprp))
  :returns (string stringp)
  :verify-guards nil
  (b* ((dialect (c::make-dialect :std (c::standard-c17)))
       (pstate (init-pristate (default-priopt) dialect))
       (pstate (print-hash-if/elif-expr expr pstate)))
    (acl2::nats=>string (rev (pristate->bytes-rev pstate)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; In #if and #elif expressions,
; two consecutive unary + or - operators are separated by a space.

(defconst *printer-test-hash-number*
  (hash-if/elif-expr-number
   (make-iconst :core (dec/oct/hex-const-dec 1) :suffix? nil :info nil)))

(acl2::assert-equal
 (printer-test-render-hash-if/elif-expr
  (hash-if/elif-expr-plus
   (hash-if/elif-expr-plus *printer-test-hash-number*)))
 "+ +1")

(acl2::assert-equal
 (printer-test-render-hash-if/elif-expr
  (hash-if/elif-expr-minus
   (hash-if/elif-expr-minus *printer-test-hash-number*)))
 "- -1")
