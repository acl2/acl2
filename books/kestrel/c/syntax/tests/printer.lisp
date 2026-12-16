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

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary
   :op (unop-address)
   :arg (make-expr-unary
         :op (unop-address)
         :arg *printer-test-ident*
         :info nil)
   :info nil))
 "& &x")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-unary
   :op (unop-address)
   :arg (expr-label-addr (ident "l"))
   :info nil))
 "& &&l")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Postfix increment and decrement need no parentheses before ->.

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-memberp
   :arg (make-expr-unary :op (unop-postinc) :arg *printer-test-ident*)
   :name (ident "next")))
 "x++->next")

(acl2::assert-equal
 (printer-test-render-expr
  (make-expr-memberp
   :arg (make-expr-unary :op (unop-postdec) :arg *printer-test-ident*)
   :name (ident "next")))
 "x--->next")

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

; Render the output of FORM, which prints into the variable PSTATE,
; using the C17 dialect and the default printing options.

(defmacro printer-test-render (form)
  `(b* ((dialect (c::make-dialect :std (c::standard-c17)))
        (pstate (init-pristate (default-priopt) dialect))
        (pstate ,form))
     (acl2::nats=>string (rev (pristate->bytes-rev pstate)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bitwise negation in #if and #elif conditions is printed as ~.

(acl2::assert-equal
 (printer-test-render
  (print-hash-if/elif-expr
   (hash-if/elif-expr-bitnot
    (hash-if/elif-expr-number
     (make-iconst :core (dec/oct/hex-const-dec 1))))
   pstate))
 "~1")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A header name between angle brackets may contain <.

(acl2::assert-equal
 (printer-test-render
  (print-header-name
   (header-name-angles (list (h-char (char-code #\a))
                             (h-char (char-code #\<))
                             (h-char (char-code #\b))))
   pstate))
 "<a<b>")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An array declarator with qualifiers before static has an opening bracket.

(acl2::assert-equal
 (printer-test-render
  (print-dirdeclor
   (make-dirdeclor-array-static2
    :declor (dirdeclor-ident (ident "a"))
    :qualspecs (list (typequal/attribspec-type (type-qual-const)))
    :size *printer-test-ident*)
   pstate))
 "a[const static x]")

(acl2::assert-equal
 (printer-test-render
  (print-dirabsdeclor
   (make-dirabsdeclor-array-static2
    :declor? nil
    :qualspecs (list (typequal/attribspec-type (type-qual-const)))
    :size *printer-test-ident*)
   pstate))
 "[const static x]")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; If the `then' branch of an if-else ends with an if without else,
; it is printed between braces, so that the else is not parsed as
; belonging to the inner if.

(acl2::assert-equal
 (printer-test-render
  (print-stmt
   (make-stmt-ifelse
    :test (make-expr-ident :ident (ident "a") :info nil)
    :then (make-stmt-if
           :test (make-expr-ident :ident (ident "b") :info nil)
           :then (make-stmt-expr :expr? *printer-test-ident* :info nil))
    :else (make-stmt-expr :expr? *printer-test-ident* :info nil))
   pstate))
 "if (a) {
  if (b)
    x;
} else
  x;
")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An ellipsis is preceded by a comma only if there are parameters.

(defconst *printer-test-int-param*
  (make-param-declon :specs (list (decl-spec-typespec (type-spec-int)))
                     :declor (make-param-declor-none :info nil)))

(acl2::assert-equal
 (printer-test-render
  (print-dirdeclor
   (make-dirdeclor-function-params :declor (dirdeclor-ident (ident "f"))
                                   :params nil
                                   :ellipsis t)
   pstate))
 "f(...)")

(acl2::assert-equal
 (printer-test-render
  (print-dirabsdeclor
   (make-dirabsdeclor-function :declor? nil
                               :params nil
                               :ellipsis t)
   pstate))
 "(...)")

(acl2::assert-equal
 (printer-test-render
  (print-dirabsdeclor
   (make-dirabsdeclor-function :declor? nil
                               :params (list *printer-test-int-param*)
                               :ellipsis t)
   pstate))
 "(int, ...)")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The closing brace of a structure defined in a block is indented.

(defconst *printer-test-block-struct*
  (stmt-compound
   (make-comp-stmt
    :labels nil
    :items
    (list
     (make-block-item-declon
      :declon
      (make-declon-declon
       :extension nil
       :specs
       (list
        (decl-spec-typespec
         (make-type-spec-struct
          :spec
          (make-struni-spec
           :attribs nil
           :name? (ident "s")
           :members
           (list
            (make-struct-declon-member
             :extension nil
             :specquals (list (spec/qual-typespec (type-spec-int)))
             :declors (list (make-struct-declor
                             :declor? (make-declor
                                       :pointers nil
                                       :direct (dirdeclor-ident (ident "x")))
                             :expr? nil
                             :info nil))
             :attribs nil)))
          :info nil)))
       :declors nil)
      :info nil)))))

(acl2::assert-equal
 (printer-test-render (print-stmt *printer-test-block-struct* pstate))
 "{
  struct s {
    int x;
  };
}
")
