; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../parser")

(include-book "std/testing/assert-bang-stobj" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; for ASSERT!-STOBJ
(make-event (er-progn (add-global-stobj 'parstate state)
                      (acl2::value '(value-triple nil)))
            :check-expansion t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Test parsing functions.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro test-parse (fn
                      input
                      &key
                      pos
                      more-inputs
                      dialect
                      skip-control-lines
                      cond)
  ;; INPUT is an ACL2 term with the text to parse,
  ;; where the term evaluates to a string.
  ;; Optional POS is the initial position for the parser state.
  ;; Optional MORE-INPUTS go just before parser state input.
  ;; DIALECT indicates the C dialect.
  ;; SKIP-CONTROL-LINES flag says to skip #... control lines.
  ;; Optional COND may be over variables AST, SPAN, PARSTATE.
  `(assert!-stobj
    (b* ((dialect (or ,dialect (c::make-dialect :std (c::standard-c17))))
         (parstate (init-parstate ""
                                  (acl2::string=>nats ,input)
                                  dialect
                                  ,skip-control-lines
                                  parstate))
         (,(cond ((eq fn 'parse-translation-unit)
                  '(mv erp ?ast parstate))
                 (t '(mv erp ?ast ?span parstate)))
          (,fn ,@more-inputs parstate))
         ,@(and pos
                `((parstate (update-parstate->position ,pos parstate)))))
      (mv (if erp
              (cw "~@0" erp) ; CW returns NIL, so ASSERT!-STOBJ fails
            ,(or cond t)) ; assertion passes if COND is absent or else holds
          parstate))
    parstate))

(defmacro test-parse-fail (fn
                           input
                           &key
                           pos
                           more-inputs
                           dialect
                           skip-control-lines)
  ;; INPUT is an ACL2 term with the text to parse,
  ;; where the term evaluates to a string.
  ;; Optional POS is the initial position for the parser state.
  ;; Optional MORE-INPUTS go just before parser state input.
  ;; DIALECT indicates the C dialect.
  ;; SKIP-CONTROL-LINES flag says to skip #... control lines.
  `(assert!-stobj
    (b* ((dialect (or ,dialect (c::make-dialect :std (c::standard-c17))))
         (parstate (init-parstate ""
                                  (acl2::string=>nats ,input)
                                  dialect
                                  ,skip-control-lines
                                  parstate))
         (,(cond ((eq fn 'parse-translation-unit)
                  '(mv erp ?ast parstate))
                 (t '(mv erp ?ast ?span parstate)))
          (,fn ,@more-inputs parstate))
         ,@(and pos
                `((parstate (update-parstate->position ,pos parstate)))))
      (mv erp parstate))
    parstate))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-cast-expression

(test-parse
 parse-cast-expression
 "0xFFFF"
 :cond (expr-case ast :const))

(test-parse
 parse-cast-expression
 "(uint32_t) x"
 :cond (expr-case ast :cast))

(test-parse
 parse-cast-expression
 "(T) (x)"
 :cond (expr-case ast :cast/call-ambig))

(test-parse
 parse-cast-expression
 "(T) * x"
 :cond (expr-case ast :cast/mul-ambig))

(test-parse
 parse-cast-expression
 "(T) + x"
 :cond (expr-case ast :cast/add-ambig))

(test-parse
 parse-cast-expression
 "(T) - x"
 :cond (expr-case ast :cast/sub-ambig))

(test-parse
 parse-cast-expression
 "(T) & x"
 :cond (expr-case ast :cast/and-ambig))

(test-parse
 parse-cast-expression
 "(T) && x"
 :cond (and (expr-case ast :paren)
            (expr-case (expr-paren->inner ast) :ident)))

(test-parse
 parse-cast-expression
 "(T) && x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :cast/logand-ambig))

(test-parse
 parse-cast-expression
 "(A(B)) ++ (C) [3]"
 :cond (and (expr-case ast :cast/call-ambig)
            (equal (expr-cast/call-ambig->inc/dec ast)
                   (list (inc/dec-op-inc)))))

(test-parse
 parse-cast-expression
 "(( __be16)(__u16)f());"
 :cond (and (expr-case ast :paren)
            (expr-case (expr-paren->inner ast) :cast)
            (expr-case (expr-cast->arg (expr-paren->inner ast)) :cast)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-unary-expression

(test-parse
 parse-unary-expression
 "123")

(test-parse
 parse-unary-expression
 "sizeof y"
 :cond (expr-case ast :unary))

(test-parse
 parse-unary-expression
 "sizeof (x+y)"
 :cond (expr-case ast :unary))

(test-parse
 parse-unary-expression
 "sizeof (_Atomic(int))"
 :cond (expr-case ast :sizeof))

(test-parse
 parse-unary-expression
 "sizeof (var_or_tydef)"
 :cond (expr-case ast :sizeof-ambig))

(test-parse
 parse-unary-expression
 "sizeof(also(ambig))"
 :cond (expr-case ast :sizeof-ambig))

(test-parse
 parse-unary-expression
 "sizeof(x).m"
 :cond (and (expr-case ast :unary)
            (expr-case (expr-unary->arg ast) :member)))

(test-parse
 parse-unary-expression
 "sizeof(x)->m"
 :cond (and (expr-case ast :unary)
            (expr-case (expr-unary->arg ast) :memberp)))

(test-parse-fail
 parse-unary-expression
 "_Alignof y")

(test-parse
 parse-unary-expression
 "_Alignof y"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :unary))

(test-parse
 parse-unary-expression
 "_Alignof(int)"
 :cond (expr-case ast :alignof))

(test-parse-fail
 parse-unary-expression
 "__alignof(int)")

(test-parse-fail
 parse-unary-expression
 "__alignof__(int)")

(test-parse
 parse-unary-expression
 "_Alignof (x+y)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :unary))

(test-parse
 parse-unary-expression
 "__alignof__ (_Atomic(int))"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :alignof))

(test-parse
 parse-unary-expression
 "_Alignof (var_or_tydef)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :alignof-ambig))

(test-parse
 parse-unary-expression
 "__alignof(also(ambig))"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :alignof-ambig))

(test-parse
 parse-unary-expression
 "__alignof__(x).m"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :unary)
            (expr-case (expr-unary->arg ast) :member)))

(test-parse
 parse-unary-expression
 "_Alignof(x)->m"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :unary)
            (expr-case (expr-unary->arg ast) :memberp)))

(test-parse-fail
 parse-unary-expression
 "&&label")

(test-parse
 parse-unary-expression
 "&&label"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :label-addr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-postfix-expression

(test-parse
 parse-postfix-expression
 "var"
 :cond (expr-case ast :ident))

(test-parse
 parse-postfix-expression
 "var[4]"
 :cond (expr-case ast :arrsub))

(test-parse
 parse-postfix-expression
 "var[4].a->u(y,w)[q+e]"
 :cond (and (expr-case ast :arrsub)
            (expr-case (expr-arrsub->arg1 ast) :funcall)
            (expr-case (expr-arrsub->arg2 ast) :binary)))

(test-parse
 parse-postfix-expression
 "(int[]) { 1, 2, 3, }")

(test-parse
 parse-postfix-expression
 "(int) {}.x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :member))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-expression

(test-parse
 parse-expression
 "f(x+1,3)")

(test-parse
 parse-expression
 "__builtin_types_compatible_p(typeof(a), signed long long)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-expression
 "__builtin_offsetof(struct pt_regs, ss)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-expression
 "__builtin_va_arg(args, ngx_str_t *)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-expression
 "__builtin_bit_cast(unsigned int, x)"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (expr-case ast :bit-cast))

(test-parse
 parse-expression
 "__builtin_bit_cast(int, a, b)"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (and (expr-case ast :bit-cast)
            (expr-case (expr-bit-cast->arg ast) :comma)))

(test-parse-fail
 parse-expression
 "__builtin_bit_cast(unsigned int, x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-expression
 "({x = 0;})(x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :funcall))

(test-parse
 parse-expression
 "sizeof(*ctx)"
 :cond (and (expr-case ast :unary)
            (expr-case (expr-unary->arg ast) :paren)))

(test-parse
 parse-expression
 "__extension__ x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :extension)
            (expr-case (expr-extension->expr ast) :ident)))

(test-parse
 parse-expression
 "__extension__ x + y"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :binary)
            (expr-case (expr-binary->arg1 ast) :extension)
            (expr-case (expr-binary->arg2 ast) :ident)))

(test-parse
 parse-expression
 "__extension__ (x + y)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :extension)
            (expr-case (expr-extension->expr ast) :paren)))

(test-parse
 parse-expression
 "__extension__ -x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :extension)
            (expr-case (expr-extension->expr ast) :unary)))

(test-parse
 parse-expression
 "__extension__ (int)x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :extension)
            (expr-case (expr-extension->expr ast) :cast)))

(test-parse
 parse-expression
 "__extension__ f(x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :extension)
            (expr-case (expr-extension->expr ast) :funcall)))

(test-parse
 parse-expression
 "__extension__ p[0].m++"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :extension)
            (b* ((arg (expr-extension->expr ast)))
              (and (expr-case arg :unary)
                   (unop-case (expr-unary->op arg) :postinc)
                   (expr-case (expr-unary->arg arg) :member)))))

(test-parse
 parse-expression
 "__extension__ __extension__ *p"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (and (expr-case ast :extension)
            (expr-case (expr-extension->expr ast) :extension)))

(test-parse
 parse-expression
 "__extension__ (int)x + y"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (and (expr-case ast :binary)
            (expr-case (expr-binary->arg1 ast) :extension)
            (expr-case (expr-binary->arg2 ast) :ident)))

(test-parse
 parse-expression
 "sizeof __extension__ (int)x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :unary)
            (unop-case (expr-unary->op ast) :sizeof)
            (expr-case (expr-unary->arg ast) :extension)))

(test-parse
 parse-expression
 "((int) {}.x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :paren)
            (expr-case (expr-paren->inner ast) :member)))

(test-parse
 parse-expression
 "sizeof ((struct s) {}.x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :unary))

(test-parse
 parse-expression
 "((struct s) {}.x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :paren)
            (expr-case (expr-paren->inner ast) :member)))

(test-parse
 parse-expression
 "(struct s) {}.x"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :member))

(test-parse
 parse-expression
 "((struct s) {})"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :paren)
            (expr-case (expr-paren->inner ast) :complit)))

(test-parse
 parse-expression
 "(id) {}.x)"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (expr-case ast :member))

(test-parse
 parse-expression
 "((id) {}.x))"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (expr-case ast :paren)
            (expr-case (expr-paren->inner ast) :member)))

(test-parse
 parse-expression
 "(f)()"
 :cond (equal (expr-kind ast) :funcall))

(test-parse
 parse-expression
 "(x->y >= (f()) && x->y < (g()))"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-expression
 "true"
 :dialect (c::make-dialect :std (c::standard-c17))
 :cond (expr-case ast :ident))

(test-parse
 parse-expression
 "false"
 :dialect (c::make-dialect :std (c::standard-c17))
 :cond (expr-case ast :ident))

(test-parse
 parse-expression
 "true"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (expr-case ast :const)
            (const-case (expr-const->const ast) :int)))

(test-parse
 parse-expression
 "false"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (expr-case ast :const)
            (const-case (expr-const->const ast) :int)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-designator

(test-parse
 parse-designator
 "[18]")

(test-parse
 parse-designator
 "[0 ... 9]"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse-fail
 parse-designator
 "[0 ... 9]")

(test-parse
 parse-designator
 ".m")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-struct-or-union-specifier

(test-parse
 parse-struct-or-union-specifier
 "empty {}"
 :pos (position "" 1 7)
 :more-inputs (t (span (position "" 1 0) (position "" 1 6)))
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (type-spec-case ast :struct-empty))

(test-parse
 parse-struct-or-union-specifier
 "{}"
 :pos (position "" 1 7)
 :more-inputs (t (span (position "" 1 0) (position "" 1 6)))
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (type-spec-case ast :struct-empty))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-array/function-abstract-declarator

(test-parse
 parse-array/function-abstract-declarator
 "[]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-array/function-abstract-declarator
 "[const]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-array/function-abstract-declarator
 "[const _Atomic]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-array/function-abstract-declarator
 "[*uu]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-array/function-abstract-declarator
 "[*]"
 :cond (dirabsdeclor-case ast :array-star))

(test-parse
 parse-array/function-abstract-declarator
 "[80]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-array/function-abstract-declarator
 "[restrict 80+0]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-array/function-abstract-declarator
 "[static restrict 80+0]"
 :cond (dirabsdeclor-case ast :array-static1))

(test-parse
 parse-array/function-abstract-declarator
 "[restrict static 80+0]"
 :cond (dirabsdeclor-case ast :array-static2))

(test-parse
 parse-array/function-abstract-declarator
 "(id)"
 :cond (dirabsdeclor-case ast :function))

(test-parse
 parse-array/function-abstract-declarator
 "(int x, int y)"
 :cond (dirabsdeclor-case ast :function))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-direct-abstract-declarator

(test-parse
 parse-direct-abstract-declarator
 "(*)"
 :cond (dirabsdeclor-case ast :paren))

(test-parse
 parse-direct-abstract-declarator
 "(*)[]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-direct-abstract-declarator
 "(*)[const _Atomic]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-direct-abstract-declarator
 "(*)[80]"
 :cond (dirabsdeclor-case ast :array))

(test-parse
 parse-direct-abstract-declarator
 "(*)[80](int x, int y)"
 :cond (dirabsdeclor-case ast :function))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-direct-declarator

(test-parse
 parse-direct-declarator
 "x"
 :cond (dirdeclor-case ast :ident))

(test-parse
 parse-direct-declarator
 "(x)"
 :cond (dirdeclor-case ast :paren))

(test-parse
 parse-direct-declarator
 "x[]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[10]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[a+b]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[const a+b]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[const volatile a+b]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[static a+b]"
 :cond (dirdeclor-case ast :array-static1))

(test-parse
 parse-direct-declarator
 "x[static const a+b]"
 :cond (dirdeclor-case ast :array-static1))

(test-parse
 parse-direct-declarator
 "x[const static a+b]"
 :cond (dirdeclor-case ast :array-static2))

(test-parse
 parse-direct-declarator
 "x[*]"
 :cond (dirdeclor-case ast :array-star))

(test-parse
 parse-direct-declarator
 "x[*y]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[restrict *]"
 :cond (dirdeclor-case ast :array-star))

(test-parse
 parse-direct-declarator
 "x[restrict *y]"
 :cond (dirdeclor-case ast :array))

(test-parse
 parse-direct-declarator
 "x[_Atomic static *y]"
 :cond (dirdeclor-case ast :array-static2))

(test-parse
 parse-direct-declarator
 "(a)(b)"
 :cond (dirdeclor-case ast :function-params))

(test-parse
 parse-direct-declarator
 "f(int, _Bool)"
 :cond (dirdeclor-case ast :function-params))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-abstract-declarator

(test-parse
 parse-abstract-declarator
 "[a[3]]"
 :cond (and (equal (absdeclor->pointers ast) nil)
            (dirabsdeclor-case (absdeclor->direct? ast) :array)))

(test-parse
 parse-abstract-declarator
 "(a)"
 :cond (and (equal (absdeclor->pointers ast) nil)
            (dirabsdeclor-case (absdeclor->direct? ast) :function)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-declarator

(test-parse
 parse-declarator
 "o")

(test-parse
 parse-declarator
 "*o")

(test-parse
 parse-declarator
 "*o[15]")

(test-parse
 parse-declarator
 "(*o)[15]")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-struct-declaration

(test-parse
 parse-struct-declaration
 ";"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (struct-declon-case ast :empty))

(test-parse-fail
 parse-struct-declaration
 ";")

(test-parse
 parse-struct-declaration
 "int __attribute((a));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (equal ast
              (make-struct-declon-member
               :extension nil
               :specquals (list (spec/qual-typespec (type-spec-int))
                                (spec/qual-attrib
                                 (make-attrib-spec
                                  :uscores nil
                                  :attribs (list (attrib-name-only
                                                  (attrib-name-ident
                                                   (ident "a")))))))
               :declors nil
               :attribs nil)))

(test-parse
 parse-struct-declaration
 "_Alignas(int) char c;"
 :cond (and (struct-declon-case ast :member)
            (b* ((specqual (car (struct-declon-member->specquals ast))))
              (and (spec/qual-case specqual :align)
                   (b* ((alignspec (spec/qual-align->spec specqual)))
                     (and (align-spec-case alignspec :alignas-type)
                          (equal (align-spec-alignas-type->uscore alignspec)
                                 t)))))))

(test-parse
 parse-struct-declaration
 "alignas(int) char c;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (struct-declon-case ast :member)
            (b* ((specqual (car (struct-declon-member->specquals ast))))
              (and (spec/qual-case specqual :align)
                   (b* ((alignspec (spec/qual-align->spec specqual)))
                     (and (align-spec-case alignspec :alignas-type)
                          (equal (align-spec-alignas-type->uscore alignspec)
                                 nil)))))))

(test-parse
 parse-struct-declaration
 "char alignas(int) c;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (struct-declon-case ast :member)
            (b* ((specqual (cadr (struct-declon-member->specquals ast))))
              (and (spec/qual-case specqual :align)
                   (b* ((alignspec (spec/qual-align->spec specqual)))
                     (and (align-spec-case alignspec :alignas-type)
                          (equal (align-spec-alignas-type->uscore alignspec)
                                 nil)))))))

(test-parse
 parse-struct-declaration
 "_Static_assert(1, \"m\");"
 :cond (and (struct-declon-case ast :statassert)
            (b* ((statassert (struct-declon-statassert->statassert ast)))
              (equal (statassert->uscore statassert) t))))

(test-parse
 parse-struct-declaration
 "static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (struct-declon-case ast :statassert)
            (b* ((statassert (struct-declon-statassert->statassert ast)))
              (equal (statassert->uscore statassert) nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-struct-declaration-list

(test-parse
 parse-struct-declaration-list
 "int x; static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (equal (len ast) 2)
            (struct-declon-case (cadr ast) :statassert)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-parameter-declaration

(test-parse
 parse-parameter-declaration
 "int x,"
 :cond (param-declor-case (param-declon->declor ast) :nonabstract))

(test-parse
 parse-parameter-declaration
 "int *x,"
 :cond (param-declor-case (param-declon->declor ast) :nonabstract))

(test-parse
 parse-parameter-declaration
 "int *,"
 :cond (param-declor-case (param-declon->declor ast) :abstract))

(test-parse
 parse-parameter-declaration
 "int (x)(y))"
 :cond (param-declor-case (param-declon->declor ast) :ambig))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-type-name

(test-parse
 parse-type-name
 "_Bool"
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec (type-spec-bool t))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "bool"
 :dialect (c::make-dialect :std (c::standard-c17))
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (make-type-spec-typedef :name (ident "bool")
                                                  :info nil))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "bool"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec (type-spec-bool nil))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "_Bool"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec (type-spec-bool t))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "_Complex"
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (type-spec-complex (keyword-uscores-none)))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "__complex"
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (make-type-spec-typedef :name (ident "__complex")
                                                  :info nil))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "__complex"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (type-spec-complex (keyword-uscores-start)))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "__complex__"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (type-spec-complex (keyword-uscores-both)))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "__complex"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (type-spec-complex (keyword-uscores-start)))))
            (equal (tyname->declor? ast)
                   nil)))

(test-parse
 parse-type-name
 "__complex__"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (and (equal (tyname->specquals ast)
                   (list (spec/qual-typespec
                          (type-spec-complex (keyword-uscores-both)))))
            (equal (tyname->declor? ast)
                   nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-declarator-or-abstract-declarator

(test-parse
 parse-declarator-or-abstract-declarator
 "zzz,"
 :cond (amb?-declor/absdeclor-case ast :declor))

(test-parse
 parse-declarator-or-abstract-declarator
 "(*),"
 :cond (amb?-declor/absdeclor-case ast :absdeclor))

(test-parse
 parse-declarator-or-abstract-declarator
 "(h),"
 :cond (amb?-declor/absdeclor-case ast :ambig))

(test-parse
 parse-declarator-or-abstract-declarator
 "(h)[*],"
 :cond (amb?-declor/absdeclor-case ast :ambig))

(test-parse
 parse-declarator-or-abstract-declarator
 "(h)[*](uint32_t),"
 :cond (amb?-declor/absdeclor-case ast :ambig))

(test-parse
 parse-declarator-or-abstract-declarator
 "(h)[*](uint32_t)(T,T),"
 :cond (amb?-declor/absdeclor-case ast :ambig))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-expression-or-type-name

(test-parse
 parse-expression-or-type-name
 "abc)"
 :more-inputs (t)
 :cond (amb?-expr/tyname-case ast :ambig))

(test-parse
 parse-expression-or-type-name
 "id(id))"
 :more-inputs (nil)
 :cond (amb?-expr/tyname-case ast :ambig))

(test-parse
 parse-expression-or-type-name
 "+x)"
 :more-inputs (t)
 :cond (amb?-expr/tyname-case ast :expr))

(test-parse
 parse-expression-or-type-name
 "int *)"
 :more-inputs (nil)
 :cond (amb?-expr/tyname-case ast :tyname))

(test-parse
 parse-expression-or-type-name
 "a + b)"
 :more-inputs (t)
 :cond (amb?-expr/tyname-case ast :expr))

(test-parse
 parse-expression-or-type-name
 "a _Atomic)"
 :more-inputs (nil)
 :cond (amb?-expr/tyname-case ast :tyname))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-declaration

(test-parse
 parse-declaration
 "extern int remove (const char *__filename)
    __attribute__ ((__nothrow__ , __leaf__));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-declaration
 "int __seg_fs *x;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-declaration
 "int __seg_gs *x;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-declaration
 "int * _Nonnull ptr = 0;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-parse
 parse-declaration
 "int * _Null_unspecified ptr = 0;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-parse
 parse-declaration
 "int * _Nullable ptr = 0;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-parse
 parse-declaration
 "int * _Nullable_result f();"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t))

(test-parse-fail
 parse-declaration
 "int * _Nonnull ptr = 0;") ; no Clang extensions

(test-parse-fail
 parse-declaration
 "int * _Nonnull ptr = 0;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)) ; Clang-only extension

(test-parse
 parse-declaration
 "char * __capability p;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

(test-parse
 parse-declaration
 "__capability char *p;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

(test-parse-fail
 parse-declaration
 "char * __capability p;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)) ; no CHERI extensions

(test-parse
 parse-declaration
 "unsigned __intcap x;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t :cheri t))

(test-parse
 parse-declaration
 "_Alignas(16) int x;"
 :cond (and (declon-case ast :declon)
            (b* ((declspec (car (declon-declon->specs ast))))
              (and (decl-spec-case declspec :align)
                   (b* ((alignspec (decl-spec-align->spec declspec)))
                     (and (align-spec-case alignspec :alignas-expr)
                          (equal (align-spec-alignas-expr->uscore alignspec)
                                 t)))))))

(test-parse-fail
 parse-declaration
 "alignas(16) int x;"
 :dialect (c::make-dialect :std (c::standard-c17))) ; not a keyword in C17

(test-parse
 parse-declaration
 "alignas(16) int x;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :declon)
            (b* ((declspec (car (declon-declon->specs ast))))
              (and (decl-spec-case declspec :align)
                   (b* ((alignspec (decl-spec-align->spec declspec)))
                     (and (align-spec-case alignspec :alignas-expr)
                          (equal (align-spec-alignas-expr->uscore alignspec)
                                 nil)))))))

(test-parse
 parse-declaration
 "_Alignas(16) int x;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :declon)
            (b* ((declspec (car (declon-declon->specs ast))))
              (and (decl-spec-case declspec :align)
                   (b* ((alignspec (decl-spec-align->spec declspec)))
                     (and (align-spec-case alignspec :alignas-expr)
                          (equal (align-spec-alignas-expr->uscore alignspec)
                                 t)))))))

(test-parse
 parse-declaration
 "alignas(T) int x;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :declon)
            (b* ((declspec (car (declon-declon->specs ast))))
              (and (decl-spec-case declspec :align)
                   (b* ((alignspec (decl-spec-align->spec declspec)))
                     (and (align-spec-case alignspec :alignas-ambig)
                          (equal (align-spec-alignas-ambig->uscore alignspec)
                                 nil)))))))

(test-parse
 parse-declaration
 "_Static_assert(1, \"m\");"
 :cond (and (declon-case ast :statassert)
            (b* ((statassert (declon-statassert->statassert ast)))
              (equal (statassert->uscore statassert) t))))

(test-parse-fail
 parse-declaration
 "static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c17))) ; not a keyword in C17

(test-parse
 parse-declaration
 "static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :statassert)
            (b* ((statassert (declon-statassert->statassert ast)))
              (equal (statassert->uscore statassert) nil))))

(test-parse
 parse-declaration
 "_Static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :statassert)
            (b* ((statassert (declon-statassert->statassert ast)))
              (equal (statassert->uscore statassert) t))))

(test-parse
 parse-declaration
 "_Thread_local int x;"
 :cond (and (declon-case ast :declon)
            (equal (car (declon-declon->specs ast))
                   (decl-spec-stoclass (stor-spec-thread-local t)))))

(test-parse
 parse-declaration
 "thread_local int x;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :declon)
            (equal (car (declon-declon->specs ast))
                   (decl-spec-stoclass (stor-spec-thread-local nil)))))

(test-parse
 parse-declaration
 "_Thread_local int x;"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (declon-case ast :declon)
            (equal (car (declon-declon->specs ast))
                   (decl-spec-stoclass (stor-spec-thread-local t)))))

(test-parse
 parse-declaration
 "__thread int x;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (declon-case ast :declon)
            (equal (car (declon-declon->specs ast))
                   (decl-spec-stoclass (stor-spec-thread)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-statement

(test-parse
 parse-statement
 "return __extension__ -x;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (stmt-case ast :return)
            (expr-case (stmt-return->expr? ast) :extension)
            (equal (position->column (span->start span)) 0)
            (equal (position->column (span->end span)) 23)))

(test-parse
 parse-statement
 "return __extension__ (int)x;"
 :dialect (c::make-dialect :std (c::standard-c17) :clang t)
 :cond (and (stmt-case ast :return)
            (expr-case (stmt-return->expr? ast) :extension)))

(test-parse-fail
 parse-statement
 "return __extension__ ;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse-fail
 parse-statement
 "return __extension__ x;")

(test-parse
 parse-statement
 "   printf(\"exploit_read_from_file(): \"
          \"bytes_read=%zd is supposed to be bytes_expected_to_be_read=%zd, \"
          \"pre_offset=%ld is supposed to be post_offset=%ld, \"
          \"pre_offset is supposed to be 1, \"
          \"post_offset is supposed to be 1.\\n\",
          ret, exploit_size,
          pre_offset, post_offset);")

(test-parse
 parse-statement
 "return (*(const volatile typeof( _Generic((*(unsigned long *)addr), char: (char)0, unsigned char: (unsigned char)0, signed char: (signed char)0, unsigned short: (unsigned short)0, signed short: (signed short)0, unsigned int: (unsigned int)0, signed int: (signed int)0, unsigned long: (unsigned long)0, signed long: (signed long)0, unsigned long long: (unsigned long long)0, signed long long: (signed long long)0, default: (*(unsigned long *)addr))) *)&(*(unsigned long *)addr));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-statement
 "case 'a' ... 'z': return;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-statement
 "{}")

(test-parse
 parse-statement
 "{
  int x = 0;
}")

(test-parse
 parse-statement
 "{
  __label__ lab;
  int x = 0;
}"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (stmt-case ast :compound)
            (equal (comp-stmt->labels (stmt-compound->stmt ast))
                   (list (list (ident "lab"))))))

(test-parse
 parse-statement
 "{
  __label__ lab1, lab2;
  int x = 0;
}"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (stmt-case ast :compound)
            (equal (comp-stmt->labels (stmt-compound->stmt ast))
                   (list (list (ident "lab1")
                               (ident "lab2"))))))

(test-parse
 parse-statement
 "{
  __label__ lab1, lab2;
  __label__ lab3;
  int x = 0;
}"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (stmt-case ast :compound)
            (equal (comp-stmt->labels (stmt-compound->stmt ast))
                   (list (list (ident "lab1")
                               (ident "lab2"))
                         (list (ident "lab3"))))))

(test-parse
 parse-statement
 "__attribute__((fallthrough));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (stmt-case ast :null-attrib))

(test-parse
 parse-statement
 "__attribute__((assume(x == 42)));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (stmt-case ast :null-attrib))

(test-parse
 parse-statement
 "__attribute__((musttail)) return bar();"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (stmt-case ast :return-attrib))

(test-parse
 parse-statement
 "return __extension__ (int) x;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-statement
 "return __extension__ (int) { 0 };"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-block-item

(test-parse
 parse-block-item
 "idx = &((char*)session_peak())[i*BUFSIZE];")

(test-parse
 parse-block-item
 "__attribute__((fallthrough));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (block-item-case ast :stmt)
            (stmt-case (block-item-stmt->stmt ast) :null-attrib)))

(test-parse
 parse-block-item
 "__attribute__((assume(x == 42)));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (block-item-case ast :stmt)
            (stmt-case (block-item-stmt->stmt ast) :null-attrib)))

(test-parse
 parse-block-item
 "__attribute__((musttail)) return bar();"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (and (block-item-case ast :stmt)
            (stmt-case (block-item-stmt->stmt ast) :return-attrib)))

(test-parse
 parse-block-item
 "static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (block-item-case ast :declon)
            (b* ((declon (block-item-declon->declon ast)))
              (and (declon-case declon :statassert)
                   (b* ((statassert (declon-statassert->statassert declon)))
                     (equal (statassert->uscore statassert) nil))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-external-declaration

(test-parse
 parse-external-declaration
 ";"
 :cond (ext-declon-case ast :empty)
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-external-declaration
 "static_assert(1, \"m\");"
 :dialect (c::make-dialect :std (c::standard-c23))
 :cond (and (ext-declon-case ast :declon)
            (b* ((declon (ext-declon-declon->declon ast)))
              (and (declon-case declon :statassert)
                   (b* ((statassert (declon-statassert->statassert declon)))
                     (equal (statassert->uscore statassert) nil))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-hash-if-or-ifdef-or-ifndef

(test-parse
 parse-hash-if-or-ifdef-or-ifndef
 "if defined(M)"
 :pos (position "" 1 7)
 :more-inputs ((span (position "" 1 6) (position "" 1 6)))
 :cond (equal ast
              (hash-if/ifdef/ifndef-if
               (hash-if/elif-expr-defined (ident "M")))))

(test-parse
 parse-hash-if-or-ifdef-or-ifndef
 "if 2 + 3"
 :pos (position "" 1 7)
 :more-inputs ((span (position "" 1 6) (position "" 1 6)))
 :cond (equal ast
              (hash-if/ifdef/ifndef-if
               (hash-if/elif-expr-add
                (hash-if/elif-expr-number
                 (iconst (dec/oct/hex-const-dec 2) nil nil))
                (hash-if/elif-expr-number
                 (iconst (dec/oct/hex-const-dec 3) nil nil))))))

(test-parse
 parse-hash-if-or-ifdef-or-ifndef
 "if 'a'"
 :pos (position "" 1 7)
 :more-inputs ((span (position "" 1 6) (position "" 1 6)))
 :cond (equal ast
              (hash-if/ifdef/ifndef-if
               (hash-if/elif-expr-char
                (cconst nil (list (c-char-char (char-code #\a))))))))

(test-parse
 parse-hash-if-or-ifdef-or-ifndef
 "ifdef X"
 :pos (position "" 1 7)
 :more-inputs ((span (position "" 1 6) (position "" 1 6)))
 :cond (equal ast
              (hash-if/ifdef/ifndef-ifdef (ident "X"))))

(test-parse
 parse-hash-if-or-ifdef-or-ifndef
 "ifndef X"
 :pos (position "" 1 7)
 :more-inputs ((span (position "" 1 6) (position "" 1 6)))
 :cond (equal ast
              (hash-if/ifdef/ifndef-ifndef (ident "X"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-translation-item

(test-parse
 parse-translation-item
 "#include \"f.c\"")

(test-parse
 parse-translation-item
 "#include <f.h>")

(test-parse
 parse-translation-item
 "#define X X")

(test-parse-fail
 parse-translation-item
 "#define X Y")

(test-parse
 parse-translation-item
 "#undef X")

(test-parse
 parse-translation-item
 "#if defined(M)
  int x;
  #endif")

(test-parse
 parse-translation-item
 "#if defined(M)
  int x;
  #else
  int y;
  #endif")

(test-parse
 parse-translation-item
 "#if defined(M)
  int x;
  #elif defined (N)
  int y;
  #endif")

(test-parse
 parse-translation-item
 "#if defined(M)
  int x;
  #elif defined (N)
  int y;
  #elif defined (O)
  int z;
  #endif")

(test-parse
 parse-translation-item
 "#if defined(M)
  int x;
  #elif defined (N)
  int y;
  #elif defined (O)
  int z;
  #else
  int w;
  #endif")

(test-parse
 parse-translation-item
 "#ifdef X
  int x;
  #elif defined (N)
  int y;
  #elif defined (O)
  int z;
  #else
  int w;
  #endif")

(test-parse
 parse-translation-item
 "#ifndef Y
  int x;
  #elif defined (N)
  int y;
  #elif defined (O)
  int z;
  #else
  int w;
  #endif")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-*-translation-item

(test-parse
 parse-*-translation-item
 "struct mystruct
{
   int *val;
};")

(test-parse
 parse-*-translation-item
 "typedef void foo;
struct bar
{
 int val;
};")

(test-parse
 parse-*-translation-item
 "int ith(int *a) {
 return a[0];
}")

(test-parse
 parse-*-translation-item
 "int ith(int a[]) {
 return a[0];
}")

(test-parse
 parse-*-translation-item
 "void foo (int val) {
 printf(\"Val = %d\\n\", val);
}")

(test-parse
 parse-*-translation-item
 "int main() { }")

(test-parse
 parse-*-translation-item
 "int foo (unsigned int v)
{
 return (v >> 1);
}")

(test-parse
 parse-*-translation-item
 "void encrypt (uint32_t* v) {
}")

(test-parse
 parse-*-translation-item
 "void encrypt () {
  uint32_t v0=1;
}")

(test-parse
 parse-*-translation-item
 "void foo () {
  gen_config_t gen_config = {100};
}")

(test-parse
 parse-*-translation-item
 "int A [] = {0,1,2,3};")

(test-parse
 parse-*-translation-item
 "int spec_int(unsigned int v)
{
  unsigned int c;
  for (c = 0; v; v >>= 1)
    c += v & 1;
  return c;
}")

(test-parse
 parse-*-translation-item
 "int sum(int a[], int n) {
  int s = 0;
  for (int i = 1; i <= n; ++i)
    s += a[i];
  return s;
}")

(test-parse
 parse-*-translation-item
 "int foo (char x, char y) { return x < y && y < x; }")

(test-parse
 parse-*-translation-item
 "int foo (int x, int y) { return x < y || y < x; }")

(test-parse
 parse-*-translation-item
 "int foo (int x) { int z = 0 ; z &= x; }")

(test-parse
 parse-*-translation-item
 "void foo () {
  while (x > y) {
    x++;
  }
}")

(test-parse
 parse-*-translation-item
 "int foo () {
  int i = 0;
  i--;
}")

(test-parse
 parse-*-translation-item
 "int main() {
 int a = 10, b = 5;
 a %= b;
}")

(test-parse
 parse-*-translation-item
 "char string[] = \"\";")

(test-parse
 parse-*-translation-item
 "void foo () {
  managedtask * newtask = (managedtask *) malloc(sizeof(managedtask));
}")

(test-parse
 parse-*-translation-item
 "void foo () {
 idx = (arr)[3];
}")

(test-parse
 parse-*-translation-item
 "void test(int i)
{
    y[i] = (i ? inv : src)[i];
}")

(test-parse
 parse-*-translation-item
 "extern char *tmpnam (char[20]);")

(test-parse
 parse-*-translation-item
 "extern int __uflow (FILE *);")

(test-parse
 parse-*-translation-item
 "int c[1][2];")

(test-parse
 parse-*-translation-item
 "struct A
{
  int c1, c2;
};")

(test-parse
 parse-*-translation-item
 "long long foo () {
  return 1LL;
}")

(test-parse
 parse-*-translation-item
 "extern int sscanf (const char *__s, const char *__format, ...);")

(test-parse
 parse-*-translation-item
 "extern int remove (const char *__filename) __attribute__ ((__nothrow__ , __leaf__));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "typedef int register_t __attribute__ ((__mode__ (__word__)));"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "extern int fscanf (FILE *__restrict __stream, const char *__restrict __format, ...) __asm__ (\"\" \"__isoc99_fscanf\") ;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "void foo() {
  for (size_t bar; ; ) {}
}")

(test-parse
 parse-*-translation-item
 "static int func_1(void)
{
   int i;
lbl_15:
   return 2;
}")

(test-parse
 parse-*-translation-item
 "extern __inline __attribute__ ((__always_inline__)) __attribute__ ((__gnu_inline__)) void
error (int __status, int __errnum, const char *__format, ...)
{
 if (__builtin_constant_p (__status) && __status != 0)
   __error_noreturn (__status, __errnum, __format, __builtin_va_arg_pack ());
 else
   __error_alias (__status, __errnum, __format, __builtin_va_arg_pack ());
}"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "int foo asm (\"myfoo\") = 2;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "extern struct static_call_key __SCK__might_resched; extern typeof(__cond_resched) __SCT__might_resched;;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "static ngx_thread_value_t __stdcall ngx_iocp_timer(void *data);"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "__declspec(thread) int nevents = 0;"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "__declspec(thread) WSAEVENT events[WSA_MAXIMUM_WAIT_EVENTS + 1];"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "__declspec(thread) ngx_connection_t *conn[WSA_MAXIMUM_WAIT_EVENTS + 1];"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-block-item-list
 "__asm__ (
        \"cpuid\"
    : \"=a\" (eax), \"=b\" (ebx), \"=c\" (ecx), \"=d\" (edx) : \"a\" (i) );
  buf[0] = eax;
  }"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t)
 :cond (equal (len ast) 2))

(test-parse
 parse-*-translation-item
 "const void *x = 0;
  // foo
  void *y = (void *) x;
  // bar
")

(test-parse
 parse-*-translation-item
 "void * foo(void) {
  const void *x = 0;
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored \"-Wcast-qual\"
  return (void *) x;
#pragma GCC diagnostic pop
}
"
 :skip-control-lines t)

(test-parse-fail
 parse-*-translation-item
 "void * foo(void) {
  const #pragma GCC diagnostic push
    void *x = 0;
#pragma GCC diagnostic ignored \"-Wcast-qual\"
  return (void *) x;
#pragma GCC diagnostic pop
}
"
 :skip-control-lines t)

(test-parse
 parse-*-translation-item
 "#pragma once
  int x;
"
 :skip-control-lines t)

(test-parse
 parse-*-translation-item
 " #pragma once
  int x;
"
 :skip-control-lines t)

(test-parse
 parse-*-translation-item
 "#pragma once
  int x;
"
 :skip-control-lines t)

(test-parse
 parse-*-translation-item
 "#pragma onceint x;
"
 :cond (equal (len ast) 1)
 :skip-control-lines t)

(test-parse
 parse-*-translation-item
 "int foo (int arg __attribute__((unused))) {
  return 0;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "struct s x = {};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "double __cabs (_Complex double z) {
  return __hypot (__real__ z, __imag__ z);
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "int foo(void) {
  my_label: __attribute__((unused))
  return 1;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "struct __attribute__((aligned(64))) secret {
  char secret_top_str[20];
  union secret_data {
    uint8_t secret_u8s[24];
    uint16_t secret_u16s[12];
    uint32_t secret_u32s[6];
  } secret_data;
  char secret_bot_str[20];
};
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-*-translation-item
 "enum __attribute__((packed)) color { RED, GREEN, BLUE };
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; parse-translation-unit

(test-parse-fail
 parse-translation-unit
 "")

(test-parse
 parse-translation-unit
 ""
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-translation-unit
 "int foo(x)
  int x;
{
  return x;
}
")

(test-parse
 parse-translation-unit
 "void f(int x) {
 __alignof__ x;
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))

(test-parse
 parse-translation-unit
 "int foo(int x) {
  switch (x) {
  case 0:
    x++;
    __attribute__((__fallthrough__));
  default:
    return x;
  }
}
"
 :dialect (c::make-dialect :std (c::standard-c17) :gcc t))
