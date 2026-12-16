; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)
; Supporting author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "abstract-syntax-irrelevants")
(include-book "abstract-syntax-structurals")
(include-book "implementation-environments")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ abstract-syntax-operations
  :parents (abstract-syntax)
  :short "Operations on the abstract syntax."
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define dec/oct/hex-const->value ((const dec/oct/hex-constp))
  :returns (value natp)
  :short "Evaluate a decimal, octal, or hexadecimal constant to a natural number."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a decimal or octal constant, the value is a component of the fixtype.
     For a hexadecimal constant, we use a library function
     to convert the digits into a value;
     the digits are as they appear in the concrete syntax,
     i.e. in big-endian order."))
  (dec/oct/hex-const-case
    const
    :dec const.value
    :oct const.value
    :hex (str::hex-digit-chars-value const.digits))
  :inline t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nat-to-iconst ((n natp) (ienv ienvp))
  :returns (iconst? iconst-optionp)
  :short "Create an integer constant from a natural number."
  :long
  (xdoc::topstring
   (xdoc::p
    "A ``length'' suffix is added to the constant if
     the number is not otherwise be representable.
     An ``unsigned'' suffix is added only if
     the number cannot be represented as a @('signed long long').")
   (xdoc::p
    "If the number is not representable by an integer type,
     @('nil') is returned instead."))
  (b* ((n (lnfix n))
       (core (if (= (the unsigned-byte n) 0)
                 (make-dec/oct/hex-const-oct :leading-zeros 1 :value 0)
               (dec/oct/hex-const-dec n)))
       ((mv too-big-p suffix?)
        (cond ((<= n (ienv->sint-max ienv))
               (mv nil nil))
              ((<= n (ienv->slong-max ienv))
               (mv nil (isuffix-l (lsuffix-locase-l))))
              ((<= n (ienv->sllong-max ienv))
               (mv nil (isuffix-l (lsuffix-locase-ll))))
              ((<= n (ienv->ullong-max ienv))
               (mv nil
                   (make-isuffix-ul :unsigned (usuffix-locase-u)
                                    :length (lsuffix-locase-ll))))
              (t (mv t nil)))))
    (if too-big-p
        nil
      (make-iconst :core core :suffix? suffix?)))

  ///
  (defrule iconstp-of-nat-to-iconst-undef-iff
    (iff (iconstp (nat-to-iconst n ienv))
         (nat-to-iconst n ienv))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr-postfix/primary-p ((expr exprp))
  :returns (yes/no booleanp)
  :short "Check if an expression is postfix or primary."
  :long
  (xdoc::topstring
   (xdoc::p
    "According to the grammar definition,
     postfix expressions include primary expressions;
     the grammar defines expressions hierarchically.
     So this test, performed on abstract syntax,
     is equivalent to testing whether the expression
     is a postfix one according to the grammar."))
  (and (member-eq (expr-kind expr)
                  '(:ident
                    :const
                    :string
                    :paren
                    :gensel
                    :arrsub
                    :funcall
                    :member
                    :memberp
                    :complit
                    :stmt
                    :tycompat
                    :offsetof
                    :va-arg
                    :convertvector
                    :bit-cast))
       t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr-unary/postfix/primary-p ((expr exprp))
  :returns (yes/no booleanp)
  :short "Check if an expression is unary or postfix or primary."
  :long
  (xdoc::topstring
   (xdoc::p
    "According to the grammar definition,
     unary expressions include postfix and primary expressions;
     the grammar defines expressions hierarchically.
     So this test, performed on abstract syntax,
     is equivalent to testing whether the expression
     is a unary one according to the grammar."))
  (and (member-eq (expr-kind expr)
                  '(:ident
                    :const
                    :string
                    :paren
                    :gensel
                    :arrsub
                    :funcall
                    :member
                    :memberp
                    :complit
                    :unary
                    :label-addr
                    :sizeof
                    :sizeof-ambig
                    :alignof
                    :alignof-ambig
                    :stmt
                    :tycompat
                    :offsetof
                    :va-arg
                    :convertvector
                    :bit-cast
                    :extension))
       t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum expr-priority
  :short "Fixtype of expression priorities."
  :long
  (xdoc::topstring
   (xdoc::p
    "The grammar defines different kinds of expressions
     in order to specify their relative priorities.
     This fixtype corresponds to those kinds/priorities of expressions,
     straighforwardly derived from the grammar.
     The @(':expr') case is for top-level expressions,
     i.e. the rule name @('expression') in the ABNF grammar."))
  (:primary ())
  (:postfix ())
  (:unary ())
  (:cast ())
  (:mul ())
  (:add ())
  (:sh ())
  (:rel ())
  (:eq ())
  (:and ())
  (:xor ())
  (:ior ())
  (:logand ())
  (:logor ())
  (:cond ())
  (:asg ())
  (:expr ())
  :pred expr-priorityp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binop->priority ((op binopp))
  :returns (priority expr-priorityp)
  :short "Priority of (binary expressions with) operators."
  (binop-case
   op
   :mul (expr-priority-mul)
   :div (expr-priority-mul)
   :rem (expr-priority-mul)
   :add (expr-priority-add)
   :sub (expr-priority-add)
   :shl (expr-priority-sh)
   :shr (expr-priority-sh)
   :lt (expr-priority-rel)
   :gt (expr-priority-rel)
   :le (expr-priority-rel)
   :ge (expr-priority-rel)
   :eq (expr-priority-eq)
   :ne (expr-priority-eq)
   :bitand (expr-priority-and)
   :bitxor (expr-priority-xor)
   :bitior (expr-priority-ior)
   :logand (expr-priority-logand)
   :logor (expr-priority-logor)
   :asg (expr-priority-asg)
   :asg-mul (expr-priority-asg)
   :asg-div (expr-priority-asg)
   :asg-rem (expr-priority-asg)
   :asg-add (expr-priority-asg)
   :asg-sub (expr-priority-asg)
   :asg-shl (expr-priority-asg)
   :asg-shr (expr-priority-asg)
   :asg-and (expr-priority-asg)
   :asg-xor (expr-priority-asg)
   :asg-ior (expr-priority-asg)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr->priority ((expr exprp))
  :returns (priority expr-priorityp)
  :short "Priorities of expressions."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each expression in the abstract syntax
     has an associated priority (see @(tsee expr-priority)),
     straightforwardly according to the grammar.")
   (xdoc::p
    "An ambiguous @('sizeof') has the same priority as an unambiguous one.
     An ambiguous @('_Alignof') (and keyword variants)
     has the same priority as an unambiguous one.
     An ambiguous cast/call expression is given
     the higher priority of the two possibilities,
     i.e. the priority of a postfix expression.
     Ambiguous cast/binary expressions are given
     the higher priority of the two possibilities,
     i.e. the priority of a cast expression."))
  (expr-case
   expr
   :ident (expr-priority-primary)
   :const (expr-priority-primary)
   :string (expr-priority-primary)
   :paren (expr-priority-primary)
   :gensel (expr-priority-primary)
   :arrsub (expr-priority-postfix)
   :funcall (expr-priority-postfix)
   :member (expr-priority-postfix)
   :memberp (expr-priority-postfix)
   :complit (expr-priority-postfix)
   :unary (if (unop-case expr.op '(:postinc :postdec))
              (expr-priority-postfix)
            (expr-priority-unary))
   :label-addr (expr-priority-unary)
   :sizeof (expr-priority-unary)
   :sizeof-ambig (expr-priority-unary)
   :alignof (expr-priority-unary)
   :alignof-ambig (expr-priority-unary)
   :cast (expr-priority-cast)
   :binary (binop->priority expr.op)
   :cond (expr-priority-cond)
   :comma (expr-priority-expr)
   :cast/call-ambig (expr-priority-postfix)
   :cast/mul-ambig (expr-priority-cast)
   :cast/add-ambig (expr-priority-cast)
   :cast/sub-ambig (expr-priority-cast)
   :cast/and-ambig (expr-priority-cast)
   :cast/logand-ambig (expr-priority-cast)
   :stmt (expr-priority-primary)
   :tycompat (expr-priority-primary)
   :offsetof (expr-priority-primary)
   :va-arg (expr-priority-primary)
   :convertvector (expr-priority-primary)
   :bit-cast (expr-priority-primary)
   :extension (expr-priority-unary)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr-priority-<= ((prio1 expr-priorityp) (prio2 expr-priorityp))
  :returns (yes/no booleanp)
  :short "Total order on expression priorities: less than or equal to."
  :long
  (xdoc::topstring
   (xdoc::p
    "We assign a unique numeric index to each priority,
     and we compare the numbers.
     The higher the priority, the higher the number.
     The exact numbers do not matter;
     only their relative magnitude does.")
   (xdoc::p
    "This total order on expression priorities is
     the reflexive and transitive closure of the binary relation
     that consists of the pairs @('priority1 < priority2') such that
     there is a grammar (sub)rule <i>nonterm1: nonterm2</i>
     saying that the nonterminal <i>nonterm1</i>
     corresponding to @('priority1')
     may expand to the nonterminal <i>nonterm2</i>
     corresponding to @('priority2').
     For instance, @('priority2') is the priority of multiplicative expressions
     and @('priority1') is the priority of additive expressions,
     because there is a (sub)rule
     <i>additive-expression: multiplicative-expression</i> in the grammar.
     (Here by `subrule' we mean a rule not necessarily in the grammar
     but obtainable by selecting just some of the alternatives in the definiens
     that are on different lines in [C17].)
     The nonterminal <i>additive-expression</i> also has other alternatives,
     but those are not single nonterminals;
     here we are only concerned with single nonterminals as rule definientia."))
  (<= (expr-priority-number prio1)
      (expr-priority-number prio2))

  :prepwork
  ((define expr-priority-number ((prio expr-priorityp))
     :returns (number natp)
     :parents nil
     (expr-priority-case
      prio
      :primary 16
      :postfix 15
      :unary 14
      :cast 13
      :mul 12
      :add 11
      :sh 10
      :rel 9
      :eq 8
      :and 7
      :xor 6
      :ior 5
      :logand 4
      :logor 3
      :cond 2
      :asg 1
      :expr 0))))

;;;;;;;;;;;;;;;;;;;;

(define expr-priority->= ((prio1 expr-priorityp) (prio2 expr-priorityp))
  :returns (yes/no booleanp)
  :short "Total order on expression priorities: greater than or equal to."
  (expr-priority-<= prio2 prio1))

;;;;;;;;;;;;;;;;;;;;

(define expr-priority-< ((prio1 expr-priorityp) (prio2 expr-priorityp))
  :returns (yes/no booleanp)
  :short "Total order on expression priorities: less than."
  (not (expr-priority-<= prio2 prio1)))

;;;;;;;;;;;;;;;;;;;;

(define expr-priority-> ((prio1 expr-priorityp) (prio2 expr-priorityp))
  :returns (yes/no booleanp)
  :short "Total order on expression priorities: greater than."
  (not (expr-priority-<= prio1 prio2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binop-expected-priorities ((op binopp))
  :returns (mv (left-prio expr-priorityp)
               (right-prio expr-priorityp))
  :short "Expected expression priorities
          of the operands of the binary operators."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are straightforwardly based on the grammar rules."))
  (binop-case op
              :mul (mv (expr-priority-mul) (expr-priority-cast))
              :div (mv (expr-priority-mul) (expr-priority-cast))
              :rem (mv (expr-priority-mul) (expr-priority-cast))
              :add (mv (expr-priority-add) (expr-priority-mul))
              :sub (mv (expr-priority-add) (expr-priority-mul))
              :shl (mv (expr-priority-sh) (expr-priority-add))
              :shr (mv (expr-priority-sh) (expr-priority-add))
              :lt (mv (expr-priority-rel) (expr-priority-sh))
              :gt (mv (expr-priority-rel) (expr-priority-sh))
              :le (mv (expr-priority-rel) (expr-priority-sh))
              :ge (mv (expr-priority-rel) (expr-priority-sh))
              :eq (mv (expr-priority-eq) (expr-priority-rel))
              :ne (mv (expr-priority-eq) (expr-priority-rel))
              :bitand (mv (expr-priority-and) (expr-priority-eq))
              :bitxor (mv (expr-priority-xor) (expr-priority-and))
              :bitior (mv (expr-priority-ior) (expr-priority-xor))
              :logand (mv (expr-priority-logand) (expr-priority-ior))
              :logor (mv (expr-priority-logor) (expr-priority-logand))
              :asg (mv (expr-priority-unary) (expr-priority-asg))
              :asg-mul (mv (expr-priority-unary) (expr-priority-asg))
              :asg-div (mv (expr-priority-unary) (expr-priority-asg))
              :asg-rem (mv (expr-priority-unary) (expr-priority-asg))
              :asg-add (mv (expr-priority-unary) (expr-priority-asg))
              :asg-sub (mv (expr-priority-unary) (expr-priority-asg))
              :asg-shl (mv (expr-priority-unary) (expr-priority-asg))
              :asg-shr (mv (expr-priority-unary) (expr-priority-asg))
              :asg-and (mv (expr-priority-unary) (expr-priority-asg))
              :asg-xor (mv (expr-priority-unary) (expr-priority-asg))
              :asg-ior (mv (expr-priority-unary) (expr-priority-asg))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binop-strictp ((op binopp))
  :returns (yes/no booleanp)
  :short "Check if a binary operator is strict."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are all the binary operators
     except logical conjunction and disjunction."))
  (and (member-eq (binop-kind op)
                  (list :mul
                        :div
                        :rem
                        :add
                        :sub
                        :shl
                        :shr
                        :lt
                        :gt
                        :le
                        :ge
                        :eq
                        :ne
                        :bitand
                        :bitxor
                        :bitior
                        :asg
                        :asg-mul
                        :asg-div
                        :asg-rem
                        :asg-add
                        :asg-sub
                        :asg-shl
                        :asg-shr
                        :asg-and
                        :asg-xor
                        :asg-ior))
       t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr-zerop ((expr exprp))
  :returns (yes/no booleanp)
  :short "Check if an expression is zero."
  :long
  (xdoc::topstring
   (xdoc::p
    "There are syntactically different expressions in C
     that evaluate to ``zero'' in a broad sense.
     For now we only include
     the octal integer constant @('0') without suffixes
     and with just one digit.
     So this operation is very limited in scope,
     but sufficient for its current usage (elsewhere)."))
  (b* (((unless (expr-case expr :const)) nil)
       (const (expr-const->const expr))
       ((unless (const-case const :int)) nil)
       ((iconst iconst) (const-int->iconst const))
       ((when iconst.suffix?) nil)
       ((unless (dec/oct/hex-const-case iconst.core :oct)) nil)
       ((dec/oct/hex-const-oct doh) iconst.core)
       ((unless (= doh.leading-zeros 1)) nil)
       ((unless (= doh.value 0)) nil))
    t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines declor/dirdeclor->ident
  :short "Identifier of a declarator or direct declarator."
  :long
  (xdoc::topstring
   (xdoc::p
    "A (direct) declarator always contains an identifier at its core.
     This function returns it,
     together with a companion function that operates on direct declarators,
     which is mutually recursive with the one for declarators."))

  (define declor->ident ((declor declorp))
    :returns (ident identp)
    :parents (declor/dirdeclor->ident abstract-syntax-operations)
    :short "Identifier of a declarator."
    (dirdeclor->ident (declor->direct declor))
    :measure (declor-count declor))

  (define dirdeclor->ident ((dirdeclor dirdeclorp))
    :returns (ident identp)
    :parents (declor/dirdeclor->ident abstract-syntax-operations)
    :short "Identifier of a direct declarator."
    (dirdeclor-case
     dirdeclor
     :ident dirdeclor.ident
     :paren (declor->ident dirdeclor.inner)
     :array (dirdeclor->ident dirdeclor.declor)
     :array-static1 (dirdeclor->ident dirdeclor.declor)
     :array-static2 (dirdeclor->ident dirdeclor.declor)
     :array-star (dirdeclor->ident dirdeclor.declor)
     :function-params (dirdeclor->ident dirdeclor.declor)
     :function-names (dirdeclor->ident dirdeclor.declor))
    :measure (dirdeclor-count dirdeclor))

  ///

  (fty::deffixequiv-mutual declor/dirdeclor->ident))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines declor/dirdeclor-derived-type-depth
  :short "Depth of the type derived by a declarator or direct declarator."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the number of array, pointer, and function type constructors
     contributed by the (direct) declarator.
     Parentheses do not contribute to the depth."))

  (define declor-derived-type-depth ((declor declorp))
    :returns (depth natp)
    :parents (declor/dirdeclor-derived-type-depth abstract-syntax-operations)
    :short "Depth of the type derived by a declarator."
    (b* (((declor declor) declor))
      (+ (len declor.pointers)
         (dirdeclor-derived-type-depth declor.direct)))
    :measure (declor-count declor))

  (define dirdeclor-derived-type-depth ((dirdeclor dirdeclorp))
    :returns (depth natp)
    :parents (declor/dirdeclor-derived-type-depth abstract-syntax-operations)
    :short "Depth of the type derived by a direct declarator."
    (dirdeclor-case
      dirdeclor
      :ident 0
      :paren (declor-derived-type-depth dirdeclor.inner)
      :array (1+ (dirdeclor-derived-type-depth dirdeclor.declor))
      :array-static1 (1+ (dirdeclor-derived-type-depth dirdeclor.declor))
      :array-static2 (1+ (dirdeclor-derived-type-depth dirdeclor.declor))
      :array-star (1+ (dirdeclor-derived-type-depth dirdeclor.declor))
      :function-params (1+ (dirdeclor-derived-type-depth dirdeclor.declor))
      :function-names (1+ (dirdeclor-derived-type-depth dirdeclor.declor)))
    :measure (dirdeclor-count dirdeclor))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines absdeclor/dirabsdeclor-derived-type-depth
  :short "Depth of the type derived by an abstract declarator
          or direct abstract declarator."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the number of array, pointer, and function type constructors
     contributed by the (direct) abstract declarator.
     Parentheses do not contribute to the depth."))

  (define absdeclor-derived-type-depth ((absdeclor absdeclorp))
    :returns (depth natp)
    :parents (absdeclor/dirabsdeclor-derived-type-depth
              abstract-syntax-operations)
    :short "Depth of the type derived by an abstract declarator."
    (b* (((absdeclor absdeclor) absdeclor))
      (+ (len absdeclor.pointers)
         (dirabsdeclor-option-derived-type-depth absdeclor.direct?)))
    :measure (absdeclor-count absdeclor))

  (define dirabsdeclor-option-derived-type-depth
    ((dirabsdeclor? dirabsdeclor-optionp))
    :returns (depth natp)
    :parents (absdeclor/dirabsdeclor-derived-type-depth
              abstract-syntax-operations)
    :short "Depth of the type derived by an optional direct abstract
            declarator."
    (dirabsdeclor-option-case
      dirabsdeclor?
      :none 0
      :some (dirabsdeclor-derived-type-depth dirabsdeclor?.val))
    :measure (dirabsdeclor-option-count dirabsdeclor?))

  (define dirabsdeclor-derived-type-depth ((dirabsdeclor dirabsdeclorp))
    :returns (depth natp)
    :parents (absdeclor/dirabsdeclor-derived-type-depth
              abstract-syntax-operations)
    :short "Depth of the type derived by a direct abstract declarator."
    (dirabsdeclor-case
      dirabsdeclor
      :dummy-base 0
      :paren (absdeclor-derived-type-depth dirabsdeclor.inner)
      :array
      (1+ (dirabsdeclor-option-derived-type-depth dirabsdeclor.declor?))
      :array-static1
      (1+ (dirabsdeclor-option-derived-type-depth dirabsdeclor.declor?))
      :array-static2
      (1+ (dirabsdeclor-option-derived-type-depth dirabsdeclor.declor?))
      :array-star
      (1+ (dirabsdeclor-option-derived-type-depth dirabsdeclor.declor?))
      :function
      (1+ (dirabsdeclor-option-derived-type-depth dirabsdeclor.declor?)))
    :measure (dirabsdeclor-count dirabsdeclor))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define init-declor->ident
  ((initdeclor init-declorp))
  :returns (ident identp)
  :short "Identifier of an initializer declarator."
  (b* (((init-declor initdeclor) initdeclor))
    (declor->ident initdeclor.declor)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines declor/dirdeclor-rename
  :short "Change the identifier of a declarator or direct declarator."
  :long
  (xdoc::topstring
   (xdoc::p
    "As noted in @(tsee declor/dirdeclor->ident),
     a (direct) declarator always contains one identifier.
     These two mutually recursive companions change it."))

  (define declor-rename
    ((declor declorp)
     (ident identp))
    :returns (declor$ declorp)
    :parents (declor/dirdeclor-rename abstract-syntax-operations)
    :short "Change the identifier of the declarator."
    (b* (((declor declor) declor))
      (change-declor
       declor
       :direct (dirdeclor-rename declor.direct ident)))
    :measure (declor-count declor))

  (define dirdeclor-rename
    ((dirdeclor dirdeclorp)
     (ident identp))
    :returns (dirdeclor$ dirdeclorp)
    :parents (declor/dirdeclor-rename abstract-syntax-operations)
    :short "Change the identifier of the direct declarator."
    (dirdeclor-case
     dirdeclor
     :ident (change-dirdeclor-ident
             dirdeclor
             :ident ident)
     :paren (change-dirdeclor-paren
             dirdeclor
             :inner (declor-rename dirdeclor.inner ident))
     :array (change-dirdeclor-array
             dirdeclor
             :declor (dirdeclor-rename dirdeclor.declor ident))
     :array-static1 (change-dirdeclor-array-static1
                     dirdeclor
                     :declor (dirdeclor-rename dirdeclor.declor ident))
     :array-static2 (change-dirdeclor-array-static2
                     dirdeclor
                     :declor (dirdeclor-rename dirdeclor.declor ident))
     :array-star (change-dirdeclor-array-star
                  dirdeclor
                  :declor (dirdeclor-rename dirdeclor.declor ident))
     :function-params (change-dirdeclor-function-params
                       dirdeclor
                       :declor (dirdeclor-rename dirdeclor.declor ident))
     :function-names (change-dirdeclor-function-names
                      dirdeclor
                      :declor (dirdeclor-rename dirdeclor.declor ident)))
    :measure (dirdeclor-count dirdeclor))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual declor/dirdeclor-rename))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines declor/dirdeclor-has-params-p
  :short "Check if a declarator or direct declarator
          contains function parameters or names."
  :long
  (xdoc::topstring
   (xdoc::p
    "The names of these two mutually recursive functions
     only mention @('params') (instead of something like @('params/names'))
     for brevity, also since names are also function parameters."))

  (define declor-has-params-p ((declor declorp))
    :returns (yes/no booleanp)
    :parents (declor/dirdeclor-has-params-p abstract-syntax-operations)
    :short "Check if a declarator contains function parameters/names."
    (b* (((declor declor) declor))
      (dirdeclor-has-params-p declor.direct))
    :measure (declor-count declor))

  (define dirdeclor-has-params-p ((dirdeclor dirdeclorp))
    :returns (yes/no booleanp)
    :parents (declor/dirdeclor-has-params-p abstract-syntax-operations)
    :short "Check if a direct declarator contains function parameters/names."
    (dirdeclor-case
     dirdeclor
     :ident nil
     :paren (declor-has-params-p dirdeclor.inner)
     :array (dirdeclor-has-params-p dirdeclor.declor)
     :array-static1 (dirdeclor-has-params-p dirdeclor.declor)
     :array-static2 (dirdeclor-has-params-p dirdeclor.declor)
     :array-star (dirdeclor-has-params-p dirdeclor.declor)
     :function-params t
     :function-names t)
    :measure (dirdeclor-count dirdeclor))

  ///

  (fty::deffixequiv-mutual declor/dirdeclor-has-params-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define dirabsdeclor-declor?-nil-p ((dirabsdeclor dirabsdeclorp))
  :returns (yes/no booleanp)
  :short "Check if a direct abstract declarator has
          a @('declor?') component that is @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This excludes the base case(s) of direct abstract declarators.
     All the other recursive cases have a @('declor?') component."))
  (dirabsdeclor-case
   dirabsdeclor
   :dummy-base nil
   :paren nil
   :array (not dirabsdeclor.declor?)
   :array-static1 (not dirabsdeclor.declor?)
   :array-static2 (not dirabsdeclor.declor?)
   :array-star (not dirabsdeclor.declor?)
   :function (not dirabsdeclor.declor?)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define combine-dirabsdeclor-into-dirabsdeclor ((dirabsdeclor1 dirabsdeclorp)
                                                (dirabsdeclor2 dirabsdeclorp))
  :guard (dirabsdeclor-declor?-nil-p dirabsdeclor2)
  :returns (dirabsdeclor dirabsdeclorp)
  :short "Combine a direct abstract declarator into another."
  :long
  (xdoc::topstring
   (xdoc::p
    "A direct abstract declarator has, except for the base case(s),
     a slot @('declor?') for another optional direct abstract declarator;
     this follows the structure of the grammar.
     The real base case is just one, a parenthesized abstract declarator;
     the other base case is a dummy one (see @(tsee dirabsdeclor)).")
   (xdoc::p
    "This function stores @('dirabsdeclor1')
     into the @('declor?') slot of @('dirabsdeclor2'),
     obtaining a new combined direct abstract declarator,
     provided that @('dirabsdeclor2') has that slot and contains @('nil'),
     as required by the guard."))
  (b* ((dirabsdeclor1 (dirabsdeclor-fix dirabsdeclor1)))
    (dirabsdeclor-case
     dirabsdeclor2
     :dummy-base (prog2$ (impossible) (irr-dirabsdeclor))
     :paren (prog2$ (impossible) (irr-dirabsdeclor))
     :array (change-dirabsdeclor-array dirabsdeclor2
                                       :declor? dirabsdeclor1)
     :array-static1 (change-dirabsdeclor-array-static1 dirabsdeclor2
                                                       :declor? dirabsdeclor1)
     :array-static2 (change-dirabsdeclor-array-static2 dirabsdeclor2
                                                       :declor? dirabsdeclor1)
     :array-star (change-dirabsdeclor-array-star dirabsdeclor2
                                                 :declor? dirabsdeclor1)
     :function (change-dirabsdeclor-function dirabsdeclor2
                                             :declor? dirabsdeclor1)))
  :guard-hints (("Goal" :in-theory (enable dirabsdeclor-declor?-nil-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines absdeclor/dirabsdeclor-to-declor/dirdeclor
  (define absdeclor-to-declor ((absdeclor absdeclorp) (ident identp))
    :returns (declor declorp)
    :short "Turn an abstract declarator into a regular declarator using the
            provided identifier."
    (b* (((absdeclor absdeclor) absdeclor))
      (make-declor
        :pointers absdeclor.pointers
        :direct (dirabsdeclor-option-to-dirdeclor absdeclor.direct? ident)))
    :measure (absdeclor-count absdeclor))

  (define dirabsdeclor-option-to-dirdeclor ((dirabsdeclor? dirabsdeclor-optionp)
                                            (ident identp))
    :returns (dirdeclor dirdeclorp)
    :short "Turn an optional abstract direct declarator into a regular direct
            declarator using the provided identifier."
    (dirabsdeclor-option-case
      dirabsdeclor?
      :some (dirabsdeclor-to-dirdeclor
              (dirabsdeclor-option-some->val dirabsdeclor?)
              ident)
      :none (dirdeclor-ident ident))
    :measure (dirabsdeclor-option-count dirabsdeclor?))

  (define dirabsdeclor-to-dirdeclor ((dirabsdeclor dirabsdeclorp)
                                     (ident identp))
    :returns (dirdeclor dirdeclorp)
    :short "Turn an abstract direct declarator into a regular direct declarator
            using the provided identifier."
    (dirabsdeclor-case
      dirabsdeclor
      :dummy-base (dirdeclor-ident ident)
      :paren (dirdeclor-paren (absdeclor-to-declor dirabsdeclor.inner ident))
      :array (make-dirdeclor-array
               :declor (dirabsdeclor-option-to-dirdeclor dirabsdeclor.declor?
                                                         ident)
               :qualspecs dirabsdeclor.qualspecs
               :size? dirabsdeclor.size?)
      :array-static1 (make-dirdeclor-array-static1
                       :declor (dirabsdeclor-option-to-dirdeclor
                                 dirabsdeclor.declor?
                                 ident)
                       :qualspecs dirabsdeclor.qualspecs
                       :size dirabsdeclor.size)
      :array-static2 (make-dirdeclor-array-static2
                       :declor (dirabsdeclor-option-to-dirdeclor
                                 dirabsdeclor.declor?
                                 ident)
                       :qualspecs dirabsdeclor.qualspecs
                       :size dirabsdeclor.size)
      :array-star (make-dirdeclor-array-star
                    :declor (dirabsdeclor-option-to-dirdeclor
                              dirabsdeclor.declor?
                              ident)
                    :qualspecs nil)
      :function (make-dirdeclor-function-params
                  :declor (dirabsdeclor-option-to-dirdeclor
                            dirabsdeclor.declor?
                            ident)
                  :params dirabsdeclor.params
                  :ellipsis dirabsdeclor.ellipsis))
    :measure (dirabsdeclor-count dirabsdeclor))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define declor-to-dirdeclor ((declor declorp))
  :returns (ddeclor dirdeclorp)
  :short "Turn a declarator into a direct declarator."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the declarator has no pointers,
     we return its direct declarator component.
     Otherwise, we parenthesize it into a direct declarator."))
  (b* (((declor declor) declor))
    (if declor.pointers
        (dirdeclor-paren declor)
      declor.direct)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define absdeclor-to-dirabsdeclor? ((adeclor absdeclorp))
  :returns (dadeclor dirabsdeclor-optionp)
  :short "Turn an abstract declarator into
          an optional direct abstract declarator."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the abstract declarator has no pointers,
     we return its direct abstract declarator component.
     Otherwise, we parenthesize it
     into an optional direct abstract declarator."))
  (b* (((absdeclor adeclor) adeclor))
    (if adeclor.pointers
        (dirabsdeclor-paren adeclor)
      adeclor.direct?)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-expr-ident ((expr exprp))
  :returns (ident? ident-optionp)
  :short "Check if an expression is an identifier,
          returning the identifier if the check passes."
  (and (expr-case expr :ident)
       (expr-ident->ident expr)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-expr-iconst ((expr exprp))
  :returns (iconst? iconst-optionp)
  :short "Check if an expression is an integer constant,
          returning the integer constant if the check passes."
  (b* (((unless (expr-case expr :const)) nil)
       (const (expr-const->const expr))
       ((unless (const-case const :int)))
       (iconst (const-int->iconst const)))
    iconst))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-expr-binary ((expr exprp))
  :returns (mv (yes/no booleanp) (op binopp) (arg1 exprp) (arg2 exprp))
  :short "Check if an expression is a binary expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "If it is, return its operator and sub-expressions."))
  (if (expr-case expr :binary)
      (mv t
          (expr-binary->op expr)
          (expr-binary->arg1 expr)
          (expr-binary->arg2 expr))
    (mv nil (irr-binop) (irr-expr) (irr-expr)))

  ///

  (defret expr-count-of-check-expr-binary-arg1
    (implies yes/no
             (< (expr-count arg1)
                (expr-count expr)))
    :rule-classes :linear)

  (defret expr-count-of-check-expr-binary-arg2
    (implies yes/no
             (< (expr-count arg2)
                (expr-count expr)))
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-expr-mul ((expr exprp))
  :returns (mv (yes/no booleanp) (arg1 exprp) (arg2 exprp))
  :short "Check if an expression is a multiplication."
  :long
  (xdoc::topstring
   (xdoc::p
    "If it is, return its two sub-expressions."))
  (if (and (expr-case expr :binary)
           (binop-case (expr-binary->op expr) :mul))
      (mv t (expr-binary->arg1 expr) (expr-binary->arg2 expr))
    (mv nil (irr-expr) (irr-expr)))

  ///

  (defret expr-count-of-check-expr-mul-arg1
    (implies yes/no
             (< (expr-count arg1)
                (expr-count expr)))
    :rule-classes :linear)

  (defret expr-count-of-check-expr-mul-arg2
    (implies yes/no
             (< (expr-count arg2)
                (expr-count expr)))
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-ext-declon-declon ((edeclon ext-declonp))
  :returns (declon? declon-optionp)
  :short "Check if an external declaration is a declaration,
          return the declaration if successful."
  (if (ext-declon-case edeclon :declon)
      (ext-declon-declon->declon edeclon)
    nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-ext-declon-fundef ((edeclon ext-declonp))
  :returns (fundef? fundef-optionp)
  :short "Check if an external declaration is a function definition,
          return the function definition if successful."
  (if (ext-declon-case edeclon :fundef)
      (ext-declon-fundef->fundef edeclon)
    nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-trans-item-ext-declon ((item trans-itemp))
  :returns (edeclon? ext-declon-optionp)
  :short "Check if a translation item is an external declaration,
          returning the external declaration if successful."
  (if (trans-item-case item :declon)
      (trans-item-declon->declon item)
    nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-trans-item-declon ((item trans-itemp))
  :returns (declon? declon-optionp)
  :short "Check if a translation item is a declaration,
          returning the declaration if successful."
  (b* ((edeclon (check-trans-item-ext-declon item)))
    (if edeclon
        (check-ext-declon-declon edeclon)
      nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-trans-item-fundef ((item trans-itemp))
  :returns (fundef? fundef-optionp)
  :short "Check if a translation item is a function definition,
          returning the function definition if successful."
  (b* ((edeclon (check-trans-item-ext-declon item)))
    (if edeclon
        (check-ext-declon-fundef edeclon)
      nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-struni-spec-no-members ((struni-spec struni-specp))
  :returns (ident? ident-optionp)
  :short "Check if a structure or union specifier has no members,
          returning the name if the check passes."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the specifier is empty (i.e. has no members or name),
     we throw a hard error,
     because the specifier does not conform to the concrete syntax."))
  (b* (((struni-spec struni-spec) struni-spec)
       ((when struni-spec.members) nil)
       ((unless struni-spec.name?)
        (raise "Misusage error: empty structure or union specifier.")))
    struni-spec.name?)
  :no-function nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-enum-spec-no-list ((enumspec enum-specp))
  :returns (ident? ident-optionp)
  :short "Check if an enumeration union specifier has no enumerators,
          returning the name if the check passes."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the specifier is empty (i.e. has no enumerators or name),
     we throw a hard error,
     because the specifier does not conform to the concrete syntax."))
  (b* (((enum-spec enumspec) enumspec)
       ((when enumspec.enumers) nil)
       ((unless enumspec.name?)
        (raise "Misusage error: empty enumeration specifier.")))
    enumspec.name?)
  :no-function nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-decl-spec-list-all-typespec ((declspecs decl-spec-listp))
  :returns (mv (yes/no booleanp) (tyspecs type-spec-listp))
  :short "Check if all the declaration specifiers in a list
          are type specifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the check succeeds,
     also return the list of type specifiers, in the same order."))
  (b* (((when (endp declspecs)) (mv t nil))
       (declspec (car declspecs))
       ((unless (decl-spec-case declspec :typespec)) (mv nil nil))
       ((mv yes/no tyspecs) (check-decl-spec-list-all-typespec (cdr declspecs))))
    (if yes/no
        (mv t (cons (decl-spec-typespec->spec declspec) tyspecs))
      (mv nil nil)))

  ///

  (defrule check-decl-spec-list-all-typespec-of-decl-spec-typespec-list
    (equal (check-decl-spec-list-all-typespec
            (decl-spec-typespec-list tyspecs))
           (mv t (type-spec-list-fix tyspecs)))
    :induct t
    :enable decl-spec-typespec-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-decl-spec-list-all-typespec/stoclass ((declspecs decl-spec-listp))
  :returns (mv (yes/no booleanp)
               (tyspecs type-spec-listp)
               (stor-specs stor-spec-listp))
  :short "Check if all the declaration specifiers in a list
          are type specifiers or storage class specifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the check succeeds,
     also return the lists of type specifiers and storage class specifiers,
     in the same order."))
  (b* (((when (endp declspecs)) (mv t nil nil))
       (declspec (car declspecs))
       ((when (decl-spec-case declspec :typespec))
        (b* (((mv yes/no tyspecs stor-specs)
              (check-decl-spec-list-all-typespec/stoclass (cdr declspecs))))
          (if yes/no
              (mv t
                  (cons (decl-spec-typespec->spec declspec) tyspecs)
                  stor-specs)
            (mv nil nil nil))))
       ((when (decl-spec-case declspec :stoclass))
        (b* (((mv yes/no tyspecs stor-specs)
              (check-decl-spec-list-all-typespec/stoclass (cdr declspecs))))
          (if yes/no
              (mv t
                  tyspecs
                  (cons (decl-spec-stoclass->spec declspec) stor-specs))
            (mv nil nil nil)))))
    (mv nil nil nil))

  ///

  (defruled check-decl-spec-list-all-typespec/stoclass-when-all-typespec
    (implies (mv-nth 0 (check-decl-spec-list-all-typespec
                        declspecs))
             (and (mv-nth 0 (check-decl-spec-list-all-typespec/stoclass
                             declspecs))
                  (equal (mv-nth 1 (check-decl-spec-list-all-typespec/stoclass
                                    declspecs))
                         (mv-nth 1 (check-decl-spec-list-all-typespec
                                    declspecs)))
                  (equal (mv-nth 2 (check-decl-spec-list-all-typespec/stoclass
                                    declspecs))
                         nil)))
    :induct t
    :enable check-decl-spec-list-all-typespec)

  (defrule
    check-decl-spec-list-all-typespec/stoclass-of-decl-spec-typespec-list
    (equal (check-decl-spec-list-all-typespec/stoclass
            (decl-spec-typespec-list tyspecs))
           (mv t (type-spec-list-fix tyspecs) nil))
    :induct t
    :enable decl-spec-typespec-list)

  (defrule
    check-decl-spec-list-all-typespec/stoclass-of-stoclass-and-typespec-append-lists
    (equal (check-decl-spec-list-all-typespec/stoclass
            (append (decl-spec-stoclass-list stor-specs)
                    (decl-spec-typespec-list tyspecs)))
           (mv t
               (type-spec-list-fix tyspecs)
               (stor-spec-list-fix stor-specs)))
    :induct t
    :enable decl-spec-stoclass-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-spec/qual-list-all-typespec ((specquals spec/qual-listp))
  :returns (mv (yes/no booleanp) (tyspecs type-spec-listp))
  :short "Check if all the specifiers and qualifiers in a list
          are type specifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the check succeeds,
     also return the list of type specifiers, in the same order."))
  (b* (((when (endp specquals)) (mv t nil))
       (specqual (car specquals))
       ((unless (spec/qual-case specqual :typespec)) (mv nil nil))
       ((mv yes/no tyspecs) (check-spec/qual-list-all-typespec (cdr specquals))))
    (if yes/no
        (mv t (cons (spec/qual-typespec->spec specqual) tyspecs))
      (mv nil nil)))

  ///

  (defrule check-spec/qual-list-all-typespec-of-spec/qual-typespec-list
    (equal (check-spec/qual-list-all-typespec
            (spec/qual-typespec-list tyspecs))
           (mv t (type-spec-list-fix tyspecs)))
    :induct t
    :enable spec/qual-typespec-list))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decl-spec-list-to-type-spec-list ((declspecs decl-spec-listp))
  :returns (tyspecs type-spec-listp)
  :short "Extract the list of type specifiers
          from a list of declaration specifiers,
          preserving the order."
  (b* (((when (endp declspecs)) nil)
       (declspec (car declspecs)))
    (if (decl-spec-case declspec :typespec)
        (cons (decl-spec-typespec->spec declspec)
              (decl-spec-list-to-type-spec-list (cdr declspecs)))
      (decl-spec-list-to-type-spec-list (cdr declspecs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decl-spec-list-to-stor-spec-list ((declspecs decl-spec-listp))
  :returns (stor-specs stor-spec-listp)
  :short "Extract the list of storage class specifiers
          from a list of declaration specifiers,
          preserving the order."
  (b* (((when (endp declspecs)) nil)
       (declspec (car declspecs)))
    (if (decl-spec-case declspec :stoclass)
        (cons (decl-spec-stoclass->spec declspec)
              (decl-spec-list-to-stor-spec-list (cdr declspecs)))
      (decl-spec-list-to-stor-spec-list (cdr declspecs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decl-spec-list-standalone-tag-gcc-okp ((declspecs decl-spec-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of declaration specifiers
          is allowed by GCC in a standalone tag declaration."
  :long
  (xdoc::topstring-p
   "See @(tsee check-declon-standalone-tag).
    GCC does not treat a declaration as a standalone tag declaration
    if it has storage class specifiers
    (other than @('_Thread_local'), @('thread_local'), and @('__thread')),
    type qualifiers,
    or alignment specifiers.")
  (b* (((when (endp declspecs)) t)
       (declspec (car declspecs))
       ((when (decl-spec-case declspec '(:typequal :align))) nil)
       ((when (and (decl-spec-case declspec :stoclass)
                   (not (stor-spec-case (decl-spec-stoclass->spec declspec)
                                        '(:thread-local :thread)))))
        nil))
    (decl-spec-list-standalone-tag-gcc-okp (cdr declspecs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define check-declon-standalone-tag ((declon declonp) (dialect c::dialectp))
  :returns (mv (ident? ident-optionp) (unionp booleanp))
  :short "Check if a declaration is a standalone tag declaration,
          returning the tag and whether it is a union tag
          if the check succeeds."
  :long
  (xdoc::topstring
   (xdoc::p
    "A declaration of the form @('struct-or-union identifier ;')
     declares the identifier as the tag of a new type in the current scope,
     even if a tag with the same name is visible from an outer scope
     [C17:6.7.2.3/7] [C23:6.7.3.4/11].
     In other contexts, a structure or union type specifier without members
     refers to the visible tag, if any [C17:6.7.2.3/9] [C23:6.7.3.4/13].
     The standard does not name this form of declaration;
     we introduce the term `standalone tag declaration' for it,
     generalized to the GCC and Clang extensions as described below.")
   (xdoc::p
    "In all dialects,
     the declaration must have no declarators
     and exactly one type specifier,
     which must be a structure or union type specifier
     with a tag and no members.
     Attributes between the @('struct') or @('union') keyword and the tag
     are allowed.
     The other declaration specifiers, if any, depend on the dialect:")
   (xdoc::ul
    (xdoc::li
     "Without GCC or Clang extensions,
      there must be no other declaration specifiers,
      as in the standard.")
    (xdoc::li
     "With GCC extensions,
      the other declaration specifiers
      must satisfy @(tsee decl-spec-list-standalone-tag-gcc-okp).
      This is not documented in the GCC manual,
      but it is the observed behavior,
      and it is described in the comments of the GCC test
      @('gcc.dg/c99-tag-3.c').")
    (xdoc::li
     "With Clang extensions,
      the type specifier must be the last declaration specifier,
      i.e. any other declaration specifiers must precede it.
      This is not documented in the Clang manual,
      but it is the observed behavior."))
   (xdoc::p
    "If the check fails, we return @('nil') as the tag."))
  (b* (((unless (declon-case declon :declon)) (mv nil nil))
       (specs (declon-declon->specs declon))
       ((when (consp (declon-declon->declors declon))) (mv nil nil))
       (tyspecs (decl-spec-list-to-type-spec-list specs))
       ((unless (and (consp tyspecs)
                     (endp (cdr tyspecs))))
        (mv nil nil))
       (tyspec (car tyspecs))
       ((unless (type-spec-case tyspec '(:struct :union))) (mv nil nil))
       (unionp (type-spec-case tyspec :union))
       ((struni-spec struni-spec) (if unionp
                                      (type-spec-union->spec tyspec)
                                    (type-spec-struct->spec tyspec)))
       ((unless (and struni-spec.name?
                     (endp struni-spec.members)))
        (mv nil nil))
       ((unless (cond ((c::dialect->gcc dialect)
                       (decl-spec-list-standalone-tag-gcc-okp specs))
                      ((c::dialect->clang dialect)
                       (equal (car (last specs))
                              (decl-spec-typespec tyspec)))
                      (t (endp (cdr specs)))))
        (mv nil nil)))
    (mv struni-spec.name? unionp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define spec/qual-list-to-type-spec-list ((specquals spec/qual-listp))
  :returns (tyspecs type-spec-listp)
  :short "Extract the list of type specifiers
          from a list of type specifiers and qualifiers,
          preserving the order."
  (b* (((when (endp specquals)) nil)
       (specqual (car specquals)))
    (if (spec/qual-case specqual :typespec)
        (cons (spec/qual-typespec->spec specqual)
              (spec/qual-list-to-type-spec-list (cdr specquals)))
      (spec/qual-list-to-type-spec-list (cdr specquals)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define attrib-vector-size-p ((attr attribp))
  :returns (yes/no booleanp)
  :short "Check if an attribute is a @('vector_size') attribute."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('vector_size') attribute, supported by GCC "
    (xdoc::ahref "https://gcc.gnu.org/onlinedocs/gcc/Common-Attributes.html"
                 "[GCCM:6.4.1]")
    " and Clang "
    (xdoc::ahref
     "https://clang.llvm.org/docs/LanguageExtensions.html#vectors-and-extended-vectors"
     "[CLE#vectors-and-extended-vectors]")
    ", turns the type it applies to into a vector type.
     The attribute name may be written
     with or without surrounding double underscores.
     The attribute has one parameter, the size of the vector in bytes,
     which we do not check."))
  (attrib-case
   attr
   :name-only nil
   :name-params (attrib-name-case
                 attr.name
                 :ident (b* ((name (ident->unwrap attr.name.ident)))
                          (or (equal name "vector_size")
                              (equal name "__vector_size__")))
                 :keyword nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define attrib-list-has-vector-size-p ((attrs attrib-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of attributes has a @('vector_size') attribute."
  (and (consp attrs)
       (or (attrib-vector-size-p (car attrs))
           (attrib-list-has-vector-size-p (cdr attrs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define attrib-spec-list-has-vector-size-p ((attrspecs attrib-spec-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of attribute specifiers
          has a @('vector_size') attribute."
  (and (consp attrspecs)
       (or (attrib-list-has-vector-size-p
            (attrib-spec->attribs (car attrspecs)))
           (attrib-spec-list-has-vector-size-p (cdr attrspecs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define decl-spec-has-vector-size-p ((declspec decl-specp))
  :returns (yes/no booleanp)
  :short "Check if a declaration specifier is an attribute specifier
          with a @('vector_size') attribute."
  (decl-spec-case
   declspec
   :attrib (attrib-list-has-vector-size-p (attrib-spec->attribs declspec.spec))
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define spec/qual-has-vector-size-p ((specqual spec/qual-p))
  :returns (yes/no booleanp)
  :short "Check if a type specifier or qualifier is an attribute specifier
          with a @('vector_size') attribute."
  (spec/qual-case
   specqual
   :attrib (attrib-list-has-vector-size-p (attrib-spec->attribs specqual.spec))
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define typequal/attribspec-has-vector-size-p
  ((tyqualattrib typequal/attribspec-p))
  :returns (yes/no booleanp)
  :short "Check if a type qualifier or attribute specifier
          is an attribute specifier with a @('vector_size') attribute."
  (typequal/attribspec-case
   tyqualattrib
   :type nil
   :attrib (attrib-list-has-vector-size-p
            (attrib-spec->attribs tyqualattrib.spec))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define typequal/attribspec-list-has-vector-size-p
  ((tyqualattribs typequal/attribspec-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of type qualifiers and attribute specifiers
          has a @('vector_size') attribute."
  (and (consp tyqualattribs)
       (or (typequal/attribspec-has-vector-size-p (car tyqualattribs))
           (typequal/attribspec-list-has-vector-size-p (cdr tyqualattribs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define typequal/attribspec-list-list-has-vector-size-p
  ((tyqualattribss typequal/attribspec-list-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of lists of type qualifiers and attribute specifiers
          has a @('vector_size') attribute."
  (and (consp tyqualattribss)
       (or (typequal/attribspec-list-has-vector-size-p (car tyqualattribss))
           (typequal/attribspec-list-list-has-vector-size-p
            (cdr tyqualattribss)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define apply-pre-inc/dec-ops ((ops inc/dec-op-listp) (expr exprp))
  :returns (new-expr exprp)
  :short "Apply a sequence of pre-increment and pre-decrement operators
          to an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first one in the list will be the outermost,
     and the last one in the list will be the innermost."))
  (b* (((when (endp ops)) (expr-fix expr))
       (op (car ops))
       (expr (apply-pre-inc/dec-ops (cdr ops) expr)))
    (inc/dec-op-case
     op
     :inc (make-expr-unary :op (unop-preinc) :arg expr :info nil)
     :dec (make-expr-unary :op (unop-predec) :arg expr :info nil)))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define apply-post-inc/dec-ops ((expr exprp) (ops inc/dec-op-listp))
  :returns (new-expr exprp)
  :short "Apply a sequence of post-increment and post-decrement operators
          to an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first one in the list will be the innermost,
     and the last one in the list will be the outermost."))
  (b* (((when (endp ops)) (expr-fix expr))
       (op (car ops))
       (expr (inc/dec-op-case
              op
              :inc (make-expr-unary :op (unop-postinc) :arg expr :info nil)
              :dec (make-expr-unary :op (unop-postdec) :arg expr :info nil))))
    (apply-post-inc/dec-ops expr (cdr ops))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr-to-asg-expr-list ((expr exprp))
  :returns (asg-exprs expr-listp)
  :short "Turn an expression into a list of assignment expressions."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the grammar, an expression is defined as
     a comma-separated sequence of one or more assignment expressions.
     If there are no commas, then the expression is an assignment expression.")
   (xdoc::p
    "In abstract syntax,
     we flatten the expression according to the @(':comma')s.
     We do it for both sub-expressions of each @(':comma'),
     recursively, regardless of the nesting resulting from the parser."))
  (if (expr-case expr :comma)
      (append (expr-to-asg-expr-list (expr-comma->first expr))
              (expr-to-asg-expr-list (expr-comma->next expr)))
    (list (expr-fix expr)))
  :measure (expr-count expr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define string-list-map-ident
  ((strings string-listp))
  :returns (idents ident-listp)
  :short "Map @(tsee ident) over a list of strings."
  (if (endp strings)
      nil
    (cons (ident (mbe :logic (acl2::str-fix (first strings))
                      :exec (first strings)))
          (string-list-map-ident (rest strings))))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  ///

  (more-returns
   (idents true-listp :rule-classes :type-prescription)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ident-list-map-expr-ident
  ((idents ident-listp))
  :returns (exprs expr-listp)
  :short "Map @(tsee expr-ident) over a list of identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('nil') is provided for the @('info') argument of @(tsee expr-ident)."))
  (if (endp idents)
      nil
    (cons (make-expr-ident :ident (first idents))
          (ident-list-map-expr-ident (rest idents))))
  ///

  (more-returns
   (exprs true-listp :rule-classes :type-prescription)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define declor-spec-list-filter-out-linkage-specs
  ((specs decl-spec-listp))
  :returns (specs$ decl-spec-listp)
  :short "Drop declaration specifiers related to linkage."
  (b* (((when (endp specs))
        nil)
       (spec (first specs))
       (drop-specp
         (decl-spec-case
           spec
           :stoclass (or (stor-spec-case spec.spec :static)
                         (stor-spec-case spec.spec :extern))
           :otherwise nil)))
    (if drop-specp
        (declor-spec-list-filter-out-linkage-specs (rest specs))
      (cons (decl-spec-fix (first specs))
            (declor-spec-list-filter-out-linkage-specs (rest specs))))))

(define declor-spec-list-make-static
  ((specs decl-spec-listp))
  :returns (specs$ decl-spec-listp)
  :short "Add the @('static') declaration specifier and remove all existing
          specifiers related to linkage."
  (cons (decl-spec-stoclass (stor-spec-static))
        (declor-spec-list-filter-out-linkage-specs specs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist trans-item-list-declon/include-p (x)
  :guard (trans-item-listp x)
  :short "Check if all the translation items in a list
          are external declarations or @('#include') directives."
  (or (trans-item-case x :declon)
      (trans-item-case x :include))
  :elementp-of-nil t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist trans-item-list-commentp (x)
  :guard (trans-item-listp x)
  :short "Check if all the translation items in a list are comments."
  (trans-item-case x :line-comment)
  :elementp-of-nil nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define block-item-null-stmt-p ((item block-itemp))
  :returns (yes/no booleanp)
  :short "Check if a block item is a null statement,
          i.e. an expression statement without expression [C17:6.8.3/3]."
  (block-item-case item
                   :stmt (and (stmt-case item.stmt :expr)
                              (not (stmt-expr->expr? item.stmt)))
                   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define stmt-ends-with-if-without-else-p ((stmt stmtp))
  :returns (yes/no booleanp)
  :short "Check if a statement ends with an @('if') without @('else')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This holds for an @('if') without @('else'),
     and for a statement whose last sub-statement satisfies this predicate.
     An @('else') immediately following such a statement
     would be associated with that @('if') [C17:6.8.4.1/3]."))
  (stmt-case
   stmt
   :labeled (stmt-ends-with-if-without-else-p stmt.stmt)
   :if t
   :ifelse (stmt-ends-with-if-without-else-p stmt.else)
   :switch (stmt-ends-with-if-without-else-p stmt.body)
   :while (stmt-ends-with-if-without-else-p stmt.body)
   :for-expr (stmt-ends-with-if-without-else-p stmt.body)
   :for-declon (stmt-ends-with-if-without-else-p stmt.body)
   :for-ambig (stmt-ends-with-if-without-else-p stmt.body)
   :otherwise nil)
  :measure (stmt-count stmt)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define trans-unit-emptyp ((tunit trans-unitp))
  :returns (yes/no booleanp)
  :short "Check if a translation unit is empty, in the sense of having
          no external declarations and no @('#include') directives."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if the translation unit only contains comments,
     it is regarded as effectively empty, according to this predicate."))
  (trans-item-list-commentp (trans-unit->items tunit)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define trans-ensemble-paths ((tunits trans-ensemblep))
  :returns (paths filepath-setp)
  :short "Set of file paths in a translation ensemble."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the keys of the map from file paths to translation units.")
   (xdoc::p
    "It is more concise, and more abstract,
     than extracting the map and then the keys.")
   (xdoc::p
    "Together with @(tsee trans-unit-at-path),
     it can be used as an API to inspect translation ensembles."))
  (omap::keys (trans-ensemble->units tunits)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define trans-unit-at-path ((path filepathp) (tunits trans-ensemblep))
  :guard (set::in path (trans-ensemble-paths tunits))
  :returns (tunit trans-unitp)
  :short "Translation unit at a certain path in a translation ensemble."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the value associated to the key (path) in the map,
     which the guard requires to be in the translation ensemble.")
   (xdoc::p
    "It is more concise, and more abstract,
     than accessing the map and then looking up the path.")
   (xdoc::p
    "Together with @(tsee trans-ensemble-paths),
     it can be used an as API to inspect a file set."))
  (trans-unit-fix
   (omap::lookup (filepath-fix path) (trans-ensemble->units tunits)))
  :guard-hints (("Goal" :in-theory (enable trans-ensemble-paths))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines expr-syntactic-lvalue-p
  (define expr-syntactic-lvalue-p ((expr exprp))
    :returns (yes/no booleanp)
    :short "Check if an expression is a syntactic lvalue."
    :long
    (xdoc::topstring
     (xdoc::p
      "An ``lvalue'' is an expression that
       ``potentially designates an object'' [C17:6.3.2.1/1].
       Whether an expression is an lvalue is determined by a combination
       of syntactic and semantic conditions.
       This predicate is an overapproximate recognizer for lvalues,
       checking only the syntactic conditions.")
     (xdoc::p
      "To determine whether an expression may be an lvalue,
       we consider the following cases.")
      (xdoc::ul
       (xdoc::li
        "An identifier is an lvalue if it has been declared
         and designates an object [C17:6.5.1/2].
         In our syntactic approximation,
         an identifier is always considered an lvalue.")
       (xdoc::li
        "A string literal is always an lvalue [C17:6.5.1/4].")
       (xdoc::li
        "A parenthesized expression is an lvalue iff
         the subexpression is an lvalue [C17:6.5.1/5].")
       (xdoc::li
        "A generic selection is an lvalue if
         its result expression is an lvalue [C17:6.5.1.1/4].
         Although not stated explicitly,
         we interpret this to be the <emph>only</emph> case
         in which a generic selection is an lvalue.
         In our syntactic overapproximation,
         we do not determine the result expression.
         Instead, we check whether any of the possible result expressions
         is an lvalue.")
       (xdoc::li
        "An array subscript expression is considered identical
         to the corresponding dereference expression [C17:6.5.2.1/2].
         Therefore, the array subscript is an lvalue iff
         the dereference expression an lvalue.
         The dereference expression is an lvalue if the dereferenced pointer
         points to an object [C17:6.5.3.2/4].
         In our syntactic approximation, an array subscript expression
         is always considered an lvalue.")
       (xdoc::li
        "A direct member access expression
         (i.e. an expression with the infix @('.') operator)
         is an lvalue if the subexpression is an lvalue [C17:6.5.2.3/3].
         When the standard says ``if'' in this case,
         we take it to mean ``if and only if''.
         Therefore, we recurse on the subexpression.")
       (xdoc::li
        "An indirect member access expression
         (i.e. an expression with the infix @('->') operator)
         is always an lvalue [C17:6.5.2.3/4].")
       (xdoc::li
        "A compound literal is always an lvalue [C17:6.5.2.5/4].")
       (xdoc::li
        "A dereference expression is an lvalue if
         it points to an object [C17:6.5.3.2/4].
         Again, we take this to mean ``if and only if.''
         It is never stated whether any of the other
         unary operator expressions are or are not lvalues.
         Our interpretation is that they are not.")
       (xdoc::li
        "@(':stmt') (GCC extension):
         The GCC manual [GCCM:6.12.1] documents statement expressions
         but does not explicitly state their lvalue status.
         Experiments with GCC indicate that a statement expression
         is an lvalue iff its last expression is an lvalue,
         and that a labeled statement is never an lvalue
         (even if its body ends in an lvalue).")
       (xdoc::li
        "An expression beginning with @('__extension__ ')
         is identical to the subexpression,
         except that it may suppress certain warnings [GCCM:6.12.23].
         It is therefore an lvalue iff the subexpression is an lvalue."))
     (xdoc::p
      "Finally, we note the expression cases not covered above,
       and justify why they cannot be lvalues.")
      (xdoc::ul
       (xdoc::li
        "It is explicitly stated that cast expressions are not lvalues
         [C17:6.5.4/5, footnote 108].")
       (xdoc::li
        "All assignment expressions are explicitly stated to not be lvalues
         [C17:6.5.16/3].
         No other binary operator expression is explicitly characterized.
         Our interpretation is that <emph>no</emph>
         binary operator expression is an lvalue.")
       (xdoc::li
        "A conditional expression is explicitly said
         to not be an lvalue [C17:6.5.15/4, footnote 114].")
       (xdoc::li
        "A comma expression is explicitly stated
         to not be an lvalue [C17:6.5.17/2, footnote 117].")
       (xdoc::li
        "@('__builtin_types_compatible_p'),
         @('__builtin_va_arg'),
         @('__builtin_offsetof'), and
         @('__builtin_convertvector')
         are all GCC extensions.
         The GCC manual does not indicate whether they yield lvalues.
         Experiments with GCC indicate that they do not.")
       (xdoc::li
        "@('__builtin_bit_cast') is a Clang extension,
         which we did not find documented in [CLE].
         Experiments with Clang indicate that it does not yield an lvalue.")
       (xdoc::li
        "The remaining cases &mdash;
         constant expressions and function calls &mdash;
         are not characterized either way.
         Once again, we interpret them as never being lvalues.")))
    (expr-case
     expr
     :ident t
     :const nil
     :string t
     :paren (expr-syntactic-lvalue-p expr.inner)
     :gensel (if (endp expr.assocs)
                 nil
               (genassoc-list-syntactic-lvalue-p expr.assocs))
     :arrsub t
     :funcall nil
     :member (expr-syntactic-lvalue-p expr.arg)
     :memberp t
     :complit t
     :unary (unop-case expr.op :indir t :otherwise nil)
     :label-addr nil
     :sizeof nil
     :sizeof-ambig nil
     :alignof nil
     :alignof-ambig nil
     :cast nil
     :binary nil
     :cond nil
     :comma nil
     :stmt (comp-stmt-syntactic-lvalue-p expr.stmt)
     :tycompat nil
     :offsetof nil
     :va-arg nil
     :convertvector nil
     :bit-cast nil
     :extension (expr-syntactic-lvalue-p expr.expr)
     :cast/call-ambig nil
     :cast/mul-ambig nil
     :cast/add-ambig nil
     :cast/sub-ambig nil
     :cast/and-ambig nil
     :cast/logand-ambig nil)
    :measure (expr-count expr))

  (define comp-stmt-syntactic-lvalue-p ((cstmt comp-stmtp))
    :returns (yes/no booleanp)
    (b* (((comp-stmt cstmt) cstmt)
         ((when (endp cstmt.items)) nil))
      (block-item-list-syntactic-lvalue-p cstmt.items))
    :measure (comp-stmt-count cstmt))

  (define block-item-list-syntactic-lvalue-p ((items block-item-listp))
    :guard (not (endp items))
    :returns (yes/no booleanp)
    (b* (((unless (mbt (not (endp items)))) nil)
         ((when (endp (cdr items)))
          (block-item-syntactic-lvalue-p (car items))))
      (block-item-list-syntactic-lvalue-p (cdr items)))
    :measure (block-item-list-count items))

  (define block-item-syntactic-lvalue-p ((item block-itemp))
    :returns (yes/no booleanp)
    (block-item-case
     item
     :declon nil
     :stmt (stmt-syntactic-lvalue-p item.stmt)
     :ambig nil)
    :measure (block-item-count item))

  (define genassoc-list-syntactic-lvalue-p ((assocs genassoc-listp))
    :guard (not (endp assocs))
    :returns (yes/no booleanp)
    (b* (((unless (mbt (not (endp assocs)))) nil)
         ((when (genassoc-syntactic-lvalue-p (car assocs))) t)
         ((when (endp (cdr assocs))) nil))
      (genassoc-list-syntactic-lvalue-p (cdr assocs)))
    :measure (genassoc-list-count assocs))

  (define genassoc-syntactic-lvalue-p ((assoc genassocp))
    :returns (yes/no booleanp)
    (genassoc-case
     assoc
     :type (expr-syntactic-lvalue-p assoc.expr)
     :default (expr-syntactic-lvalue-p assoc.expr))
    :measure (genassoc-count assoc))

  (define stmt-syntactic-lvalue-p ((stmt stmtp))
    :returns (yes/no booleanp)
    (stmt-case
     stmt
     :labeled nil
     :compound (comp-stmt-syntactic-lvalue-p stmt.stmt)
     :expr (expr-option-case
            stmt.expr?
            :some (expr-syntactic-lvalue-p stmt.expr?.val)
            :none nil)
     :otherwise nil)
    :measure (stmt-count stmt))

  ///

  (fty::deffixequiv-mutual expr-syntactic-lvalue-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define unop-requires-lvalue-p ((op unopp))
  :returns (yes/no booleanp)
  :short "Recognize unary operators which require an lvalue operand."
  :long
  (xdoc::topstring
   (xdoc::p
    "The operand must be an lvalue for
     prefix increments/decrements [C17:6.5.3.1/1]
     and postfix increments/decrements [C17:6.5.2.4/1].")
   (xdoc::p
    "The operand to the address operator @('&') may be an lvalue,
     but it is not required [C17:6.5.3.2/1].
     It may also be a function designator,
     a dereference expression,
     or an array subscript expression."))
  (and (unop-case op '(:preinc :predec :postinc :postdec))
       t))

(define binop-arg1-requires-lvalue-p ((op binopp))
  :returns (yes/no booleanp)
  :short "Recognize binary operators which require an lvalue
          for the first operand."
  :long
  (xdoc::topstring-p
   "All assignment operators must have an lvalue
    for the first operand [C17:6.5.16].")
  (and (binop-case op '(:asg
                        :asg-mul
                        :asg-div
                        :asg-rem
                        :asg-add
                        :asg-sub
                        :asg-shl
                        :asg-shr
                        :asg-and
                        :asg-xor
                        :asg-ior))
       t))
