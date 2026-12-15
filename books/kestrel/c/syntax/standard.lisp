; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "abstract-syntax-trees")
(include-book "abstract-syntax-operations")

(include-book "kestrel/fty/deffold-reduce" :dir :system)

(local (include-book "kestrel/built-ins/disable" :dir :system))
(local (acl2::disable-most-builtin-logic-defuns))
(local (acl2::disable-builtin-rewrite-rules-for-defaults))
(set-induction-depth-limit 0)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ standard
  :parents (abstract-syntax)
  :short "Standard syntax (i.e. without GCC or Clang extensions)."
  :long
  (xdoc::topstring
   (xdoc::p
    "Our abstract syntax includes constructs for GCC and Clang extensions.
     Standard C syntax corresponds to a subset of our abstract syntax.
     Here we define predicates that characterize the standard subset.")
   (xdoc::p
    "We plan to extend this predicate to one that takes a "
    (xdoc::seetopic "c::dialect" "C dialect")
    " as an additional argument,
     and says whether the syntax conforms to that dialect.")
   (xdoc::p
    "The current definition is a bit out of date
     with respect to all the GCC and Clang extensions in our ASTs.
     We should update it, along with the extension mentioned just above."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce standardp
  :short "Definition of the predicates that check whether
          the abstract syntax is standard C,
          i.e. without any GCC or Clang extensions."
  :long
  (xdoc::topstring
   (xdoc::p
    "We use @(tsee fty::deffold-reduce) to define these predicates concisely.")
   (xdoc::p
    "We use @('t') as @(':default') because
     there are more standard constructs than GCC and Clang extensions.")
   (xdoc::p
    "The @(':combine') operator is @(tsee and),
     because we need to check all the identifiers, recursively.")
   (xdoc::p
    "We override predicates for types that may involve GCC or Clang extensions.
     We exclude the @('\\%') simple escape,
     the variant keywords with underscores,
     the unary @('&&') operator,
     absent `then' branchs in conditional expressions,
     statement expressions,
     built-in functions that take type names as inputs,
     expressions preceded by @('__extension__'),
     the GCC type specifiers,
     the GCC declaration specifiers,
     GCC attributes,
     the empty structure declaration,
     and ranges in @('case')s.")
   (xdoc::p
    "Standard C prohibits empty translation units,
     i.e. with no external declarations [C17:6.9/1].
     However, since our ASTs may contain @('#include') directives,
     non-emptiness of a translation unit is a non-local property,
     requiring knowledge of the included translation units.
     But we want to define this predicate locally,
     i.e. on just one translation unit at a time.
     So we require to contain
     at least one external declaration or @('#include') directive,
     i.e. not to consist solely of comments.
     Although the translation unit referenced by a @('#include') could be empty,
     it we assume that this predicate is used on
     all the translation units of an ensemble,
     and that the @('#include') references are closed within the ensemble,
     then the local check suffices to guarantee non-emptiness.")
   (xdoc::p
    "Since we intend to use this predicate only on disambiguated ASTs,
     we add overridings for ambiguous constructs that thrown hard errors.
     Once @(tsee fty::deffold-reduce) is extended to support guards,
     we will add a guard saying that the AST are unambiguous instead."))
  :types (simple-escape
          escape
          c-char
          c-char-list
          cconst
          const
          s-char
          s-char-list
          stringlit
          stringlit-list
          stor-spec
          type-qual
          fun-spec
          exprs/decls/stmts
          fundef
          ext-declon
          ext-declon-list
          hash-if/elif-expr
          hash-if/ifdef/ifndef
          trans-items
          trans-unit
          filepath-trans-unit-map
          trans-ensemble)
  :result booleanp
  :default t
  :combine and
  :override
  ((simple-escape :percent nil)
   (unop :real nil)
   (unop :imag nil)
   (stor-spec :thread nil)
   (type-qual :restrict (keyword-uscores-case
                         (type-qual-restrict->uscores type-qual) :none))
   (type-qual :volatile (keyword-uscores-case
                         (type-qual-volatile->uscores type-qual) :none))
   (type-qual :seg-fs nil)
   (type-qual :seg-gs nil)
   (type-qual :nonnull nil)
   (type-qual :null-unspecified nil)
   (type-qual :nullable nil)
   (type-qual :nullable-result nil)
   (type-qual :capability nil)
   (fun-spec :inline (keyword-uscores-case
                      (fun-spec-inline->uscores fun-spec) :none))
   (expr :unary (and (expr-standardp (expr-unary->arg expr))
                     (not (member-eq (expr-unary->op expr)
                                     '(:alignof :real :imag)))))
   (expr :label-addr nil)
   (expr :sizeof-ambig (raise "Internal error: ambiguous ~x0."
                              (expr-fix expr)))
   (expr :alignof (and (tyname-standardp (expr-alignof->type expr))
                       (keyword-uscores-case
                        (expr-alignof->uscores expr) :none)))
   (expr :alignof-ambig (raise "Internal error: ambiguous ~x0."
                               (expr-fix expr)))
   (expr :cond (and (expr-standardp (expr-cond->test expr))
                    (expr-option-case (expr-cond->then expr) :some)
                    (expr-standardp (expr-option-some->val
                                     (expr-cond->then expr)))
                    (expr-standardp (expr-cond->else expr))))
   (expr :cast/call-ambig (raise "Internal error: ambiguous ~x0."
                                 (expr-fix expr)))
   (expr :cast/mul-ambig (raise "Internal error: ambiguous ~x0."
                                (expr-fix expr)))
   (expr :cast/add-ambig (raise "Internal error: ambiguous ~x0."
                                (expr-fix expr)))
   (expr :cast/sub-ambig (raise "Internal error: ambiguous ~x0."
                                (expr-fix expr)))
   (expr :cast/and-ambig (raise "Internal error: ambiguous ~x0."
                                (expr-fix expr)))
   (expr :cast/logand-ambig (raise "Internal error: ambiguous ~x0."
                                   (expr-fix expr)))
   (expr :stmt nil)
   (expr :tycompat nil)
   (expr :offsetof nil)
   (expr :va-arg nil)
   (expr :convertvector nil)
   (expr :bit-cast nil)
   (expr :extension nil)
   (type-spec :signed (keyword-uscores-case
                       (type-spec-signed->uscores type-spec) :none))
   (type-spec :complex (keyword-uscores-case
                        (type-spec-complex->uscores type-spec) :none))
   (type-spec :int128 nil)
   (type-spec :locase-float128 nil)
   (type-spec :float16 nil)
   (type-spec :float16x nil)
   (type-spec :float32 nil)
   (type-spec :float32x nil)
   (type-spec :float64 nil)
   (type-spec :float64x nil)
   (type-spec :float128 nil)
   (type-spec :float128x nil)
   (type-spec :bf16 nil)
   (type-spec :struct-empty nil)
   (type-spec :typeof-expr nil)
   (type-spec :typeof-type nil)
   (type-spec :typeof-ambig (raise "Internal error: ambiguous ~x0."
                                   (type-spec-fix type-spec)))
   (type-spec :auto-type nil)
   (type-spec :intcap nil)
   (align-spec :alignas-ambig (raise "Internal error: ambiguous ~x0."
                                     (align-spec-fix align-spec)))
   (decl-spec :attrib nil)
   (decl-spec :stdcall nil)
   (decl-spec :declspec nil)
   (typequal/attribspec :attrib nil)
   (dirabsdeclor :dummy-base (raise "Internal error: ~
                                     dummy base case of ~
                                     direct abstract declarator."))
   (param-declon (and (decl-spec-list-standardp
                       (param-declon->specs param-declon))
                      (param-declor-standardp
                       (param-declon->declor param-declon))
                      (endp (param-declon->attribs param-declon))))
   (struni-spec (and (endp (struni-spec->attribs struni-spec))
                     (struct-declon-list-standardp
                      (struni-spec->members struni-spec))))
   (struct-declon :member
                  (and (not (struct-declon-member->extension struct-declon))
                       (spec/qual-list-standardp
                        (struct-declon-member->specquals struct-declon))
                       (struct-declor-list-standardp
                        (struct-declon-member->declors struct-declon))
                       (endp (struct-declon-member->attribs struct-declon))))
   (struct-declon :empty nil)
   (enum-spec (and (endp (enum-spec->attribs enum-spec))
                   (enumer-list-standardp (enum-spec->enumers enum-spec))))
   (attrib nil)
   (attrib-spec nil)
   (init-declor (and (declor-standardp (init-declor->declor init-declor))
                     (not (init-declor->asm? init-declor))
                     (endp (init-declor->attribs init-declor))
                     (initer-option-standardp
                      (init-declor->initer? init-declor))))
   (declon :declon (and (not (declon-declon->extension declon))
                        (decl-spec-list-standardp (declon-declon->specs declon))
                        (init-declor-list-standardp
                         (declon-declon->declors declon))))
   (label :name (endp (label-name->attribs label)))
   (label :casexpr (and (const-expr-standardp (label-casexpr->expr label))
                        (const-expr-option-case
                         (label-casexpr->range? label) :none)))
   (asm-output nil)
   (asm-input nil)
   (asm-stmt nil)
   (stmt :null-attrib nil)
   (stmt :for-ambig (raise "Internal error: ambiguous ~x0."
                           (stmt-fix stmt)))
   (stmt :gotoe nil)
   (stmt :return-attrib nil)
   (stmt :asm nil)
   (comp-stmt (and (endp (comp-stmt->labels comp-stmt))
                   (block-item-list-standardp (comp-stmt->items comp-stmt))))
   (block-item :ambig (raise "Internal error: ambiguous ~x0."
                             (block-item-fix block-item)))
   (amb-expr/tyname (raise "Internal error: ambiguous ~x0."
                           (amb-expr/tyname-fix amb-expr/tyname)))
   (amb-declor/absdeclor (raise "Internal error: ambiguous ~x0."
                                (amb-declor/absdeclor-fix
                                 amb-declor/absdeclor)))
   (amb-declon/stmt (raise "Internal error: ambiguous ~x0."
                           (amb-declon/stmt-fix amb-declon/stmt)))
   (fundef (and (not (fundef->extension fundef))
                (decl-spec-list-standardp (fundef->specs fundef))
                (declor-standardp (fundef->declor fundef))
                (asm-name-spec-option-case (fundef->asm? fundef) :none)
                (endp (fundef->attribs fundef))
                (declon-list-standardp (fundef->declons fundef))
                (comp-stmt-standardp (fundef->body fundef))))
   (ext-declon :empty nil)
   (ext-declon :asm nil)
   (trans-unit (and (not (trans-item-list-commentp
                          (trans-unit->items trans-unit)))
                    (trans-item-list-standardp
                     (trans-unit->items trans-unit)))))
  :name abstract-syntax-standardp)
