; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; List of symbols that provide an API to the C syntax for tools,
; importable in a package definition.
; The list does not contain all the symbols yet; it can be extended as needed.

(defconst *exported-symbols*
  '(

    ;; code representation:

    ident
    identp
    ident-fix
    ident->unwrap

    ident-list
    ident-listp
    ident-list-fix
    ident-list-of

    ident-list-listp

    ident-set
    ident-setp
    ident-set-fix

    ident-option
    ident-optionp
    ident-option-fix

    ident-option-set
    ident-option-setp
    ident-option-set-fix

    dec/oct/hex-const-case
    dec/oct/hex-const-oct

    iconst

    constp
    const-fix
    const-case
    const-int->iconst

    typequal/attribspec-list-listp

    keyword-uscores-p

    unopp
    unop-case
    unop-kind

    binopp
    binop-case
    binop-kind

    stor-spec
    stor-spec-fix

    type-qual
    type-qual-fix

    asm-name-spec-optionp

    exprs/decls/stmts

    expr
    exprp
    expr-fix
    expr-count
    expr-kind
    expr-case
    expr-ident
    make-expr-ident
    expr-ident->ident
    expr-string
    make-expr-string
    expr-const
    make-expr-const
    expr-const->const
    expr-paren
    make-expr-gensel
    make-expr-arrsub
    make-expr-funcall
    make-expr-member
    expr-member->arg
    make-expr-memberp
    expr-memberp->arg
    make-expr-complit
    expr-unary
    make-expr-unary
    expr-sizeof
    expr-alignof
    make-expr-alignof
    expr-cast
    make-expr-cast
    expr-binary
    make-expr-binary
    expr-binary->op
    expr-binary->arg1
    expr-binary->arg2
    expr-cond
    make-expr-cond
    make-expr-comma
    expr-stmt
    make-expr-tycompat
    make-expr-offsetof
    make-expr-va-arg
    make-expr-convertvector
    make-expr-bit-cast
    expr-extension

    expr-listp
    expr-list-fix
    expr-list-count

    expr-optionp
    expr-option-fix
    expr-option-count
    expr-option-case
    expr-option-some->val

    const-exprp
    const-expr-count
    const-expr
    make-const-expr
    const-expr->expr
    const-expr->info

    const-expr-optionp
    const-expr-option-fix
    const-expr-option-count
    const-expr-option-case

    genassoc
    genassocp
    genassoc-fix
    genassoc-count
    genassoc-case
    make-genassoc-type
    genassoc-default

    genassoc-listp
    genassoc-list-fix
    genassoc-list-count

    member-designor
    member-designorp
    member-designor-fix
    member-designor-count
    member-designor-case
    make-member-designor-dot
    make-member-designor-sub

    type-spec
    type-specp
    type-spec-fix
    type-spec-count
    type-spec-case
    type-spec-atomic
    type-spec-struct
    type-spec-struct->spec
    type-spec-union
    type-spec-enum
    make-type-spec-typeof-expr
    make-type-spec-typeof-type

    type-spec-optionp

    type-spec-listp

    spec/qual
    spec/qual-p
    spec/qual-fix
    spec/qual-count
    spec/qual-case
    spec/qual-typespec
    spec/qual-align
    spec/qual-attrib

    spec/qual-listp
    spec/qual-list-fix
    spec/qual-list-count

    align-spec
    align-specp
    align-spec-fix
    align-spec-count
    align-spec-case
    align-spec-alignas-type
    align-spec-alignas-expr

    decl-spec
    decl-specp
    decl-spec-fix
    decl-spec-count
    decl-spec-case
    decl-spec-typespec
    decl-spec-typespec->spec
    decl-spec-align
    decl-spec-attrib

    decl-spec-listp
    decl-spec-list-fix
    decl-spec-list-count

    initer
    initerp
    initer-fix
    initer-count
    initer-case
    initer-single
    make-initer-list

    initer-optionp
    initer-option-fix
    initer-option-count
    initer-option-case

    desiniterp
    desiniter-fix
    desiniter-count
    desiniter
    make-desiniter

    desiniter-listp
    desiniter-list-fix
    desiniter-list-count

    designor
    designorp
    designor-fix
    designor-count
    designor-case
    make-designor-sub

    designor-listp
    designor-list-fix
    designor-list-count

    declorp
    declor-fix
    declor-count
    declor
    make-declor
    declor->direct

    declor-optionp
    declor-option-fix
    declor-option-count
    declor-option-case

    dirdeclorp
    dirdeclor-fix
    dirdeclor-ident
    dirdeclor-ident->ident
    dirdeclor-count
    dirdeclor-case
    dirdeclor-kind
    dirdeclor-paren
    dirdeclor
    make-dirdeclor-array
    make-dirdeclor-array-static1
    make-dirdeclor-array-static2
    make-dirdeclor-array-star
    make-dirdeclor-function-params
    make-dirdeclor-function-names
    dirdeclor-function-params->declor
    dirdeclor-function-params->params
    dirdeclor-function-names->names

    absdeclorp
    absdeclor-fix
    absdeclor-count
    absdeclor
    make-absdeclor

    absdeclor-optionp
    absdeclor-option-fix
    absdeclor-option-count
    absdeclor-option-case

    dirabsdeclorp
    dirabsdeclor-fix
    dirabsdeclor-count
    dirabsdeclor-case
    dirabsdeclor-paren
    make-dirabsdeclor-array
    make-dirabsdeclor-array-static1
    make-dirabsdeclor-array-static2
    dirabsdeclor-array-star
    make-dirabsdeclor-function

    dirabsdeclor-optionp
    dirabsdeclor-option-fix
    dirabsdeclor-option-count
    dirabsdeclor-option-case

    param-declon
    param-declonp
    param-declon-fix
    param-declon-count
    make-param-declon

    param-declon-listp
    param-declon-list-fix
    param-declon-list-count

    param-declor
    param-declorp
    param-declor-fix
    param-declor-count
    param-declor-case
    param-declor-nonabstract
    make-param-declor-nonabstract
    param-declor-nonabstract->declor
    param-declor-nonabstract->info
    param-declor-abstract
    make-param-declor-abstract
    param-declor-none

    tynamep
    tyname-fix
    tyname-count
    tyname
    make-tyname
    tyname->info

    struni-specp
    struni-spec-fix
    struni-spec-count
    struni-spec
    make-struni-spec

    struct-declonp
    struct-declon-fix
    struct-declon-count
    struct-declon-case
    struct-declon-member
    make-struct-declon-member
    struct-declon-statassert
    struct-declon-empty

    struct-declon-listp
    struct-declon-list-fix
    struct-declon-list-count

    struct-declorp
    struct-declor-fix
    struct-declor-count
    struct-declor
    make-struct-declor
    struct-declor->info

    struct-declor-listp
    struct-declor-list-fix
    struct-declor-list-count

    enum-specp
    enum-spec-fix
    enum-spec-count
    enum-spec
    make-enum-spec

    enumerp
    enumer-fix
    enumer-count
    enumer
    make-enumer

    enumer-listp
    enumer-list-fix
    enumer-list-count

    statassertp
    statassert-fix
    statassert-count
    statassert
    make-statassert

    attrib

    attrib-spec-listp

    init-declorp
    init-declor-fix
    init-declor-count
    init-declor
    make-init-declor
    init-declor->declor
    init-declor->initer?
    init-declor->info

    init-declor-listp
    init-declor-list-fix
    init-declor-list-count

    declonp
    declon
    declon-fix
    declon-count
    declon-case
    declon-declon
    make-declon-declon
    declon-declon->extension
    declon-declon->specs
    declon-declon->declors
    declon-statassert

    declon-optionp

    declon-listp
    declon-list-count

    labelp
    label-fix
    label-count
    label-case
    make-label-name
    make-label-casexpr

    asm-output
    asm-outputp
    asm-output-count
    change-asm-output

    asm-output-listp
    asm-output-list-count

    asm-input
    asm-inputp
    asm-input-count
    change-asm-input

    asm-input-listp
    asm-input-list-count

    asm-stmt
    asm-stmtp
    asm-stmt-fix
    asm-stmt-count
    change-asm-stmt

    stmtp
    stmt-fix
    stmt-count
    stmt-case
    make-stmt-labeled
    stmt-compound
    stmt-compound->stmt
    make-stmt-compound
    stmt-compound->items
    stmt-expr
    make-stmt-expr
    stmt-null-attrib
    make-stmt-null-attrib
    stmt-if
    make-stmt-if
    stmt-ifelse
    make-stmt-ifelse
    make-stmt-switch
    stmt-while
    make-stmt-while
    stmt-dowhile
    make-stmt-dowhile
    make-stmt-for-expr
    make-stmt-for-declon
    stmt-return
    make-stmt-return
    stmt-return->expr?
    stmt-return-attrib
    make-stmt-return-attrib
    stmt-asm
    stmt-gotoe

    block-itemp
    block-item-fix
    block-item-count
    block-item-case
    block-item-declon
    make-block-item-declon
    block-item-stmt
    make-block-item-stmt
    block-item-stmt->stmt

    block-item-listp
    block-item-list-fix
    block-item-list-count

    comp-stmt
    make-comp-stmt
    comp-stmtp
    comp-stmt-count
    comp-stmt->labels
    comp-stmt->items

    fundef
    fundefp
    fundef-fix
    make-fundef
    fundef->declor
    fundef->body
    fundef->info

    fundef-optionp
    fundef-option-case

    ext-declon
    ext-declonp
    ext-declon-fix
    ext-declon-case
    ext-declon-fundef
    ext-declon-fundef->fundef
    ext-declon-declon
    ext-declon-declon->declon
    ext-declon-empty
    ext-declon-asm

    ext-declon-optionp

    ext-declon-listp
    ext-declon-list-fix

    trans-items

    trans-item
    trans-itemp
    trans-item-fix
    trans-item-equiv
    trans-item-case
    trans-item-declon
    trans-item-declon->declon
    trans-item-line-comment

    trans-item-listp
    trans-item-list-fix

    trans-unit
    trans-unitp
    make-trans-unit
    trans-unit-fix
    trans-unit->items

    filepath-optionp

    filepath-trans-unit-map
    filepath-trans-unit-mapp

    trans-ensemble
    trans-ensemblep
    trans-ensemble->units

    filepathp
    filepath
    filepath->string

    filedatap
    filedata
    filedata->bytes

    filesetp
    fileset
    fileset->files

    code-ensemble
    code-ensemblep
    code-ensemble->trans-units
    code-ensemble->ienv
    code-ensemble->strict-types
    make-code-ensemble
    change-code-ensemble

    ienv

    ;; irrelevants:

    irr-ident
    irr-expr
    irr-const-expr
    irr-type-spec
    irr-align-spec
    irr-dirdeclor
    irr-absdeclor
    irr-dirabsdeclor
    irr-param-declon
    irr-param-declor
    irr-declon
    irr-stmt
    irr-comp-stmt
    irr-block-item
    irr-fundef
    irr-trans-item
    irr-trans-unit
    irr-trans-ensemble
    irr-code-ensemble

    ;; unambiguity:

    expr-unambp
    expr-list-unambp
    expr-option-unambp
    const-expr-unambp
    const-expr-option-unambp
    genassoc-unambp
    genassoc-list-unambp
    member-designor-unambp
    type-spec-unambp
    type-spec-list-unambp
    spec/qual-unambp
    spec/qual-list-unambp
    align-spec-unambp
    decl-spec-unambp
    decl-spec-list-unambp
    initer-unambp
    initer-option-unambp
    desiniter-unambp
    desiniter-list-unambp
    designor-unambp
    designor-list-unambp
    declor-unambp
    declor-option-unambp
    dirdeclor-unambp
    absdeclor-unambp
    absdeclor-option-unambp
    dirabsdeclor-unambp
    dirabsdeclor-option-unambp
    param-declon-unambp
    param-declon-list-unambp
    param-declor-unambp
    tyname-unambp
    struni-spec-unambp
    struct-declon-unambp
    struct-declon-list-unambp
    struct-declor-unambp
    struct-declor-list-unambp
    enum-spec-unambp
    enumer-unambp
    enumer-list-unambp
    statassert-unambp
    init-declor-unambp
    init-declor-list-unambp
    declon-unambp
    declon-list-unambp
    label-unambp
    asm-output-unambp
    asm-output-list-unambp
    asm-input-unambp
    asm-input-list-unambp
    asm-stmt-unambp
    stmt-unambp
    comp-stmt-unambp
    block-item-unambp
    block-item-list-unambp
    fundef-unambp
    ext-declon-unambp
    ext-declon-list-unambp
    trans-item-unambp
    trans-item-list-unambp
    trans-unit-unambp
    filepath-trans-unit-map-unambp
    trans-ensemble-unambp
    code-ensemble-unambp

    ;; purity:

    expr-purep
    expr-option-purep

    ;; ASCII identifiers:

    ident-aidentp
    ident-list-list-aidentp
    const-aidentp
    expr-aidentp
    expr-list-aidentp
    expr-option-aidentp
    const-expr-aidentp
    const-expr-option-aidentp
    genassoc-aidentp
    genassoc-list-aidentp
    member-designor-aidentp
    type-spec-aidentp
    spec/qual-aidentp
    spec/qual-list-aidentp
    align-spec-aidentp
    decl-spec-aidentp
    decl-spec-list-aidentp
    initer-aidentp
    initer-option-aidentp
    desiniter-aidentp
    desiniter-list-aidentp
    designor-aidentp
    designor-list-aidentp
    declor-aidentp
    declor-option-aidentp
    dirdeclor-aidentp
    absdeclor-aidentp
    absdeclor-option-aidentp
    dirabsdeclor-aidentp
    dirabsdeclor-option-aidentp
    param-declon-aidentp
    param-declon-list-aidentp
    param-declor-aidentp
    tyname-aidentp
    struni-spec-aidentp
    struct-declon-aidentp
    struct-declon-list-aidentp
    struct-declor-aidentp
    struct-declor-list-aidentp
    enum-spec-aidentp
    enumer-aidentp
    enumer-list-aidentp
    statassert-aidentp
    attrib-spec-list-aidentp
    init-declor-aidentp
    init-declor-list-aidentp
    declon-aidentp
    declon-list-aidentp
    label-aidentp
    asm-output-aidentp
    asm-output-list-aidentp
    asm-input-aidentp
    asm-input-list-aidentp
    asm-stmt-aidentp
    stmt-aidentp
    comp-stmt-aidentp
    block-item-aidentp
    block-item-list-aidentp
    fundef-aidentp
    ext-declon-aidentp
    ext-declon-list-aidentp
    trans-item-aidentp
    trans-item-list-aidentp
    trans-unit-aidentp
    filepath-trans-unit-map-aidentp
    trans-ensemble-aidentp
    code-ensemble-aidentp

    ;; formalized subset:

    ident-formalp
    const-formalp
    type-spec-list-integer-formalp
    type-spec-list-formalp
    stor-spec-list-formalp
    tyname-formalp
    expr-formalp
    expr-option-formalp
    initer-formalp
    dirdeclor-obj-block-formalp
    declor-obj-block-formalp
    declor-fun-formalp
    init-declor-obj-block-formalp
    init-declor-list-obj-block-formalp
    declon-obj-block-formalp
    stmt-formalp
    comp-stmt-formalp
    block-item-formalp
    block-item-list-formalp
    fundef-formalp

    ;; language mapping:

    ldm-ident
    ldm-const
    ldm-tyname
    ldm-binop
    ldm-expr
    ldm-expr-option
    ldm-initer
    ldm-type-spec-list
    ldm-declon-obj
    ldm-stmt
    ldm-comp-stmt
    ldm-block-item
    ldm-block-item-list
    ldm-param-declon-list
    ldm-fundef
    ldm-type
    ldm-type-set
    ldm-type-option-set

    ildm-type

    ;; validation information:

    uid
    uidp
    uid-fix

    type
    typep
    type-fix
    type-case
    type-kind
    type-count
    type-void
    type-sint
    type-unknown

    type-pointer->to

    type-list
    type-listp
    type-list-count

    type-struct->uid
    type-struct->tag/members

    type-struni-tag/members-p
    type-struni-tag/members-count
    type-struni-tag/members-case
    type-struni-tag/members-tagged->tag

    type-struni-member-p
    type-struni-member-count

    type-struni-member-list
    type-struni-member-listp
    type-struni-member-list-count
    type-struni-member->type

    type-params-p
    type-params-case
    type-params-count

    type-completions-p

    ident-type-map
    ident-type-mapp
    ident-type-map-fix

    type-formalp
    type-to-value-kind
    type-integer-4p

    iconst-vinfo

    var-vinfo
    var-vinfop
    var-vinfo-fix
    var-vinfo->uid
    coerce-var-vinfo

    type-spec-struct-vinfop
    type-spec-struct-vinfo->type

    type-spec-union-vinfop
    type-spec-union-vinfo->type

    type-vinfop
    type-vinfo-fix
    type-vinfo->type

    type+uid-vinfo
    type+uid-vinfop
    type+uid-vinfo->type
    type+uid-vinfo->uid

    init-declor-vinfo
    init-declor-vinfop
    init-declor-vinfo->type
    init-declor-vinfo->typedefp

    expr-type
    initer-type
    stmt-types
    comp-stmt-types
    block-item-types
    block-item-list-types
    fundef-types
    param-declon-type

    valid-ord-info-case
    valid-ord-info-objfun->type

    valid-ord-scopep

    valid-scopep
    valid-scope->ord

    valid-scope-listp

    valid-tablep
    valid-table->scopes

    iconst-annop
    const-annop
    expr-annop
    expr-list-annop
    expr-option-annop
    const-expr-annop
    const-expr-option-annop
    genassoc-annop
    genassoc-list-annop
    member-designor-annop
    type-spec-annop
    spec/qual-annop
    spec/qual-list-annop
    align-spec-annop
    decl-spec-annop
    decl-spec-list-annop
    initer-annop
    initer-option-annop
    desiniter-annop
    desiniter-list-annop
    designor-annop
    designor-list-annop
    declor-annop
    declor-option-annop
    dirdeclor-annop
    absdeclor-annop
    absdeclor-option-annop
    dirabsdeclor-annop
    dirabsdeclor-option-annop
    param-declon-annop
    param-declon-list-annop
    param-declor-annop
    tyname-annop
    struni-spec-annop
    struct-declon-annop
    struct-declon-list-annop
    struct-declor-annop
    struct-declor-list-annop
    enum-spec-annop
    enumer-annop
    enumer-list-annop
    statassert-annop
    init-declor-annop
    init-declor-list-annop
    declon-annop
    declon-list-annop
    label-annop
    asm-output-annop
    asm-output-list-annop
    asm-input-annop
    asm-input-list-annop
    asm-stmt-annop
    stmt-annop
    comp-stmt-annop
    block-item-annop
    block-item-list-annop
    fundef-annop
    ext-declon-annop
    ext-declon-list-annop
    trans-item-annop
    trans-item-list-annop
    trans-unit-annop
    filepath-trans-unit-map-annop
    trans-ensemble-annop
    code-ensemble-annop

    ;; other operations:

    expr-zerop
    check-decl-spec-list-all-typespec
    check-spec/qual-list-all-typespec
    declor->ident

   ))
