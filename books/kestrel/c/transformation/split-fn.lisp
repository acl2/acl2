; C Library
;
; Copyright (C) 2025 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C2C")

(include-book "std/util/bstar" :dir :system)
(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "centaur/fty/deftypes" :dir :system)
(include-book "kestrel/fty/deffold-reduce" :dir :system)
(include-book "kestrel/utilities/er-soft-plus" :dir :system)
(include-book "kestrel/utilities/messages" :dir :system)
(include-book "std/system/constant-value" :dir :system)
(include-book "std/util/error-value-tuples" :dir :system)

(include-book "../syntax/abstract-syntax-operations")
(include-book "../syntax/code-ensembles")
(include-book "../syntax/validation-annotations")
(include-book "utilities/free-vars")
(include-book "utilities/subst-free")

(local (include-book "kestrel/built-ins/disable" :dir :system))
(local (acl2::disable-most-builtin-logic-defuns))
(local (acl2::disable-builtin-rewrite-rules-for-defaults))
(local (in-theory (disable (tau-system))))
(set-induction-depth-limit 0)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/system/w" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::make-define-config
  :no-function t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::evmac-topic-implementation split-fn
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defomap ident-param-declon-map
  :key-type ident
  :val-type param-declon
  :pred ident-param-declon-mapp)

(defrulel ident-listp-of-keys-when-ident-param-declon-mapp
  (implies (ident-param-declon-mapp map)
           (ident-listp (omap::keys map)))
  :induct t
  :enable omap::keys)

(defrulel param-declon-listp-of-strip-cdrs-when-ident-param-declon-mapp
  (implies (ident-param-declon-mapp map)
           (param-declon-listp (strip-cdrs map)))
  :induct t
  :enable (strip-cdrs
           ident-param-declon-mapp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-call-args
  ((idents ident-listp)
   (by-value ident-setp))
  :short "The arguments of the call of the new function."
  :long
  (xdoc::topstring
   (xdoc::p
     "The identifiers in @('by-value') are passed by value,
      and the other identifiers are passed by address."))
  :returns (exprs expr-listp)
  (if (endp idents)
      nil
    (cons (if (tset::in (first idents) by-value)
              (make-expr-ident :ident (first idents))
            (make-expr-unary :op (c$::unop-address)
                             :arg (make-expr-ident :ident (first idents))))
          (split-fn-call-args (rest idents) by-value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define param-declon-to-ident-param-declon-map
  ((paramdecl param-declonp))
  :short "Convert a parameter declaration into a singleton omap associating the
          declared identifier to the declaration."
  :long
  (xdoc::topstring
   (xdoc::p
     "If the parameter declaration is unnamed, or if it has not been
      disambiguated, the empty map is returned instead."))
  :returns (map ident-param-declon-mapp)
  (b* (((param-declon paramdecl) paramdecl))
    (param-declor-case
      paramdecl.declor
      :nonabstract (omap::update (declor->ident paramdecl.declor.declor)
                                 (param-declon-fix paramdecl)
                                 nil)
      :otherwise nil)))

(define param-declon-list-to-ident-param-declon-map
  ((paramdecls param-declon-listp))
  :short "Fold @(tsee param-declon-to-ident-param-declon-map) over a list."
  :returns (map ident-param-declon-mapp)
  (if (endp paramdecls)
        nil
    (omap::update* (param-declon-to-ident-param-declon-map (first paramdecls))
                   (param-declon-list-to-ident-param-declon-map (rest paramdecls))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define declon-to-ident-param-declon-map
  ((declon declonp))
  :short "Convert a regular declaration into an omap of identifiers to
          parameter declarations."
  :long
  (xdoc::topstring
   (xdoc::p
     "The resulting parameter declarations represent the same variables, with
      the same types and qualifiers. The keys to the omap are the identifiers
      bound by each parameter declaration.")
   (xdoc::p
     "A declaration which introduces multiple variables is converted to an omap
      of equal length to the number of identifiers. For instance, the
      declaration @('int x = 0, y = 0;') is converted to the omap associating
      @('x') to parameter declaration @('int x'), and @('y') to @('int y').")
   (xdoc::p
     "Only variable declarations are converted. Static assertions result in
     @('nil').")
   (xdoc::p
     "This is used by @(tsee split-fn) to track declared variables and to
      create parameters for the newly generated function (with the subset of
      declared variables which are used)."))
  :returns (map ident-param-declon-mapp)
  (declon-case
   declon
   :declon (declon-to-ident-param-declon-map0 declon.specs declon.declors)
   :statassert nil)
  :prepwork
  ((define declon-to-ident-param-declon-map0
     ((declspecs decl-spec-listp)
      (initdeclors init-declor-listp))
     :returns
     (map ident-param-declon-mapp)
     (b* (((when (endp initdeclors))
           nil)
          ((init-declor initdeclor) (first initdeclors))
          (ident (declor->ident initdeclor.declor)))
       (omap::update
         ident
         (make-param-declon
           :specs declspecs
           :declor (make-param-declor-nonabstract :declor initdeclor.declor
                                                  :info nil)
           :attribs nil)
         (declon-to-ident-param-declon-map0 declspecs (rest initdeclors))))
     :verify-guards :after-returns)))

(define declon-list-to-ident-param-declon-map
  ((declons declon-listp))
  :short "Fold @(tsee declon-to-ident-param-declon-map) over a list."
  :returns (map ident-param-declon-mapp)
  (if (endp declons)
        nil
    (omap::update* (declon-to-ident-param-declon-map (first declons))
                   (declon-list-to-ident-param-declon-map (rest declons))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; TODO: avoid excessive parentheses
(defines add-pointer-declor/dirdeclor
  (define add-pointer-declor
    ((declor declorp))
    :returns (declor$ declorp)
    (b* (((declor declor) declor))
      (dirdeclor-case
        declor.direct
        :ident (make-declor
                 :pointers (append declor.pointers (list nil))
                 :direct declor.direct)
        :otherwise (make-declor
                     :pointers declor.pointers
                     :direct (add-pointer-dirdeclor declor.direct))))
    :measure (declor-count declor))

  (define add-pointer-dirdeclor
    ((dirdeclor dirdeclorp))
    :returns (dirdeclor$ dirdeclorp)
    (dirdeclor-case
     dirdeclor
     :ident (dirdeclor-paren (make-declor :pointers (list nil)
                                          :direct (dirdeclor-fix dirdeclor)))
     :paren (dirdeclor-paren (add-pointer-declor dirdeclor.inner))
     :array (make-dirdeclor-array
              :declor (add-pointer-dirdeclor dirdeclor.declor)
              :qualspecs dirdeclor.qualspecs
              :size? dirdeclor.size?)
     :array-static1 (make-dirdeclor-array-static1
                      :declor (add-pointer-dirdeclor dirdeclor.declor)
                      :qualspecs dirdeclor.qualspecs
                      :size dirdeclor.size)
     :array-static2 (make-dirdeclor-array-static2
                      :declor (add-pointer-dirdeclor dirdeclor.declor)
                      :qualspecs dirdeclor.qualspecs
                      :size dirdeclor.size)
     :array-star (make-dirdeclor-array-star
                   :declor (add-pointer-dirdeclor dirdeclor.declor)
                   :qualspecs dirdeclor.qualspecs)
     :function-params (make-dirdeclor-function-params
                        :declor (add-pointer-dirdeclor dirdeclor.declor)
                        :params dirdeclor.params
                        :ellipsis dirdeclor.ellipsis)
     :function-names (make-dirdeclor-function-names
                        :declor (add-pointer-dirdeclor dirdeclor.declor)
                        :names dirdeclor.names))
    :measure (dirdeclor-count dirdeclor))

  :verify-guards :after-returns)

(define add-pointer-param-declon
  ((param-declon param-declonp))
  :returns (param-declon$ param-declonp)
  (b* (((param-declon param-declon) param-declon))
    (make-param-declon
      :specs param-declon.specs
      :declor (param-declor-case
                param-declon.declor
                :nonabstract (make-param-declor-nonabstract
                              :declor (add-pointer-declor
                                       param-declon.declor.declor)
                              :info nil)
                ;; TODO (not used here, but should be implemented for a general
                ;; utility).
                :abstract (param-declor-fix param-declon.declor)
                :none (param-declor-fix param-declon.declor)
                :ambig (param-declor-fix param-declon.declor))
      :attribs param-declon.attribs)))

(define split-fn-new-params
  ((idents ident-listp)
   (params param-declon-listp)
   (by-value ident-setp))
  :short "The parameters of the new function."
  :long
  (xdoc::topstring
   (xdoc::p
     "The list @('idents') gives the identifiers declared by @('params'),
      in the same order.
      A parameter for an identifier in @('by-value')
      is declared as in @('params');
      the others are declared as pointers to the types in @('params')."))
  :returns (params$ param-declon-listp)
  (if (endp params)
      nil
    (cons (if (tset::in (first idents) by-value)
              (param-declon-fix (first params))
            (add-pointer-param-declon (first params)))
          (split-fn-new-params (rest idents) (rest params) by-value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define make-deref-subst
  ((idents ident-listp)
   (by-value ident-setp))
  :short "Substitution of dereferences for the identifiers
          passed by address."
  :long
  (xdoc::topstring
   (xdoc::p
     "Each identifier in @('idents') that is not in @('by-value')
      is mapped to its dereference."))
  :returns (subst ident-expr-mapp)
  (b* (((when (endp idents))
        nil)
       (subst (make-deref-subst (rest idents) by-value))
       ((when (tset::in (first idents) by-value))
        subst))
    (omap::update (ident-fix (first idents))
                  (expr-paren
                    (c$::make-expr-unary
                      :op (c$::unop-indir)
                      :arg (make-expr-ident :ident (first idents))))
                  subst))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define abstract-fn
  ((new-fn-name identp)
   (specs decl-spec-listp)
   (pointers typequal/attribspec-list-listp)
   (items block-item-listp)
   (decls ident-param-declon-mapp)
   (by-value ident-setp))
  :short "Create a new function from the block items following the @(tsee
          split-fn) split point."
  :long
  (xdoc::topstring
   (xdoc::p
     "The new function will be created with same return type as the original.")
   (xdoc::p
     "Arguments to the function are determined by taking the variable
      declarations of the original function which appear free in the block
      items, which will constitute the body of the new function.")
   (xdoc::p
     "The variables in @('by-value') are passed by value,
      and their parameters are declared as in the original function.
      The other variables are passed by address:
      their parameters are pointers,
      and the new body dereferences them."))
  :returns (mv (idents ident-listp
                       "The identifiers appearing in argument @('decls')
                        corresponding to the function parameters (in the same
                        order).")
               (new-fn fundefp
                       "The new function definition."))
  (b* (((mv idents -)
        (free-vars-block-item-list items (tset::empty)))
       (decls (ident-param-declon-map-filter decls idents))
       (idents (omap::keys decls))
       ;; We use strip-cdrs instead of omap::values because we need these in
       ;; the same order as idents.
       (params (strip-cdrs decls))
       (deref-subst (make-deref-subst idents by-value))
       ((mv items -)
        (block-item-list-subst-free items deref-subst nil)))
    (mv
      idents
      (make-fundef
        :specs specs
        :declor (make-declor
                  :pointers pointers
                  :direct (make-dirdeclor-function-params
                            :declor (dirdeclor-ident new-fn-name)
                            :params (split-fn-new-params idents
                                                         params
                                                         by-value)))
        :body (make-comp-stmt :labels nil :items items)
        :info nil)))
  :guard-hints (("Goal" :in-theory (enable omap::alistp-when-mapp)))
  :prepwork
  ((define ident-param-declon-map-filter
     ((map ident-param-declon-mapp)
      (idents ident-setp))
     :returns (new-map ident-param-declon-mapp)
     (b* ((map (ident-param-declon-map-fix map))
          ((when (omap::emptyp map))
           nil)
          ((mv key val)
           (omap::head map)))
       (if (tset::in key idents)
           (omap::update key
                         val
                         (ident-param-declon-map-filter (omap::tail map) idents))
         (ident-param-declon-map-filter
           (omap::tail map)
           idents)))
     :measure (acl2-count (ident-param-declon-map-fix map))
     :verify-guards :after-returns)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-block-item-list
  ((new-fn-name identp)
   (items block-item-listp)
   (specs decl-spec-listp)
   (pointers typequal/attribspec-list-listp)
   (decls ident-param-declon-mapp)
   (by-value ident-setp)
   (voidp booleanp)
   (split-point natp))
  :short "Transform a list of block items."
  :long
  (xdoc::topstring
   (xdoc::p
     "This function will walk over a list of block items until it reaches the
      designated split point. Until then, it processes each declaration,
      associating locally introduced identifiers to parameter declarations
      compatible with their original declaration. When the split point is
      reached, @(tsee abstract-fn) is invoked to generate the new function with
      parameters derived from this parameter declaration map. The previous
      function is truncated at this point, and a statement added calling the
      newly split-out function.")
   (xdoc::p
     "The variables in @('by-value') are passed to the new function by value,
      and the others by address.")
   (xdoc::p
     "The flag @('voidp') says whether the function returns @('void'). If it
      does, the call is an expression statement, after which the function
      returns. Otherwise, the call is in a @('return') statement."))
  :returns (mv (er? maybe-msgp)
               (new-fn fundefp)
               (truncated-items block-item-listp))
  (b* ((items (block-item-list-fix items))
       ((reterr) (c$::irr-fundef) items)
       ((when (zp split-point))
        (b* (((mv idents new-fn)
              (abstract-fn new-fn-name specs pointers items decls by-value))
             (call (make-expr-funcall
                     :fun (make-expr-ident :ident new-fn-name :info nil)
                     :args (split-fn-call-args idents by-value))))
          (retok new-fn
                 (list
                   (make-block-item-stmt
                    :stmt (if voidp
                              (make-stmt-expr :expr? call :info nil)
                            (make-stmt-return :expr? call :info nil))
                    :info nil)))))
       ((when (endp items))
        (retmsg$ "Bad split point specifier"))
       (item (first items))
       (decls
        (block-item-case
          item
          :declon (omap::update* (declon-to-ident-param-declon-map item.declon)
                                 (ident-param-declon-map-fix decls))
          :otherwise decls))
       ((erp new-fn truncated-items)
        (split-fn-block-item-list new-fn-name
                                  (rest items)
                                  specs
                                  pointers
                                  decls
                                  by-value
                                  voidp
                                  (- split-point 1))))
    (retok new-fn
           (cons (first items)
                 truncated-items)))
  :measure (block-item-list-count items)
  :hints (("Goal" :in-theory (enable block-item-list-fix))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define expr-designates-var-p ((expr exprp) (uid uidp))
  :returns (yes/no booleanp)
  :short "Check whether an expression is the variable
          with a given unique identifier, possibly in parentheses."
  (expr-case
   expr
   :ident (and (c$::var-vinfop expr.info)
               (equal (c$::var-vinfo->uid expr.info) (uid-fix uid)))
   :paren (expr-designates-var-p expr.inner uid)
   :otherwise nil)
  :measure (expr-count expr)
  :hooks (:fix))

(fty::deffold-reduce takes-address-p
  :short "Definition of the predicates that check whether ASTs
          take the address of the variable with a given unique identifier."
  :types (c$::exprs/decls/stmts)
  :extra-args ((uid uidp))
  :result booleanp
  :default nil
  :combine or
  :override
  ((expr :unary (or (and (equal (unop-kind expr.op) :address)
                         (expr-designates-var-p expr.arg uid))
                    (expr-takes-address-p expr.arg uid))))
  :name abstract-syntax-takes-address-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define param-declon-by-value-p ((param param-declonp))
  :returns (yes/no booleanp)
  :short "Check whether a parameter declaration declares
          a named parameter that @(tsee split-fn) passes by value."
  :long
  (xdoc::topstring
   (xdoc::p
     "These are the parameters declared with array or function type,
      which is adjusted to a pointer type
      [C17:6.7.6.3/7] [C17:6.7.6.3/8],
      and those whose type the validator does not know,
      such as @('va_list') parameters,
      whose type may be an array type.
      We check the declared type, before adjustment,
      as recorded by the validator."))
  (b* (((param-declon param) param))
    (param-declor-case
     param.declor
     :nonabstract (b* ((info param.declor.info))
                    (and (type+uid-vinfop info)
                         (b* ((type (type+uid-vinfo->type info)))
                           (or (type-case type :array)
                               (type-case type :function)
                               (type-case type :unknown)
                               (type-case type :unknown-builtin)))))
     :otherwise nil)))

(define split-fn-by-value-params ((params param-declon-listp))
  :returns (idents ident-setp)
  :short "The parameters of the original function
          that are passed to the new function by value."
  :long
  (xdoc::topstring
   (xdoc::p
     "These are the parameters recognized by @(tsee param-declon-by-value-p).
      Their declarators do not express their adjusted types,
      or we cannot tell whether their types are adjusted,
      so the new function declares them as the original function does,
      and receives their values."))
  (b* (((when (endp params))
        nil)
       (idents (split-fn-by-value-params (rest params)))
       (param (first params))
       ((unless (param-declon-by-value-p param))
        idents))
    (tset::insert (declor->ident
                   (c$::param-declor-nonabstract->declor
                    (c$::param-declon->declor param)))
                  idents))
  :guard-hints (("Goal" :in-theory (enable param-declon-by-value-p)))
  :verify-guards :after-returns)

(define split-fn-check-by-value-params ((params param-declon-listp)
                                        (items block-item-listp))
  :returns (er? maybe-msgp)
  :short "Check that the code before the split point
          does not take the address of a parameter passed by value."
  :long
  (xdoc::topstring
   (xdoc::p
     "The block items @('items') are those that stay in the original function.
      If they took the address of a parameter passed by value
      (see @(tsee split-fn-by-value-params)),
      they could access the original parameter
      while the new function accesses its copy."))
  (b* (((when (endp params))
        nil)
       (param (first params))
       ((unless (param-declon-by-value-p param))
        (split-fn-check-by-value-params (rest params) items))
       (declor (c$::param-declon->declor param))
       ((when (block-item-list-takes-address-p
               items
               (type+uid-vinfo->uid
                (c$::param-declor-nonabstract->info declor))))
        (msg$ "The parameter ~x0 has array, function, or unknown type, ~
               so it is passed to the new function by value, ~
               but its address is taken before the split point."
             (ident->unwrap
              (declor->ident
               (c$::param-declor-nonabstract->declor declor))))))
    (split-fn-check-by-value-params (rest params) items))
  :guard-hints (("Goal" :in-theory (enable param-declon-by-value-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-fundef
  ((target-fn identp)
   (new-fn-name identp)
   (fundef fundefp)
   (split-point natp))
  :short "Transform a function definition, splitting it if matches the target
          identifier, or else leaving it untouched."
  :long
  (xdoc::topstring
   (xdoc::p
     "The function definition to split must have validation information, from
      which we find whether the function returns @('void')."))
  :returns (mv (er? maybe-msgp)
               (fundef1 fundefp)
               (fundef2 fundef-optionp))
  (b* (((reterr) (c$::irr-fundef) nil)
       ((fundef fundef) fundef)
       ((declor fundef.declor) fundef.declor)
       ((mv well-formedp fundef-name params)
        (dirdeclor-case
         fundef.declor.direct
         :function-params
         (mv t
             (c$::dirdeclor->ident fundef.declor.direct.declor)
             fundef.declor.direct.params)
         :function-names
         (mv t
             (c$::dirdeclor->ident fundef.declor.direct.declor)
             nil)
         :otherwise (mv nil nil nil)))
       ((unless (and well-formedp
                     (equal target-fn fundef-name)))
        (retok (fundef-fix fundef) nil))
       ((unless (type+uid-vinfop fundef.info))
        (retmsg$ "The definition of ~x0 has no validation information."
                 (ident->unwrap target-fn)))
       (type (type+uid-vinfo->type fundef.info))
       (voidp (and (type-case type :function)
                   (b* ((ret (c$::type-function->ret type)))
                     (type-case ret :void))))
       (by-value (split-fn-by-value-params params))
       ((erp new-fn truncated-items)
        (split-fn-block-item-list
         new-fn-name
         (comp-stmt->items fundef.body)
         fundef.specs
         fundef.declor.pointers
         (param-declon-list-to-ident-param-declon-map params)
         by-value
         voidp
         split-point))
       (er? (split-fn-check-by-value-params params truncated-items))
       ((when er?)
        (reterr er?)))
    (retok new-fn
           (make-fundef
            :extension fundef.extension
            :specs fundef.specs
            :declor fundef.declor
            :declons fundef.declons
            :body (make-comp-stmt :labels (comp-stmt->labels fundef.body)
                                  :items truncated-items)
            :info fundef.info))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-ext-declon
  ((target-fn identp)
   (new-fn-name identp)
   (extdecl ext-declonp)
   (split-point natp))
  :short "Transform an external declaration."
  :returns (mv (er? maybe-msgp)
               (target-found booleanp)
               (extdecls ext-declon-listp))
  (b* (((reterr) nil nil))
    (ext-declon-case
      extdecl
      :fundef (b* (((erp fundef1 fundef2)
                    (split-fn-fundef
                      target-fn
                      new-fn-name
                      extdecl.fundef
                      split-point)))
                (fundef-option-case
                  fundef2
                  :some (retok t (list (ext-declon-fundef fundef1)
                                       (ext-declon-fundef fundef2.val)))
                  :none (retok nil (list (ext-declon-fundef fundef1)))))
      :declon (retok nil (list (ext-declon-fix extdecl)))
      :empty (retok nil (list (ext-declon-fix extdecl)))
      :asm (retok nil (list (ext-declon-fix extdecl)))))
  ///
  (more-returns
   (extdecls true-listp :rule-classes :type-prescription)))

(define split-fn-trans-item
  ((target-fn identp)
   (new-fn-name identp)
   (item trans-itemp)
   (split-point natp))
  :short "Transform an external declaration."
  :returns (mv (er? maybe-msgp)
               (target-found booleanp)
               (items trans-item-listp))
  (b* (((reterr) nil nil))
    (trans-item-case
      item
      :declon (b* (((erp target-found extdecls)
                    (split-fn-ext-declon target-fn
                                         new-fn-name
                                         item.declon
                                         split-point)))
                (retok target-found
                       (c$::trans-item-list-declon extdecls)))
      :include (retmsg$ "#include directives not supported.")
      :define (retmsg$ "#define directives not supported.")
      :undef (retmsg$ "#undef directives not supported.")
      :cond (retmsg$ "Conditional directives not supported.")
      :line-comment (retok nil (list (trans-item-fix item)))))
  ///
  (more-returns
   (items true-listp :rule-classes :type-prescription)))

(define split-fn-trans-item-list
  ((target-fn identp)
   (new-fn-name identp)
   (items trans-item-listp)
   (split-point natp))
  :short "Transform a list of external declarations."
  :returns (mv (er? maybe-msgp)
               (new-items trans-item-listp))
  (b* (((reterr) nil)
       ((when (endp items))
        (retok nil))
       ((erp target-found items1)
        (split-fn-trans-item target-fn new-fn-name (first items) split-point))
       ((when target-found)
        (retok (append items1 (trans-item-list-fix (rest items)))))
       ((erp items2)
        (split-fn-trans-item-list target-fn new-fn-name (rest items) split-point)))
    (retok (append items1 items2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-trans-unit
  ((target-fn identp)
   (new-fn-name identp)
   (tunit trans-unitp)
   (split-point natp))
  :short "Transform a translation unit."
  :returns (mv (er? maybe-msgp)
               (new-tunit trans-unitp))
  (b* (((reterr) (irr-trans-unit))
       ((trans-unit tunit) tunit)
       ((mv er items)
        (split-fn-trans-item-list target-fn new-fn-name tunit.items split-point)))
    (mv er (make-trans-unit :items items
                           :info tunit.info))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-filepath-trans-unit-map
  ((target-fn identp)
   (new-fn-name identp)
   (map filepath-trans-unit-mapp)
   (split-point natp))
  :short "Transform a filepath."
  :returns (mv (er? maybe-msgp)
               (new-map filepath-trans-unit-mapp
                        :hyp (filepath-trans-unit-mapp map)))
  (b* (((reterr) nil)
       ((when (omap::emptyp map))
        (retok nil))
       ((mv path tunit) (omap::head map))
       ((erp new-tunit)
        (split-fn-trans-unit target-fn new-fn-name tunit split-point))
       ((erp new-map)
        (split-fn-filepath-trans-unit-map target-fn
                                         new-fn-name
                                         (omap::tail map)
                                         split-point)))
    (retok (omap::update (c$::filepath-fix path)
                         new-tunit
                         new-map)))
  :verify-guards :after-returns)

(define split-fn-trans-ensemble
  ((target-fn identp)
   (new-fn-name identp)
   (tunits trans-ensemblep)
   (split-point natp))
  :short "Transform a translation ensemble."
  :returns (mv (er? maybe-msgp)
               (new-tunits trans-ensemblep))
  (b* (((trans-ensemble tunits) tunits)
       ((mv er map)
        (split-fn-filepath-trans-unit-map target-fn
                                         new-fn-name
                                         tunits.units
                                         split-point)))
    (mv er (c$::make-trans-ensemble :units map))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-code-ensemble
  ((target-fn identp)
   (new-fn-name identp)
   (code code-ensemblep)
   (split-point natp))
  :returns (mv (er? maybe-msgp)
               (new-code code-ensemblep))
  :short "Transform a code ensemble."
  (b* (((code-ensemble code) code)
       ((reterr) (irr-code-ensemble))
       ((erp tunits) (split-fn-trans-ensemble target-fn
                                              new-fn-name
                                              code.trans-units
                                              split-point)))
    (retok (change-code-ensemble code :trans-units tunits))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::evmac-topic-input-processing split-fn)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-process-inputs
  (const-old
   const-new
   target
   new-fn
   split-point
   (wrld plist-worldp))
  :returns (mv (er? maybe-msgp)
               (code code-ensemblep)
               (const-new$ symbolp)
               (target$ identp)
               (new-fn$ identp)
               (split-point natp))
  :short "Process the inputs."
  (b* (((reterr)
        (irr-code-ensemble) nil (c$::irr-ident) (c$::irr-ident) 0)
       ((unless (symbolp const-old))
        (retmsg$ "~x0 must be a symbol." const-old))
       (code (acl2::constant-value const-old wrld))
       ((unless (code-ensemblep code))
        (retmsg$ "~x0 must be a code ensemble." const-old))
       ((unless (c$::code-ensemble-annop code))
        (retmsg$ "~x0 must be annotated with validation information."
                 const-old))
       ((unless (symbolp const-new))
        (retmsg$ "~x0 must be a symbol." const-new))
       ((unless (stringp target))
        (retmsg$ "~x0 must be a string." target))
       (target (ident target))
       ((unless (stringp new-fn))
        (retmsg$ "~x0 must be a string." new-fn))
       (new-fn (ident new-fn))
       ((unless (natp split-point))
        (retmsg$ "~x0 must be a natural number." split-point)))
    (retok code const-new target new-fn split-point)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::evmac-topic-event-generation split-fn)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-gen-everything
  ((code code-ensemblep)
   (const-new symbolp)
   (target identp)
   (new-fn identp)
   (split-point natp))
  :returns (mv (er? maybe-msgp)
               (event pseudo-event-formp))
  :short "Generate all the events."
  (b* (((reterr) '(_))
       ((erp code)
        (split-fn-code-ensemble
          target
          new-fn
          code
          split-point))
       (defconst-event
         `(defconst ,const-new
            ',code)))
    (retok defconst-event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-process-inputs-and-gen-everything
  (const-old
   const-new
   target
   new-fn
   split-point
   (wrld plist-worldp))
  :returns (mv (er? maybe-msgp)
               (event pseudo-event-formp))
  :short "Process the inputs and generate the events."
  (b* (((reterr) '(_))
       ((erp code const-new target new-fn split-point)
        (split-fn-process-inputs
          const-old const-new target new-fn split-point wrld))
       ((erp event)
        (split-fn-gen-everything code const-new target new-fn split-point)))
    (retok event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define split-fn-fn
  (const-old
   const-new
   target
   new-fn
   split-point
   (ctx ctxp)
   state)
  :returns (mv (erp booleanp :rule-classes :type-prescription)
               (event pseudo-event-formp)
               state)
  :short "Event expansion of @(tsee split-fn)."
  (b* (((mv erp event)
        (split-fn-process-inputs-and-gen-everything
          const-old const-new target new-fn split-point (w state)))
       ((when erp) (er-soft+ ctx t '(_) "~@0" erp)))
    (value event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection split-fn-macro-definition
  :short "Definition of @(tsee split-fn)."
  (defmacro split-fn
    (const-old
     const-new
     &key
     target
     new-fn
     split-point)
    `(make-event (split-fn-fn ',const-old
                              ',const-new
                              ',target
                              ',new-fn
                              ',split-point
                              'split-fn
                              state))))
