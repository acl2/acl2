; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "grammaticality")
(include-book "../versions")

(include-book "kestrel/fty/deffold-reduce" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ version-restrictions
  :parents (syntax-for-tools)
  :short "Constructs that a version of Rust, in an edition, does not allow,
          of the syntax that the parser reads."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parser reads what either supported version of Rust accepts
     (see @(see rust::versions)), in either edition:
     it does not depend on the version.
     The versions differ in a few constructs.
     So this check is made on the abstract syntax tree
     that the parser returns,
     by the functions that parse a source unit,
     which know its version and its edition
     (see @(see parser-entry-points)),
     and it rejects the constructs
     that the version, in the edition, does not allow.")
   (xdoc::p
    "rustc 1.87.0 does not allow:")
   (xdoc::ul
    (xdoc::li
     "a let chain of more than one condition
      in the conditions of @('if') and @('while'),
      as in @('if let x = y && z {}'),
      and a let chain in a guard,
      as in @('match x { _ if let y = z => {} }'),
      which are the syntax of features that are not stable
      in that version;")
    (xdoc::li
     "a let statement with @('else')
      whose expression ends with a right brace
      that rustc 1.87.0 finds
      through the parentheses of a bound,
      as in @('let x = y as dyn (F() -> m! {}) else {};')
      (see @(tsee expression-trailing-brace-p));")
    (xdoc::li
     "an impl trait type whose only bound is a lifetime,
      without a final @('+'),
      followed by a keyword or @('_'),
      as in @('fn f() -> impl 'a where T: Copy {}'):
      rustc 1.87.0 reports a missing @('+') there,
      as before an identifier
      (see @(tsee impl-lifetime-bound-okp))."))
   (xdoc::p
    "rustc 1.100.0 does not allow:")
   (xdoc::ul
    (xdoc::li
     "a let chain of more than one condition
      in the conditions of @('if') and @('while')
      in the edition 2021;")
    (xdoc::li
     "@('unsafe') or @('!') on an inherent implementation,
      as in @('unsafe impl S {}');")
    (xdoc::li
     "a suffix on a tuple index,
      as in @('x.0u32') and @('S { 0usize: x }');")
    (xdoc::li
     "a tuple index as the shorthand of a field of a struct pattern,
      as in @('S { 0 }');")
    (xdoc::li
     "an item of a where clause with @('=') or @('=='),
      as in @('where T = U');")
    (xdoc::li
     "a @('typeof') type;")
    (xdoc::li
     "a parameter @('...') without a pattern
      in a function that is not an item of an extern block,
      with a body or without one,
      as in @('fn f(...) {}') and @('trait T { fn f(...); }'),
      which rustc 1.100.0 reports with the lint
      @('varargs_without_pattern'):
      the parameters of these functions have patterns,
      and those of the items of an extern block may have none.
      The lint is deny-by-default,
      and @('#[allow(varargs_without_pattern)]') turns it off,
      but we reject the parameter,
      as we reject what the deny-by-default lints of the lexer report
      (see @(see text-direction-check));")
    (xdoc::li
     "an argument of a function trait that rustc 1.100.0 reads
      as a @('self') parameter:
      @('self'), a reference to @('self'),
      or a raw pointer to @('self'), as in @('F(&self)').
      rustc 1.100.0 reads these arguments
      as the parameters of a function,
      and a named parameter there is the syntax of a feature
      that is not stable."))
   (xdoc::p
    "The check is a fold over the tree
     (see @(see abstract-syntax-version-restrictions)),
     which returns the constructs that the version, in the edition,
     does not allow:
     the tree passes the check when there are none."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod restricted-construct
  :short "Fixtype of the constructs that a version of Rust does not allow."
  :long
  (xdoc::topstring
   (xdoc::p
    "A construct has the span of its node,
     or of the part that rustc reports,
     and a description, for the message of its error
     (see @(tsee restricted-construct-syntax-error))."))
  ((span span)
   (description string))
  :pred restricted-constructp)

(fty::deflist restricted-construct-list
  :short "Fixtype of lists of the constructs
          that a version of Rust does not allow."
  :elt-type restricted-construct
  :true-listp t
  :elementp-of-nil nil
  :pred restricted-construct-listp)

(define restricted-construct-list-append ((x restricted-construct-listp)
                                          (y restricted-construct-listp))
  :returns (z restricted-construct-listp)
  :short "Put two lists of restricted constructs together."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee append) on these lists,
     with a result that is such a list without hypotheses,
     as the fold below needs for the results that it combines."))
  (mbe :logic (append (restricted-construct-list-fix x)
                      (restricted-construct-list-fix y))
       :exec (append x y)))

(define restricted-construct-list-remove ((x restricted-construct-listp)
                                          (y restricted-construct-listp))
  :returns (z restricted-construct-listp)
  :short "The restricted constructs of a list that are not in another."
  (b* (((when (endp x)) nil)
       (construct (restricted-construct-fix (car x)))
       (rest (restricted-construct-list-remove (cdr x) y))
       ((when (member-equal construct (restricted-construct-list-fix y)))
        rest))
    (cons construct rest))
  :verify-guards :after-returns)

(define restricted-construct-if ((test booleanp)
                                 (span spanp)
                                 (description stringp))
  :returns (constructs restricted-construct-listp)
  :short "A restricted construct, if a test holds, or none."
  (and test
       (list (make-restricted-construct :span span
                                        :description description))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The checks of the constructs.

(define let-chain-first-let-span ((x let-chain-condition-listp))
  :returns (span spanp)
  :short "The span of the first @('let') of a let chain."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc reports the @('let') of a let chain
     that a version does not allow.
     A let chain has a @('let') [SC32]."))
  (cond ((endp x) (irr-span))
        ((let-chain-condition-case (car x) :let)
         (node-info->span (let-chain-condition-let->info (car x))))
        (t (let-chain-first-let-span (cdr x)))))

(define if-while-conditions-restricted ((x conditionsp)
                                        (version rust::versionp)
                                        (edition rust::editionp))
  :returns (constructs restricted-construct-listp)
  :short "The let chain of the conditions of @('if') or @('while'),
          if the version, in the edition, does not allow it."
  :long
  (xdoc::topstring
   (xdoc::p
    "A let chain of one condition, a @('let'),
     is allowed by both versions.
     A let chain of more than one condition
     is allowed by rustc 1.100.0 in the edition 2024 only."))
  (conditions-case
   x
   :expression nil
   :let-chain (restricted-construct-if
               (and (consp (cdr x.conditions))
                    (or (rust::version-case version :1.87.0)
                        (rust::edition-case edition :2021)))
               (let-chain-first-let-span x.conditions)
               "a let chain of more than one condition")))

(define guard-restricted ((x conditions-optionp)
                          (version rust::versionp))
  :returns (constructs restricted-construct-listp)
  :short "The let chain of a guard, if the version does not allow it."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc 1.100.0 allows a let chain in a guard, in both editions."))
  (conditions-option-case
   x
   :none nil
   :some (conditions-case
          x.val
          :expression nil
          :let-chain (restricted-construct-if
                      (rust::version-case version :1.87.0)
                      (let-chain-first-let-span x.val.conditions)
                      "a let in a guard"))))

(define tuple-index-restricted ((x tuple-indexp)
                                (version rust::versionp))
  :returns (constructs restricted-construct-listp)
  :short "A tuple index with a suffix, if the version does not allow it."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc 1.87.0 accepts the suffixes @('i32'), @('u32'), @('isize'),
     and @('usize'), with a warning, and rejects the others
     (see @(tsee tuple-index-suffix-okp));
     rustc 1.100.0 rejects them all."))
  (b* ((lit (tuple-index->literal x))
       (suffix (lit-case lit
                         :int (int-lit->suffix lit.int)
                         :float (float-lit->suffix lit.float)
                         :otherwise "")))
    (restricted-construct-if
     (and (rust::version-case version :1.100.0)
          (not (equal suffix "")))
     (node-info->span (tuple-index->info x))
     "a suffix on a tuple index")))

(define self-type-path-p ((x type-pathp))
  :returns (yes/no booleanp)
  :short "Check if a type path is @('self') alone."
  (b* (((type-path x) x))
    (and (not x.leading-colons)
         (consp x.segments)
         (atom (cdr x.segments))
         (b* (((type-path-segment s) (car x.segments)))
           (and (path-ident-segment-case s.ident :self-lower)
                (not s.generic-args)
                (not s.type-path-fn))))))

(define self-param-type-p ((x typep))
  :returns (yes/no booleanp)
  :short "Check if a type is what rustc 1.100.0's @('parse_self_param')
          reads as a @('self') parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('self'), a reference to @('self') with one @('&'),
     with or without a lifetime and @('mut'),
     or a raw pointer to @('self')."))
  (type-case
   x
   :type-path (self-type-path-p x.path)
   :reference-type (and (not x.and-and)
                        (type-case x.type :type-path)
                        (self-type-path-p (type-type-path->path x.type)))
   :raw-pointer-type (and (type-case x.type :type-path)
                          (self-type-path-p (type-type-path->path x.type)))
   :otherwise nil))

(define self-param-type-span ((x typep))
  :returns (span spanp)
  :short "The span of a type that @(tsee self-param-type-p) recognizes."
  (type-case x
             :type-path (node-info->span (type-path->info x.path))
             :reference-type (node-info->span x.info)
             :raw-pointer-type (node-info->span x.info)
             :otherwise (irr-span)))

(define fn-trait-inputs-restricted ((x type-listp)
                                    (version rust::versionp))
  :returns (constructs restricted-construct-listp)
  :short "The arguments of a function trait that rustc 1.100.0 reads
          as @('self') parameters, if the version is 1.100.0."
  (cond ((endp x) nil)
        (t (restricted-construct-list-append
            (restricted-construct-if
             (and (rust::version-case version :1.100.0)
                  (self-param-type-p (car x)))
             (self-param-type-span (car x))
             "a self parameter in the arguments of a function trait")
            (fn-trait-inputs-restricted (cdr x) version))))
  :verify-guards :after-returns)

(define variadic-params-restricted ((x function-param-listp)
                                    (version rust::versionp))
  :returns (constructs restricted-construct-listp)
  :short "The parameters @('...') without a pattern of a function,
          if the version is 1.100.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are allowed in a function that is an item of an extern block
     (see @(tsee extern-block-variadic-params))."))
  (cond ((endp x) nil)
        (t (b* ((param (car x)))
             (restricted-construct-list-append
              (function-param-case
               param
               :variadic (restricted-construct-if
                          (rust::version-case version :1.100.0)
                          (node-info->span param.info)
                          "a parameter ... without a pattern")
               :otherwise nil)
              (variadic-params-restricted (cdr x) version)))))
  :verify-guards :after-returns)

(define extern-block-variadic-params ((items item-listp)
                                      (version rust::versionp))
  :returns (constructs restricted-construct-listp)
  :short "The parameters @('...') without a pattern
          of the functions that are items of an extern block,
          if the version is 1.100.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fold finds them in each function
     (see @(tsee variadic-params-restricted)),
     and takes them out of what it finds in an extern block,
     where they are allowed.
     Those of a function in a block in an item of an extern block,
     as in @('extern \"C\" { static X: [u8; { fn g(...) {} 0 }]; }'),
     are not allowed: only the items of the block are foreign."))
  (cond ((endp items) nil)
        (t (b* ((item (car items)))
             (restricted-construct-list-append
              (item-case item
                         :function (variadic-params-restricted
                                    item.parameters
                                    version)
                         :otherwise nil)
              (extern-block-variadic-params (cdr items) version)))))
  :verify-guards :after-returns)

(define let-else-restricted ((expression expression-optionp)
                             (else block-expression-optionp)
                             (info node-infop)
                             (version rust::versionp))
  :returns (constructs restricted-construct-listp)
  :short "A let statement with @('else') whose expression ends
          with a right brace through the parentheses of a bound,
          if the version is 1.87.0."
  (expression-option-case
   expression
   :some (restricted-construct-if
          (and (rust::version-case version :1.87.0)
               (block-expression-option-case else :some)
               (expression-trailing-brace-p expression.val t))
          (node-info->span info)
          "a right brace before else in the parentheses of a bound")
   :none nil))

(define next-keyword-or-underscore-p ((offset natp)
                                      (tokens token+span-listp))
  :returns (yes/no booleanp)
  :short "Check if the first token that starts at an offset or after it
          is a keyword or @('_')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tokens are those of a source unit, in the order of the text."))
  (b* (((when (endp tokens)) nil)
       ((token+span token) (car tokens))
       ((when (< (span->start token.span) (lnfix offset)))
        (next-keyword-or-underscore-p offset (cdr tokens))))
    (or (token-case token.token :keyword)
        (equal token.token (token-punct "_")))))

(define impl-lifetime-restricted ((bounds type-param-boundsp)
                                  (info node-infop)
                                  (version rust::versionp)
                                  (tokens token+span-listp))
  :returns (constructs restricted-construct-listp)
  :short "An impl trait type whose only bound is a lifetime,
          followed by a keyword or @('_'), if the version is 1.87.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tokens are those of the source unit.
     The token after the type is the first one
     that starts at the end of its span or after it."))
  (b* (((type-param-bounds bounds) bounds)
       (span (node-info->span info)))
    (restricted-construct-if
     (and (rust::version-case version :1.87.0)
          (consp bounds.bounds)
          (atom (cdr bounds.bounds))
          (not bounds.final-plus)
          (type-param-bound-case (car bounds.bounds) :lifetime)
          (next-keyword-or-underscore-p (span->end span) tokens))
     span
     "a keyword or _ after impl and a lifetime")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro restricted-construct-list-append* (&rest xs)
  (cond ((endp xs) nil)
        ((endp (cdr xs)) (car xs))
        (t `(restricted-construct-list-append
             ,(car xs)
             (restricted-construct-list-append* ,@(cdr xs))))))

(fty::deffold-reduce version-restrictions
  :types (tuple-index
          abstract-syntax-fixtypes
          crate)
  :extra-args ((version rust::versionp)
               (edition rust::editionp)
               (tokens token+span-listp))
  :result restricted-construct-listp
  :default nil
  :combine restricted-construct-list-append
  :override
  ((tuple-index (tuple-index-restricted tuple-index version))
   (expression
    :if-expression
    (restricted-construct-list-append*
     (if-while-conditions-restricted (if-expression->conditions expression)
                                     version
                                     edition)
     (attribute-list-version-restrictions (if-expression->attrs expression)
                                          version edition tokens)
     (conditions-version-restrictions (if-expression->conditions expression)
                                      version edition tokens)
     (block-expression-version-restrictions (if-expression->block expression)
                                            version edition tokens)
     (expression-option-version-restrictions (if-expression->else expression)
                                             version edition tokens)))
   (expression
    :predicate-loop-expression
    (restricted-construct-list-append*
     (if-while-conditions-restricted
      (predicate-loop-expression->conditions expression)
      version
      edition)
     (attribute-list-version-restrictions
      (predicate-loop-expression->attrs expression)
      version edition tokens)
     (conditions-version-restrictions
      (predicate-loop-expression->conditions expression)
      version edition tokens)
     (block-expression-version-restrictions
      (predicate-loop-expression->block expression)
      version edition tokens)))
   (match-arm
    (restricted-construct-list-append*
     (guard-restricted (match-arm->guard match-arm) version)
     (attribute-list-version-restrictions (match-arm->attrs match-arm)
                                          version edition tokens)
     (pattern-version-restrictions (match-arm->pattern match-arm)
                                   version edition tokens)
     (conditions-option-version-restrictions (match-arm->guard match-arm)
                                             version edition tokens)
     (expression-version-restrictions (match-arm->body match-arm)
                                      version edition tokens)))
   (item
    :inherent-impl
    (restricted-construct-list-append*
     (restricted-construct-if
      (and (rust::version-case version :1.100.0)
           (or (inherent-impl->unsafe item)
               (inherent-impl->negative item)))
      (node-info->span (inherent-impl->info item))
      "unsafe or ! on an inherent implementation")
     (attribute-list-version-restrictions (inherent-impl->attrs item)
                                          version edition tokens)
     (generic-params-option-version-restrictions
      (inherent-impl->generic-params item)
      version edition tokens)
     (type-version-restrictions (inherent-impl->type item)
                                version edition tokens)
     (where-clause-option-version-restrictions
      (inherent-impl->where-clause item)
      version edition tokens)
     (attribute-list-version-restrictions (inherent-impl->inner-attrs item)
                                          version edition tokens)
     (item-list-version-restrictions (inherent-impl->items item)
                                     version edition tokens)))
   (item
    :extern-block
    (restricted-construct-list-append*
     (attribute-list-version-restrictions (extern-block->attrs item)
                                          version edition tokens)
     (attribute-list-version-restrictions (extern-block->inner-attrs item)
                                          version edition tokens)
     (restricted-construct-list-remove
      (item-list-version-restrictions (extern-block->items item)
                                      version edition tokens)
      (extern-block-variadic-params (extern-block->items item) version))))
   (item
    :function
    (restricted-construct-list-append*
     (variadic-params-restricted (function->parameters item) version)
     (attribute-list-version-restrictions (function->attrs item)
                                          version edition tokens)
     (generic-params-option-version-restrictions
      (function->generic-params item)
      version edition tokens)
     (self-param-option-version-restrictions (function->self-param item)
                                             version edition tokens)
     (function-param-list-version-restrictions (function->parameters item)
                                               version edition tokens)
     (type-option-version-restrictions (function->return-type item)
                                       version edition tokens)
     (where-clause-option-version-restrictions (function->where-clause item)
                                               version edition tokens)
     (block-expression-option-version-restrictions (function->body item)
                                                   version edition tokens)))
   (struct-pattern-field
    :tuple-index-shorthand
    (restricted-construct-list-append*
     (restricted-construct-if
      (rust::version-case version :1.100.0)
      (node-info->span
       (struct-pattern-field-tuple-index-shorthand->info struct-pattern-field))
      "a tuple index as the shorthand of a field")
     (attribute-list-version-restrictions
      (struct-pattern-field-tuple-index-shorthand->attrs struct-pattern-field)
      version edition tokens)
     (tuple-index-version-restrictions
      (struct-pattern-field-tuple-index-shorthand->index struct-pattern-field)
      version edition tokens)))
   (where-clause-item
    :type-equality-where-clause-item
    (restricted-construct-list-append*
     (restricted-construct-if
      (rust::version-case version :1.100.0)
      (node-info->span
       (type-equality-where-clause-item->info where-clause-item))
      "an equality in a where clause")
     (generic-params-option-version-restrictions
      (type-equality-where-clause-item->for-lifetimes where-clause-item)
      version edition tokens)
     (type-version-restrictions
      (type-equality-where-clause-item->left where-clause-item)
      version edition tokens)
     (type-version-restrictions
      (type-equality-where-clause-item->right where-clause-item)
      version edition tokens)))
   (type
    :typeof-type
    (restricted-construct-list-append*
     (restricted-construct-if (rust::version-case version :1.100.0)
                              (node-info->span (typeof-type->info type))
                              "a typeof type")
     (expression-version-restrictions (typeof-type->expression type)
                                      version edition tokens)))
   (type
    :impl-trait-type
    (restricted-construct-list-append*
     (impl-lifetime-restricted (impl-trait-type->bounds type)
                               (impl-trait-type->info type)
                               version
                               tokens)
     (type-param-bounds-version-restrictions (impl-trait-type->bounds type)
                                             version edition tokens)))
   (type-path-fn
    (restricted-construct-list-append*
     (fn-trait-inputs-restricted (type-path-fn->inputs type-path-fn) version)
     (type-list-version-restrictions (type-path-fn->inputs type-path-fn)
                                     version edition tokens)
     (type-option-version-restrictions (type-path-fn->output type-path-fn)
                                       version edition tokens)))
   (statement
    :let-statement
    (restricted-construct-list-append*
     (let-else-restricted (let-statement->expression statement)
                          (let-statement->else statement)
                          (let-statement->info statement)
                          version)
     (attribute-list-version-restrictions (let-statement->attrs statement)
                                          version edition tokens)
     (pattern-no-top-alt-version-restrictions (let-statement->pattern statement)
                                              version edition tokens)
     (type-option-version-restrictions (let-statement->type statement)
                                       version edition tokens)
     (expression-option-version-restrictions
      (let-statement->expression statement)
      version edition tokens)
     (block-expression-option-version-restrictions
      (let-statement->else statement)
      version edition tokens))))
  :name abstract-syntax-version-restrictions
  :parents (version-restrictions)
  :short "The constructs of a tree that a version of Rust,
          in an edition, does not allow."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is a function @('<type>-version-restrictions')
     for each fixtype of the abstract syntax
     whose values can hold such constructs
     (see @(see abstract-syntax-trees)).
     It returns them in the order of the components of each node.
     The tokens of the source unit
     give the token after an impl trait type
     (see @(tsee impl-lifetime-restricted)).")))
