; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../syntax/abstract-syntax-trees")

(include-book "kestrel/fty/deffold-reduce" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ r0
  :parents (subsets)
  :short "The subset R0 of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "R0 is the first subset of Rust that this library gives a meaning to:
     one source file of functions, structs, and enumerations,
     over the integer types, @('bool'), and @('char'),
     with references and arrays,
     and without generics, traits, macros, the heap,
     or the standard library.
     Its static and dynamic semantics are defined
     on the abstract syntax of @(see rust$::syntax-for-tools),
     for the crates that the predicate here admits.")
   (xdoc::p
    "The predicate is syntactic.
     A crate is in R0 when it has none of the constructs
     that @(tsee outside-r0) collects.
     Its items are functions, structs (unit structs among them),
     and enumerations,
     without generic parameters or @('where') clauses;
     a function has no qualifier
     (@('const'), @('async'), @('unsafe'), @('extern')),
     no @('self') parameter, and a body,
     and its parameters are patterns with types;
     an enumeration gives no explicit discriminant.
     No item is in a block.
     The visibilities are @('pub'), @('pub(crate)'), and @('pub(self)'),
     which have no effect in one module.
     The attributes are the lint attributes
     (@('allow'), @('warn'), @('deny'), @('forbid'), @('expect'))
     and the documentation comments,
     which do not change what a program means.")
   (xdoc::p
    "A @('let') statement has an initializer and no @('else').
     The expressions are:
     literals (integers, with no suffix or the name of an integer type;
     @('true') and @('false'); characters);
     the paths @('x'), @('E::V'), @('crate::x'), and @('crate::E::V'),
     without generic arguments;
     borrows that are not raw, dereferences, and negations;
     the binary operators;
     assignments and compound assignments to places;
     groupings; arrays, with an integer literal as the length of a repeat;
     indexing; tuples and tuple indexing; struct expressions;
     calls of paths; field access; casts;
     @('break'), @('continue'), and @('return');
     blocks, @('loop'), labeled blocks, and @('match');
     and @('if') and @('while') with one condition,
     which may be a @('let').")
   (xdoc::p
    "The patterns are those of the grammar
     but macro invocations, the obsolete ranges with @('...'),
     and ranges with a path as a bound.
     The types are paths to a primitive type, a struct, or an enumeration
     (@('T') or @('crate::T')),
     tuples, references without lifetimes,
     arrays with an integer literal as the length,
     parenthesized types, @('_'),
     and @('!') as the return type of a function."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod construct-outside-r0
  :short "Fixtype of the constructs that are outside R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "A construct has the span of its node
     and a description, such as @('a method call')."))
  ((span rust$::span)
   (description string))
  :pred construct-outside-r0-p)

(fty::deflist construct-outside-r0-list
  :short "Fixtype of lists of the constructs that are outside R0."
  :elt-type construct-outside-r0
  :true-listp t
  :elementp-of-nil nil
  :pred construct-outside-r0-listp)

(define construct-outside-r0-list-append ((x construct-outside-r0-listp)
                                          (y construct-outside-r0-listp))
  :returns (z construct-outside-r0-listp)
  :short "Put two lists of constructs outside R0 together."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee append) on these lists,
     with a result that is such a list without hypotheses,
     as the fold below needs for the results that it combines."))
  (mbe :logic (append (construct-outside-r0-list-fix x)
                      (construct-outside-r0-list-fix y))
       :exec (append x y)))

(defmacro construct-outside-r0-list-append* (&rest xs)
  (cond ((endp xs) nil)
        ((endp (cdr xs)) (car xs))
        (t `(construct-outside-r0-list-append
             ,(car xs)
             (construct-outside-r0-list-append* ,@(cdr xs))))))

(define outside-r0-if ((test booleanp)
                       (span rust$::spanp)
                       (description stringp))
  :returns (constructs construct-outside-r0-listp)
  :short "A construct outside R0, if a test holds, or none."
  (and test
       (list (make-construct-outside-r0 :span span
                                        :description description))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defconst *r0-integer-suffixes*
  ;; No suffix, and the names of the integer types.
  '("" "i8" "i16" "i32" "i64" "i128" "isize"
    "u8" "u16" "u32" "u64" "u128" "usize"))

(define lit-outside-r0 ((lit rust$::litp) (span rust$::spanp))
  :returns (constructs construct-outside-r0-listp)
  :short "The literal token of a literal, if it is outside R0."
  (rust$::lit-case
   lit
   :int (outside-r0-if (not (member-equal (rust$::int-lit->suffix lit.int)
                                          *r0-integer-suffixes*))
                       span
                       "an integer literal whose suffix is not an integer type")
   :float (outside-r0-if t span "a floating-point literal")
   :char (outside-r0-if (or (rust$::char-lit->byte lit.char)
                            (not (equal (rust$::char-lit->suffix lit.char) "")))
                        span
                        "a byte literal, or a character literal with a suffix")
   :str (outside-r0-if t span "a string literal")))

(define literal-outside-r0 ((literal rust$::literalp) (span rust$::spanp))
  :returns (constructs construct-outside-r0-listp)
  :short "A literal of an expression or a pattern, if it is outside R0."
  (rust$::literal-case literal
                       :lit (lit-outside-r0 literal.lit span)
                       :bool nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define path-ident-segment-name-p ((ident rust$::path-ident-segmentp))
  :returns (yes/no booleanp)
  :short "Check if a segment of a path is an identifier."
  (rust$::path-ident-segment-case ident :identifier))

(define path-ident-segment-crate-p ((ident rust$::path-ident-segmentp))
  :returns (yes/no booleanp)
  :short "Check if a segment of a path is @('crate')."
  (rust$::path-ident-segment-case ident :crate))

(define path-idents-r0p ((idents rust$::path-ident-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a path are those of a path of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are @('x'), @('E::V'), @('crate::x'), and @('crate::E::V')."))
  (b* ((idents (rust$::path-ident-segment-list-fix idents))
       ((unless (consp idents)) nil)
       (names (if (path-ident-segment-crate-p (car idents))
                  (cdr idents)
                idents)))
    (and (consp names)
         (path-ident-segment-name-p (car names))
         (or (endp (cdr names))
             (and (path-ident-segment-name-p (cadr names))
                  (endp (cddr names)))))))

(define path-expr-segments-plain-p ((segments rust$::path-expr-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a path have
          no generic arguments and no parenthesized arguments."
  (or (endp segments)
      (and (rust$::generic-args-option-case
            (rust$::path-expr-segment->generic-args (car segments))
            :none)
           (rust$::type-path-fn-option-case
            (rust$::path-expr-segment->type-path-fn (car segments))
            :none)
           (path-expr-segments-plain-p (cdr segments)))))

(define path-expr-segment-list-idents
  ((segments rust$::path-expr-segment-listp))
  :returns (idents rust$::path-ident-segment-listp)
  :short "The identifiers, or other names, of the segments of a path."
  (if (endp segments)
      nil
    (cons (rust$::path-expr-segment->ident (car segments))
          (path-expr-segment-list-idents (cdr segments)))))

(define path-in-expression-r0p ((path rust$::path-in-expressionp))
  :returns (yes/no booleanp)
  :short "Check if a path of an expression or a pattern is a path of R0."
  (b* (((rust$::path-in-expression path) path))
    (and (not path.leading-colons)
         (path-expr-segments-plain-p path.segments)
         (path-idents-r0p (path-expr-segment-list-idents path.segments)))))

(define path-expression-r0p ((path rust$::path-expressionp))
  :returns (yes/no booleanp)
  :short "Check if a path of an expression or a pattern,
          possibly qualified, is a path of R0."
  (rust$::path-expression-case
   path
   :path-in-expression (path-in-expression-r0p path.path)
   :qualified-path-in-expression nil))

(define path-expression-span ((path rust$::path-expressionp))
  :returns (span rust$::spanp)
  :short "The span of a path of an expression or a pattern."
  (rust$::node-info->span
   (rust$::path-expression-case
    path
    :path-in-expression (rust$::path-in-expression->info path.path)
    :qualified-path-in-expression path.info)))

(define type-path-segments-plain-p ((segments rust$::type-path-segment-listp))
  :returns (yes/no booleanp)
  :short "Check if the segments of a type path have
          no generic arguments and no parenthesized arguments."
  (or (endp segments)
      (and (rust$::generic-args-option-case
            (rust$::type-path-segment->generic-args (car segments))
            :none)
           (rust$::type-path-fn-option-case
            (rust$::type-path-segment->type-path-fn (car segments))
            :none)
           (type-path-segments-plain-p (cdr segments)))))

(define type-path-segment-list-idents
  ((segments rust$::type-path-segment-listp))
  :returns (idents rust$::path-ident-segment-listp)
  :short "The identifiers, or other names, of the segments of a type path."
  (if (endp segments)
      nil
    (cons (rust$::type-path-segment->ident (car segments))
          (type-path-segment-list-idents (cdr segments)))))

(define type-path-r0p ((path rust$::type-pathp))
  :returns (yes/no booleanp)
  :short "Check if a type path is one of R0: @('T') or @('crate::T')."
  (b* (((rust$::type-path path) path)
       (idents (type-path-segment-list-idents path.segments)))
    (and (not path.leading-colons)
         (type-path-segments-plain-p path.segments)
         (consp idents)
         (b* ((names (if (path-ident-segment-crate-p (car idents))
                         (cdr idents)
                       idents)))
           (and (consp names)
                (path-ident-segment-name-p (car names))
                (endp (cdr names)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define attr-r0p ((attr rust$::attrp))
  :returns (yes/no booleanp)
  :short "Check if an attribute is a lint attribute:
          @('allow'), @('warn'), @('deny'), @('forbid'), or @('expect')."
  (b* (((rust$::attr attr) attr)
       ((rust$::simple-path path) attr.path)
       ((when attr.unsafe) nil)
       ((when path.leading-colons) nil)
       ((unless (and (consp path.segments)
                     (endp (cdr path.segments))))
        nil)
       (segment (car path.segments)))
    (and (rust$::path-ident-segment-case segment :identifier)
         (member-equal (rust$::identifier->name
                        (rust$::path-ident-segment-identifier->identifier
                         segment))
                       '("allow" "warn" "deny" "forbid" "expect"))
         t)))

(define function-qualifiers-none-p ((qualifiers rust$::function-qualifiersp))
  :returns (yes/no booleanp)
  :short "Check if the qualifiers of a function are none:
          no @('const'), @('async'), safety, @('extern'), or ABI."
  (b* (((rust$::function-qualifiers qualifiers) qualifiers))
    (and (not qualifiers.const)
         (not qualifiers.async)
         (not qualifiers.extern)
         (rust$::item-safety-option-case qualifiers.safety :none)
         (rust$::abi-option-case qualifiers.abi :none))))

(define expression-place-form-p ((expr rust$::expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression has the form of a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "A path, a field, a tuple index, an index, a dereference,
     or one of these in parentheses.
     This is the left operand of an assignment in R0:
     the other forms are those of destructuring assignments."))
  (rust$::expression-case
   expr
   :path-expression t
   :field-expression t
   :tuple-indexing-expression t
   :index-expression t
   :dereference-expression t
   :grouped-expression (expression-place-form-p expr.expression)
   :otherwise nil)
  :measure (rust$::expression-count expr))

(define expression-length-literal-p ((expr rust$::expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is an integer literal
          with no suffix or the suffix @('usize'),
          as the length of an array type or of a repeat in R0."
  (b* (((unless (rust$::expression-case expr :literal-expression)) nil)
       (literal (rust$::literal-expression->literal expr))
       ((unless (rust$::literal-case literal :lit)) nil)
       (lit (rust$::literal-lit->lit literal))
       ((unless (rust$::lit-case lit :int)) nil)
       (suffix (rust$::int-lit->suffix (rust$::lit-int->int lit))))
    (or (equal suffix "")
        (equal suffix "usize"))))

(define conditions-one-p ((conditions rust$::conditionsp))
  :returns (yes/no booleanp)
  :short "Check if the conditions of @('if') or @('while') are one:
          an expression, or one @('let')."
  (rust$::conditions-case
   conditions
   :expression t
   :let-chain (and (consp conditions.conditions)
                   (endp (cdr conditions.conditions)))))

(define item-span ((item rust$::itemp))
  :returns (span rust$::spanp)
  :short "The span of an item."
  (rust$::node-info->span
   (rust$::item-case
    item
    :module item.info
    :extern-crate item.info
    :use-declaration item.info
    :function item.info
    :type-alias item.info
    :struct-struct item.info
    :tuple-struct item.info
    :enumeration item.info
    :union item.info
    :constant-item item.info
    :static-item item.info
    :trait item.info
    :inherent-impl item.info
    :trait-impl item.info
    :extern-block item.info
    :macro-invocation-semi item.info
    :macro-rules-definition item.info)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce outside-r0
  :types (rust$::tuple-index
          rust$::visibility
          rust$::visibility-option
          rust$::abstract-syntax-fixtypes
          rust$::crate)
  :result construct-outside-r0-listp
  :default nil
  :combine construct-outside-r0-list-append
  :name outside-r0
  :parents (r0)
  :short "The constructs of a tree that are outside R0."
  :override
  ((rust$::tuple-index
    (b* ((index rust$::tuple-index)
         (lit (rust$::tuple-index->literal index)))
      (outside-r0-if (not (and (rust$::lit-case lit :int)
                               (equal (rust$::int-lit->suffix
                                       (rust$::lit-int->int lit))
                                      "")))
                     (rust$::node-info->span (rust$::tuple-index->info index))
                     "a tuple index with a suffix")))
   (rust$::visibility
    :pub-super
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::visibility-pub-super->info rust$::visibility))
                   "pub(super)"))
   (rust$::visibility
    :pub-in
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::visibility-pub-in->info rust$::visibility))
                   "pub(in ...)"))
   (rust$::attribute
    :inner-attribute
    (outside-r0-if (not (attr-r0p (rust$::inner-attribute->attr
                                   rust$::attribute)))
                   (rust$::node-info->span
                    (rust$::inner-attribute->info rust$::attribute))
                   "an attribute other than a lint attribute"))
   (rust$::attribute
    :outer-attribute
    (outside-r0-if (not (attr-r0p (rust$::outer-attribute->attr
                                   rust$::attribute)))
                   (rust$::node-info->span
                    (rust$::outer-attribute->info rust$::attribute))
                   "an attribute other than a lint attribute"))
   ;; Expressions.
   (rust$::expression
    :literal-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append
       (attribute-list-outside-r0 (rust$::literal-expression->attrs expr))
       (literal-outside-r0 (rust$::literal-expression->literal expr)
                           (rust$::node-info->span
                            (rust$::literal-expression->info expr))))))
   (rust$::expression
    :path-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append
       (outside-r0-if (not (path-expression-r0p
                            (rust$::expression-path-expression->path expr)))
                      (rust$::node-info->span
                       (rust$::expression-path-expression->info expr))
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (attribute-list-outside-r0
        (rust$::expression-path-expression->attrs expr)))))
   (rust$::expression
    :borrow-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::borrow-expression->raw expr)
                      (rust$::node-info->span
                       (rust$::borrow-expression->info expr))
                      "a raw borrow")
       (attribute-list-outside-r0 (rust$::borrow-expression->attrs expr))
       (expression-outside-r0 (rust$::borrow-expression->expression expr)))))
   (rust$::expression
    :assignment-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (expression-place-form-p
                            (rust$::assignment-expression->left expr)))
                      (rust$::node-info->span
                       (rust$::assignment-expression->info expr))
                      "a destructuring assignment")
       (attribute-list-outside-r0 (rust$::assignment-expression->attrs expr))
       (expression-outside-r0 (rust$::assignment-expression->left expr))
       (expression-outside-r0 (rust$::assignment-expression->right expr)))))
   (rust$::expression
    :compound-assignment-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (expression-place-form-p
                            (rust$::compound-assignment-expression->left
                             expr)))
                      (rust$::node-info->span
                       (rust$::compound-assignment-expression->info expr))
                      "a compound assignment to an expression that is not a place")
       (attribute-list-outside-r0
        (rust$::compound-assignment-expression->attrs expr))
       (expression-outside-r0
        (rust$::compound-assignment-expression->left expr))
       (expression-outside-r0
        (rust$::compound-assignment-expression->right expr)))))
   (rust$::expression
    :call-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (rust$::expression-case
                            (rust$::call-expression->function expr)
                            :path-expression))
                      (rust$::node-info->span
                       (rust$::call-expression->info expr))
                      "a call of an expression other than a path")
       (attribute-list-outside-r0 (rust$::call-expression->attrs expr))
       (expression-outside-r0 (rust$::call-expression->function expr))
       (expression-list-outside-r0
        (rust$::call-expression->arguments expr)))))
   (rust$::expression
    :struct-expr-struct
    (b* ((expr rust$::expression)
         (span (rust$::node-info->span (rust$::struct-expr-struct->info expr))))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (path-in-expression-r0p
                            (rust$::struct-expr-struct->path expr)))
                      span
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (outside-r0-if (and (rust$::struct-expr-struct->et-cetera expr)
                           (rust$::expression-option-case
                            (rust$::struct-expr-struct->base expr)
                            :none))
                      span
                      "a struct expression with .. and no base")
       (attribute-list-outside-r0 (rust$::struct-expr-struct->attrs expr))
       (struct-expr-field-list-outside-r0
        (rust$::struct-expr-struct->fields expr))
       (expression-option-outside-r0
        (rust$::struct-expr-struct->base expr)))))
   (rust$::expression
    :array-expression
    (b* ((expr rust$::expression)
         (elements (rust$::array-expression->elements expr)))
      (construct-outside-r0-list-append*
       (outside-r0-if (and (rust$::array-elements-option-case elements :some)
                           (b* ((elems (rust$::array-elements-option-some->val
                                        elements)))
                             (and (rust$::array-elements-case elems :repeat)
                                  (not (expression-length-literal-p
                                        (rust$::array-elements-repeat->length-operand
                                         elems))))))
                      (rust$::node-info->span
                       (rust$::array-expression->info expr))
                      "a repeat whose length is not an integer literal")
       (attribute-list-outside-r0 (rust$::array-expression->attrs expr))
       (array-elements-option-outside-r0 elements))))
   (rust$::expression
    :if-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (conditions-one-p
                            (rust$::if-expression->conditions expr)))
                      (rust$::node-info->span (rust$::if-expression->info expr))
                      "a let chain")
       (attribute-list-outside-r0 (rust$::if-expression->attrs expr))
       (conditions-outside-r0 (rust$::if-expression->conditions expr))
       (block-expression-outside-r0 (rust$::if-expression->block expr))
       (expression-option-outside-r0 (rust$::if-expression->else expr)))))
   (rust$::expression
    :predicate-loop-expression
    (b* ((expr rust$::expression))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (conditions-one-p
                            (rust$::predicate-loop-expression->conditions
                             expr)))
                      (rust$::node-info->span
                       (rust$::predicate-loop-expression->info expr))
                      "a let chain")
       (attribute-list-outside-r0
        (rust$::predicate-loop-expression->attrs expr))
       (conditions-outside-r0
        (rust$::predicate-loop-expression->conditions expr))
       (block-expression-outside-r0
        (rust$::predicate-loop-expression->block expr)))))
   (rust$::expression
    :error-propagation-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::error-propagation-expression->info
                     rust$::expression))
                   "the ? operator"))
   (rust$::expression
    :await-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::await-expression->info rust$::expression))
                   "await"))
   (rust$::expression
    :method-call-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::method-call-expression->info rust$::expression))
                   "a method call"))
   (rust$::expression
    :closure-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::closure-expression->info rust$::expression))
                   "a closure"))
   (rust$::expression
    :async-block-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::async-block-expression->info rust$::expression))
                   "an async block"))
   (rust$::expression
    :range-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-from-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-from-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-to-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-to-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-full-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-full-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-inclusive-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-inclusive-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :range-to-inclusive-expr
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::range-to-inclusive-expr->info rust$::expression))
                   "a range expression"))
   (rust$::expression
    :underscore-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::underscore-expression->info rust$::expression))
                   "an underscore expression"))
   (rust$::expression
    :macro-invocation
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::expression-macro-invocation->info
                     rust$::expression))
                   "a macro invocation"))
   (rust$::expression
    :const-block-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::const-block-expression->info rust$::expression))
                   "a const block"))
   (rust$::expression
    :unsafe-block-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::unsafe-block-expression->info rust$::expression))
                   "an unsafe block"))
   (rust$::expression
    :iterator-loop-expression
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::iterator-loop-expression->info rust$::expression))
                   "a for loop"))
   ;; Statements.
   (rust$::statement
    :item
    (b* ((item (rust$::statement-item->item rust$::statement)))
      (outside-r0-if t
                     (item-span item)
                     (if (rust$::item-case item :macro-invocation-semi)
                         "a macro invocation"
                       "an item in a block"))))
   (rust$::statement
    :let-statement
    (b* ((stmt rust$::statement)
         (span (rust$::node-info->span (rust$::let-statement->info stmt))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::expression-option-case
                       (rust$::let-statement->expression stmt)
                       :none)
                      span
                      "a let without an initializer")
       (outside-r0-if (rust$::block-expression-option-case
                       (rust$::let-statement->else stmt)
                       :some)
                      span
                      "a let with else")
       (attribute-list-outside-r0 (rust$::let-statement->attrs stmt))
       (pattern-no-top-alt-outside-r0 (rust$::let-statement->pattern stmt))
       (type-option-outside-r0 (rust$::let-statement->type stmt))
       (expression-option-outside-r0
        (rust$::let-statement->expression stmt)))))
   ;; Match arms.
   (rust$::match-arm
    (b* ((arm rust$::match-arm)
         (guard (rust$::match-arm->guard arm)))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::conditions-option-case
                       guard
                       :some (rust$::conditions-case guard.val :let-chain)
                       :none nil)
                      (rust$::node-info->span (rust$::match-arm->info arm))
                      "a let in a match guard")
       (attribute-list-outside-r0 (rust$::match-arm->attrs arm))
       (pattern-outside-r0 (rust$::match-arm->pattern arm))
       (conditions-option-outside-r0 guard)
       (expression-outside-r0 (rust$::match-arm->body arm)))))
   ;; Items.
   (rust$::item
    :function
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::function->info item)))
         (return-type (rust$::function->return-type item)))
      (construct-outside-r0-list-append*
       (outside-r0-if (not (function-qualifiers-none-p
                            (rust$::function->qualifiers item)))
                      span
                      "a function with a qualifier")
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::function->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::function->where-clause item)
                       :some)
                      span
                      "a where clause")
       (outside-r0-if (rust$::self-param-option-case
                       (rust$::function->self-param item)
                       :some)
                      span
                      "a self parameter")
       (outside-r0-if (rust$::block-expression-option-case
                       (rust$::function->body item)
                       :none)
                      span
                      "a function without a body")
       (attribute-list-outside-r0 (rust$::function->attrs item))
       (visibility-option-outside-r0 (rust$::function->vis item))
       (function-param-list-outside-r0 (rust$::function->parameters item))
       (if (and (rust$::type-option-case return-type :some)
                (rust$::type-case (rust$::type-option-some->val return-type)
                                  :never-type))
           nil
         (type-option-outside-r0 (rust$::function->return-type item)))
       (block-expression-option-outside-r0 (rust$::function->body item)))))
   (rust$::item
    :struct-struct
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::struct-struct->info item))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::struct-struct->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::struct-struct->where-clause item)
                       :some)
                      span
                      "a where clause")
       (attribute-list-outside-r0 (rust$::struct-struct->attrs item))
       (visibility-option-outside-r0 (rust$::struct-struct->vis item))
       (struct-field-list-outside-r0 (rust$::struct-struct->fields item)))))
   (rust$::item
    :tuple-struct
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::tuple-struct->info item))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::tuple-struct->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::tuple-struct->where-clause item)
                       :some)
                      span
                      "a where clause")
       (attribute-list-outside-r0 (rust$::tuple-struct->attrs item))
       (visibility-option-outside-r0 (rust$::tuple-struct->vis item))
       (tuple-field-list-outside-r0 (rust$::tuple-struct->fields item)))))
   (rust$::item
    :enumeration
    (b* ((item rust$::item)
         (span (rust$::node-info->span (rust$::enumeration->info item))))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::generic-params-option-case
                       (rust$::enumeration->generic-params item)
                       :some)
                      span
                      "generic parameters")
       (outside-r0-if (rust$::where-clause-option-case
                       (rust$::enumeration->where-clause item)
                       :some)
                      span
                      "a where clause")
       (attribute-list-outside-r0 (rust$::enumeration->attrs item))
       (visibility-option-outside-r0 (rust$::enumeration->vis item))
       (enum-item-list-outside-r0 (rust$::enumeration->items item)))))
   (rust$::item
    :module
    (outside-r0-if t (item-span rust$::item) "a module"))
   (rust$::item
    :extern-crate
    (outside-r0-if t (item-span rust$::item) "an extern crate"))
   (rust$::item
    :use-declaration
    (outside-r0-if t (item-span rust$::item) "a use declaration"))
   (rust$::item
    :type-alias
    (outside-r0-if t (item-span rust$::item) "a type alias"))
   (rust$::item
    :union
    (outside-r0-if t (item-span rust$::item) "a union"))
   (rust$::item
    :constant-item
    (outside-r0-if t (item-span rust$::item) "a constant"))
   (rust$::item
    :static-item
    (outside-r0-if t (item-span rust$::item) "a static"))
   (rust$::item
    :trait
    (outside-r0-if t (item-span rust$::item) "a trait"))
   (rust$::item
    :inherent-impl
    (outside-r0-if t (item-span rust$::item) "an implementation"))
   (rust$::item
    :trait-impl
    (outside-r0-if t (item-span rust$::item) "an implementation"))
   (rust$::item
    :extern-block
    (outside-r0-if t (item-span rust$::item) "an extern block"))
   (rust$::item
    :macro-invocation-semi
    (outside-r0-if t (item-span rust$::item) "a macro invocation"))
   (rust$::item
    :macro-rules-definition
    (outside-r0-if t (item-span rust$::item) "a macro definition"))
   (rust$::enum-item
    (b* ((variant rust$::enum-item))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::expression-option-case
                       (rust$::enum-item->discriminant variant)
                       :some)
                      (rust$::node-info->span (rust$::enum-item->info variant))
                      "an explicit discriminant")
       (attribute-list-outside-r0 (rust$::enum-item->attrs variant))
       (visibility-option-outside-r0 (rust$::enum-item->vis variant))
       (enum-item-fields-option-outside-r0
        (rust$::enum-item->fields variant)))))
   (rust$::function-param
    :function-param-pattern
    (b* ((param rust$::function-param))
      (construct-outside-r0-list-append*
       (outside-r0-if (rust$::type-option-case
                       (rust$::function-param-pattern->type param)
                       :none)
                      (rust$::node-info->span
                       (rust$::function-param-pattern->info param))
                      "a parameter without a type")
       (attribute-list-outside-r0
        (rust$::function-param-pattern->attrs param))
       (pattern-no-top-alt-outside-r0
        (rust$::function-param-pattern->pattern param))
       (type-option-outside-r0 (rust$::function-param-pattern->type param)))))
   (rust$::function-param
    :variadic
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::function-param-variadic->info
                     rust$::function-param))
                   "a variadic parameter"))
   (rust$::function-param
    :type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::function-param-type->info rust$::function-param))
                   "a parameter without a pattern"))
   ;; Patterns.
   (rust$::pattern-no-top-alt
    :literal-pattern
    (literal-outside-r0 (rust$::literal-pattern->literal
                         rust$::pattern-no-top-alt)
                        (rust$::node-info->span
                         (rust$::literal-pattern->info
                          rust$::pattern-no-top-alt))))
   (rust$::pattern-no-top-alt
    :path-pattern
    (b* ((path (rust$::path-pattern->path rust$::pattern-no-top-alt)))
      (outside-r0-if (not (path-expression-r0p path))
                     (path-expression-span path)
                     "a path other than x, E::V, crate::x, and crate::E::V")))
   (rust$::pattern-no-top-alt
    :struct-pattern
    (b* ((pat rust$::pattern-no-top-alt))
      (construct-outside-r0-list-append
       (outside-r0-if (not (path-in-expression-r0p
                            (rust$::struct-pattern->path pat)))
                      (rust$::node-info->span (rust$::struct-pattern->info pat))
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (struct-pattern-field-list-outside-r0
        (rust$::struct-pattern->fields pat)))))
   (rust$::pattern-no-top-alt
    :tuple-struct-pattern
    (b* ((pat rust$::pattern-no-top-alt))
      (construct-outside-r0-list-append
       (outside-r0-if (not (path-in-expression-r0p
                            (rust$::tuple-struct-pattern->path pat)))
                      (rust$::node-info->span
                       (rust$::tuple-struct-pattern->info pat))
                      "a path other than x, E::V, crate::x, and crate::E::V")
       (pattern-list-outside-r0 (rust$::tuple-struct-pattern->items pat)))))
   (rust$::pattern-no-top-alt
    :macro-invocation
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::macro-invocation->info
                     (rust$::pattern-no-top-alt-macro-invocation->invocation
                      rust$::pattern-no-top-alt)))
                   "a macro invocation"))
   (rust$::pattern-no-top-alt
    :obsolete-range-pattern
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::obsolete-range-pattern->info
                     rust$::pattern-no-top-alt))
                   "a range pattern with ..."))
   (rust$::range-pattern-bound
    :literal
    (literal-outside-r0 (rust$::range-pattern-bound-literal->literal
                         rust$::range-pattern-bound)
                        (rust$::node-info->span
                         (rust$::range-pattern-bound-literal->info
                          rust$::range-pattern-bound))))
   (rust$::range-pattern-bound
    :path-expression
    (outside-r0-if t
                   (path-expression-span
                    (rust$::range-pattern-bound-path-expression->path
                     rust$::range-pattern-bound))
                   "a range pattern with a path as a bound"))
   ;; Types.
   (rust$::type
    :type-path
    (b* ((path (rust$::type-type-path->path rust$::type)))
      (outside-r0-if (not (type-path-r0p path))
                     (rust$::node-info->span (rust$::type-path->info path))
                     "a type path other than T and crate::T")))
   (rust$::type
    :never-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::never-type->info rust$::type))
                   "the never type, other than as the return type of a function"))
   (rust$::type
    :reference-type
    (b* ((type rust$::type))
      (construct-outside-r0-list-append
       (outside-r0-if (rust$::lifetime-option-case
                       (rust$::reference-type->lifetime type)
                       :some)
                      (rust$::node-info->span
                       (rust$::reference-type->info type))
                      "a lifetime")
       (type-outside-r0 (rust$::reference-type->type type)))))
   (rust$::type
    :array-type
    (b* ((type rust$::type))
      (construct-outside-r0-list-append
       (outside-r0-if (not (expression-length-literal-p
                            (rust$::array-type->length type)))
                      (rust$::node-info->span (rust$::array-type->info type))
                      "an array type whose length is not an integer literal")
       (type-outside-r0 (rust$::array-type->type type)))))
   (rust$::type
    :impl-trait-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::impl-trait-type->info rust$::type))
                   "an impl trait type"))
   (rust$::type
    :trait-object-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::trait-object-type->info rust$::type))
                   "a trait object type"))
   (rust$::type
    :raw-pointer-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::raw-pointer-type->info rust$::type))
                   "a raw pointer type"))
   (rust$::type
    :slice-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::slice-type->info rust$::type))
                   "a slice type"))
   (rust$::type
    :qualified-path-in-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::qualified-path-in-type->info rust$::type))
                   "a qualified path"))
   (rust$::type
    :bare-function-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::bare-function-type->info rust$::type))
                   "a function pointer type"))
   (rust$::type
    :macro-invocation
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::macro-invocation->info
                     (rust$::type-macro-invocation->invocation rust$::type)))
                   "a macro invocation"))
   (rust$::type
    :typeof-type
    (outside-r0-if t
                   (rust$::node-info->span
                    (rust$::typeof-type->info rust$::type))
                   "typeof"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-r0p ((crate rust$::cratep))
  :returns (yes/no booleanp)
  :short "Check if a crate is in R0."
  (endp (crate-outside-r0 crate)))
