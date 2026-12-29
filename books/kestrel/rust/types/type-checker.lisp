; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "typing")

(include-book "std/util/error-value-tuples" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-checker
  :parents (type-system)
  :short "The type checker for elaborated crates of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The checker computes the typings of a crate
     that the judgment of @(see typing) relates it to,
     or an error.
     It follows the rules of the judgment,
     and it is proved sound and complete for it
     (see @(see type-checker-correctness)).")
   (xdoc::p
    "An error has a keyword, a span, and a description, as in the resolver:
     @(':outside-r0') for what rustc accepts but R0 does not have,
     such as a comparison of tuples, which the standard library defines,
     a function used as a value, whose type R0 cannot express,
     a cast of an enumeration to an integer,
     or an empty array without an expected array type;
     and @(':invalid') for what rustc rejects.
     The judgment has no rule for either."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Spans and errors.

(define expression-span ((expr rust$::expressionp))
  :returns (span rust$::spanp)
  :short "The span of an expression."
  (rust$::node-info->span
   (rust$::expression-case
    expr
    :literal-expression expr.info
    :path-expression expr.info
    :borrow-expression expr.info
    :dereference-expression expr.info
    :error-propagation-expression expr.info
    :negation-expression expr.info
    :arithmetic-or-logical-expression expr.info
    :comparison-expression expr.info
    :lazy-boolean-expression expr.info
    :type-cast-expression expr.info
    :assignment-expression expr.info
    :compound-assignment-expression expr.info
    :grouped-expression expr.info
    :array-expression expr.info
    :await-expression expr.info
    :index-expression expr.info
    :tuple-expression expr.info
    :tuple-indexing-expression expr.info
    :struct-expr-struct expr.info
    :call-expression expr.info
    :method-call-expression expr.info
    :field-expression expr.info
    :closure-expression expr.info
    :async-block-expression expr.info
    :continue-expression expr.info
    :break-expression expr.info
    :range-expr expr.info
    :range-from-expr expr.info
    :range-to-expr expr.info
    :range-full-expr expr.info
    :range-inclusive-expr expr.info
    :range-to-inclusive-expr expr.info
    :return-expression expr.info
    :underscore-expression expr.info
    :macro-invocation expr.info
    :block-expression expr.info
    :const-block-expression expr.info
    :unsafe-block-expression expr.info
    :infinite-loop-expression expr.info
    :predicate-loop-expression expr.info
    :iterator-loop-expression expr.info
    :label-block-expression expr.info
    :if-expression expr.info
    :match-expression expr.info)))

(define statement-span ((stmt rust$::statementp))
  :returns (span rust$::spanp)
  :short "The span of a statement."
  (rust$::statement-case
   stmt
   :empty (rust$::node-info->span stmt.info)
   :item (rust$::irr-span)
   :let-statement (rust$::node-info->span stmt.info)
   :expression-statement (rust$::node-info->span stmt.info)))

(define type-error-info ((err fty::reserrp)
                         (span rust$::spanp)
                         (description stringp))
  :returns (info consp :rule-classes :type-prescription)
  :short "The keyword, span, and description of an error
          of @(tsee denoted-type) or @(tsee crate-signatures)."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are those that the innermost function that reports it gives:
     @(':outside-r0') for a type outside R0, such as @('f64'),
     and @(':invalid') for one that rustc rejects, such as @('_').
     An error without them gives @(':invalid')
     with the span and the description given here."))
  (b* ((frames (fty::reserr->info err))
       (frame (and (consp frames) (car (last frames))))
       (info (and (consp frame) (consp (cdr frame)) (cadr frame))))
    (if (and (true-listp info)
             (equal (len info) 3)
             (member-eq (first info) '(:invalid :outside-r0))
             (rust$::spanp (second info))
             (stringp (third info)))
        info
      (list :invalid (rust$::span-fix span) (acl2::str-fix description)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Assignments that are destructuring assignments.

(define expression-unit-path-p ((expr rust$::expressionp) (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if an expression, in parentheses or not,
          is a path to a unit struct or to a variant without fields."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc reads an assignment to such a path,
     as in @('U = U') for a unit struct @('U'),
     as a destructuring assignment, which is outside R0.
     The predicate of R0 reads it as an assignment to a place,
     since a path does not say whether it is a local.
     Resolution finds such an assignment
     (see @(tsee crate-names-beyond-r0-p)),
     so this applies only to a crate that the resolver has not resolved."))
  (rust$::expression-case
   expr
   :grouped-expression (expression-unit-path-p expr.expression env)
   :path-expression (and (equal (path-local-name expr.path) "")
                         (path-expression-value-type expr.path env)
                         t)
   :otherwise nil)
  :measure (rust$::expression-count expr))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paths that are values.

(define path-expression-function-p ((path rust$::path-expressionp)
                                    (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if a path is a function,
          a struct with positional fields,
          or a variant with positional fields."
  (b* (((unless (rust$::path-expression-case path :path-in-expression)) nil)
       (names? (path-in-expression-names
                (rust$::path-expression-path-in-expression->path path)))
       ((unless names?) nil))
    (path-names-case
     names?
     :name (b* (((unless names?.crate) nil)
                ((mv found-function &) (env-function names?.name env))
                ((mv found-struct fields) (env-struct names?.name env)))
             (or found-function
                 (and found-struct (fields-case fields :tuple))))
     :variant (b* (((unless names?.crate) nil)
                   ((mv found fields)
                    (env-variant names?.enum names?.variant env)))
                (and found (fields-case fields :tuple))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Blocks.

(define node-typing-list-snoc ((typings node-typing-listp)
                               (typing node-typingp))
  :returns (new-typings node-typing-listp)
  :short "Add a typing at the end of a list."
  (append (node-typing-list-fix typings) (list (node-typing-fix typing))))

(define block-typing-finish ((stmt-typings node-typing-listp)
                             (tail-typings node-typing-listp)
                             (expected type-optionp)
                             (label stringp)
                             (span rust$::spanp))
  :returns (mv erp (typing node-typingp))
  :short "The typing of a block,
          given the typings of its statements and of its final operand."
  (b* (((reterr) (default-node-typing))
       (parts (append stmt-typings tail-typings))
       (stmts-diverge (node-typing-list-any-diverges stmt-typings))
       (escapes (node-typing-list-escapes parts))
       (label (acl2::str-fix label))
       (labels (if (equal label "") nil (list label)))
       (captured (escape-list-captured escapes labels))
       (inputs (append captured
                       (if (consp tail-typings)
                           (list (coercion-input-value
                                  (node-typing->type (car tail-typings))))
                         (if stmts-diverge
                             nil
                           (list (coercion-input-unit))))))
       ((mv okp type) (coerce-many inputs expected))
       ((unless okp)
        (reterr (list :invalid (rust$::span-fix span)
                      "a block of another type"))))
    (retok (make-node-typing
            :type type
            :diverges (and (not (consp captured))
                           (node-typing-list-any-diverges parts))
            :escapes (escape-list-uncaptured escapes labels)
            :parts parts))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defines check-expressions
  :short "Check expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each function returns the typing
     that the judgment of @(see typing) relates its tree to,
     or an error, following the rule of the judgment.
     The judgment's conditions are checked in order,
     after the typings of the parts that they use."))
  :flag-local nil

  (define check-expression ((expr rust$::expressionp)
                            (env typing-envp)
                            (expected type-optionp))
    :returns (mv erp (typing node-typingp))
    :measure (rust$::expression-count expr)
    (b* (((reterr) (default-node-typing))
         (span (expression-span expr)))
      (rust$::expression-case
       expr
       :literal-expression
       (b* ((type? (literal-type expr.literal))
            ((unless type?)
             (reterr
              (list :invalid
                    span
                    (cond
                     ((literal-too-large-p expr.literal)
                      "an integer literal too large for every integer type")
                     ((rust$::literal-case
                       expr.literal
                       :bool nil
                       :lit (rust$::lit-case expr.literal.lit :int))
                      "an integer literal without the suffix of a type")
                     (t "a literal without a type in R0"))))))
         (retok (make-node-typing :type type?
                                  :diverges nil
                                  :escapes nil
                                  :parts nil)))
       :path-expression
       (b* ((type? (path-expression-value-type expr.path env))
            ((unless type?)
             (reterr (if (path-expression-function-p expr.path env)
                         (list :outside-r0 span "a function used as a value")
                       (list :invalid span "a path that is not a value")))))
         (retok (make-node-typing
                 :type type?
                 :diverges (type-case (type-option-some->val type?) :never)
                 :escapes nil
                 :parts nil)))
       :borrow-expression
       (b* (((when expr.raw) (reterr (list :outside-r0 span "a raw borrow")))
            (sub-expected (if expr.and-and
                              (expected-referent (expected-referent expected))
                            (expected-referent expected)))
            ((erp sub) (check-expression expr.expression env sub-expected))
            (ref-type (make-type-reference :mut expr.mut
                                           :type (node-typing->type sub)))
            (type (if expr.and-and
                      (make-type-reference :mut nil :type ref-type)
                    ref-type)))
         (retok (make-node-typing
                 :type type
                 :diverges (expression-diverges-p expr.expression nil sub)
                 :escapes (node-typing->escapes sub)
                 :parts (list sub))))
       :dereference-expression
       (b* (((erp sub) (check-expression expr.expression env nil))
            (sub-type (node-typing->type sub))
            ((unless (type-case sub-type :reference))
             (reterr (list :invalid span
                           "a dereference of a value that is not a reference")))
            (type (type-reference->type sub-type)))
         (retok (make-node-typing
                 :type type
                 :diverges (or (node-typing->diverges sub)
                               (type-case type :never))
                 :escapes (node-typing->escapes sub)
                 :parts (list sub))))
       :negation-expression
       (b* (((erp sub) (check-expression expr.expression env expected))
            (operand (node-typing->type sub))
            (type? (or (negation-type expr.operator operand)
                       (and (typing-env->beyond-r0 env)
                            (negation-library-type expr.operator operand))))
            ((unless type?)
             (reterr
              (if (negation-library-type expr.operator operand)
                  (list :outside-r0 span
                        "a negation that the standard library defines")
                (list :invalid span "a negation of an operand of this type")))))
         (retok (make-node-typing :type type?
                                  :diverges (node-typing->diverges sub)
                                  :escapes (node-typing->escapes sub)
                                  :parts (list sub))))
       :arithmetic-or-logical-expression
       (b* (((erp left) (check-expression expr.left env nil))
            ((erp right) (check-expression expr.right env nil))
            (left-type (node-typing->type left))
            (right-type (node-typing->type right))
            (type? (or (arithmetic-or-logical-type expr.operator
                                                   left-type
                                                   right-type)
                       (and (typing-env->beyond-r0 env)
                            (arithmetic-or-logical-library-type
                             expr.operator left-type right-type))))
            ((unless type?)
             (reterr
              (if (arithmetic-or-logical-library-type expr.operator
                                                      left-type
                                                      right-type)
                  (list :outside-r0 span
                        "an operation that the standard library defines")
                (list :invalid span
                      "an operation on operands of these types")))))
         (retok (make-node-typing
                 :type type?
                 :diverges (or (node-typing->diverges left)
                               (node-typing->diverges right))
                 :escapes (append (node-typing->escapes left)
                                  (node-typing->escapes right))
                 :parts (list left right))))
       :comparison-expression
       (b* (((erp left) (check-expression expr.left env nil))
            ((erp right) (check-expression expr.right env nil))
            (left-type (node-typing->type left))
            (right-type (node-typing->type right))
            ((unless (or (comparison-operands-p left-type right-type)
                         (and (typing-env->beyond-r0 env)
                              (comparable-types-p left-type right-type))))
             (reterr
              (if (comparable-types-p left-type right-type)
                  (list :outside-r0 span
                        "a comparison that the standard library defines")
                (list :invalid span
                      "a comparison of operands of these types")))))
         (retok (make-node-typing
                 :type (type-bool)
                 :diverges (or (node-typing->diverges left)
                               (node-typing->diverges right))
                 :escapes (append (node-typing->escapes left)
                                  (node-typing->escapes right))
                 :parts (list left right))))
       :lazy-boolean-expression
       (b* (((erp left) (check-expression expr.left env (type-bool)))
            ((unless (coercible-p (node-typing->type left) (type-bool)))
             (reterr (list :invalid span "a lazy operand that is not a bool")))
            ((erp right) (check-expression expr.right env (type-bool)))
            ((unless (coercible-p (node-typing->type right) (type-bool)))
             (reterr (list :invalid span "a lazy operand that is not a bool"))))
         (retok (make-node-typing
                 :type (type-bool)
                 :diverges (node-typing->diverges left)
                 :escapes (append (node-typing->escapes left)
                                  (node-typing->escapes right))
                 :parts (list left right))))
       :type-cast-expression
       (b* ((type (denoted-type expr.type
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type))
             (reterr (type-error-info type span "a cast to a type")))
            ((erp sub) (check-expression expr.expression env nil))
            (sub-type (node-typing->type sub))
            ((unless (or (cast-allowed-p sub-type type)
                         (and (typing-env->beyond-r0 env)
                              (enum-cast-library-p sub-type type env))))
             (reterr
              (if (enum-cast-library-p sub-type type env)
                  (list :outside-r0 span "a cast of an enumeration")
                (list :invalid span "a cast between these types")))))
         (retok (make-node-typing
                 :type type
                 :diverges (or (node-typing->diverges sub)
                               (type-case type :never))
                 :escapes (node-typing->escapes sub)
                 :parts (list sub))))
       :assignment-expression
       (b* (((unless (expression-place-p expr.left env))
             (reterr
              (if (expression-unit-path-p expr.left env)
                  (list :outside-r0 span "a destructuring assignment")
                (list :invalid span "an assignment to a value"))))
            ((erp left) (check-expression expr.left env nil))
            ((erp right) (check-expression expr.right env
                                           (node-typing->type left)))
            ((unless (coercible-p (node-typing->type right)
                                  (node-typing->type left)))
             (reterr (list :invalid span "an assignment of another type"))))
         (retok (make-node-typing
                 :type (type-unit)
                 :diverges (or (expression-diverges-p expr.left nil left)
                               (node-typing->diverges right))
                 :escapes (append (node-typing->escapes left)
                                  (node-typing->escapes right))
                 :parts (list left right))))
       :compound-assignment-expression
       (b* (((unless (expression-place-p expr.left env))
             (reterr (list :invalid span "a compound assignment to a value")))
            ((erp left) (check-expression expr.left env nil))
            ((erp right) (check-expression expr.right env nil))
            (left-type (node-typing->type left))
            (right-type (node-typing->type right))
            ((unless (or (arithmetic-or-logical-type expr.operator
                                                     left-type
                                                     right-type)
                         (and (typing-env->beyond-r0 env)
                              (compound-assignment-library-p expr.operator
                                                             left-type
                                                             right-type))))
             (reterr
              (if (compound-assignment-library-p expr.operator
                                                 left-type
                                                 right-type)
                  (list :outside-r0 span
                        "an operation that the standard library defines")
                (list :invalid span
                      "an operation on operands of these types")))))
         (retok (make-node-typing
                 :type (type-unit)
                 :diverges (or (node-typing->diverges left)
                               (node-typing->diverges right))
                 :escapes (append (node-typing->escapes left)
                                  (node-typing->escapes right))
                 :parts (list left right))))
       :grouped-expression
       (b* (((erp sub) (check-expression expr.expression env expected)))
         (retok (make-node-typing :type (node-typing->type sub)
                                  :diverges (node-typing->diverges sub)
                                  :escapes (node-typing->escapes sub)
                                  :parts (list sub))))
       :array-expression
       (b* ((elem-expected (expected-array-element expected)))
         (rust$::array-elements-option-case
          expr.elements
          :none
          (b* (((unless elem-expected)
                (reterr
                 (list :outside-r0 span
                       "an empty array without an expected array type"))))
            (retok (make-node-typing
                    :type (make-type-array
                           :type (type-option-some->val elem-expected)
                           :length 0)
                    :diverges nil
                    :escapes nil
                    :parts nil)))
          :some
          (b* ((elements expr.elements.val))
            (rust$::array-elements-case
             elements
             :list
             (b* (((erp parts) (check-array-element-list elements.elements
                                                         env
                                                         elem-expected
                                                         nil))
                  ((mv okp elem) (coerce-many (node-typing-list-inputs parts)
                                              elem-expected))
                  ((unless okp)
                   (reterr (list :invalid span
                                 "array elements of different types"))))
               (retok (make-node-typing
                       :type (make-type-array
                              :type elem
                              :length (len elements.elements))
                       :diverges (node-typing-list-any-diverges parts)
                       :escapes (node-typing-list-escapes parts)
                       :parts parts)))
             :repeat
             (b* ((length? (array-length-literal-value
                            elements.length-operand))
                  ((unless length?)
                   (reterr (list :invalid span
                                 "a repeat whose length is not a literal")))
                  ((when (literal-value-too-large-p length?))
                   (reterr
                    (list
                     :invalid
                     span
                     "an integer literal too large for every integer type")))
                  (array-length (array-length-of-value length?))
                  ((erp sub) (check-expression elements.repeat-operand
                                               env
                                               elem-expected))
                  ((unless (coercible-to-option-p (node-typing->type sub)
                                                  elem-expected))
                   (reterr (list :invalid span
                                 "a repeated element of another type")))
                  (elem (type-option-case elem-expected
                                          :some elem-expected.val
                                          :none (node-typing->type sub)))
                  ((unless (or (< array-length 2) (type-copy-p elem)))
                   (reterr (list :invalid span
                                 "a repeated element that is not Copy"))))
               (retok (make-node-typing
                       :type (make-type-array :type elem
                                              :length array-length)
                       :diverges (node-typing->diverges sub)
                       :escapes (node-typing->escapes sub)
                       :parts (list sub))))))))
       :index-expression
       (b* (((erp base) (check-expression expr.expression env nil))
            ((erp index) (check-expression expr.index env nil))
            (elem? (type-autoderef-array (node-typing->type base)))
            ((unless elem?)
             (reterr (list :invalid span "an index into a non-array")))
            ((unless (equal (node-typing->type index)
                            (type-integer (integer-type-usize))))
             (reterr (list :invalid span "an index that is not a usize"))))
         (retok (make-node-typing
                 :type elem?
                 :diverges (or (node-typing->diverges base)
                               (node-typing->diverges index)
                               (type-case (type-option-some->val elem?)
                                          :never))
                 :escapes (append (node-typing->escapes base)
                                  (node-typing->escapes index))
                 :parts (list base index))))
       :tuple-expression
       (b* ((expecteds (expected-tuple-elements expected expr.elements))
            ((erp parts) (check-expression-list expr.elements env expecteds))
            ((mv okp types) (tuple-element-types (node-typing-list-types parts)
                                                 expecteds))
            ((unless okp)
             (reterr (list :invalid span
                           "a tuple element of another type"))))
         (retok (make-node-typing
                 :type (make-type-tuple :elements types)
                 :diverges (node-typing-list-any-diverges parts)
                 :escapes (node-typing-list-escapes parts)
                 :parts parts)))
       :tuple-indexing-expression
       (b* (((erp base) (check-expression expr.expression env nil))
            (type? (type-autoderef-tuple-index (node-typing->type base)
                                               (tuple-index-value expr.index)
                                               env))
            ((unless type?)
             (reterr (list :invalid span "an index of no field"))))
         (retok (make-node-typing
                 :type type?
                 :diverges (or (node-typing->diverges base)
                               (type-case (type-option-some->val type?)
                                          :never))
                 :escapes (node-typing->escapes base)
                 :parts (list base))))
       :struct-expr-struct
       (b* (((mv found item-type fields)
             (path-in-expression-item expr.path env))
            ((unless found)
             (reterr (list :invalid span
                           "a struct expression of no struct or variant")))
            ((when expr.et-cetera)
             (reterr (list :invalid span
                           "a struct expression with .. and no base")))
            (keys (struct-expr-field-list-keys expr.fields))
            ((unless (no-duplicatesp-equal keys))
             (reterr (list :invalid span "a field given twice")))
            ((erp field-typings) (check-struct-expr-field-list expr.fields
                                                               env
                                                               fields))
            ((when (rust$::expression-option-case expr.base :none))
             (b* (((unless (subsetp-equal (fields-keys fields) keys))
                   (reterr (list :invalid span "a missing field"))))
               (retok (make-node-typing
                       :type item-type
                       :diverges (node-typing-list-any-diverges field-typings)
                       :escapes (node-typing-list-escapes field-typings)
                       :parts field-typings))))
            ((unless (type-case item-type :struct))
             (reterr (list :invalid span
                           "a base in an expression of a variant")))
            ((erp base) (check-expression (rust$::expression-option-some->val
                                           expr.base)
                                          env
                                          item-type))
            (base-type (node-typing->type base))
            ((unless (and (coercible-p base-type item-type)
                          (or (equal base-type item-type)
                              (type-case base-type :never))))
             (reterr (list :invalid span "a base of another type")))
            (parts (node-typing-list-snoc field-typings base)))
         (retok (make-node-typing
                 :type item-type
                 :diverges (node-typing-list-any-diverges parts)
                 :escapes (node-typing-list-escapes parts)
                 :parts parts)))
       :call-expression
       (b* (((mv found params result) (call-signature expr.function env))
            ((unless found)
             (reterr (list :invalid span "a call of no function")))
            ((erp parts) (check-expression-list expr.arguments
                                                env
                                                (type-list-options params)))
            ((unless (type-list-coercible-p (node-typing-list-types parts)
                                            params))
             (reterr (list :invalid span
                           "arguments of other types or another number"))))
         (retok (make-node-typing
                 :type result
                 :diverges (or (node-typing-list-any-diverges parts)
                               (type-case result :never))
                 :escapes (node-typing-list-escapes parts)
                 :parts parts)))
       :field-expression
       (b* (((unless (rust$::path-ident-segment-case expr.name :identifier))
             (reterr (list :invalid span "a field that is not an identifier")))
            (name (rust$::identifier->name
                   (rust$::path-ident-segment-identifier->identifier
                    expr.name)))
            ((erp base) (check-expression expr.expression env nil))
            (type? (type-autoderef-field (node-typing->type base) name env))
            ((unless type?)
             (reterr (list :invalid span "a field that the type lacks"))))
         (retok (make-node-typing
                 :type type?
                 :diverges (or (node-typing->diverges base)
                               (type-case (type-option-some->val type?)
                                          :never))
                 :escapes (node-typing->escapes base)
                 :parts (list base))))
       :continue-expression
       (b* (((mv found target)
             (breakable-list-target (label-name expr.label)
                                    (typing-env->breakables env)))
            ((unless found)
             (reterr (list :invalid span "a continue outside a loop")))
            ((when (label-kind-case (breakable->kind target) :block))
             (reterr (list :invalid span "a continue of a block"))))
         (retok (make-node-typing :type (type-never)
                                  :diverges t
                                  :escapes nil
                                  :parts nil)))
       :break-expression
       (b* ((label (label-name expr.label))
            ((mv found target)
             (breakable-list-target label (typing-env->breakables env)))
            ((unless found)
             (reterr (list :invalid span "a break outside a loop"))))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* (((when (label-kind-case (breakable->kind target) :while))
                (reterr (list :invalid span
                              "a break with a value from a while")))
               ((erp sub) (check-expression expr.expression.val
                                            env
                                            (breakable->expected target))))
            (retok (make-node-typing
                    :type (type-never)
                    :diverges t
                    :escapes (append
                              (node-typing->escapes sub)
                              (list (make-escape
                                     :label label
                                     :input (coercion-input-value
                                             (node-typing->type sub)))))
                    :parts (list sub))))
          :none
          (retok (make-node-typing
                  :type (type-never)
                  :diverges t
                  :escapes (list (make-escape :label label
                                              :input (coercion-input-unit)))
                  :parts nil))))
       :return-expression
       (b* ((return-type (typing-env->return-type env)))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* (((erp sub) (check-expression expr.expression.val
                                            env
                                            return-type))
               ((unless (coercible-p (node-typing->type sub) return-type))
                (reterr (list :invalid span
                              "a return of another type"))))
            (retok (make-node-typing :type (type-never)
                                     :diverges t
                                     :escapes (node-typing->escapes sub)
                                     :parts (list sub))))
          :none
          (b* (((unless (equal return-type (type-unit)))
                (reterr
                 (list :invalid span
                       "a return without a value that the function returns"))))
            (retok (make-node-typing :type (type-never)
                                     :diverges t
                                     :escapes nil
                                     :parts nil)))))
       :block-expression
       (b* (((erp sub) (check-block-expression expr.block env expected "")))
         (retok (make-node-typing
                 :type (node-typing->type sub)
                 :diverges (or (node-typing->diverges sub)
                               (type-case (node-typing->type sub) :never))
                 :escapes (node-typing->escapes sub)
                 :parts (list sub))))
       :infinite-loop-expression
       (b* ((label (label-name expr.label))
            (env1 (env-enter-breakable label (label-kind-loop) expected env))
            (labels (if (equal label "") (list "") (list "" label)))
            ((erp body) (check-block-expression expr.block
                                                env1
                                                (type-unit)
                                                ""))
            ((unless (or (equal (node-typing->type body) (type-unit))
                         (type-case (node-typing->type body) :never)))
             (reterr (list :invalid span "a loop body that is not ()")))
            (inputs (escape-list-captured (node-typing->escapes body) labels))
            ((mv okp type) (coerce-many inputs expected))
            ((unless okp)
             (reterr (list :invalid span "breaks of different types"))))
         (retok (make-node-typing
                 :type (if (consp inputs) type (type-never))
                 :diverges (not (consp inputs))
                 :escapes (escape-list-uncaptured (node-typing->escapes body)
                                                  labels)
                 :parts (list body))))
       :predicate-loop-expression
       (b* ((label (label-name expr.label))
            (env1 (env-enter-breakable label (label-kind-while) nil env))
            (labels (if (equal label "") (list "") (list "" label)))
            ((erp condition) (check-conditions expr.conditions env1))
            ((erp body) (check-block-expression
                         expr.block
                         (conditions-env expr.conditions condition env1)
                         (type-unit)
                         ""))
            ((unless (or (equal (node-typing->type body) (type-unit))
                         (type-case (node-typing->type body) :never)))
             (reterr (list :invalid span "a while body that is not ()")))
            (escapes (append (node-typing->escapes condition)
                             (node-typing->escapes body))))
         (retok (make-node-typing
                 :type (type-unit)
                 :diverges nil
                 :escapes (escape-list-uncaptured escapes labels)
                 :parts (list condition body))))
       :label-block-expression
       (b* ((label (rust$::lifetime->name expr.label))
            ((when (equal label ""))
             (reterr (list :invalid span "a labeled block with no label")))
            (env1 (env-enter-breakable label (label-kind-block) expected env))
            ((erp sub) (check-block-expression expr.block env1 expected label)))
         (retok (make-node-typing
                 :type (node-typing->type sub)
                 :diverges (or (node-typing->diverges sub)
                               (type-case (node-typing->type sub) :never))
                 :escapes (node-typing->escapes sub)
                 :parts (list sub))))
       :if-expression
       (b* (((erp condition) (check-conditions expr.conditions env))
            (env1 (conditions-env expr.conditions condition env))
            ((erp then) (check-block-expression expr.block env1 expected ""))
            (then-input (coercion-input-value (node-typing->type then))))
         (rust$::expression-option-case
          expr.else
          :some
          (b* (((erp else) (check-expression expr.else.val env expected))
               ((mv okp type)
                (coerce-many (list then-input
                                   (coercion-input-value
                                    (node-typing->type else)))
                             expected))
               ((unless okp)
                (reterr (list :invalid span "branches of different types"))))
            (retok (make-node-typing
                    :type type
                    :diverges (or (conditions-diverge-p expr.conditions
                                                        condition)
                                  (and (node-typing->diverges then)
                                       (node-typing->diverges else))
                                  (type-case type :never))
                    :escapes (append (node-typing->escapes condition)
                                     (node-typing->escapes then)
                                     (node-typing->escapes else))
                    :parts (list condition then else))))
          :none
          (b* (((mv okp type)
                (coerce-many (list then-input (coercion-input-unit))
                             expected))
               ((unless okp)
                (reterr (list :invalid span
                              "an if without else that is not ()"))))
            (retok (make-node-typing
                    :type type
                    :diverges (conditions-diverge-p expr.conditions condition)
                    :escapes (append (node-typing->escapes condition)
                                     (node-typing->escapes then))
                    :parts (list condition then))))))
       :match-expression
       (b* (((erp scrutinee) (check-expression expr.scrutinee env nil))
            ((erp arms) (check-match-arm-list expr.arms
                                              env
                                              (node-typing->type scrutinee)
                                              expected))
            ((mv okp type) (coerce-many (node-typing-list-inputs arms)
                                        expected))
            ((unless okp)
             (reterr (list :invalid span "match arms of different types"))))
         (retok (make-node-typing
                 :type type
                 :diverges (or (expression-diverges-p
                                expr.scrutinee
                                (match-arm-list-reads-p expr.arms)
                                scrutinee)
                               (node-typing-list-all-diverge arms)
                               (type-case type :never))
                 :escapes (append (node-typing->escapes scrutinee)
                                  (node-typing-list-escapes arms))
                 :parts (cons scrutinee arms))))
       :otherwise
       (reterr (list :outside-r0 span "an expression outside R0")))))

  (define check-expression-list ((exprs rust$::expression-listp)
                                 (env typing-envp)
                                 (expecteds type-option-listp))
    :returns (mv erp (typings node-typing-listp))
    :measure (rust$::expression-list-count exprs)
    (b* (((reterr) nil)
         ((when (endp exprs)) (retok nil))
         ((erp typing) (check-expression (car exprs)
                                         env
                                         (and (consp expecteds)
                                              (car expecteds))))
         ((erp typings) (check-expression-list (cdr exprs)
                                               env
                                               (and (consp expecteds)
                                                    (cdr expecteds)))))
      (retok (cons typing typings))))

  (define check-array-element-list ((exprs rust$::expression-listp)
                                    (env typing-envp)
                                    (expected type-optionp)
                                    (hint type-optionp))
    :returns (mv erp (typings node-typing-listp))
    :measure (rust$::expression-list-count exprs)
    (b* (((reterr) nil)
         ((when (endp exprs)) (retok nil))
         (element-expected (type-option-case expected
                                             :some expected
                                             :none hint))
         ((erp typing) (check-expression (car exprs) env element-expected))
         (type (node-typing->type typing))
         ((erp typings) (check-array-element-list
                         (cdr exprs)
                         env
                         expected
                         (type-option-case hint
                                           :some hint
                                           :none (if (type-case type :never)
                                                     nil
                                                   type)))))
      (retok (cons typing typings))))

  (define check-struct-expr-field ((field rust$::struct-expr-fieldp)
                                   (env typing-envp)
                                   (fields fieldsp))
    :returns (mv erp (typing node-typingp))
    :measure (rust$::struct-expr-field-count field)
    (b* (((reterr) (default-node-typing))
         (type? (struct-expr-field-type field fields))
         ((unless type?)
          (reterr (list :invalid (rust$::irr-span) "a field that is not one")))
         (field-type (type-option-some->val type?)))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (b* ((local? (typed-local-list-lookup
                     (rust$::identifier->name field.name)
                     (typing-env->locals env)))
            ((unless local?)
             (reterr (list :invalid (rust$::node-info->span field.info)
                           "a shorthand field of no local")))
            ((unless (coercible-p (type-option-some->val local?) field-type))
             (reterr (list :invalid (rust$::node-info->span field.info)
                           "a field of another type"))))
         (retok (make-node-typing
                 :type local?
                 :diverges (type-case (type-option-some->val local?) :never)
                 :escapes nil
                 :parts nil)))
       :identifier
       (b* (((erp typing) (check-expression field.expression env field-type))
            ((unless (coercible-p (node-typing->type typing) field-type))
             (reterr (list :invalid (rust$::node-info->span field.info)
                           "a field of another type"))))
         (retok typing))
       :tuple-index
       (b* (((erp typing) (check-expression field.expression env field-type))
            ((unless (coercible-p (node-typing->type typing) field-type))
             (reterr (list :invalid (rust$::node-info->span field.info)
                           "a field of another type"))))
         (retok typing)))))

  (define check-struct-expr-field-list
    ((fields rust$::struct-expr-field-listp)
     (env typing-envp)
     (item-fields fieldsp))
    :returns (mv erp (typings node-typing-listp))
    :measure (rust$::struct-expr-field-list-count fields)
    (b* (((reterr) nil)
         ((when (endp fields)) (retok nil))
         ((erp typing) (check-struct-expr-field (car fields) env item-fields))
         ((erp typings) (check-struct-expr-field-list (cdr fields)
                                                      env
                                                      item-fields)))
      (retok (cons typing typings))))

  (define check-match-arm ((arm rust$::match-armp)
                           (env typing-envp)
                           (scrutinee-type typep)
                           (expected type-optionp))
    :returns (mv erp (typing node-typingp))
    :measure (rust$::match-arm-count arm)
    (b* (((reterr) (default-node-typing))
         ((rust$::match-arm arm) arm)
         (span (rust$::node-info->span arm.info))
         ((unless (pattern-typing-p arm.pattern scrutinee-type env))
          (reterr (list :invalid span
                        "a pattern of a type other than the scrutinee's")))
         (env1 (env-add-locals (pattern-binding-types arm.pattern
                                                      scrutinee-type
                                                      env)
                               env)))
      (rust$::conditions-option-case
       arm.guard
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression))
             (reterr (list :outside-r0 span "a let in a match guard")))
            ((erp guard) (check-expression
                          (rust$::conditions-expression->expression
                           arm.guard.val)
                          env1
                          (type-bool)))
            ((unless (coercible-p (node-typing->type guard) (type-bool)))
             (reterr (list :invalid span "a guard that is not a bool")))
            ((erp body) (check-expression arm.body env1 expected)))
         (retok (make-node-typing
                 :type (node-typing->type body)
                 :diverges (node-typing->diverges body)
                 :escapes (append (node-typing->escapes guard)
                                  (node-typing->escapes body))
                 :parts (list guard body))))
       :none
       (b* (((erp body) (check-expression arm.body env1 expected)))
         (retok (make-node-typing
                 :type (node-typing->type body)
                 :diverges (node-typing->diverges body)
                 :escapes (node-typing->escapes body)
                 :parts (list body)))))))

  (define check-match-arm-list ((arms rust$::match-arm-listp)
                                (env typing-envp)
                                (scrutinee-type typep)
                                (expected type-optionp))
    :returns (mv erp (typings node-typing-listp))
    :measure (rust$::match-arm-list-count arms)
    (b* (((reterr) nil)
         ((when (endp arms)) (retok nil))
         ((erp typing) (check-match-arm (car arms)
                                        env
                                        scrutinee-type
                                        expected))
         ((erp typings) (check-match-arm-list (cdr arms)
                                              env
                                              scrutinee-type
                                              expected)))
      (retok (cons typing typings))))

  (define check-conditions ((conditions rust$::conditionsp)
                            (env typing-envp))
    :returns (mv erp (typing node-typingp))
    :measure (rust$::conditions-count conditions)
    (b* (((reterr) (default-node-typing)))
      (rust$::conditions-case
       conditions
       :expression
       (b* (((erp typing) (check-expression conditions.expression
                                            env
                                            (type-bool)))
            ((unless (coercible-p (node-typing->type typing) (type-bool)))
             (reterr (list :invalid
                           (expression-span conditions.expression)
                           "a condition that is not a bool"))))
         (retok typing))
       :let-chain
       (b* ((lets conditions.conditions)
            ((unless (and (consp lets)
                          (endp (cdr lets))
                          (rust$::let-chain-condition-case (car lets) :let)))
             (reterr (list :outside-r0 (rust$::irr-span) "a let chain")))
            (let-condition (car lets))
            ((erp typing) (check-expression
                           (rust$::let-chain-condition-let->scrutinee
                            let-condition)
                           env
                           nil))
            ((unless (pattern-typing-p (rust$::let-chain-condition-let->pattern
                                        let-condition)
                                       (node-typing->type typing)
                                       env))
             (reterr (list :invalid
                           (rust$::node-info->span
                            (rust$::let-chain-condition-let->info
                             let-condition))
                           "a pattern of a type other than the scrutinee's"))))
         (retok typing)))))

  (define check-block-expression ((block rust$::block-expressionp)
                                  (env typing-envp)
                                  (expected type-optionp)
                                  (label stringp))
    :returns (mv erp (typing node-typingp))
    :measure (rust$::block-expression-count block)
    (b* (((reterr) (default-node-typing))
         (span (rust$::node-info->span (rust$::block-expression->info block)))
         (stmts (block-statements block))
         (tail? (block-tail block))
         ((erp stmt-typings) (check-statement-list stmts env))
         ((when (rust$::expression-option-case tail? :none))
          (block-typing-finish stmt-typings nil expected label span))
         ((erp tail) (check-expression (rust$::expression-option-some->val
                                        tail?)
                                       (statement-list-env stmts env)
                                       expected)))
      (block-typing-finish stmt-typings (list tail) expected label span)))

  (define check-statement-list ((stmts rust$::statement-listp)
                                (env typing-envp))
    :returns (mv erp (typings node-typing-listp))
    :measure (rust$::statement-list-count stmts)
    (b* (((reterr) nil)
         ((when (endp stmts)) (retok nil))
         (stmt (car stmts))
         ((erp typing) (check-statement stmt env))
         ((erp typings) (check-statement-list
                         (cdr stmts)
                         (statement-list-env (list stmt) env))))
      (retok (cons typing typings))))

  (define check-statement ((stmt rust$::statementp) (env typing-envp))
    :returns (mv erp (typing node-typingp))
    :measure (rust$::statement-count stmt)
    (b* (((reterr) (default-node-typing))
         (span (statement-span stmt)))
      (rust$::statement-case
       stmt
       :empty (retok (make-node-typing :type (type-unit)
                                       :diverges nil
                                       :escapes nil
                                       :parts nil))
       :item (reterr (list :outside-r0 span "an item in a block"))
       :let-statement
       (b* (((unless (and (rust$::type-option-case stmt.type :some)
                          (rust$::expression-option-case stmt.expression
                                                         :some)
                          (rust$::block-expression-option-case stmt.else
                                                               :none)))
             (reterr (list :invalid span
                           "a let without a type and an initializer")))
            (type (denoted-type (rust$::type-option-some->val stmt.type)
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type))
             (reterr (type-error-info type span "a let of a type")))
            (init (rust$::expression-option-some->val stmt.expression))
            (read (pattern-no-top-alt-reads-p stmt.pattern))
            ((erp sub) (check-expression init env type))
            ((unless (expression-coercible-p init
                                             read
                                             (node-typing->type sub)
                                             type))
             (reterr (list :invalid span "an initializer of another type")))
            ((unless (pattern-no-top-alt-typing-p stmt.pattern type env))
             (reterr (list :invalid span "a pattern of another type"))))
         (retok (make-node-typing
                 :type (type-unit)
                 :diverges (expression-diverges-p init read sub)
                 :escapes (node-typing->escapes sub)
                 :parts (list sub))))
       :expression-statement
       (b* (((erp sub)
             (if stmt.semicolon
                 (check-expression stmt.expression env nil)
               (b* (((reterr) (default-node-typing))
                    ((erp sub) (check-expression stmt.expression
                                                 env
                                                 (type-unit)))
                    ((unless (or (equal (node-typing->type sub) (type-unit))
                                 (type-case (node-typing->type sub) :never)))
                     (reterr (list :invalid span
                                   "a statement that is not ()"))))
                 (retok sub)))))
         (retok (make-node-typing :type (type-unit)
                                  :diverges (node-typing->diverges sub)
                                  :escapes (node-typing->escapes sub)
                                  :parts (list sub)))))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions, items, and crates.

(define check-function ((item rust$::itemp) (env typing-envp))
  :guard (rust$::item-case item :function)
  :returns (mv erp (typing node-typingp))
  :short "Check a function, following @(tsee function-typing-p)."
  (b* (((reterr) (default-node-typing))
       (span (rust$::node-info->span (rust$::function->info item)))
       (body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some))
        (reterr (list :outside-r0 span "a function without a body")))
       (return-type (denoted-return-type (rust$::function->return-type item)
                                         (typing-env->structs env)
                                         (typing-env->enums env)))
       ((when (fty::reserrp return-type))
        (reterr (type-error-info return-type span "a return type")))
       ((mv okp env1) (function-param-list-env
                       (rust$::function->parameters item)
                       env))
       ((unless okp)
        (reterr (list :invalid span "a parameter of another type")))
       (env1 (change-typing-env env1
                                :return-type return-type
                                :breakables nil))
       ((mv found sig) (env-function
                        (rust$::identifier->name (rust$::function->name item))
                        env))
       ((unless found)
        (reterr (list :invalid span "a function without a signature")))
       ((unless (function-elision-valid-p (function-signature->parameters sig)
                                          return-type))
        (reterr (list :invalid span
                      "a returned reference without one lifetime to take")))
       ((erp typing) (check-block-expression
                      (rust$::block-expression-option-some->val body?)
                      env1
                      return-type
                      ""))
       ((unless (coercible-p (node-typing->type typing) return-type))
        (reterr (list :invalid span "a body of another type")))
       ((unless (endp (node-typing->escapes typing)))
        (reterr (list :invalid span "a break outside a loop"))))
    (retok typing)))

(define check-item ((item rust$::itemp) (env typing-envp))
  :returns (mv erp (typing node-typingp))
  :short "Check an item, following @(tsee item-typing-p)."
  (b* (((reterr) (default-node-typing)))
    (rust$::item-case
     item
     :function (check-function item env)
     :struct-struct (retok (default-node-typing))
     :tuple-struct (retok (default-node-typing))
     :enumeration (retok (default-node-typing))
     :otherwise (reterr (list :outside-r0 (item-span item)
                              "an item outside R0")))))

(define check-item-list ((items rust$::item-listp) (env typing-envp))
  :returns (mv erp (typings node-typing-listp))
  :short "Lift @(tsee check-item) to lists."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((erp typing) (check-item (car items) env))
       ((erp typings) (check-item-list (cdr items) env)))
    (retok (cons typing typings))))

(define check-crate-mode ((crate rust$::cratep) (beyond-r0 booleanp))
  :returns (mv erp (typings node-typing-listp))
  :short "Check a crate, following @(tsee crate-typing-mode-p)."
  (b* (((reterr) nil)
       (span (rust$::node-info->span (rust$::crate->info crate)))
       (sigs (crate-signatures crate))
       ((when (fty::reserrp sigs))
        (reterr (type-error-info sigs span "a signature")))
       (env (crate-env crate sigs beyond-r0))
       (names (append (typing-env->structs env) (typing-env->enums env)))
       ((unless (adts-valid-p names sigs))
        (reterr (list :invalid span
                      "fields with one name, or with references")))
       ((unless (signatures-acyclic-p names sigs))
        (reterr (list :invalid span "a type that contains itself")))
       ((erp typings) (check-item-list (rust$::crate->items crate) env))
       ((unless (or (attribute-list-library-p (rust$::crate->attrs crate))
                    (main-function-valid-p sigs)))
        (reterr (list :invalid span
                      "no main function, or one of another type"))))
    (retok typings)))

(define check-crate ((crate rust$::cratep))
  :returns (mv erp (typings node-typing-listp))
  :short "Check a crate, following @(tsee crate-typing-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This returns the typings that the judgment of typing
     relates to the crate, if there are some.
     Otherwise, if the crate has typings
     with the rules for the operations beyond R0,
     its operations are beyond R0
     (see @(tsee crate-operations-beyond-r0-p)),
     and the error is @(':outside-r0'),
     with the span and the description of the first operation beyond R0;
     if it does not, the error is that of
     the checking with those rules."))
  (b* (((mv erp typings) (check-crate-mode crate nil))
       ((unless erp) (mv nil typings))
       ((mv erp-beyond &) (check-crate-mode crate t))
       ((when erp-beyond) (mv erp-beyond nil))
       (erp (true-list-fix erp)))
    (mv (list :outside-r0 (second erp) (third erp)) nil)))
