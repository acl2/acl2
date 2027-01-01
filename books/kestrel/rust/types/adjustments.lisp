; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "elaboration")
(include-book "type-checker-correctness")

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::defprod break-target
  :short "Fixtype of the loops and labeled blocks around an expression,
          for adjustments."
  :long
  (xdoc::topstring
   (xdoc::p
    "A loop or labeled block has its label,
     or the empty string if it has none, its kind,
     the type that a value of a @('break') is checked with
     (see @(tsee expression-adjust)), if there is one,
     and the type to which these values are coerced."))
  ((label string)
   (kind label-kind)
   (hint type-option)
   (type type))
  :pred break-targetp)

(fty::deflist break-target-list
  :short "Fixtype of lists of loops and labeled blocks, for adjustments."
  :elt-type break-target
  :true-listp t
  :elementp-of-nil nil
  :pred break-target-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ adjustments
  :parents (type-system)
  :short "The adjusted crate: an elaborated crate of R0
          with its implicit dereferences written."
  :long
  (xdoc::topstring
   (xdoc::p
    "In Rust, types decide where a reference is dereferenced
     without a @('*') in the text:
     a coercion from @('&&u8') to @('&u8') dereferences once,
     and a field access and an indexing dereference their operand
     as often as its type needs.
     This changes what a program does when it runs,
     so the adjusted crate has these dereferences written.
     The dynamic semantics is defined on adjusted crates,
     and needs no types.")
   (xdoc::p
    "For example, where @('b') has type @('&u8'),
     @('let a: &u8 = &b;') becomes @('let a: &u8 = &**&b;'),
     and where @('r') has type @('&&S'),
     @('r.x') becomes @('(**r).x').
     The result is Rust:
     rustc accepts it when it accepts the elaborated crate,
     and gives it the same meaning.")
   (xdoc::p
    "A coercion that does not change the value stays implicit:
     from @('!'), whose value never exists,
     and from @('&mut T') to @('&T').
     Where rustc reborrows a mutable reference for such a coercion,
     as in @('&mut *r'), elaboration has written it
     (see @(tsee expression-reborrow)).")
   (xdoc::p
    "A crate is adjusted with its typings (see @(tsee crate-typing-p)),
     which have the type of each expression before its coercion
     and the type that it is coerced to.
     The coercions are where the judgment of typing has them.
     Where a coercion is written matters in the edition 2024,
     in which the temporaries of the tail of a block
     do not outlive the block:
     @('&**{ &&a }') reads a temporary that is gone,
     and @('{ &**&&a }') does not.
     As in rustc, the tail is coerced
     if the block is checked with the type,
     and otherwise the whole block."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Dereferences.

(define type-deref-count ((type typep) (target typep))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "How often a type is dereferenced through references
          to get to a type."
  :measure (type-count type)
  (cond ((equal (type-fix type) (type-fix target)) 0)
        ((type-case type :reference)
         (1+ (type-deref-count (type-reference->type type) target)))
        (t 0)))

(define coercion-deref-count ((from typep) (to typep))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "How many dereferences a coercion makes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A coercion from a reference to a reference
     (see @(tsee coercible-p)) that does not change the value makes none.
     Another one dereferences the value until it gets to the place
     that the result refers to, and borrows that place:
     from @('&&u8') to @('&u8') it dereferences twice."))
  (if (and (type-case from :reference)
           (type-case to :reference))
      (b* ((count (type-deref-count (type-reference->type from)
                                    (type-reference->type to))))
        (if (equal count 0) 0 (1+ count)))
    0))

(define type-reference-depth ((type typep))
  :returns (depth natp :rule-classes (:rewrite :type-prescription))
  :short "How often a type can be dereferenced through references."
  :measure (type-count type)
  (type-case type
             :reference (1+ (type-reference-depth type.type))
             :otherwise 0))

(define expression-group ((expr rust$::expressionp))
  :returns (new-expr rust$::expressionp)
  :short "Put an expression in parentheses."
  (rust$::make-grouped-expression :info (rust$::irr-node-info)
                                  :attrs nil
                                  :expression expr))

(define expression-deref ((count natp) (expr rust$::expressionp))
  :returns (new-expr rust$::expressionp)
  :short "Write some dereferences before an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cast is put in parentheses,
     since @('*') binds more tightly than @('as').
     No other expression of a reference type in R0 needs them."))
  (expression-deref-loop count
                         (if (rust$::expression-case expr
                                                     :type-cast-expression)
                             (expression-group expr)
                           expr))
  :prepwork
  ((define expression-deref-loop ((count natp) (expr rust$::expressionp))
     :returns (new-expr rust$::expressionp)
     (if (zp count)
         (rust$::expression-fix expr)
       (rust$::make-dereference-expression
        :info (rust$::irr-node-info)
        :attrs nil
        :expression (expression-deref-loop (1- count) expr)))
     :verify-guards :after-returns
     :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))))

(define expression-coerce ((expr rust$::expressionp) (from typep) (to typep))
  :returns (new-expr rust$::expressionp)
  :short "Write the dereferences of a coercion of an expression."
  (b* ((count (coercion-deref-count from to)))
    (if (equal count 0)
        (rust$::expression-fix expr)
      (rust$::make-borrow-expression
       :info (rust$::irr-node-info)
       :attrs nil
       :and-and nil
       :raw nil
       :mut (and (type-case to :reference)
                 (type-reference->mut to))
       :expression (expression-deref count expr)))))

(define expression-autoderef ((expr rust$::expressionp) (type typep))
  :returns (new-expr rust$::expressionp)
  :short "Write the dereferences of an expression
          whose field or element is accessed."
  (b* ((depth (type-reference-depth type)))
    (if (equal depth 0)
        (rust$::expression-fix expr)
      (expression-group (expression-deref depth expr)))))

(define expression-as-block ((expr rust$::expressionp))
  :returns (block rust$::block-expressionp)
  :short "The block whose only content is an expression."
  (rust$::make-block-expression :info (rust$::irr-node-info)
                                :inner-attrs nil
                                :statements nil
                                :final-operand (rust$::expression-fix expr)))

(define block-as-expression ((block rust$::block-expressionp))
  :returns (expr rust$::expressionp)
  :short "A block as an expression."
  (rust$::make-expression-block-expression :info (rust$::irr-node-info)
                                           :attrs nil
                                           :block block))

(define block-coerce ((block rust$::block-expressionp)
                      (from typep)
                      (to typep))
  :returns (new-block rust$::block-expressionp)
  :short "Write the dereferences of a coercion of a block
          that must remain a block, such as a branch of an @('if')."
  (if (equal (coercion-deref-count from to) 0)
      (rust$::block-expression-fix block)
    (expression-as-block
     (expression-coerce (block-as-expression block) from to))))

(define else-coerce ((expr rust$::expressionp) (from typep) (to typep))
  :returns (new-expr rust$::expressionp)
  :short "Write the dereferences of a coercion of what follows @('else'),
          which must be a block or an @('if')."
  (if (equal (coercion-deref-count from to) 0)
      (rust$::expression-fix expr)
    (block-as-expression
     (expression-as-block
      (expression-coerce expr from to)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Hints.

(define type-with-hint ((type typep) (hint type-optionp))
  :returns (new-type typep)
  :short "The type of a construct whose branches are coerced to a hint,
          if there is one, given its type without the hint."
  (b* ((hint (type-option-fix hint)))
    (if (and hint
             (not (type-case type :never))
             (coercible-p type hint))
        hint
      (type-fix type))))

(define coercion-input-list-hint ((inputs coercion-input-listp))
  :returns (hint type-optionp)
  :short "The type of the first of some values that is not @('!'),
          if there is one."
  (b* (((when (endp inputs)) nil)
       (input (car inputs))
       ((unless (coercion-input-case input :value))
        (coercion-input-list-hint (cdr inputs)))
       (type (coercion-input-value->type input)))
    (if (type-case type :never)
        (coercion-input-list-hint (cdr inputs))
      type)))

(define expression-adjusted-type ((expr rust$::expressionp)
                                  (typing node-typingp)
                                  (hint type-optionp))
  :returns (type typep)
  :short "The type of an expression that is adjusted with a hint,
          before its coercion."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without a hint, it is the type of its typing.
     A hint gives its type to a construct with blocks or arms,
     and passes through parentheses and borrows."))
  :measure (rust$::expression-count expr)
  (b* ((type (node-typing->type typing))
       (hint (type-option-fix hint))
       ((unless hint) type)
       (sub (part-0 (node-typing->parts typing))))
    (rust$::expression-case
     expr
     :borrow-expression
     (b* ((sub-hint (if expr.and-and
                        (expected-referent (expected-referent hint))
                      (expected-referent hint)))
          (ref-type (make-type-reference
                     :mut expr.mut
                     :type (expression-adjusted-type expr.expression
                                                     sub
                                                     sub-hint))))
       (if expr.and-and
           (make-type-reference :mut nil :type ref-type)
         ref-type))
     :grouped-expression (expression-adjusted-type expr.expression sub hint)
     :block-expression (type-with-hint type hint)
     :infinite-loop-expression (type-with-hint type hint)
     :label-block-expression (type-with-hint type hint)
     :if-expression (type-with-hint type hint)
     :match-expression (type-with-hint type hint)
     :otherwise type))
  :verify-guards :after-returns)

(define usable-hint ((type typep) (hint type-optionp) (to typep))
  :returns (new-hint type-optionp)
  :short "A hint for a tree that has a type when it is adjusted with the hint,
          or none if that type does not coerce to the type
          that the tree is coerced to."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where rustc accepts a crate, each hint is usable.
     The judgment of typing checks the value of a @('break') without a hint,
     and so accepts some crates that rustc rejects, such as one with")
   (xdoc::codeblock
    "loop { if c { break &&&a; } break & &mut { &&&a }; }")
   (xdoc::p
    "where @('a') has type @('u8').
     The loop has type @('&&&u8'), and the second value,
     of type @('&&mut &&&u8'), coerces to it.
     With the hint, its block would be coerced to @('&u8'),
     and the value would have type @('&&mut &u8'),
     which does not coerce to the type of the loop.
     So it is adjusted without the hint."))
  (and (coercible-p type to)
       (type-option-fix hint)))

(define expression-usable-hint ((expr rust$::expressionp)
                                (typing node-typingp)
                                (hint type-optionp)
                                (to typep))
  :returns (new-hint type-optionp)
  :short "The hint with which an expression is adjusted
          that is then coerced to a type (see @(tsee usable-hint))."
  (usable-hint (expression-adjusted-type expr typing hint) hint to))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Targets of breaks.

(define break-target-list-lookup ((label stringp)
                                  (targets break-target-listp))
  :returns (mv (found booleanp) (target break-targetp))
  :short "The loop or labeled block that a @('break') leaves:
          the innermost with its label, if it has one,
          or else the innermost loop."
  :measure (acl2-count targets)
  (b* (((when (endp targets))
        (mv nil (make-break-target :label ""
                                   :kind (label-kind-loop)
                                   :hint nil
                                   :type (type-never))))
       (target (car targets))
       (name (acl2::str-fix label))
       ((when (if (equal name "")
                  (not (label-kind-case (break-target->kind target) :block))
                (equal (break-target->label target) name)))
        (mv t (break-target-fix target))))
    (break-target-list-lookup label (cdr targets))))

(define break-target-list-enter ((label stringp)
                                 (kind label-kindp)
                                 (body node-typingp)
                                 (hint type-optionp)
                                 (type typep)
                                 (targets break-target-listp))
  :returns (new-targets break-target-listp)
  :short "Enter a loop or a labeled block."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('body') is the typing of its block.
     The values of its @('break')s are checked with the hint of the construct,
     if it has one, or else with the type of the first of them
     that is not of type @('!')."))
  (b* ((label (acl2::str-fix label))
       (labels (cond ((label-kind-case kind :block) (list label))
                     ((equal label "") (list ""))
                     (t (list "" label))))
       (inputs (escape-list-captured (node-typing->escapes body) labels))
       (hint (type-option-fix hint)))
    (cons (make-break-target :label label
                             :kind kind
                             :hint (or hint (coercion-input-list-hint inputs))
                             :type type)
          (break-target-list-fix targets))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Adjustments.

(define type-copies ((items true-listp) (type typep))
  :returns (types type-listp)
  :short "As many copies of a type as the items of a list."
  (if (endp items)
      nil
    (cons (type-fix type)
          (type-copies (cdr items) type))))

(defines expression-adjust
  :short "The adjustment of expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each tree is adjusted with its typing,
     the loops and labeled blocks around it, and the environment,
     whose return type is that of the function.
     The result of adjusting an expression has the type of its typing:
     its parts are coerced, and the expression itself is coerced
     by the construct that it is a part of.")
   (xdoc::p
    "An expression may be adjusted with a type as a hint.
     In a loop or labeled block without an expected type,
     rustc checks the value of a @('break') with the type
     of the first such value as the expected type,
     and so coerces within the blocks of the value.
     The judgment of typing checks the value without an expected type
     (see @(tsee expression-typing-p)),
     so its typing does not say this, and the hint does.
     With a hint, the result has the type
     that @(tsee expression-adjusted-type) gives.
     The parts of a construct that give its value,
     such as the branches of an @('if'), get its hint
     if they are then coerced to its type (see @(tsee usable-hint))."))
  :flag-local nil
  :ruler-extenders :all

  (define expression-adjust ((expr rust$::expressionp)
                             (typing node-typingp)
                             (hint type-optionp)
                             (targets break-target-listp)
                             (env typing-envp))
    :returns (new-expr rust$::expressionp)
    :measure (rust$::expression-count expr)
    (b* ((type (node-typing->type typing))
         (parts (node-typing->parts typing))
         (p0 (part-0 parts))
         (p1 (part-1 parts))
         (hint (type-option-fix hint))
         (new-type (type-with-hint type hint)))
      (rust$::expression-case
       expr
       :borrow-expression
       (rust$::change-borrow-expression
        expr
        :expression (expression-adjust
                     expr.expression
                     p0
                     (if expr.and-and
                         (expected-referent (expected-referent hint))
                       (expected-referent hint))
                     targets
                     env))
       :dereference-expression
       (rust$::change-dereference-expression
        expr
        :expression (expression-adjust expr.expression p0 nil targets env))
       :negation-expression
       (rust$::change-negation-expression
        expr
        :expression (expression-adjust expr.expression p0 nil targets env))
       :arithmetic-or-logical-expression
       (rust$::change-arithmetic-or-logical-expression
        expr
        :left (expression-adjust expr.left p0 nil targets env)
        :right (expression-adjust expr.right p1 nil targets env))
       :comparison-expression
       (rust$::change-comparison-expression
        expr
        :left (expression-adjust expr.left p0 nil targets env)
        :right (expression-adjust expr.right p1 nil targets env))
       :lazy-boolean-expression
       (rust$::change-lazy-boolean-expression
        expr
        :left (expression-adjust expr.left p0 nil targets env)
        :right (expression-adjust expr.right p1 nil targets env))
       :type-cast-expression
       (rust$::change-type-cast-expression
        expr
        :expression (expression-coerce
                     (expression-adjust expr.expression p0 nil targets env)
                     (node-typing->type p0)
                     type))
       :assignment-expression
       (rust$::change-assignment-expression
        expr
        :left (expression-adjust expr.left p0 nil targets env)
        :right (expression-coerce
                (expression-adjust expr.right p1 nil targets env)
                (node-typing->type p1)
                (node-typing->type p0)))
       :compound-assignment-expression
       (rust$::change-compound-assignment-expression
        expr
        :left (expression-adjust expr.left p0 nil targets env)
        :right (expression-adjust expr.right p1 nil targets env))
       :grouped-expression
       (rust$::change-grouped-expression
        expr
        :expression (expression-adjust expr.expression p0 hint targets env))
       :array-expression
       (b* ((elem (type-case type :array type.type :otherwise type)))
         (rust$::array-elements-option-case
          expr.elements
          :none (rust$::expression-fix expr)
          :some
          (b* ((elements expr.elements.val))
            (rust$::change-array-expression
             expr
             :elements
             (rust$::array-elements-case
              elements
              :list (rust$::change-array-elements-list
                     elements
                     :elements (expression-list-adjust
                                elements.elements
                                parts
                                (type-copies elements.elements elem)
                                targets
                                env))
              :repeat (rust$::change-array-elements-repeat
                       elements
                       :repeat-operand (expression-coerce
                                        (expression-adjust
                                         elements.repeat-operand
                                         p0
                                         nil
                                         targets
                                         env)
                                        (node-typing->type p0)
                                        elem)))))))
       :index-expression
       (rust$::change-index-expression
        expr
        :expression (expression-autoderef
                     (expression-adjust expr.expression p0 nil targets env)
                     (node-typing->type p0))
        :index (expression-adjust expr.index p1 nil targets env))
       :tuple-expression
       (rust$::change-tuple-expression
        expr
        :elements (expression-list-adjust
                   expr.elements
                   parts
                   (type-case type :tuple type.elements :otherwise nil)
                   targets
                   env))
       :tuple-indexing-expression
       (rust$::change-tuple-indexing-expression
        expr
        :expression (expression-autoderef
                     (expression-adjust expr.expression p0 nil targets env)
                     (node-typing->type p0)))
       :struct-expr-struct
       (b* (((mv & & item-fields) (path-in-expression-item expr.path env)))
         (rust$::change-struct-expr-struct
          expr
          :fields (struct-expr-field-list-adjust
                   expr.fields
                   (node-typing-list-prefix expr.fields parts)
                   item-fields
                   targets
                   env)
          :base (rust$::expression-option-case
                 expr.base
                 :some (expression-adjust expr.base.val
                                          (part-0 (node-typing-list-suffix
                                                   expr.fields parts))
                                          nil
                                          targets
                                          env)
                 :none nil)))
       :call-expression
       (b* (((mv & params &) (call-signature expr.function env)))
         (rust$::change-call-expression
          expr
          :arguments (expression-list-adjust expr.arguments
                                             parts
                                             params
                                             targets
                                             env)))
       :field-expression
       (rust$::change-field-expression
        expr
        :expression (expression-autoderef
                     (expression-adjust expr.expression p0 nil targets env)
                     (node-typing->type p0)))
       :break-expression
       (b* (((mv & target)
             (break-target-list-lookup (label-name expr.label) targets))
            (to (break-target->type target)))
         (rust$::change-break-expression
          expr
          :expression (rust$::expression-option-case
                       expr.expression
                       :some
                       (b* ((hint (expression-usable-hint
                                   expr.expression.val
                                   p0
                                   (break-target->hint target)
                                   to)))
                         (expression-coerce
                          (expression-adjust expr.expression.val
                                             p0
                                             hint
                                             targets
                                             env)
                          (expression-adjusted-type expr.expression.val
                                                    p0
                                                    hint)
                          to))
                       :none nil)))
       :return-expression
       (rust$::change-return-expression
        expr
        :expression (rust$::expression-option-case
                     expr.expression
                     :some (expression-coerce
                            (expression-adjust expr.expression.val
                                               p0
                                               nil
                                               targets
                                               env)
                            (node-typing->type p0)
                            (typing-env->return-type env))
                     :none nil))
       :block-expression
       (rust$::change-expression-block-expression
        expr
        :block (block-adjust expr.block p0 hint targets env))
       :infinite-loop-expression
       (rust$::change-infinite-loop-expression
        expr
        :block (block-adjust expr.block
                             p0
                             nil
                             (break-target-list-enter (label-name expr.label)
                                                      (label-kind-loop)
                                                      p0
                                                      hint
                                                      new-type
                                                      targets)
                             env))
       :predicate-loop-expression
       (b* ((targets (break-target-list-enter (label-name expr.label)
                                              (label-kind-while)
                                              p1
                                              nil
                                              type
                                              targets)))
         (rust$::change-predicate-loop-expression
          expr
          :conditions (conditions-adjust expr.conditions p0 targets env)
          :block (block-adjust expr.block p1 nil targets env)))
       :label-block-expression
       (rust$::change-label-block-expression
        expr
        :block (block-adjust expr.block
                             p0
                             hint
                             (break-target-list-enter
                              (rust$::lifetime->name expr.label)
                              (label-kind-block)
                              ; The block's own typing has not its breaks,
                              ; which the typings of its parts have.
                              (change-node-typing
                               p0
                               :escapes (node-typing-list-escapes
                                         (node-typing->parts p0)))
                              hint
                              new-type
                              targets)
                             env))
       :if-expression
       (b* ((p2 (part-0 (cddr parts)))
            (type1 (node-typing->type p1))
            (hint1 (usable-hint (type-with-hint type1 hint) hint new-type)))
         (rust$::change-if-expression
          expr
          :conditions (conditions-adjust expr.conditions p0 targets env)
          :block (block-coerce
                  (block-adjust expr.block p1 hint1 targets env)
                  (type-with-hint type1 hint1)
                  new-type)
          :else (rust$::expression-option-case
                 expr.else
                 :some
                 (b* ((hint2 (expression-usable-hint expr.else.val
                                                     p2
                                                     hint
                                                     new-type)))
                   (else-coerce
                    (expression-adjust expr.else.val p2 hint2 targets env)
                    (expression-adjusted-type expr.else.val p2 hint2)
                    new-type))
                 :none nil)))
       :match-expression
       (rust$::change-match-expression
        expr
        :scrutinee (expression-adjust expr.scrutinee p0 nil targets env)
        :arms (match-arm-list-adjust expr.arms
                                     (cdr parts)
                                     hint
                                     new-type
                                     targets
                                     env))
       :otherwise (rust$::expression-fix expr))))

  (define expression-list-adjust ((exprs rust$::expression-listp)
                                  (typings node-typing-listp)
                                  (types type-listp)
                                  (targets break-target-listp)
                                  (env typing-envp))
    :returns (new-exprs rust$::expression-listp)
    :measure (rust$::expression-list-count exprs)
    :short "Adjust some expressions, and coerce each to a type."
    (b* (((when (endp exprs)) nil)
         (typing (part-0 typings))
         (from (node-typing->type typing)))
      (cons (expression-coerce
             (expression-adjust (car exprs) typing nil targets env)
             from
             (if (consp types) (car types) from))
            (expression-list-adjust (cdr exprs)
                                    (and (consp typings) (cdr typings))
                                    (and (consp types) (cdr types))
                                    targets
                                    env))))

  (define struct-expr-field-adjust ((field rust$::struct-expr-fieldp)
                                    (typing node-typingp)
                                    (item-fields fieldsp)
                                    (targets break-target-listp)
                                    (env typing-envp))
    :returns (new-field rust$::struct-expr-fieldp)
    :measure (rust$::struct-expr-field-count field)
    :short "Adjust a field of a struct expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "Where the field @('x') is written as the shorthand @('x')
       and the local is coerced, the field is written in full,
       as in @('x: &**x')."))
    (b* ((from (node-typing->type typing))
         (type? (struct-expr-field-type field item-fields))
         (to (type-option-case type? :some type?.val :none from)))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (if (equal (coercion-deref-count from to) 0)
           (rust$::struct-expr-field-fix field)
         (rust$::make-struct-expr-field-identifier
          :info field.info
          :attrs field.attrs
          :name field.name
          :expression (expression-coerce (local-path-expression field.name)
                                         from
                                         to)))
       :identifier
       (rust$::change-struct-expr-field-identifier
        field
        :expression (expression-coerce
                     (expression-adjust field.expression typing nil targets env)
                     from
                     to))
       :tuple-index
       (rust$::change-struct-expr-field-tuple-index
        field
        :expression (expression-coerce
                     (expression-adjust field.expression typing nil targets env)
                     from
                     to)))))

  (define struct-expr-field-list-adjust
    ((fields rust$::struct-expr-field-listp)
     (typings node-typing-listp)
     (item-fields fieldsp)
     (targets break-target-listp)
     (env typing-envp))
    :returns (new-fields rust$::struct-expr-field-listp)
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        nil
      (cons (struct-expr-field-adjust (car fields)
                                      (part-0 typings)
                                      item-fields
                                      targets
                                      env)
            (struct-expr-field-list-adjust (cdr fields)
                                           (and (consp typings) (cdr typings))
                                           item-fields
                                           targets
                                           env))))

  (define match-arm-adjust ((arm rust$::match-armp)
                            (typing node-typingp)
                            (hint type-optionp)
                            (type typep)
                            (targets break-target-listp)
                            (env typing-envp))
    :returns (new-arm rust$::match-armp)
    :measure (rust$::match-arm-count arm)
    :short "Adjust an arm of a @('match'), and coerce its body to a type."
    :long
    (xdoc::topstring
     (xdoc::p
      "The body gets a comma after it when it is coerced,
       since it may have been a block without one."))
    (b* (((rust$::match-arm arm) arm)
         (parts (node-typing->parts typing))
         (guardp (rust$::conditions-option-case arm.guard :some))
         (body-typing (if guardp (part-1 parts) (part-0 parts)))
         (hint (expression-usable-hint arm.body body-typing hint type))
         (from (expression-adjusted-type arm.body body-typing hint))
         (body (expression-coerce
                (expression-adjust arm.body body-typing hint targets env)
                from
                type))
         (comma (or arm.comma
                    (not (equal (coercion-deref-count from type) 0)))))
      (rust$::conditions-option-case
       arm.guard
       :some (rust$::change-match-arm
              arm
              :guard (conditions-adjust arm.guard.val
                                        (part-0 parts)
                                        targets
                                        env)
              :body body
              :comma comma)
       :none (rust$::change-match-arm arm :body body :comma comma))))

  (define match-arm-list-adjust ((arms rust$::match-arm-listp)
                                 (typings node-typing-listp)
                                 (hint type-optionp)
                                 (type typep)
                                 (targets break-target-listp)
                                 (env typing-envp))
    :returns (new-arms rust$::match-arm-listp)
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        nil
      (cons (match-arm-adjust (car arms)
                              (part-0 typings)
                              hint
                              type
                              targets
                              env)
            (match-arm-list-adjust (cdr arms)
                                   (and (consp typings) (cdr typings))
                                   hint
                                   type
                                   targets
                                   env))))

  (define conditions-adjust ((conditions rust$::conditionsp)
                             (typing node-typingp)
                             (targets break-target-listp)
                             (env typing-envp))
    :returns (new-conditions rust$::conditionsp)
    :measure (rust$::conditions-count conditions)
    (rust$::conditions-case
     conditions
     :expression (rust$::change-conditions-expression
                  conditions
                  :expression (expression-adjust conditions.expression
                                                 typing
                                                 nil
                                                 targets
                                                 env))
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (endp (cdr lets))
                        (rust$::let-chain-condition-case (car lets) :let)))
           (rust$::conditions-fix conditions))
          (let-condition (car lets)))
       (rust$::change-conditions-let-chain
        conditions
        :conditions
        (list (rust$::change-let-chain-condition-let
               let-condition
               :scrutinee (expression-adjust
                           (rust$::let-chain-condition-let->scrutinee
                            let-condition)
                           typing
                           nil
                           targets
                           env)))))))

  (define block-adjust ((block rust$::block-expressionp)
                        (typing node-typingp)
                        (hint type-optionp)
                        (targets break-target-listp)
                        (env typing-envp))
    :returns (new-block rust$::block-expressionp)
    :measure (rust$::block-expression-count block)
    :short "Adjust a block, and coerce its tail to the type of the block."
    :long
    (xdoc::topstring
     (xdoc::p
      "A tail that is a statement (see @(tsee block-tail)),
       such as an @('if'), becomes the final operand when it is coerced."))
    (b* (((rust$::block-expression block) block)
         (parts (node-typing->parts typing))
         (stmts (block-statements block))
         (new-stmts (statement-list-adjust stmts
                                           (node-typing-list-prefix stmts
                                                                    parts)
                                           targets
                                           env))
         (tail? (block-tail block))
         ((unless tail?)
          (rust$::change-block-expression block :statements new-stmts))
         (tail (rust$::expression-option-some->val tail?))
         (tail-typing (part-0 (node-typing-list-suffix stmts parts)))
         (to (type-with-hint (node-typing->type typing) hint))
         (hint (expression-usable-hint tail tail-typing hint to))
         (from (expression-adjusted-type tail tail-typing hint))
         (new-tail (expression-coerce
                    (expression-adjust tail tail-typing hint targets env)
                    from
                    to)))
      (if (or (rust$::expression-option-case block.final-operand :some)
              (not (equal (coercion-deref-count from to) 0)))
          (rust$::change-block-expression block
                                          :statements new-stmts
                                          :final-operand new-tail)
        (rust$::change-block-expression
         block
         :statements (statement-list-append
                      new-stmts
                      (statement-list-trailing-statement block.statements
                                                         new-tail))))))

  (define statement-list-adjust ((stmts rust$::statement-listp)
                                 (typings node-typing-listp)
                                 (targets break-target-listp)
                                 (env typing-envp))
    :returns (new-stmts rust$::statement-listp)
    :measure (rust$::statement-list-count stmts)
    (if (endp stmts)
        nil
      (cons (statement-adjust (car stmts) (part-0 typings) targets env)
            (statement-list-adjust (cdr stmts)
                                   (and (consp typings) (cdr typings))
                                   targets
                                   env))))

  (define statement-adjust ((stmt rust$::statementp)
                            (typing node-typingp)
                            (targets break-target-listp)
                            (env typing-envp))
    :returns (new-stmt rust$::statementp)
    :measure (rust$::statement-count stmt)
    (b* ((p0 (part-0 (node-typing->parts typing))))
      (rust$::statement-case
       stmt
       :let-statement
       (b* (((unless (and (rust$::type-option-case stmt.type :some)
                          (rust$::expression-option-case stmt.expression
                                                         :some)))
             (rust$::statement-fix stmt))
            (type (denoted-type (rust$::type-option-some->val stmt.type)
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type)) (rust$::statement-fix stmt)))
         (rust$::change-let-statement
          stmt
          :expression (expression-coerce
                       (expression-adjust
                        (rust$::expression-option-some->val stmt.expression)
                        p0
                        nil
                        targets
                        env)
                       (node-typing->type p0)
                       type)))
       :expression-statement
       (rust$::change-expression-statement
        stmt
        :expression (expression-adjust stmt.expression p0 nil targets env))
       :otherwise (rust$::statement-fix stmt))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual expression-adjust))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(define item-list-adjust ((items rust$::item-listp)
                          (typings node-typing-listp)
                          (env typing-envp))
  :returns (new-items rust$::item-listp)
  :short "The adjustment of the items of a crate, with their typings:
          that of the bodies of its functions."
  (b* (((when (endp items)) nil)
       (item (rust$::item-fix (car items)))
       (rest (item-list-adjust (cdr items)
                               (and (consp typings) (cdr typings))
                               env))
       ((unless (rust$::item-case item :function)) (cons item rest))
       (body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some))
        (cons item rest))
       (type (denoted-return-type (rust$::function->return-type item)
                                  (typing-env->structs env)
                                  (typing-env->enums env)))
       ((when (fty::reserrp type)) (cons item rest))
       (env1 (change-typing-env env :return-type type)))
    (cons (rust$::change-function
           item
           :body (block-adjust (rust$::block-expression-option-some->val body?)
                               (part-0 typings)
                               nil
                               nil
                               env1))
          rest)))

(define crate-adjust ((crate rust$::cratep) (typings node-typing-listp))
  :returns (new-crate rust$::cratep)
  :short "The adjustment of a crate, with the typings of its items."
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) (rust$::crate-fix crate))
       (env (crate-env crate sigs nil)))
    (rust$::change-crate crate
                         :items (item-list-adjust (rust$::crate->items crate)
                                                  typings
                                                  env))))

(define-sk crate-adjusts-to-p ((crate rust$::cratep)
                               (new-crate rust$::cratep))
  :returns (yes/no booleanp)
  :short "The judgment of adjustment for crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "An elaborated crate adjusts to the crate
     in which the dereferences are written
     that the typings of its items imply
     (see @(tsee crate-typing-p) and @(tsee crate-adjust)).
     A crate that is not well typed does not adjust to any crate."))
  (exists (typings)
          (and (node-typing-listp typings)
               (crate-typing-p crate typings)
               (equal (rust$::crate-fix new-crate)
                      (crate-adjust crate typings)))))

(define adjust-crate ((crate rust$::cratep))
  :returns (mv erp (new-crate rust$::cratep))
  :short "Adjust a crate, with the typings that the type checker gives it."
  :long
  (xdoc::topstring
   (xdoc::p
    "An error is that of the type checker (see @(tsee check-crate))."))
  (b* (((reterr) (rust$::crate-fix crate))
       ((erp typings) (check-crate crate)))
    (retok (crate-adjust crate typings))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule adjust-crate-sound
  :short "A crate adjusts to the crate that @(tsee adjust-crate) returns."
  (b* (((mv erp new-crate) (adjust-crate crate)))
    (implies (not erp)
             (crate-adjusts-to-p crate new-crate)))
  :enable adjust-crate
  :use (:instance crate-adjusts-to-p-suff
                  (typings (mv-nth 1 (check-crate crate)))
                  (new-crate (mv-nth 1 (adjust-crate crate)))))

(defrule adjust-crate-complete
  :short "When a crate adjusts to a crate, @(tsee adjust-crate) returns it."
  (implies (crate-adjusts-to-p crate new-crate)
           (equal (adjust-crate crate)
                  (mv nil (rust$::crate-fix new-crate))))
  :enable (adjust-crate crate-adjusts-to-p))

(defrule crate-adjusts-to-unique
  :short "A crate adjusts to at most one crate."
  (implies (and (crate-adjusts-to-p crate new-crate1)
                (crate-adjusts-to-p crate new-crate2))
           (equal (rust$::crate-fix new-crate1)
                  (rust$::crate-fix new-crate2)))
  :rule-classes nil
  :use ((:instance adjust-crate-complete (new-crate new-crate1))
        (:instance adjust-crate-complete (new-crate new-crate2))))
