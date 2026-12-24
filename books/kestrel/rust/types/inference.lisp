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
(include-book "type-checker")

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

; For the guards of the appends of the typings of parts.
(local
 (defrule true-listp-when-inode-typing-listp
   (implies (inode-typing-listp x)
            (true-listp x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ inference
  :parents (type-system)
  :short "The inference of the types that an elaborated crate states."
  :long
  (xdoc::topstring
   (xdoc::p
    "Inference checks each body of a crate as rustc does,
     in rustc's order, with types with variables
     (see @(see elaboration)),
     and returns the typings with variables of the bodies,
     whose states after the bodies have the bindings of the variables
     after the fallback.")
   (xdoc::p
    "A body starts in the state without variables,
     without loops around, and without checks that wait."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define initial-istate ()
  :returns (ist istatep)
  :short "The state at the start of a body."
  (make-istate :infer (make-infer-state :vars nil :next 0)
               :breakables nil
               :deferred nil))

(define default-inode-typing ()
  :returns (typing inode-typingp)
  :short "A typing with variables, for errors."
  (make-inode-typing :type (ity-tuple nil)
                     :diverges nil
                     :parts nil
                     :after (initial-istate)))

(define inode-typing-list-any-diverges ((typings inode-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if a typing of a list diverges."
  (and (consp typings)
       (or (inode-typing->diverges (car typings))
           (inode-typing-list-any-diverges (cdr typings)))))

(define inode-typing-list-all-diverge ((typings inode-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if every typing of a non-empty list diverges."
  (and (consp typings)
       (inode-typing->diverges (car typings))
       (or (endp (cdr typings))
           (inode-typing-list-all-diverge (cdr typings)))))

(define istate-push-breakable ((breakable ibreakablep) (ist istatep))
  :returns (new-ist istatep)
  :short "Enter a loop or labeled block."
  (change-istate ist :breakables (cons breakable (istate->breakables ist))))

(define istate-pop-breakable ((ist istatep))
  :returns (mv (breakable ibreakablep) (new-ist istatep))
  :short "Leave the innermost loop or labeled block of a state."
  (b* ((breakables (istate->breakables ist)))
    (if (consp breakables)
        (mv (ibreakable-fix (car breakables))
            (change-istate ist :breakables (cdr breakables)))
      (mv (make-ibreakable :label ""
                           :kind (label-kind-loop)
                           :coerce nil
                           :may-break nil)
          (istate-fix ist)))))

(define infer-match-patterns ((arms rust$::match-arm-listp)
                              (scrutinee-type ityp)
                              (env ienvp)
                              (ist istatep))
  :returns (mv (okp booleanp)
               (typings inode-typing-listp)
               (localss ityped-local-list-listp)
               (new-ist istatep))
  :short "Check the patterns of the arms of a @('match'),
          all before the guards and the bodies, as rustc does."
  (b* (((when (endp arms)) (mv t nil nil (istate-fix ist)))
       ((mv okp locals ist1) (pattern-infer
                              (rust$::match-arm->pattern (car arms))
                              scrutinee-type
                              (binding-mode-move)
                              nil
                              env
                              ist))
       ((unless okp) (mv nil nil nil (istate-fix ist)))
       ((mv okp typings localss ist2) (infer-match-patterns (cdr arms)
                                                            scrutinee-type
                                                            env
                                                            ist1))
       ((unless okp) (mv nil nil nil (istate-fix ist))))
    (mv t
        (cons (make-ityping scrutinee-type nil nil ist1) typings)
        (cons locals localss)
        ist2)))

(define infer-block-finish ((stmt-typings inode-typing-listp)
                            (tail-typings inode-typing-listp)
                            (labeled booleanp)
                            (coerce icoercep)
                            (span rust$::spanp)
                            (ist istatep))
  :returns (mv erp (typing inode-typingp))
  :short "The typing of a block,
          given the typings of its statements and of its tail."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_block_with_expected'):
     the tail is coerced to the common type of the block,
     after the values of the @('break')s that leave a labeled block;
     a block without a tail whose statements do not diverge
     makes @('()') the common type.
     A labeled block that a @('break') leaves does not diverge."))
  (b* (((reterr) (default-inode-typing))
       ((mv breakable ist1) (if labeled
                                (istate-pop-breakable ist)
                              (mv (make-ibreakable :label ""
                                                   :kind (label-kind-block)
                                                   :coerce coerce
                                                   :may-break nil)
                                  (istate-fix ist))))
       (coerce (or (ibreakable->coerce breakable) (icoerce-fix coerce)))
       ((mv okp coerce ist2)
        (cond ((consp tail-typings)
               (istate-icoerce-push (inode-typing->type (car tail-typings))
                                    coerce
                                    ist1))
              ((inode-typing-list-any-diverges stmt-typings)
               (mv t coerce ist1))
              (t (istate-icoerce-forced-unit coerce ist1))))
       ((unless okp)
        (reterr (list :invalid (rust$::span-fix span)
                      "a block of another type")))
       (parts (append stmt-typings tail-typings)))
    (retok (make-ityping (icoerce-complete coerce)
                         (and (not (ibreakable->may-break breakable))
                              (inode-typing-list-any-diverges parts))
                         parts
                         ist2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defines infer-expressions
  :short "Infer the types of expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each function is given an environment, an expectation,
     and the state before its tree,
     and returns the typing with variables of its tree,
     whose state is the state after it.
     A construct that coerces a part, or unifies its type,
     does so after the part,
     in the state that the next part starts in;
     the typing of the part has the state before that."))
  :flag-local nil

  (define infer-expression ((expr rust$::expressionp)
                            (env ienvp)
                            (expected expectationp)
                            (ist istatep))
    :returns (mv erp (typing inode-typingp))
    :measure (rust$::expression-count expr)
    (b* (((reterr) (default-inode-typing))
         (span (expression-span expr))
         (tenv (ienv-typing-env env)))
      (rust$::expression-case
       expr
       :literal-expression
       (b* (((mv type? infer) (literal-ity expr.literal
                                           expected
                                           (istate->infer ist)))
            ((unless type?)
             (reterr (list :invalid span "a literal of no type of R0"))))
         (retok (make-ityping type?
                              nil
                              nil
                              (change-istate ist :infer infer))))
       :path-expression
       (b* ((type? (path-expression-value-ity expr.path env))
            ((unless type?)
             (reterr (if (path-expression-function-p expr.path tenv)
                         (list :outside-r0 span "a function used as a value")
                       (list :invalid span "a path that is not a value")))))
         (retok (make-ityping type? (ity-never-p type? ist) nil ist)))
       :borrow-expression
       (b* (((when expr.raw) (reterr (list :outside-r0 span "a raw borrow")))
            (sub-expected (if expr.and-and
                              (expectation-referent
                               (expectation-referent expected ist)
                               ist)
                            (expectation-referent expected ist)))
            ((erp sub) (infer-expression expr.expression env sub-expected ist))
            (ref-type (make-ity-reference :mut expr.mut
                                          :type (inode-typing->type sub)))
            (type (if expr.and-and
                      (make-ity-reference :mut nil :type ref-type)
                    ref-type)))
         (retok (make-ityping type
                              (inode-typing->diverges sub)
                              (list sub)
                              (inode-typing->after sub))))
       :dereference-expression
       (b* (((erp sub) (infer-expression expr.expression
                                         env
                                         (expectation-none)
                                         ist))
            (after (inode-typing->after sub))
            (sub-type (istate-resolve (inode-typing->type sub) after))
            ((unless (ity-case sub-type :reference))
             (reterr (list :invalid span
                           "a dereference of a value that is not a reference")))
            (type (ity-reference->type sub-type)))
         (retok (make-ityping type
                              (or (inode-typing->diverges sub)
                                  (ity-never-p type after))
                              (list sub)
                              after)))
       :negation-expression
       (b* (((erp sub) (infer-expression expr.expression env expected ist))
            ((mv type? after) (negation-infer expr.operator
                                              (inode-typing->type sub)
                                              (inode-typing->after sub)))
            ((unless type?)
             (reterr (list :invalid span
                           "a negation of a value of this type"))))
         (retok (make-ityping type?
                              (inode-typing->diverges sub)
                              (list sub)
                              after)))
       :arithmetic-or-logical-expression
       (b* (((erp left) (infer-expression expr.left env (expectation-none) ist))
            ((mv okp lhs rhs ist1) (binary-operands-start
                                    (inode-typing->type left)
                                    (inode-typing->after left)))
            ((unless okp)
             (reterr (list :invalid span "an operand of no type")))
            ((erp right) (infer-expression expr.right
                                           env
                                           (expectation-has-type rhs)
                                           ist1))
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          rhs
                                          (inode-typing->after right)))
            ((unless okp)
             (reterr (list :invalid span "an operand of no type")))
            ((mv type? ist3) (arithmetic-or-logical-infer expr.operator
                                                          lhs
                                                          rhs
                                                          ist2))
            ((unless type?)
             (reterr (list :invalid span
                           "an operation on operands of these types"))))
         (retok (make-ityping type?
                              (or (inode-typing->diverges left)
                                  (inode-typing->diverges right))
                              (list left right)
                              ist3)))
       :comparison-expression
       (b* (((erp left) (infer-expression expr.left env (expectation-none) ist))
            ((mv okp lhs rhs ist1) (binary-operands-start
                                    (inode-typing->type left)
                                    (inode-typing->after left)))
            ((unless okp)
             (reterr (list :invalid span "an operand of no type")))
            ((erp right) (infer-expression expr.right
                                           env
                                           (expectation-has-type rhs)
                                           ist1))
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          rhs
                                          (inode-typing->after right)))
            ((unless okp)
             (reterr (list :invalid span "an operand of no type")))
            ((mv okp ist3) (comparison-infer lhs rhs ist2))
            ((unless okp)
             (reterr (list :invalid span
                           "a comparison of operands of these types"))))
         (retok (make-ityping (ity-bool)
                              (or (inode-typing->diverges left)
                                  (inode-typing->diverges right))
                              (list left right)
                              ist3)))
       :lazy-boolean-expression
       (b* (((erp left) (infer-expression expr.left
                                          env
                                          (expectation-has-type (ity-bool))
                                          ist))
            ((mv okp ist1) (istate-coerce (inode-typing->type left)
                                          (ity-bool)
                                          (inode-typing->after left)))
            ((unless okp)
             (reterr (list :invalid span "an operand that is not a bool")))
            ((erp right) (infer-expression expr.right
                                           env
                                           (expectation-has-type (ity-bool))
                                           ist1))
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          (ity-bool)
                                          (inode-typing->after right)))
            ((unless okp)
             (reterr (list :invalid span "an operand that is not a bool"))))
         (retok (make-ityping (ity-bool)
                              (inode-typing->diverges left)
                              (list left right)
                              ist2)))
       :type-cast-expression
       (b* ((type (denoted-type expr.type
                                (ienv->structs env)
                                (ienv->enums env)))
            ((when (fty::reserrp type))
             (reterr (type-error-info type span "the type of a cast")))
            (to (type-to-ity type))
            ((erp sub) (infer-expression expr.expression
                                         env
                                         (expectation-castable to)
                                         ist))
            (after (istate-defer (ideferred-cast (inode-typing->type sub) type)
                                 (inode-typing->after sub))))
         (retok (make-ityping to
                              (or (inode-typing->diverges sub)
                                  (type-case type :never))
                              (list sub)
                              after)))
       :assignment-expression
       (b* (((unless (expression-place-infer-p expr.left env))
             (reterr (list :invalid span "an assignment to a value")))
            ((erp left) (infer-expression expr.left env (expectation-none) ist))
            (left-type (inode-typing->type left))
            ((erp right) (infer-expression expr.right
                                           env
                                           (expectation-has-type left-type)
                                           (inode-typing->after left)))
            ((mv okp ist1) (istate-coerce (inode-typing->type right)
                                          left-type
                                          (inode-typing->after right)))
            ((unless okp)
             (reterr (list :invalid span
                           "an assignment of a value of another type"))))
         (retok (make-ityping (ity-tuple nil)
                              (or (inode-typing->diverges left)
                                  (inode-typing->diverges right))
                              (list left right)
                              ist1)))
       :compound-assignment-expression
       (b* (((unless (expression-place-infer-p expr.left env))
             (reterr (list :invalid span "an assignment to a value")))
            ((erp left) (infer-expression expr.left env (expectation-none) ist))
            ((mv rhs ist1) (istate-fresh-var (var-kind-general)
                                             (inode-typing->after left)))
            ((erp right) (infer-expression expr.right
                                           env
                                           (expectation-has-type rhs)
                                           ist1))
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          rhs
                                          (inode-typing->after right)))
            ((unless okp)
             (reterr (list :invalid span "an operand of no type")))
            ((mv type? ist3) (arithmetic-or-logical-infer
                              expr.operator
                              (inode-typing->type left)
                              rhs
                              ist2))
            ((unless type?)
             (reterr (list :invalid span
                           "an operation on operands of these types"))))
         (retok (make-ityping (ity-tuple nil)
                              (or (inode-typing->diverges left)
                                  (inode-typing->diverges right))
                              (list left right)
                              ist3)))
       :grouped-expression
       (b* (((erp sub) (infer-expression expr.expression env expected ist)))
         (retok (make-ityping (inode-typing->type sub)
                              (inode-typing->diverges sub)
                              (list sub)
                              (inode-typing->after sub))))
       :array-expression
       (rust$::array-elements-option-case
        expr.elements
        :none
        (b* (((mv var ist1) (istate-fresh-var (var-kind-general) ist)))
          (retok (make-ityping (make-ity-array :type var :length 0)
                               nil
                               nil
                               ist1)))
        :some
        (b* ((elements expr.elements.val))
          (rust$::array-elements-case
           elements
           :list
           (b* (((mv target ist1) (array-element-target expected
                                                        (ienv->version env)
                                                        ist))
                ((erp typings coerce ist2)
                 (infer-array-elements elements.elements
                                       env
                                       target
                                       (make-icoerce :expected target
                                                     :final nil
                                                     :pushed nil)
                                       ist1)))
             (retok (make-ityping (make-ity-array
                                   :type (icoerce-complete coerce)
                                   :length (len elements.elements))
                                  (inode-typing-list-any-diverges typings)
                                  typings
                                  ist2)))
           :repeat
           (b* ((length? (array-length-literal-value elements.length-operand))
                ((unless length?)
                 (reterr (list :outside-r0 span
                               "an array length that is not a literal")))
                (length (nfix length?))
                (uty? (repeat-element-expected expected))
                ((mv elem ist1) (if uty?
                                    (mv uty? (istate-fix ist))
                                  (istate-fresh-var (var-kind-general) ist)))
                ((erp sub) (infer-expression elements.repeat-operand
                                             env
                                             (expectation-has-type elem)
                                             ist1))
                ((mv okp ist2) (if uty?
                                   (istate-coerce (inode-typing->type sub)
                                                  elem
                                                  (inode-typing->after sub))
                                 (has-type-or-error (inode-typing->type sub)
                                                    elem
                                                    (inode-typing->after sub))))
                ((unless okp)
                 (reterr (list :invalid span "an element of another type")))
                (ist3 (if (< 1 length)
                          (istate-defer (ideferred-copy elem) ist2)
                        ist2)))
             (retok (make-ityping (make-ity-array :type elem :length length)
                                  (inode-typing->diverges sub)
                                  (list sub)
                                  ist3))))))
       :index-expression
       (b* (((erp base) (infer-expression expr.expression
                                          env
                                          (expectation-none)
                                          ist))
            ((erp index) (infer-expression expr.index
                                           env
                                           (expectation-none)
                                           (inode-typing->after base)))
            (after (inode-typing->after index))
            (elem? (ity-autoderef-array
                    (istate-resolve (inode-typing->type base) after)))
            ((unless elem?)
             (reterr (list :invalid span
                           "an index of a value that is not an array")))
            ((mv okp ist1) (index-type-infer (inode-typing->type index) after))
            ((unless okp)
             (reterr (list :invalid span "an index that is not a usize"))))
         (retok (make-ityping elem?
                              (or (inode-typing->diverges base)
                                  (inode-typing->diverges index)
                                  (ity-never-p elem? ist1))
                              (list base index)
                              ist1)))
       :tuple-expression
       (b* (((erp typings types ist1)
             (infer-tuple-elements expr.elements
                                   env
                                   (expectation-tuple-elements expected ist)
                                   (ienv->version env)
                                   ist)))
         (retok (make-ityping (ity-tuple types)
                              (inode-typing-list-any-diverges typings)
                              typings
                              ist1)))
       :tuple-indexing-expression
       (b* (((erp base) (infer-expression expr.expression
                                          env
                                          (expectation-none)
                                          ist))
            (after (inode-typing->after base))
            (type? (ity-autoderef-tuple-index
                    (istate-resolve (inode-typing->type base) after)
                    (tuple-index-value expr.index)
                    env))
            ((unless type?)
             (reterr (list :invalid span "an index of no field"))))
         (retok (make-ityping type?
                              (or (inode-typing->diverges base)
                                  (ity-never-p type? after))
                              (list base)
                              after)))
       :struct-expr-struct
       (b* (((mv found item-type fields)
             (path-in-expression-item expr.path tenv))
            ((unless found)
             (reterr (list :invalid span "a struct expression of no struct")))
            (keys (struct-expr-field-list-keys expr.fields))
            ((unless (no-duplicatesp-equal keys))
             (reterr (list :invalid span "a field given more than once")))
            ((erp field-typings ist1)
             (infer-struct-expr-fields expr.fields env fields span ist))
            (adt (type-to-ity item-type)))
         (rust$::expression-option-case
          expr.base
          :some
          (b* (((unless (type-case item-type :struct))
                (reterr (list :invalid span "a base of a variant")))
               ((erp base) (infer-expression expr.base.val
                                             env
                                             (expectation-has-type adt)
                                             ist1))
               ((mv okp ist2) (has-type-or-error (inode-typing->type base)
                                                 adt
                                                 (inode-typing->after base)))
               ((unless okp)
                (reterr (list :invalid span "a base of another type")))
               (parts (append field-typings (list base))))
            (retok (make-ityping adt
                                 (inode-typing-list-any-diverges parts)
                                 parts
                                 ist2)))
          :none
          (b* (((unless (subsetp-equal (fields-keys fields) keys))
                (reterr (list :invalid span "a missing field"))))
            (retok (make-ityping adt
                                 (inode-typing-list-any-diverges field-typings)
                                 field-typings
                                 ist1)))))
       :call-expression
       (b* (((mv found params result) (call-signature expr.function tenv))
            ((unless (and found (= (len expr.arguments) (len params))))
             (reterr (list :invalid span
                           "arguments of other types or another number")))
            ((erp typings ist1) (infer-arguments expr.arguments
                                                 env
                                                 (type-list-to-ity-list params)
                                                 ist))
            (result (type-to-ity result)))
         (retok (make-ityping result
                              (or (inode-typing-list-any-diverges typings)
                                  (ity-case result :never))
                              typings
                              ist1)))
       :field-expression
       (b* (((unless (rust$::path-ident-segment-case expr.name :identifier))
             (reterr (list :invalid span "a field that is not a name")))
            (name (rust$::identifier->name
                   (rust$::path-ident-segment-identifier->identifier
                    expr.name)))
            ((erp base) (infer-expression expr.expression
                                          env
                                          (expectation-none)
                                          ist))
            (after (inode-typing->after base))
            (type? (ity-autoderef-field
                    (istate-resolve (inode-typing->type base) after)
                    name
                    env))
            ((unless type?)
             (reterr (list :invalid span "a field that the type lacks"))))
         (retok (make-ityping type?
                              (or (inode-typing->diverges base)
                                  (ity-never-p type? after))
                              (list base)
                              after)))
       :continue-expression
       (retok (make-ityping (ity-never) t nil ist))
       :break-expression
       (b* ((label (label-name expr.label))
            ((mv found target) (ibreakable-list-target
                                label
                                (istate->breakables ist)))
            ((unless found)
             (reterr (list :invalid span "a break outside a loop"))))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* ((coerce? (ibreakable->coerce target))
               ((unless coerce?)
                (reterr (list :invalid span
                              "a break with a value from a while")))
               ((erp sub) (infer-expression expr.expression.val
                                            env
                                            (expectation-has-type
                                             (icoerce->expected coerce?))
                                            ist))
               (after (inode-typing->after sub))
               ((mv & target) (ibreakable-list-target
                               label
                               (istate->breakables after)))
               (coerce? (ibreakable->coerce target))
               ((unless coerce?)
                (reterr (list :invalid span
                              "a break with a value from a while")))
               ((mv okp coerce after) (istate-icoerce-push
                                       (inode-typing->type sub)
                                       coerce?
                                       after))
               ((unless okp)
                (reterr (list :invalid span
                              "a break with a value of another type")))
               (target (change-ibreakable
                        target
                        :coerce coerce
                        :may-break (or (ibreakable->may-break target)
                                       (not (inode-typing->diverges sub)))))
               (after (change-istate after
                                     :breakables
                                     (ibreakable-list-replace-target
                                      label
                                      target
                                      (istate->breakables after)))))
            (retok (make-ityping (ity-never) t (list sub) after)))
          :none
          (b* ((coerce? (ibreakable->coerce target))
               ((mv okp coerce? after)
                (if coerce?
                    (istate-icoerce-forced-unit coerce? ist)
                  (mv t nil (istate-fix ist))))
               ((unless okp)
                (reterr (list :invalid span "a break without a value")))
               (target (change-ibreakable target
                                          :coerce coerce?
                                          :may-break t)))
            (retok (make-ityping
                    (ity-never)
                    t
                    nil
                    (change-istate after
                                   :breakables
                                   (ibreakable-list-replace-target
                                    label
                                    target
                                    (istate->breakables after))))))))
       :return-expression
       (b* ((return-type (type-to-ity (ienv->return-type env))))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* (((erp sub) (infer-expression expr.expression.val
                                            env
                                            (expectation-has-type return-type)
                                            ist))
               ((mv okp ist1) (istate-coerce (inode-typing->type sub)
                                             return-type
                                             (inode-typing->after sub)))
               ((unless okp)
                (reterr (list :invalid span
                              "a returned value of another type"))))
            (retok (make-ityping (ity-never) t (list sub) ist1)))
          :none
          (b* (((unless (equal return-type (ity-tuple nil)))
                (reterr (list :invalid span "a return without a value"))))
            (retok (make-ityping (ity-never) t nil ist)))))
       :block-expression
       (b* (((erp sub) (infer-block expr.block env expected "" ist))
            (after (inode-typing->after sub)))
         (retok (make-ityping (inode-typing->type sub)
                              (or (inode-typing->diverges sub)
                                  (ity-never-p (inode-typing->type sub) after))
                              (list sub)
                              after)))
       :infinite-loop-expression
       (b* ((label (label-name expr.label))
            ((mv target ist1) (istate-coercion-target expected ist))
            (ist2 (istate-push-breakable
                   (make-ibreakable :label label
                                    :kind (label-kind-loop)
                                    :coerce (make-icoerce :expected target
                                                          :final nil
                                                          :pushed nil)
                                    :may-break nil)
                   ist1))
            ((erp body) (infer-block expr.block
                                     env
                                     (expectation-has-type (ity-tuple nil))
                                     ""
                                     ist2))
            ((mv okp ist3) (block-no-value (inode-typing->type body)
                                           (inode-typing->after body)))
            ((unless okp)
             (reterr (list :invalid span "a loop body of another type")))
            ((mv breakable ist4) (istate-pop-breakable ist3))
            (coerce? (ibreakable->coerce breakable))
            (type (if coerce? (icoerce-complete coerce?) (ity-never))))
         (retok (make-ityping type
                              (not (ibreakable->may-break breakable))
                              (list body)
                              ist4)))
       :predicate-loop-expression
       (b* ((label (label-name expr.label))
            (ist1 (istate-push-breakable
                   (make-ibreakable :label label
                                    :kind (label-kind-while)
                                    :coerce nil
                                    :may-break nil)
                   ist))
            ((erp condition env1) (infer-conditions expr.conditions
                                                    env
                                                    span
                                                    ist1))
            ((erp body) (infer-block expr.block
                                     env1
                                     (expectation-has-type (ity-tuple nil))
                                     ""
                                     (inode-typing->after condition)))
            ((mv okp ist2) (istate-coerce (inode-typing->type body)
                                          (ity-tuple nil)
                                          (inode-typing->after body)))
            ((unless okp)
             (reterr (list :invalid span "a loop body of another type")))
            ((mv & ist3) (istate-pop-breakable ist2)))
         (retok (make-ityping (ity-tuple nil) nil (list condition body) ist3)))
       :label-block-expression
       (b* ((label (rust$::lifetime->name expr.label))
            ((erp sub) (infer-block expr.block env expected label ist))
            (after (inode-typing->after sub)))
         (retok (make-ityping (inode-typing->type sub)
                              (or (inode-typing->diverges sub)
                                  (ity-never-p (inode-typing->type sub) after))
                              (list sub)
                              after)))
       :if-expression
       (b* (((erp condition env1) (infer-conditions expr.conditions
                                                    env
                                                    span
                                                    ist))
            (ist1 (inode-typing->after condition))
            (branch-expected (expectation-for-branches expected
                                                       (istate->infer ist1)))
            ((erp then) (infer-block expr.block env1 branch-expected "" ist1))
            ((mv target ist2) (istate-coercion-target
                               branch-expected
                               (inode-typing->after then)))
            ((mv okp coerce ist3)
             (istate-icoerce-push (inode-typing->type then)
                                  (make-icoerce :expected target
                                                :final nil
                                                :pushed nil)
                                  ist2))
            ((unless okp)
             (reterr (list :invalid span "branches of different types"))))
         (rust$::expression-option-case
          expr.else
          :some
          (b* (((erp else) (infer-expression expr.else.val
                                             env
                                             branch-expected
                                             ist3))
               ((mv okp coerce ist4) (istate-icoerce-push
                                      (inode-typing->type else)
                                      coerce
                                      (inode-typing->after else)))
               ((unless okp)
                (reterr (list :invalid span "branches of different types")))
               (type (icoerce-complete coerce)))
            (retok (make-ityping type
                                 (or (inode-typing->diverges condition)
                                     (and (inode-typing->diverges then)
                                          (inode-typing->diverges else))
                                     (ity-never-p type ist4))
                                 (list condition then else)
                                 ist4)))
          :none
          (b* (((mv okp coerce ist4) (istate-icoerce-forced-unit coerce ist3))
               ((unless okp)
                (reterr (list :invalid span
                              "an if without else of a type other than ()")))
               (type (icoerce-complete coerce)))
            (retok (make-ityping type
                                 (inode-typing->diverges condition)
                                 (list condition then)
                                 ist4)))))
       :match-expression
       (b* (((when (endp expr.arms))
             (b* (((erp scrutinee) (infer-expression expr.scrutinee
                                                     env
                                                     (expectation-none)
                                                     ist)))
               (retok (make-ityping (ity-never)
                                    t
                                    (list scrutinee)
                                    (inode-typing->after scrutinee)))))
            (explicit-ref (match-arm-list-explicit-ref-p expr.arms))
            ((mv scrutinee-var ist1) (if explicit-ref
                                         (mv (ity-never) (istate-fix ist))
                                       (istate-fresh-var (var-kind-general)
                                                         ist)))
            ((erp scrutinee) (infer-expression expr.scrutinee
                                               env
                                               (if explicit-ref
                                                   (expectation-none)
                                                 (expectation-has-type
                                                  scrutinee-var))
                                               ist1))
            ((mv okp scrutinee-type ist2)
             (if explicit-ref
                 (mv t
                     (inode-typing->type scrutinee)
                     (inode-typing->after scrutinee))
               (b* (((mv okp ist2) (has-type-or-error
                                    (inode-typing->type scrutinee)
                                    scrutinee-var
                                    (inode-typing->after scrutinee))))
                 (mv okp scrutinee-var ist2))))
            ((unless okp)
             (reterr (list :invalid span "a scrutinee of no type")))
            ((mv okp pattern-typings localss ist3)
             (infer-match-patterns expr.arms scrutinee-type env ist2))
            ((unless okp)
             (reterr (list :invalid span
                           "a pattern of a type other than the scrutinee's")))
            (arm-expected (expectation-for-branches expected
                                                    (istate->infer ist3)))
            ((mv target ist4) (match-coercion-target expected ist3))
            ((erp arm-typings coerce ist5)
             (infer-match-arms expr.arms
                               localss
                               env
                               arm-expected
                               (make-icoerce :expected target
                                             :final nil
                                             :pushed nil)
                               span
                               ist4))
            (type (icoerce-complete coerce)))
         (retok (make-ityping type
                              (or (inode-typing->diverges scrutinee)
                                  (inode-typing-list-all-diverge arm-typings)
                                  (ity-never-p type ist5))
                              (cons scrutinee
                                    (append pattern-typings arm-typings))
                              ist5)))
       :otherwise
       (reterr (list :outside-r0 span "an expression outside R0")))))

  (define infer-arguments ((exprs rust$::expression-listp)
                           (env ienvp)
                           (params ity-listp)
                           (ist istatep))
    :returns (mv erp
                 (typings inode-typing-listp)
                 (new-ist istatep))
    :measure (rust$::expression-list-count exprs)
    (b* (((reterr) nil (istate-fix ist))
         ((when (endp exprs)) (retok nil (istate-fix ist)))
         (param (if (consp params) (ity-fix (car params)) (ity-tuple nil)))
         ((erp typing) (infer-expression (car exprs)
                                         env
                                         (expectation-has-type param)
                                         ist))
         ((mv okp ist1) (istate-coerce (inode-typing->type typing)
                                       param
                                       (inode-typing->after typing)))
         ((unless okp)
          (reterr (list :invalid (expression-span (car exprs))
                        "an argument of another type")))
         ((erp typings ist2) (infer-arguments (cdr exprs)
                                              env
                                              (if (consp params)
                                                  (cdr params)
                                                nil)
                                              ist1)))
      (retok (cons typing typings) ist2)))

  (define infer-tuple-elements ((exprs rust$::expression-listp)
                                (env ienvp)
                                (fields ity-listp)
                                (version versionp)
                                (ist istatep))
    :returns (mv erp
                 (typings inode-typing-listp)
                 (types ity-listp)
                 (new-ist istatep))
    :measure (rust$::expression-list-count exprs)
    :short "Infer the types of the elements of a tuple."
    :long
    (xdoc::topstring
     (xdoc::p
      "As rustc's @('check_expr_tuple'):
       an element with an expected type,
       from an expected tuple type,
       is coerced to it, which is its type in the tuple.
       In 1.87.0 an element without one is checked with no expectation
       and keeps its type;
       in 1.100.0 it is coerced to a new variable."))
    (b* (((reterr) nil nil (istate-fix ist))
         ((when (endp exprs)) (retok nil nil (istate-fix ist)))
         (coerce (or (consp fields) (version-case version :|1.100.0|)))
         ((mv field ist1) (cond ((consp fields)
                                 (mv (ity-fix (car fields)) (istate-fix ist)))
                                (coerce (istate-fresh-var (var-kind-general)
                                                          ist))
                                (t (mv (ity-tuple nil) (istate-fix ist)))))
         ((erp typing) (infer-expression (car exprs)
                                         env
                                         (if coerce
                                             (expectation-has-type field)
                                           (expectation-none))
                                         ist1))
         ((mv okp ist2) (if coerce
                            (istate-coerce (inode-typing->type typing)
                                           field
                                           (inode-typing->after typing))
                          (mv t (inode-typing->after typing))))
         ((unless okp)
          (reterr (list :invalid (expression-span (car exprs))
                        "an element of another type")))
         ((erp typings types ist3) (infer-tuple-elements (cdr exprs)
                                                         env
                                                         (if (consp fields)
                                                             (cdr fields)
                                                           nil)
                                                         version
                                                         ist2)))
      (retok (cons typing typings)
             (cons (if coerce field (inode-typing->type typing)) types)
             ist3)))

  (define infer-array-elements ((exprs rust$::expression-listp)
                                (env ienvp)
                                (target ityp)
                                (coerce icoercep)
                                (ist istatep))
    :returns (mv erp
                 (typings inode-typing-listp)
                 (new-coerce icoercep)
                 (new-ist istatep))
    :measure (rust$::expression-list-count exprs)
    (b* (((reterr) nil (icoerce-fix coerce) (istate-fix ist))
         ((when (endp exprs))
          (retok nil (icoerce-fix coerce) (istate-fix ist)))
         ((erp typing) (infer-expression (car exprs)
                                         env
                                         (expectation-has-type target)
                                         ist))
         ((mv okp coerce ist1) (istate-icoerce-push
                                (inode-typing->type typing)
                                coerce
                                (inode-typing->after typing)))
         ((unless okp)
          (reterr (list :invalid (expression-span (car exprs))
                        "array elements of different types")))
         ((erp typings coerce ist2) (infer-array-elements (cdr exprs)
                                                          env
                                                          target
                                                          coerce
                                                          ist1)))
      (retok (cons typing typings) coerce ist2)))

  (define infer-struct-expr-field ((field rust$::struct-expr-fieldp)
                                   (env ienvp)
                                   (item-fields fieldsp)
                                   (span rust$::spanp)
                                   (ist istatep))
    :returns (mv erp
                 (typing inode-typingp)
                 (new-ist istatep))
    :measure (rust$::struct-expr-field-count field)
    (b* (((reterr) (default-inode-typing) (istate-fix ist))
         (type? (struct-expr-field-type field item-fields))
         ((unless type?)
          (reterr (list :invalid span "a field that the struct lacks")))
         (field-type (type-to-ity (type-option-some->val type?))))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (b* ((local? (ityped-local-list-lookup
                     (rust$::identifier->name field.name)
                     (ienv->locals env)))
            ((unless local?)
             (reterr (list :invalid span "a field shorthand of no local")))
            ((mv okp ist1) (istate-coerce local? field-type ist))
            ((unless okp)
             (reterr (list :invalid span "a field of another type"))))
         (retok (make-ityping local? (ity-never-p local? ist) nil ist) ist1))
       :identifier
       (b* (((erp typing) (infer-expression field.expression
                                            env
                                            (expectation-has-type field-type)
                                            ist))
            ((mv okp ist1) (istate-coerce (inode-typing->type typing)
                                          field-type
                                          (inode-typing->after typing)))
            ((unless okp)
             (reterr (list :invalid span "a field of another type"))))
         (retok typing ist1))
       :tuple-index
       (b* (((erp typing) (infer-expression field.expression
                                            env
                                            (expectation-has-type field-type)
                                            ist))
            ((mv okp ist1) (istate-coerce (inode-typing->type typing)
                                          field-type
                                          (inode-typing->after typing)))
            ((unless okp)
             (reterr (list :invalid span "a field of another type"))))
         (retok typing ist1)))))

  (define infer-struct-expr-fields ((fields rust$::struct-expr-field-listp)
                                    (env ienvp)
                                    (item-fields fieldsp)
                                    (span rust$::spanp)
                                    (ist istatep))
    :returns (mv erp
                 (typings inode-typing-listp)
                 (new-ist istatep))
    :measure (rust$::struct-expr-field-list-count fields)
    (b* (((reterr) nil (istate-fix ist))
         ((when (endp fields)) (retok nil (istate-fix ist)))
         ((erp typing ist1) (infer-struct-expr-field (car fields)
                                                     env
                                                     item-fields
                                                     span
                                                     ist))
         ((erp typings ist2) (infer-struct-expr-fields (cdr fields)
                                                       env
                                                       item-fields
                                                       span
                                                       ist1)))
      (retok (cons typing typings) ist2)))

  (define infer-match-arm ((arm rust$::match-armp)
                           (env ienvp)
                           (expected expectationp)
                           (coerce icoercep)
                           (span rust$::spanp)
                           (ist istatep))
    :returns (mv erp
                 (typing inode-typingp)
                 (new-coerce icoercep)
                 (new-ist istatep))
    :measure (rust$::match-arm-count arm)
    (b* (((reterr) (default-inode-typing) (icoerce-fix coerce) (istate-fix ist))
         ((rust$::match-arm arm) arm))
      (rust$::conditions-option-case
       arm.guard
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression))
             (reterr (list :outside-r0 span "a guard with a let")))
            ((erp guard) (infer-expression
                          (rust$::conditions-expression->expression
                           arm.guard.val)
                          env
                          (expectation-has-type (ity-bool))
                          ist))
            ((mv okp ist1) (has-type-or-error (inode-typing->type guard)
                                              (ity-bool)
                                              (inode-typing->after guard)))
            ((unless okp)
             (reterr (list :invalid span "a guard that is not a bool")))
            ((erp body) (infer-expression arm.body env expected ist1))
            ((mv okp coerce ist2) (istate-icoerce-push
                                   (inode-typing->type body)
                                   coerce
                                   (inode-typing->after body)))
            ((unless okp)
             (reterr (list :invalid span "arms of different types"))))
         (retok (make-ityping (inode-typing->type body)
                              (inode-typing->diverges body)
                              (list guard body)
                              (inode-typing->after body))
                coerce
                ist2))
       :none
       (b* (((erp body) (infer-expression arm.body env expected ist))
            ((mv okp coerce ist2) (istate-icoerce-push
                                   (inode-typing->type body)
                                   coerce
                                   (inode-typing->after body)))
            ((unless okp)
             (reterr (list :invalid span "arms of different types"))))
         (retok (make-ityping (inode-typing->type body)
                              (inode-typing->diverges body)
                              (list body)
                              (inode-typing->after body))
                coerce
                ist2)))))

  (define infer-match-arms ((arms rust$::match-arm-listp)
                            (localss ityped-local-list-listp)
                            (env ienvp)
                            (expected expectationp)
                            (coerce icoercep)
                            (span rust$::spanp)
                            (ist istatep))
    :returns (mv erp
                 (typings inode-typing-listp)
                 (new-coerce icoercep)
                 (new-ist istatep))
    :measure (rust$::match-arm-list-count arms)
    (b* (((reterr) nil (icoerce-fix coerce) (istate-fix ist))
         ((when (endp arms))
          (retok nil (icoerce-fix coerce) (istate-fix ist)))
         (locals (if (consp localss)
                     (ityped-local-list-fix (car localss))
                   nil))
         ((erp typing coerce ist1) (infer-match-arm (car arms)
                                                    (ienv-add-locals locals env)
                                                    expected
                                                    coerce
                                                    span
                                                    ist))
         ((erp typings coerce ist2) (infer-match-arms (cdr arms)
                                                      (if (consp localss)
                                                          (cdr localss)
                                                        nil)
                                                      env
                                                      expected
                                                      coerce
                                                      span
                                                      ist1)))
      (retok (cons typing typings) coerce ist2)))

  (define infer-conditions ((conditions rust$::conditionsp)
                            (env ienvp)
                            (span rust$::spanp)
                            (ist istatep))
    :returns (mv erp
                 (typing inode-typingp)
                 (new-env ienvp))
    :measure (rust$::conditions-count conditions)
    :short "Infer the types of the condition of an @('if') or a @('while'):
            an expression of type @('bool'),
            or one @('let'), checked as rustc checks a @('let') expression."
    (b* (((reterr) (default-inode-typing) (ienv-fix env)))
      (rust$::conditions-case
       conditions
       :expression
       (b* (((erp sub) (infer-expression conditions.expression
                                         env
                                         (expectation-has-type (ity-bool))
                                         ist))
            ((mv okp ist1) (has-type-or-error (inode-typing->type sub)
                                              (ity-bool)
                                              (inode-typing->after sub)))
            ((unless okp)
             (reterr (list :invalid span "a condition that is not a bool"))))
         (retok (make-ityping (ity-bool)
                              (inode-typing->diverges sub)
                              (list sub)
                              ist1)
                (ienv-fix env)))
       :let-chain
       (b* ((lets conditions.conditions)
            ((unless (and (consp lets)
                          (endp (cdr lets))
                          (rust$::let-chain-condition-case (car lets) :let)))
             (reterr (list :outside-r0 span "a chain of conditions")))
            (pattern (rust$::let-chain-condition-let->pattern (car lets)))
            (scrutinee (rust$::let-chain-condition-let->scrutinee (car lets)))
            ((mv decl ist1) (istate-fresh-var (var-kind-general) ist))
            (explicit-ref (pattern-explicit-ref-p pattern))
            ((erp init) (infer-expression scrutinee
                                          env
                                          (if explicit-ref
                                              (expectation-none)
                                            (expectation-has-type decl))
                                          ist1))
            ((mv okp ist2) (if explicit-ref
                               (istate-unify decl
                                             (inode-typing->type init)
                                             (inode-typing->after init))
                             (istate-coerce (inode-typing->type init)
                                            decl
                                            (inode-typing->after init))))
            ((unless okp)
             (reterr (list :invalid span "a scrutinee of another type")))
            ((mv okp locals ist3) (pattern-infer pattern
                                                 decl
                                                 (binding-mode-move)
                                                 nil
                                                 env
                                                 ist2))
            ((unless okp)
             (reterr (list :invalid span
                           "a pattern of a type other than the scrutinee's"))))
         (retok (make-ityping (ity-bool)
                              (inode-typing->diverges init)
                              (list init (make-ityping decl nil nil ist3))
                              ist3)
                (ienv-add-locals locals env))))))

  (define infer-block ((block rust$::block-expressionp)
                       (env ienvp)
                       (expected expectationp)
                       (label stringp)
                       (ist istatep))
    :returns (mv erp (typing inode-typingp))
    :measure (rust$::block-expression-count block)
    :short "Infer the types of a block,
            the body of a labeled block when the label is not empty."
    (b* (((reterr) (default-inode-typing))
         (span (rust$::node-info->span (rust$::block-expression->info block)))
         (label (acl2::str-fix label))
         (labeled (not (equal label "")))
         (stmts (block-statements block))
         (tail? (block-tail block))
         ((mv target ist1) (istate-coercion-target expected ist))
         (coerce (make-icoerce :expected target :final nil :pushed nil))
         (ist2 (if labeled
                   (istate-push-breakable (make-ibreakable
                                           :label label
                                           :kind (label-kind-block)
                                           :coerce coerce
                                           :may-break nil)
                                          ist1)
                 ist1))
         ((erp stmt-typings env1 ist3) (infer-statement-list stmts env ist2))
         ((when (rust$::expression-option-case tail? :none))
          (infer-block-finish stmt-typings nil labeled coerce span ist3))
         ((erp tail) (infer-expression (rust$::expression-option-some->val
                                        tail?)
                                       env1
                                       expected
                                       ist3)))
      (infer-block-finish stmt-typings
                          (list tail)
                          labeled
                          coerce
                          span
                          (inode-typing->after tail))))

  (define infer-statement-list ((stmts rust$::statement-listp)
                                (env ienvp)
                                (ist istatep))
    :returns (mv erp
                 (typings inode-typing-listp)
                 (new-env ienvp)
                 (new-ist istatep))
    :measure (rust$::statement-list-count stmts)
    (b* (((reterr) nil (ienv-fix env) (istate-fix ist))
         ((when (endp stmts)) (retok nil (ienv-fix env) (istate-fix ist)))
         ((erp typing env1) (infer-statement (car stmts) env ist))
         ((erp typings env2 ist2) (infer-statement-list
                                   (cdr stmts)
                                   env1
                                   (inode-typing->after typing))))
      (retok (cons typing typings) env2 ist2)))

  (define infer-statement ((stmt rust$::statementp)
                           (env ienvp)
                           (ist istatep))
    :returns (mv erp
                 (typing inode-typingp)
                 (new-env ienvp))
    :measure (rust$::statement-count stmt)
    (b* (((reterr) (default-inode-typing) (ienv-fix env))
         (span (statement-span stmt)))
      (rust$::statement-case
       stmt
       :empty (retok (make-ityping (ity-tuple nil) nil nil ist) (ienv-fix env))
       :item (reterr (list :outside-r0 span "an item in a block"))
       :let-statement
       (b* (((unless (and (rust$::expression-option-case stmt.expression :some)
                          (rust$::block-expression-option-case stmt.else
                                                               :none)))
             (reterr (list :outside-r0 span
                           "a let without an initializer, or with else")))
            ((mv type-erp decl ist1)
             (rust$::type-option-case
              stmt.type
              :some (b* ((type (denoted-type stmt.type.val
                                             (ienv->structs env)
                                             (ienv->enums env))))
                      (if (fty::reserrp type)
                          (mv (type-error-info type span "the type of a let")
                              (ity-tuple nil)
                              (istate-fix ist))
                        (mv nil (type-to-ity type) (istate-fix ist))))
              :none (b* (((mv var ist1) (istate-fresh-var (var-kind-general)
                                                          ist)))
                      (mv nil var ist1))))
            ((when type-erp) (reterr type-erp))
            (explicit-ref (pattern-no-top-alt-explicit-ref-p stmt.pattern))
            ((erp init) (infer-expression (rust$::expression-option-some->val
                                           stmt.expression)
                                          env
                                          (if explicit-ref
                                              (expectation-none)
                                            (expectation-has-type decl))
                                          ist1))
            ((mv okp ist2) (if explicit-ref
                               (istate-unify decl
                                             (inode-typing->type init)
                                             (inode-typing->after init))
                             (istate-coerce (inode-typing->type init)
                                            decl
                                            (inode-typing->after init))))
            ((unless okp)
             (reterr (list :invalid span "an initializer of another type")))
            ((mv okp locals ist3) (pattern-no-top-alt-infer stmt.pattern
                                                            decl
                                                            (binding-mode-move)
                                                            t
                                                            env
                                                            ist2))
            ((unless okp)
             (reterr (list :invalid span "a pattern of another type"))))
         (retok (make-ityping (ity-tuple nil)
                              (inode-typing->diverges init)
                              (list init (make-ityping decl nil nil ist3))
                              ist3)
                (ienv-add-locals locals env)))
       :expression-statement
       (if stmt.semicolon
           (b* (((erp sub) (infer-expression stmt.expression
                                             env
                                             (expectation-none)
                                             ist)))
             (retok (make-ityping (ity-tuple nil)
                                  (inode-typing->diverges sub)
                                  (list sub)
                                  (inode-typing->after sub))
                    (ienv-fix env)))
         (b* (((erp sub) (infer-expression
                          stmt.expression
                          env
                          (expectation-has-type (ity-tuple nil))
                          ist))
              ((mv okp ist1) (has-type-or-error (inode-typing->type sub)
                                                (ity-tuple nil)
                                                (inode-typing->after sub)))
              ((unless okp)
               (reterr (list :invalid span
                             "an expression statement not of type ()"))))
           (retok (make-ityping (ity-tuple nil)
                                (inode-typing->diverges sub)
                                (list sub)
                                ist1)
                  (ienv-fix env)))))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions, items, and crates.

(define infer-function-params ((params rust$::function-param-listp)
                               (env ienvp)
                               (ist istatep))
  :returns (mv (okp booleanp)
               (typings inode-typing-listp)
               (new-env ienvp)
               (new-ist istatep))
  :short "Check the patterns of the parameters of a function
          against their types, in order,
          and add the locals that they bind to an environment."
  (b* (((when (endp params)) (mv t nil (ienv-fix env) (istate-fix ist)))
       (param (car params))
       ((unless (rust$::function-param-case param :function-param-pattern))
        (mv nil nil (ienv-fix env) (istate-fix ist)))
       (stype? (rust$::function-param-pattern->type param))
       ((unless (rust$::type-option-case stype? :some))
        (mv nil nil (ienv-fix env) (istate-fix ist)))
       (type (denoted-type (rust$::type-option-some->val stype?)
                           (ienv->structs env)
                           (ienv->enums env)))
       ((when (fty::reserrp type)) (mv nil nil (ienv-fix env) (istate-fix ist)))
       (ity (type-to-ity type))
       ((mv okp locals ist1) (pattern-no-top-alt-infer
                              (rust$::function-param-pattern->pattern param)
                              ity
                              (binding-mode-move)
                              nil
                              env
                              ist))
       ((unless okp) (mv nil nil (ienv-fix env) (istate-fix ist)))
       ((mv okp typings env1 ist2) (infer-function-params
                                    (cdr params)
                                    (ienv-add-locals locals env)
                                    ist1))
       ((unless okp) (mv nil nil (ienv-fix env) (istate-fix ist))))
    (mv t (cons (make-ityping ity nil nil ist1) typings) env1 ist2)))

(define infer-function ((item rust$::itemp) (env ienvp))
  :guard (rust$::item-case item :function)
  :returns (mv erp (typing inode-typingp))
  :short "Infer the types of a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_fn'):
     the patterns of the parameters are checked against their types,
     the body is checked with the return type as expected type
     and coerced to it,
     and then come the fallback and the checks that wait for it
     (see @(tsee istate-finish)).
     The typing has the typings of the patterns of the parameters
     and of the body as parts,
     and its state after has the variables after the fallback."))
  (b* (((reterr) (default-inode-typing))
       (span (rust$::node-info->span (rust$::function->info item)))
       (body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some))
        (reterr (list :outside-r0 span "a function without a body")))
       (return-type (denoted-return-type (rust$::function->return-type item)
                                         (ienv->structs env)
                                         (ienv->enums env)))
       ((when (fty::reserrp return-type))
        (reterr (type-error-info return-type span "a return type")))
       ((mv found sig) (env-function
                        (rust$::identifier->name (rust$::function->name item))
                        (ienv-typing-env env)))
       ((unless found)
        (reterr (list :invalid span "a function without a signature")))
       ((unless (function-elision-valid-p (function-signature->parameters sig)
                                          return-type))
        (reterr (list :invalid span
                      "a returned reference without one lifetime to take")))
       ((mv okp param-typings env1 ist1)
        (infer-function-params (rust$::function->parameters item)
                               env
                               (initial-istate)))
       ((unless okp)
        (reterr (list :invalid span "a parameter of another type")))
       (env1 (change-ienv env1 :return-type return-type))
       (return-ity (type-to-ity return-type))
       ((erp body) (infer-block (rust$::block-expression-option-some->val body?)
                                env1
                                (expectation-has-type return-ity)
                                ""
                                ist1))
       ((mv okp ist2) (istate-coerce (inode-typing->type body)
                                     return-ity
                                     (inode-typing->after body)))
       ((unless okp)
        (reterr (list :invalid span "a body of another type")))
       ((mv okp ist3) (istate-finish ist2
                                     (ienv->version env)
                                     (ienv->edition env)))
       ((unless okp)
        (reterr (list :invalid span
                      "a cast, negation, index, or repeat of another type")))
       (parts (append param-typings (list body)))
       ((unless (inode-typing-list-ground-p parts
                                            (infer-state->vars
                                             (istate->infer ist3))))
        (reterr (list :invalid span "a type that inference leaves unknown"))))
    (retok (make-ityping return-ity nil parts ist3))))

(define infer-item ((item rust$::itemp) (env ienvp))
  :returns (mv erp (typing inode-typingp))
  :short "Infer the types of an item."
  (b* (((reterr) (default-inode-typing)))
    (rust$::item-case
     item
     :function (infer-function item env)
     :struct-struct (retok (default-inode-typing))
     :tuple-struct (retok (default-inode-typing))
     :enumeration (retok (default-inode-typing))
     :otherwise (reterr (list :outside-r0 (item-span item)
                              "an item outside R0")))))

(define infer-item-list ((items rust$::item-listp) (env ienvp))
  :returns (mv erp (typings inode-typing-listp))
  :short "Lift @(tsee infer-item) to lists."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((erp typing) (infer-item (car items) env))
       ((erp typings) (infer-item-list (cdr items) env)))
    (retok (cons typing typings))))

(define crate-ienv ((crate rust$::cratep)
                    (sigs signaturesp)
                    (version versionp)
                    (edition editionp))
  :returns (env ienvp)
  :short "The environment of inference of the items of a crate."
  (b* ((items (rust$::crate->items crate)))
    (make-ienv :sigs sigs
               :structs (item-list-struct-names items)
               :enums (item-list-enum-names items)
               :locals nil
               :return-type (type-unit)
               :version version
               :edition edition)))

(define infer-crate ((crate rust$::cratep)
                     (version versionp)
                     (edition editionp))
  :returns (mv erp (typings inode-typing-listp))
  :short "Infer the types of a crate, for a version of rustc and an edition."
  (b* (((reterr) nil)
       (span (rust$::node-info->span (rust$::crate->info crate)))
       (sigs (crate-signatures crate))
       ((when (fty::reserrp sigs))
        (reterr (type-error-info sigs span "a signature")))
       (env (crate-ienv crate sigs version edition))
       (names (append (ienv->structs env) (ienv->enums env)))
       ((unless (adts-valid-p names sigs))
        (reterr (list :invalid span
                      "fields with one name, or with references")))
       ((unless (signatures-acyclic-p names sigs))
        (reterr (list :invalid span "a type that contains itself")))
       ((erp typings) (infer-item-list (rust$::crate->items crate) env))
       ((unless (or (attribute-list-library-p (rust$::crate->attrs crate))
                    (main-function-valid-p sigs)))
        (reterr (list :invalid span
                      "no main function, or one of another type"))))
    (retok typings)))
