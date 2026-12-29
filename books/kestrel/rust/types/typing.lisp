; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "types")
(include-book "../resolve/resolution")

(include-book "std/strings/decimal" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deflist type-option-list
  :short "Fixtype of lists of optional types."
  :elt-type type-option
  :true-listp t
  :elementp-of-nil t
  :pred type-option-listp)

(fty::defprod typed-local
  :short "Fixtype of the locals in scope, with their types."
  ((name string)
   (type type))
  :pred typed-localp)

(fty::deflist typed-local-list
  :short "Fixtype of lists of locals with their types."
  :elt-type typed-local
  :true-listp t
  :elementp-of-nil nil
  :pred typed-local-listp)

(fty::deftagsum coercion-input
  :short "Fixtype of the inputs of a coercion to a common type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type of an expression, such as a branch of an @('if'),
     or the unit type of a @('break') without a value,
     or of a block without a final operand that does not diverge.
     The two are merged differently (see @(tsee coerce-many-input))."))
  (:value ((type type)))
  (:unit ())
  :pred coercion-inputp)

(fty::deflist coercion-input-list
  :short "Fixtype of lists of inputs of coercions to a common type."
  :elt-type coercion-input
  :true-listp t
  :elementp-of-nil nil
  :pred coercion-input-listp)

(fty::defprod escape
  :short "Fixtype of the @('break')s that leave an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "A @('break') has its label, or the empty string if it has none,
     and the input of the coercion of the loop or labeled block
     that it leaves: the type of its value, or the unit type."))
  ((label string)
   (input coercion-input))
  :pred escapep)

(fty::deflist escape-list
  :short "Fixtype of lists of @('break')s that leave an expression."
  :elt-type escape
  :true-listp t
  :elementp-of-nil nil
  :pred escape-listp)

(fty::deftypes node-typings
  (fty::defprod node-typing
    :short "Fixtype of the typings of the nodes of a tree."
    :long
    (xdoc::topstring
     (xdoc::p
      "The typing of an expression, a statement, a block, or a match arm
       has its type, whether it diverges,
       the @('break')s that leave it, in the order of checking,
       and the typings of its parts, in the order of the tree
       (see @(tsee expression-typing-p))."))
    ((type type)
     (diverges bool)
     (escapes escape-list)
     (parts node-typing-list))
    :pred node-typingp
    :measure (two-nats-measure (acl2-count x) 1))
  (fty::deflist node-typing-list
    :short "Fixtype of lists of typings of nodes."
    :elt-type node-typing
    :true-listp t
    :elementp-of-nil nil
    :pred node-typing-listp
    :measure (two-nats-measure (acl2-count x) 0)))

(fty::defprod breakable
  :short "Fixtype of the loops and labeled blocks around an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "A loop or labeled block has its label,
     or the empty string if it has none, its kind,
     and the expected type of the values of the @('break')s that leave it,
     if there is one."))
  ((label string)
   (kind label-kind)
   (expected type-option))
  :pred breakablep)

(fty::deflist breakable-list
  :short "Fixtype of lists of loops and labeled blocks."
  :elt-type breakable
  :true-listp t
  :elementp-of-nil nil
  :pred breakable-listp)

(fty::defprod typing-env
  :short "Fixtype of the environments of typing."
  :long
  (xdoc::topstring
   (xdoc::p
    "The signatures of the items of the crate,
     the names of its structs and enumerations,
     the locals in scope, innermost first,
     the return type of the function,
     the loops and labeled blocks around, innermost first,
     and whether the rules for the operations beyond R0 apply
     (see @(tsee crate-operations-beyond-r0-p))."))
  ((sigs signatures)
   (structs str::string-list)
   (enums str::string-list)
   (locals typed-local-list)
   (return-type type)
   (breakables breakable-list)
   (beyond-r0 bool))
  :pred typing-envp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ typing
  :parents (type-system)
  :short "The judgment of typing for elaborated crates of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The judgment is on elaborated crates (see @(see type-system)):
     crates whose names are resolved (see @(see name-resolution)),
     whose integer literals have suffixes,
     whose @('let') statements have types,
     and whose patterns bind as they are written,
     with @('&') patterns and @('ref') bindings
     where the default binding modes would put them.
     So typing is syntax-directed.")
   (xdoc::p
    "The judgment relates each expression, block, statement, and match arm
     to a typing of it (see @(tsee node-typing)):
     its type, whether it diverges, the @('break')s that leave it,
     and the typings of its parts.
     It is given the environment and the expected type, if there is one,
     as rustc checks an expression with an expectation:
     the expected type decides the type of branches and of @('break')s
     that are coerced to a common type (see @(tsee coerce-many)),
     and the type of an empty array.")
   (xdoc::p
    "The rules are those of rustc 1.87.0 and 1.100.0,
     which agree on elaborated crates of R0 in the editions 2021 and 2024.
     They follow its checking of expressions:
     the coercions (see @(tsee coercible-p)),
     the built-in operators on the primitive types,
     the casts among the integer types, @('bool'), and @('char'),
     the automatic dereferences of field access and indexing,
     and the divergence of expressions of type @('!').
     An expression of type @('!') is accepted where a coercion is,
     but not as an operand of an operator.
     What rustc accepts only through the standard library,
     such as comparisons of tuples or of references,
     and what R0's types cannot express,
     such as a function used as a value
     or a cast of an enumeration to an integer,
     has no rule.
     An empty array has a rule only with an expected array type:
     rustc also accepts @('[][0usize]')
     where a use of its value gives the type of the elements."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Environments.

(define typed-local-list-lookup ((name stringp) (locals typed-local-listp))
  :returns (type? type-optionp)
  :short "The type of the innermost local with a name, if there is one."
  (b* (((when (endp locals)) nil)
       (entry (car locals)))
    (if (equal (typed-local->name entry) (acl2::str-fix name))
        (typed-local->type entry)
      (typed-local-list-lookup name (cdr locals)))))

(define env-add-locals ((locals typed-local-listp) (env typing-envp))
  :returns (new-env typing-envp)
  :short "Add locals to an environment, in front of the others."
  (if (endp locals)
      (typing-env-fix env)
    (b* ((env (env-add-locals (cdr locals) env)))
      (change-typing-env env
                         :locals (cons (typed-local-fix (car locals))
                                       (typing-env->locals env)))))
  :verify-guards :after-returns)

(define env-enter-breakable ((label stringp)
                             (kind label-kindp)
                             (expected type-optionp)
                             (env typing-envp))
  :returns (new-env typing-envp)
  :short "Enter a loop or a labeled block."
  (change-typing-env env
                     :breakables (cons (make-breakable :label label
                                                       :kind kind
                                                       :expected expected)
                                       (typing-env->breakables env))))

(define breakable-list-target ((label stringp)
                               (breakables breakable-listp))
  :returns (mv (found booleanp) (target breakablep))
  :short "The loop or labeled block that a @('break') leaves,
          or that a @('continue') continues:
          the innermost with its label, if it has one,
          or else the innermost loop."
  (b* (((when (endp breakables))
        (mv nil (make-breakable :label ""
                                :kind (label-kind-loop)
                                :expected nil)))
       (breakable (car breakables))
       (name (acl2::str-fix label))
       ((when (if (equal name "")
                  (not (label-kind-case (breakable->kind breakable) :block))
                (equal (breakable->label breakable) name)))
        (mv t (breakable-fix breakable))))
    (breakable-list-target label (cdr breakables)))
  :measure (acl2-count breakables))

(define env-function ((name stringp) (env typing-envp))
  :returns (mv (found booleanp) (sig function-signaturep))
  :short "The signature of a function of the crate, if there is one."
  (b* ((table (signatures->functions (typing-env->sigs env)))
       (name (acl2::str-fix name)))
    (if (omap::assoc name table)
        (mv t (omap::lookup name table))
      (mv nil (make-function-signature :parameters nil
                                       :return-type (type-unit))))))

(define env-struct ((name stringp) (env typing-envp))
  :returns (mv (found booleanp) (fields fieldsp))
  :short "The fields of a struct of the crate, if there is one."
  (b* ((table (signatures->structs (typing-env->sigs env)))
       (name (acl2::str-fix name)))
    (if (omap::assoc name table)
        (mv t (omap::lookup name table))
      (mv nil (fields-unit)))))

(define enum-variant-list-fields ((name stringp)
                                  (variants enum-variant-listp))
  :returns (mv (found booleanp) (fields fieldsp))
  :short "The fields of a variant with a name, if there is one."
  (b* (((when (endp variants)) (mv nil (fields-unit)))
       (variant (car variants)))
    (if (equal (enum-variant->name variant) (acl2::str-fix name))
        (mv t (enum-variant->fields variant))
      (enum-variant-list-fields name (cdr variants)))))

(define env-variant ((enum stringp) (variant stringp) (env typing-envp))
  :returns (mv (found booleanp) (fields fieldsp))
  :short "The fields of a variant of an enumeration of the crate,
          if there is one."
  (b* ((table (signatures->enums (typing-env->sigs env)))
       (enum (acl2::str-fix enum))
       ((unless (omap::assoc enum table)) (mv nil (fields-unit))))
    (enum-variant-list-fields variant (omap::lookup enum table))))

(define field-list-type ((name stringp) (fields field-listp))
  :returns (type? type-optionp)
  :short "The type of a named field, if there is one."
  (b* (((when (endp fields)) nil)
       (field (car fields)))
    (if (equal (field->name field) (acl2::str-fix name))
        (field->type field)
      (field-list-type name (cdr fields)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Coercions.

(define type-deref-chain-has-p ((type typep) (target typep))
  :returns (yes/no booleanp)
  :short "Check if a type, or a type that dereferencing it
          through references gives, is a type."
  :measure (type-count type)
  (or (equal (type-fix type) (type-fix target))
      (and (type-case type :reference)
           (type-deref-chain-has-p (type-reference->type type) target))))

(define coercible-p ((from typep) (to typep))
  :returns (yes/no booleanp)
  :short "Check if a type coerces to a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are rustc's coercions on R0's types:
     @('!') coerces to any type;
     a reference coerces to a reference
     whose referenced type is the referenced type of the first,
     or a type that dereferencing it through references gives,
     unless the first is shared and the second mutable;
     and a type coerces to itself.
     R0 has no slices, so no unsizing."))
  (cond ((type-case from :never) t)
        ((and (type-case from :reference)
              (type-case to :reference))
         (and (or (type-reference->mut from)
                  (not (type-reference->mut to)))
              (type-deref-chain-has-p (type-reference->type from)
                                      (type-reference->type to))))
        (t (equal (type-fix from) (type-fix to)))))

(define lub-type ((prev typep) (new typep))
  :returns (mv (okp booleanp) (merged typep))
  :short "The common type of the types of earlier expressions
          and of a new one, in a coercion to a common type."
  :long
  (xdoc::topstring
   (xdoc::p
    "As in rustc: the new type coerces to the earlier one,
     or else the earlier one to the new one."))
  (cond ((equal (type-fix prev) (type-fix new)) (mv t (type-fix prev)))
        ((coercible-p new prev) (mv t (type-fix prev)))
        ((coercible-p prev new) (mv t (type-fix new)))
        (t (mv nil (type-fix prev)))))

(define coerce-many-input ((merged type-optionp)
                           (expected type-optionp)
                           (input coercion-inputp))
  :returns (mv (okp booleanp) (new-merged type-optionp))
  :short "Merge an input into a coercion to a common type."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('CoerceMany').
     @('merged') is the common type so far,
     or @('nil') while it is not known:
     before the first input that is not of type @('!'),
     when there is no expected type.
     The first input is coerced to the expected type, if there is one.
     The unit type of a @('break') without a value,
     or of a block without a final operand,
     must be the common type, without coercion."))
  (b* ((merged (type-option-fix merged))
       (expected (type-option-fix expected)))
    (coercion-input-case
     input
     :value (b* ((type input.type))
              (cond (merged (lub-type merged type))
                    (expected (if (coercible-p type expected)
                                  (mv t expected)
                                (mv nil nil)))
                    ((type-case type :never) (mv t nil))
                    (t (mv t type))))
     :unit (b* ((target (or merged expected)))
             (cond ((not target) (mv t (type-unit)))
                   ((equal target (type-unit)) (mv t target))
                   (t (mv nil nil)))))))

(define coerce-many-inputs ((inputs coercion-input-listp)
                            (merged type-optionp)
                            (expected type-optionp))
  :returns (mv (okp booleanp) (new-merged type-optionp))
  :short "Merge inputs into a coercion to a common type, in order."
  (b* (((when (endp inputs)) (mv t (type-option-fix merged)))
       ((mv okp merged) (coerce-many-input merged expected (car inputs)))
       ((unless okp) (mv nil nil)))
    (coerce-many-inputs (cdr inputs) merged expected)))

(define coerce-many ((inputs coercion-input-listp) (expected type-optionp))
  :returns (mv (okp booleanp) (type typep))
  :short "The common type of the inputs of a coercion to a common type."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without inputs, or with only inputs of type @('!')
     and no expected type, the type is @('!').
     In the second case rustc gives the type an inference variable,
     which other constraints may fix,
     and otherwise falls back to @('()') or @('!'),
     depending on the version and the edition;
     an elaborated crate states the types of its @('let')s,
     so the fallback matters only to expressions
     whose type nothing uses."))
  (b* (((mv okp merged) (coerce-many-inputs inputs nil expected))
       ((unless okp) (mv nil (type-never))))
    (mv t (type-option-case merged
                            :some merged.val
                            :none (type-never)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Operators, casts, and Copy.

(define arithmetic-or-logical-type
  ((op rust$::arithmetic-or-logical-operatorp) (left typep) (right typep))
  :returns (type? type-optionp)
  :short "The type of a built-in arithmetic or logical operation,
          if there is one."
  :long
  (xdoc::topstring
   (xdoc::p
    "Arithmetic on two operands of one integer type;
     bitwise operators on two operands of one integer type,
     or on two @('bool')s;
     shifts on any two integer types, of the type of the left operand."))
  (b* ((left (type-fix left))
       (right (type-fix right)))
    (rust$::arithmetic-or-logical-operator-case
     op
     :shl (and (type-case left :integer) (type-case right :integer) left)
     :shr (and (type-case left :integer) (type-case right :integer) left)
     :bit-and (and (equal left right)
                   (or (type-case left :integer) (type-case left :bool))
                   left)
     :bit-or (and (equal left right)
                  (or (type-case left :integer) (type-case left :bool))
                  left)
     :bit-xor (and (equal left right)
                   (or (type-case left :integer) (type-case left :bool))
                   left)
     :otherwise (and (equal left right) (type-case left :integer) left))))

(define comparison-operands-p ((left typep) (right typep))
  :returns (yes/no booleanp)
  :short "Check if two types are those of the operands
          of a built-in comparison:
          one integer type, @('bool'), or @('char')."
  (and (equal (type-fix left) (type-fix right))
       (or (type-case left :integer)
           (type-case left :bool)
           (type-case left :char))))

(define negation-type ((op rust$::negation-operatorp) (operand typep))
  :returns (type? type-optionp)
  :short "The type of a built-in negation, if there is one:
          @('-') on a signed integer type,
          and @('!') on an integer type or @('bool')."
  (rust$::negation-operator-case
   op
   :neg (and (type-case operand :integer)
             (integer-type-signedp (type-integer->type operand))
             (type-fix operand))
   :not (and (or (type-case operand :integer) (type-case operand :bool))
             (type-fix operand))))

(define cast-allowed-p ((from typep) (to typep))
  :returns (yes/no booleanp)
  :short "Check if a cast from a type to a type is one of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cast that is a coercion;
     a cast of an integer type, @('bool'), or @('char')
     to an integer type;
     and a cast of @('u8') to @('char').
     rustc also casts enumerations without fields to integer types,
     which R0 leaves out (see @(tsee enum-cast-library-p))."))
  (or (coercible-p from to)
      (and (type-case to :integer)
           (or (type-case from :integer)
               (type-case from :bool)
               (type-case from :char)))
      (and (type-case to :char)
           (equal (type-fix from) (type-integer (integer-type-u8))))))

(defines type-copy
  :short "Check if types are @('Copy')."
  :long
  (xdoc::topstring
   (xdoc::p
    "In R0: the integer types, @('bool'), @('char'), @('!'),
     shared references, and tuples and arrays of these.
     No struct or enumeration is @('Copy'), since R0 has no derives."))

  (define type-copy-p ((type typep))
    :returns (yes/no booleanp)
    :measure (type-count type)
    (type-case type
               :integer t
               :bool t
               :char t
               :never t
               :reference (not type.mut)
               :tuple (type-list-copy-p type.elements)
               :array (type-copy-p type.type)
               :struct nil
               :enum nil))

  (define type-list-copy-p ((types type-listp))
    :returns (yes/no booleanp)
    :measure (type-list-count types)
    (or (endp types)
        (and (type-copy-p (car types))
             (type-list-copy-p (cdr types)))))

  ///

  (fty::deffixequiv-mutual type-copy))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The operations beyond R0:
; what the standard library defines on the types of R0,
; and the casts of enumerations without fields.

(define type-shared-referent ((type typep))
  :returns (referent typep)
  :short "The referenced type of a shared reference, or the type itself."
  (if (and (type-case type :reference)
           (not (type-reference->mut type)))
      (type-reference->type type)
    (type-fix type)))

(define arithmetic-or-logical-library-type
  ((op rust$::arithmetic-or-logical-operatorp) (left typep) (right typep))
  :returns (type? type-optionp)
  :short "The type of an arithmetic or logical operation
          that the standard library defines on operands of these types,
          if there is one:
          @('&T op U'), @('T op &U'), and @('&T op &U'),
          with shared references,
          where the built-in operation has @('T op U')."
  (and (or (type-case left :reference) (type-case right :reference))
       (arithmetic-or-logical-type op
                                   (type-shared-referent left)
                                   (type-shared-referent right))))

(define compound-assignment-library-p
  ((op rust$::arithmetic-or-logical-operatorp) (left typep) (right typep))
  :returns (yes/no booleanp)
  :short "Check if the standard library defines a compound assignment
          on operands of these types:
          @('T op= &U'), with a shared reference,
          where the built-in operation has @('T op U')."
  (and (not (type-case left :reference))
       (type-case right :reference)
       (not (type-reference->mut right))
       (arithmetic-or-logical-type op left (type-reference->type right))
       t))

(define negation-library-type ((op rust$::negation-operatorp)
                               (operand typep))
  :returns (type? type-optionp)
  :short "The type of a negation that the standard library defines
          on an operand of this type, if there is one:
          @('!') on @('!'),
          and @('-') or @('!') on @('&T'), a shared reference,
          where the built-in negation has @('T')."
  (cond ((and (rust$::negation-operator-case op :not)
              (type-case operand :never))
         (type-never))
        ((and (type-case operand :reference)
              (not (type-reference->mut operand)))
         (negation-type op (type-reference->type operand)))
        (t nil)))

(defines comparable-types
  :short "Check if the standard library compares values of two types."
  :long
  (xdoc::topstring
   (xdoc::p
    "The primitive types that the built-in comparisons have,
     references of any mutability to comparable types,
     tuples of comparable types (among them @('()')),
     arrays of one length of comparable types,
     and any type but a struct or an enumeration on the left of @('!').
     In a comparison whose right operand diverges, as @('1u8 == return'),
     rustc finds the type of that operand
     from the implementations of @('PartialEq') for the left one,
     if there is only one:
     rustc 1.87.0 and 1.100.0 accept that comparison,
     and reject @('&1u8 == return') (E0277)."))

  (define comparable-types-p ((left typep) (right typep))
    :returns (yes/no booleanp)
    :measure (type-count left)
    (cond ((comparison-operands-p left right) t)
          ((and (type-case right :never)
                (not (type-case left :struct))
                (not (type-case left :enum)))
           t)
          ((and (type-case left :reference) (type-case right :reference))
           (comparable-types-p (type-reference->type left)
                               (type-reference->type right)))
          ((and (type-case left :tuple) (type-case right :tuple))
           (comparable-type-lists-p (type-tuple->elements left)
                                    (type-tuple->elements right)))
          ((and (type-case left :array) (type-case right :array))
           (and (equal (type-array->length left) (type-array->length right))
                (comparable-types-p (type-array->type left)
                                    (type-array->type right))))
          (t nil)))

  (define comparable-type-lists-p ((left type-listp) (right type-listp))
    :returns (yes/no booleanp)
    :measure (type-list-count left)
    (if (endp left)
        (endp right)
      (and (consp right)
           (comparable-types-p (car left) (car right))
           (comparable-type-lists-p (cdr left) (cdr right))))))

(define enum-variant-list-fieldless-p ((variants enum-variant-listp))
  :returns (yes/no booleanp)
  :short "Check if variants have no fields."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('is_payloadfree'), a variant without fields is
     @('A'), @('A()'), or @('A {}')."))
  (b* (((when (endp variants)) t)
       (fields (enum-variant->fields (car variants))))
    (and (fields-case fields
                      :named (endp fields.fields)
                      :tuple (endp fields.types)
                      :unit t)
         (enum-variant-list-fieldless-p (cdr variants)))))

(define enum-cast-library-p ((from typep) (to typep) (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if a cast is one of an enumeration whose variants
          have no fields to an integer type,
          which rustc has and R0 leaves out."
  (b* (((unless (and (type-case from :enum) (type-case to :integer))) nil)
       (table (signatures->enums (typing-env->sigs env)))
       (name (type-enum->name from))
       ((unless (omap::assoc name table)) nil))
    (enum-variant-list-fieldless-p (omap::lookup name table))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals and paths.

(define int-lit-type ((lit rust$::int-litp))
  :returns (type? type-optionp)
  :short "The type of an integer literal, given by its suffix,
          if it has the suffix of an integer type
          and is not too large (see @(tsee literal-value-too-large-p))."
  (b* ((type? (integer-type-from-name (rust$::int-lit->suffix lit))))
    (and type?
         (not (literal-value-too-large-p (rust$::int-lit-value lit)))
         (type-integer type?))))

(define literal-type ((literal rust$::literalp))
  :returns (type? type-optionp)
  :short "The type of a literal of an elaborated crate, if it has one."
  :long
  (xdoc::topstring
   (xdoc::p
    "An integer literal has the type of its suffix,
     which elaboration writes;
     @('true') and @('false') are of type @('bool'),
     and a character literal is of type @('char').
     The lexer rejects a character literal such as @(''\\u{D800}''),
     which is not that of a character;
     the judgment of typing checks this as well,
     as it does for the names of locals
     (see @(tsee typed-local-list-names-valid-p))."))
  (rust$::literal-case
   literal
   :bool (type-bool)
   :lit (b* ((lit literal.lit))
          (rust$::lit-case
           lit
           :int (int-lit-type lit.int)
           :char (and (not (rust$::char-lit->byte lit.char))
                      (equal (rust$::char-lit->suffix lit.char) "")
                      (char-code-value-p (char-lit-code lit.char))
                      (type-char))
           :otherwise nil))))

(define path-local-name ((path rust$::path-expressionp))
  :returns (name stringp)
  :short "The name of a path that is one identifier,
          or the empty string if it is not."
  :long
  (xdoc::topstring
   (xdoc::p
    "In a crate whose names are resolved,
     such a path in an expression is a local:
     resolution writes the items as paths from @('crate')."))
  (b* (((unless (rust$::path-expression-case path :path-in-expression)) "")
       (names? (path-in-expression-names
                (rust$::path-expression-path-in-expression->path path))))
    (if (and names?
             (path-names-case names? :name)
             (not (path-names-name->crate names?)))
        (path-names-name->name names?)
      "")))

(define local-path-expression ((name rust$::identifierp))
  :returns (expr rust$::expressionp)
  :short "The expression that is the name of a local."
  (b* ((info (rust$::irr-node-info)))
    (rust$::make-expression-path-expression
     :info info
     :attrs nil
     :path (rust$::path-expression-path-in-expression
            (rust$::make-path-in-expression
             :info info
             :leading-colons nil
             :segments (list (rust$::make-path-expr-segment
                              :info info
                              :ident (rust$::path-ident-segment-identifier
                                      name)
                              :generic-args nil
                              :type-path-fn nil)))))))

(define expression-place-p ((expr rust$::expressionp) (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a place, for an assignment."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('is_syntactic_place_expr'):
     a local, a dereference, a field, a tuple index, an index,
     or one of these in parentheses."))
  :measure (rust$::expression-count expr)
  (rust$::expression-case
   expr
   :path-expression (b* ((name (path-local-name expr.path)))
                      (and (not (equal name ""))
                           (typed-local-list-lookup
                            name (typing-env->locals env))
                           t))
   :dereference-expression t
   :field-expression t
   :tuple-indexing-expression t
   :index-expression t
   :grouped-expression (expression-place-p expr.expression env)
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Fields.

(define tuple-index-value ((index rust$::tuple-indexp))
  :returns (value? nat-optionp)
  :short "The index of the field that a tuple index names, if it names one."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc compares a tuple index with the names of the fields
     as it is written:
     it names the field of an index
     only if its digits are the decimal numeral of the index.
     So @('s.0x1'), @('s.01'), @('s.1_'), @('S { 0b1: 10 }'),
     and the pattern @('S { 0x1: b, .. }') name no field
     (rustc 1.87.0 and 1.100.0: errors E0609, E0560, and E0026)."))
  (b* ((lit (rust$::tuple-index->literal index))
       ((unless (rust$::lit-case lit :int)) nil)
       (int (rust$::lit-int->int lit))
       (value (rust$::int-lit-value int)))
    (and (rust$::radix-case (rust$::int-lit->radix int) :dec)
         (equal (rust$::int-lit->digits int) (str::nat-to-dec-string value))
         value)))

(define fields-named-type ((name stringp) (fields fieldsp))
  :returns (type? type-optionp)
  :short "The type of a named field, if there is one."
  (fields-case fields
               :named (field-list-type name fields.fields)
               :tuple nil
               :unit nil))

(define fields-positional-type ((index nat-optionp) (fields fieldsp))
  :returns (type? type-optionp)
  :short "The type of a positional field, if there is one,
          given its index, or none for a tuple index that names no field
          (see @(tsee tuple-index-value))."
  (b* ((index (acl2::nat-option-fix index)))
    (fields-case fields
                 :named nil
                 :tuple (and (natp index)
                             (< (lnfix index) (len fields.types))
                             (type-fix (nth (lnfix index) fields.types)))
                 :unit nil)))

(define field-list-names ((fields field-listp))
  :returns (names string-listp)
  :short "The names of named fields."
  (if (endp fields)
      nil
    (cons (field->name (car fields))
          (field-list-names (cdr fields)))))

(define type-list-indices ((index natp) (types type-listp))
  :returns (keys nat-listp)
  :short "The indices of types in a list, from an index on."
  (if (endp types)
      nil
    (cons (lnfix index)
          (type-list-indices (1+ (lnfix index)) (cdr types)))))

(define fields-keys ((fields fieldsp))
  :returns (keys true-listp)
  :short "The keys of the fields:
          the names of named fields, and the indices of positional fields."
  (fields-case fields
               :named (field-list-names fields.fields)
               :tuple (type-list-indices 0 fields.types)
               :unit nil))

(define path-in-expression-item ((path rust$::path-in-expressionp)
                                 (env typing-envp))
  :returns (mv (found booleanp) (type typep) (fields fieldsp))
  :short "The type and the fields of the struct or of the variant
          that a path from @('crate') names, if it names one."
  (b* ((names? (path-in-expression-names path))
       ((unless names?) (mv nil (type-unit) (fields-unit))))
    (path-names-case
     names?
     :name (b* (((unless names?.crate) (mv nil (type-unit) (fields-unit)))
                ((mv found fields) (env-struct names?.name env)))
             (mv found (make-type-struct :name names?.name) fields))
     :variant (b* (((unless names?.crate) (mv nil (type-unit) (fields-unit)))
                   ((mv found fields)
                    (env-variant names?.enum names?.variant env)))
                (mv found (make-type-enum :name names?.enum) fields)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(define binding-type ((ref booleanp) (mut booleanp) (type typep))
  :returns (new-type typep)
  :short "The type of a binding of a value of a type:
          the type, or a reference to it for a @('ref') binding."
  (if ref
      (make-type-reference :mut mut :type type)
    (type-fix type)))

(define pattern-rest-p ((pattern rust$::patternp))
  :returns (yes/no booleanp)
  :short "Check if a pattern is @('..')."
  (b* ((alts (rust$::pattern->alternatives pattern)))
    (and (consp alts)
         (endp (cdr alts))
         (rust$::pattern-no-top-alt-case (car alts) :rest-pattern))))

(define pattern-rest-binding ((pattern rust$::patternp))
  :returns (mv (yes/no booleanp)
               (name stringp)
               (ref booleanp)
               (mut booleanp))
  :short "Check if a pattern binds @('..'), as in @('x @ ..'),
          and return its name and whether it has @('ref') and @('mut')."
  (b* ((alts (rust$::pattern->alternatives pattern))
       ((unless (and (consp alts) (endp (cdr alts)))) (mv nil "" nil nil))
       (alt (car alts))
       ((unless (rust$::pattern-no-top-alt-case alt :identifier-pattern))
        (mv nil "" nil nil))
       (sub (rust$::identifier-pattern->subpattern alt))
       ((unless (rust$::pattern-no-top-alt-option-case sub :some))
        (mv nil "" nil nil))
       ((unless (rust$::pattern-no-top-alt-case
                 (rust$::pattern-no-top-alt-option-some->val sub)
                 :rest-pattern))
        (mv nil "" nil nil)))
    (mv t
        (rust$::identifier->name (rust$::identifier-pattern->name alt))
        (rust$::identifier-pattern->ref alt)
        (rust$::identifier-pattern->mut alt))))

(define pattern-rest-binding-p ((pattern rust$::patternp))
  :returns (yes/no booleanp)
  :short "Check if a pattern binds @('..'), as in @('x @ ..')."
  (b* (((mv yes/no & & &) (pattern-rest-binding pattern)))
    yes/no))

(define pattern-list-rest-count ((patterns rust$::pattern-listp))
  :returns (count natp)
  :short "The number of patterns that are @('..') or bind it."
  (if (endp patterns)
      0
    (+ (if (or (pattern-rest-p (car patterns))
               (pattern-rest-binding-p (car patterns)))
           1
         0)
       (pattern-list-rest-count (cdr patterns)))))

(define type-list-last ((m natp) (types type-listp))
  :returns (suffix type-listp)
  :short "The last types of a list, as many as a number,
          or all of them if there are fewer."
  (if (or (endp types) (<= (len types) (lnfix m)))
      (type-list-fix types)
    (type-list-last m (cdr types)))
  :measure (acl2-count types))

(define struct-pattern-field-key ((field rust$::struct-pattern-fieldp))
  :returns (key (or (stringp key) (natp key) (null key))
                :rule-classes :type-prescription)
  :short "The key of the field of a struct pattern:
          its name, or its index,
          or @('nil') for a tuple index that names no field
          (see @(tsee tuple-index-value))."
  (rust$::struct-pattern-field-case
   field
   :tuple-index (tuple-index-value field.index)
   :identifier (rust$::identifier->name field.name)
   :shorthand (rust$::identifier->name field.name)
   :tuple-index-shorthand (tuple-index-value field.index)))

(define struct-pattern-field-list-keys
  ((fields rust$::struct-pattern-field-listp))
  :returns (keys true-listp)
  :short "Lift @(tsee struct-pattern-field-key) to lists."
  (if (endp fields)
      nil
    (cons (struct-pattern-field-key (car fields))
          (struct-pattern-field-list-keys (cdr fields)))))

(defines pattern-binding-types
  :short "The locals that patterns bind, with their types,
          when they are matched against values of a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are in the order of the patterns.
     An alternative binds the locals of its first alternative:
     the judgment of typing requires the others to bind the same,
     with the same types.
     The results for patterns that do not have the type do not matter."))
  :flag-local nil

  (define pattern-binding-types ((pattern rust$::patternp)
                                 (type typep)
                                 (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::pattern-count pattern)
    (b* ((alternatives (rust$::pattern->alternatives pattern)))
      (if (consp alternatives)
          (pattern-no-top-alt-binding-types (car alternatives) type env)
        nil)))

  (define pattern-no-top-alt-binding-types
    ((pattern rust$::pattern-no-top-altp) (type typep) (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern
     (cons (make-typed-local :name (rust$::identifier->name pattern.name)
                             :type (binding-type pattern.ref pattern.mut type))
           (pattern-no-top-alt-option-binding-types pattern.subpattern
                                                    type
                                                    env))
     :reference-pattern
     (b* ((inner (if (type-case type :reference)
                     (type-reference->type type)
                   (type-unit)))
          (inner (if (and pattern.and-and (type-case inner :reference))
                     (type-reference->type inner)
                   inner)))
       (pattern-no-top-alt-binding-types pattern.pattern inner env))
     :struct-pattern
     (b* (((mv & & fields) (path-in-expression-item pattern.path env)))
       (struct-pattern-field-list-binding-types pattern.fields fields env))
     :tuple-struct-pattern
     (b* (((mv & & fields) (path-in-expression-item pattern.path env))
          (types (fields-case fields :tuple fields.types :otherwise nil)))
       (tuple-pattern-list-binding-types pattern.items types env))
     :tuple-pattern
     (tuple-pattern-list-binding-types pattern.items
                                       (if (type-case type :tuple)
                                           (type-tuple->elements type)
                                         nil)
                                       env)
     :grouped-pattern (pattern-binding-types pattern.pattern type env)
     :slice-pattern
     (b* (((unless (type-case type :array)) nil)
          ((type-array array) type)
          (rest-type (make-type-array
                      :type array.type
                      :length (nfix (- array.length
                                       (1- (len pattern.items)))))))
       (slice-pattern-list-binding-types pattern.items
                                         array.type
                                         rest-type
                                         env))
     :otherwise nil))

  (define pattern-no-top-alt-option-binding-types
    ((pattern? rust$::pattern-no-top-alt-optionp)
     (type typep)
     (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-binding-types pattern?.val type env)
     :none nil))

  (define tuple-pattern-list-binding-types ((patterns rust$::pattern-listp)
                                            (types type-listp)
                                            (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) nil)
         ((when (pattern-rest-p (car patterns)))
          (tuple-pattern-list-binding-types
           (cdr patterns)
           (type-list-last (len (cdr patterns)) types)
           env)))
      (append (pattern-binding-types (car patterns)
                                     (if (consp types)
                                         (car types)
                                       (type-unit))
                                     env)
              (tuple-pattern-list-binding-types (cdr patterns)
                                                (if (consp types)
                                                    (cdr types)
                                                  nil)
                                                env))))

  (define slice-pattern-list-binding-types ((patterns rust$::pattern-listp)
                                            (elem typep)
                                            (rest-type typep)
                                            (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) nil)
         ((mv rest-binding name ref mut)
          (pattern-rest-binding (car patterns)))
         ((when rest-binding)
          (cons (make-typed-local :name name
                                  :type (binding-type ref mut rest-type))
                (slice-pattern-list-binding-types (cdr patterns)
                                                  elem
                                                  rest-type
                                                  env)))
         ((when (pattern-rest-p (car patterns)))
          (slice-pattern-list-binding-types (cdr patterns)
                                            elem
                                            rest-type
                                            env)))
      (append (pattern-binding-types (car patterns) elem env)
              (slice-pattern-list-binding-types (cdr patterns)
                                                elem
                                                rest-type
                                                env))))

  (define struct-pattern-field-binding-types
    ((field rust$::struct-pattern-fieldp) (fields fieldsp) (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (b* ((type? (fields-positional-type (tuple-index-value field.index)
                                         fields)))
       (pattern-binding-types field.pattern
                              (if type?
                                  (type-option-some->val type?)
                                (type-unit))
                              env))
     :identifier
     (b* ((type? (fields-named-type (rust$::identifier->name field.name)
                                    fields)))
       (pattern-binding-types field.pattern
                              (if type?
                                  (type-option-some->val type?)
                                (type-unit))
                              env))
     :shorthand
     (b* ((name (rust$::identifier->name field.name))
          (type? (fields-named-type name fields)))
       (list (make-typed-local
              :name name
              :type (binding-type field.ref
                                  field.mut
                                  (if type?
                                      (type-option-some->val type?)
                                    (type-unit))))))
     :tuple-index-shorthand nil))

  (define struct-pattern-field-list-binding-types
    ((fields rust$::struct-pattern-field-listp)
     (item-fields fieldsp)
     (env typing-envp))
    :returns (locals typed-local-listp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (b* (((when (endp fields)) nil))
      (append (struct-pattern-field-binding-types (car fields) item-fields env)
              (struct-pattern-field-list-binding-types (cdr fields)
                                                       item-fields
                                                       env))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual pattern-binding-types))

(define typed-local-list-included-p ((locals1 typed-local-listp)
                                     (locals2 typed-local-listp))
  :returns (yes/no booleanp)
  :short "Check if each local of a list has its type in another list."
  (or (endp locals1)
      (b* ((entry (car locals1)))
        (and (equal (typed-local-list-lookup (typed-local->name entry)
                                             locals2)
                    (typed-local->type entry))
             (typed-local-list-included-p (cdr locals1) locals2)))))

(define typed-local-list-names ((locals typed-local-listp))
  :returns (names string-listp)
  :short "The names of some locals."
  (if (endp locals)
      nil
    (cons (typed-local->name (car locals))
          (typed-local-list-names (cdr locals)))))

(define typed-local-list-names-valid-p ((locals typed-local-listp))
  :returns (yes/no booleanp)
  :short "Check if the names of the locals that a pattern binds are valid:
          they are distinct (rustc's error E0416), and none is empty."
  :long
  (xdoc::topstring
   (xdoc::p
    "Resolution checks that a pattern binds each name once
     (see @(tsee pattern-bindings-valid-p)),
     and the text of a crate has no empty name.
     The judgment of typing checks both as well,
     since its rules rely on them:
     an environment gives one type to each name,
     and the empty name stands for a path that is not a local
     (see @(tsee path-local-name))."))
  (b* ((names (typed-local-list-names locals)))
    (and (no-duplicatesp-equal names)
         (not (member-equal "" names)))))

(define pattern-no-top-alt-list-same-binding-types-p
  ((patterns rust$::pattern-no-top-alt-listp)
   (locals typed-local-listp)
   (type typep)
   (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if alternatives bind the locals of a list,
          with their types."
  :long
  (xdoc::topstring
   (xdoc::p
    "Resolution checks that the alternatives bind the same names
     (see @(tsee pattern-bindings-valid-p));
     this checks their types (rustc's error E0308).
     Each alternative binds each name once
     (see @(tsee typed-local-list-names-valid-p)),
     so if it binds as many locals as the list has,
     each of them with its type in the list,
     then it binds all of the list."))
  (or (endp patterns)
      (b* ((locals1 (pattern-no-top-alt-binding-types (car patterns) type env)))
        (and (= (len locals1) (len locals))
             (typed-local-list-included-p locals1 locals)
             (pattern-no-top-alt-list-same-binding-types-p (cdr patterns)
                                                           locals
                                                           type
                                                           env)))))

(define literal-pattern-typing-p ((negative booleanp)
                                  (literal rust$::literalp)
                                  (type typep))
  :returns (yes/no booleanp)
  :short "Check if a literal in a pattern, possibly negated, has a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A negated literal has a signed integer type:
     rustc rejects @('-1u8') in a pattern (error E0277)."))
  (b* ((type? (literal-type literal)))
    (and type?
         (equal type? (type-fix type))
         (or (not negative)
             (and (type-case type :integer)
                  (integer-type-signedp (type-integer->type type))))
         t)))

(define range-pattern-bound-typing-p ((bound rust$::range-pattern-boundp)
                                      (type typep))
  :returns (yes/no booleanp)
  :short "Check if a bound of a range pattern has a type."
  (rust$::range-pattern-bound-case
   bound
   :literal (literal-pattern-typing-p bound.negative bound.literal type)
   :path-expression nil))

(define range-pattern-type-p ((type typep))
  :returns (yes/no booleanp)
  :short "Check if a type is that of a range pattern:
          an integer type or @('char') (rustc's error E0029)."
  (or (type-case type :integer)
      (type-case type :char)))

(defines pattern-typing
  :short "The judgment of typing for patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern is checked against the type of the values it matches.
     In an elaborated crate, patterns bind as they are written:
     a reference is matched by a reference pattern,
     and a struct by a struct pattern, never the other way.
     So a pattern has a type when its form is that of the type:
     a tuple pattern a tuple type, with as many items
     (or fewer, with @('..'));
     a struct or tuple-struct pattern the type of its struct or enumeration,
     with fields of the struct or of the variant
     (each named at most once, rustc's error E0025;
     all of them, without @('..'), E0027);
     a slice pattern an array type, with as many items
     (or fewer, with @('..'), which can be bound);
     a reference pattern a reference type with the same mutability;
     a literal or range pattern the type of its literals.
     A pattern binds each local once
     (see @(tsee typed-local-list-names-valid-p)),
     and the alternatives of a pattern bind the same locals,
     with the same types."))
  :flag-local nil

  (define pattern-typing-p ((pattern rust$::patternp)
                            (type typep)
                            (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (b* ((alternatives (rust$::pattern->alternatives pattern)))
      (and (consp alternatives)
           (pattern-no-top-alt-list-typing-p alternatives type env)
           (pattern-no-top-alt-list-same-binding-types-p
            (cdr alternatives)
            (pattern-no-top-alt-binding-types (car alternatives) type env)
            type
            env))))

  (define pattern-no-top-alt-typing-p ((pattern rust$::pattern-no-top-altp)
                                       (type typep)
                                       (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (and
     (typed-local-list-names-valid-p
      (pattern-no-top-alt-binding-types pattern type env))
     (rust$::pattern-no-top-alt-case
      pattern
      :literal-pattern (literal-pattern-typing-p pattern.negative
                                                 pattern.literal
                                                 type)
      :identifier-pattern (pattern-no-top-alt-option-typing-p
                           pattern.subpattern type env)
      :wildcard-pattern t
      :rest-pattern nil
      :reference-pattern
      (b* (((unless (type-case type :reference)) nil)
           (outer-mut (type-reference->mut type))
           (inner (type-reference->type type)))
        (if pattern.and-and
            (and (not outer-mut)
                 (type-case inner :reference)
                 (equal (type-reference->mut inner) pattern.mut)
                 (pattern-no-top-alt-typing-p pattern.pattern
                                              (type-reference->type inner)
                                              env))
          (and (equal outer-mut pattern.mut)
               (pattern-no-top-alt-typing-p pattern.pattern inner env))))
      :struct-pattern
      (b* (((mv found item-type fields)
            (path-in-expression-item pattern.path env))
           (keys (struct-pattern-field-list-keys pattern.fields)))
        (and found
             (equal item-type (type-fix type))
             (no-duplicatesp-equal keys)
             (or pattern.et-cetera
                 (subsetp-equal (fields-keys fields) keys))
             (struct-pattern-field-list-typing-p pattern.fields fields env)))
      :tuple-struct-pattern
      (b* (((mv found item-type fields)
            (path-in-expression-item pattern.path env)))
        (and found
             (equal item-type (type-fix type))
             (fields-case fields :tuple)
             (tuple-pattern-list-typing-p pattern.items
                                          (fields-tuple->types fields)
                                          env)))
      :tuple-pattern
      (and (type-case type :tuple)
           (tuple-pattern-list-typing-p pattern.items
                                        (type-tuple->elements type)
                                        env))
      :grouped-pattern (pattern-typing-p pattern.pattern type env)
      :slice-pattern
      (b* (((unless (type-case type :array)) nil)
           (elem (type-array->type type))
           (length (type-array->length type))
           (count (pattern-list-rest-count pattern.items))
           (n (len pattern.items)))
        (and (<= count 1)
             (if (= count 0)
                 (= n length)
               (<= (1- n) length))
             (slice-pattern-list-typing-p pattern.items elem env)))
      :path-pattern
      (b* (((unless (rust$::path-expression-case pattern.path
                                                 :path-in-expression))
            nil)
           ((mv found item-type fields)
            (path-in-expression-item
             (rust$::path-expression-path-in-expression->path pattern.path)
             env)))
        (and found
             (equal item-type (type-fix type))
             (fields-case fields :unit)))
      :macro-invocation nil
      :range-exclusive-pattern
      (and (range-pattern-type-p type)
           (range-pattern-bound-typing-p pattern.lower type)
           (range-pattern-bound-typing-p pattern.upper type))
      :range-inclusive-pattern
      (and (range-pattern-type-p type)
           (range-pattern-bound-typing-p pattern.lower type)
           (range-pattern-bound-typing-p pattern.upper type))
      :range-from-pattern
      (and (range-pattern-type-p type)
           (range-pattern-bound-typing-p pattern.lower type))
      :range-to-exclusive-pattern
      (and (range-pattern-type-p type)
           (range-pattern-bound-typing-p pattern.upper type))
      :range-to-inclusive-pattern
      (and (range-pattern-type-p type)
           (range-pattern-bound-typing-p pattern.upper type))
      :obsolete-range-pattern nil)))

  (define pattern-no-top-alt-option-typing-p
    ((pattern? rust$::pattern-no-top-alt-optionp)
     (type typep)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-typing-p pattern?.val type env)
     :none t))

  (define pattern-no-top-alt-list-typing-p
    ((patterns rust$::pattern-no-top-alt-listp)
     (type typep)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (or (endp patterns)
        (and (pattern-no-top-alt-typing-p (car patterns) type env)
             (pattern-no-top-alt-list-typing-p (cdr patterns) type env))))

  (define tuple-pattern-list-typing-p ((patterns rust$::pattern-listp)
                                       (types type-listp)
                                       (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) (endp types))
         ((when (pattern-rest-p (car patterns)))
          (b* ((after (cdr patterns)))
            (and (<= (len after) (len types))
                 (= (pattern-list-rest-count after) 0)
                 (tuple-pattern-list-typing-p after
                                              (type-list-last (len after)
                                                              types)
                                              env)))))
      (and (consp types)
           (pattern-typing-p (car patterns) (car types) env)
           (tuple-pattern-list-typing-p (cdr patterns) (cdr types) env))))

  (define slice-pattern-list-typing-p ((patterns rust$::pattern-listp)
                                       (elem typep)
                                       (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    (or (endp patterns)
        (and (or (pattern-rest-p (car patterns))
                 (pattern-rest-binding-p (car patterns))
                 (pattern-typing-p (car patterns) elem env))
             (slice-pattern-list-typing-p (cdr patterns) elem env))))

  (define struct-pattern-field-typing-p ((field rust$::struct-pattern-fieldp)
                                         (fields fieldsp)
                                         (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (b* ((type? (fields-positional-type (tuple-index-value field.index)
                                         fields)))
       (and type?
            (pattern-typing-p field.pattern
                              (type-option-some->val type?)
                              env)))
     :identifier
     (b* ((type? (fields-named-type (rust$::identifier->name field.name)
                                    fields)))
       (and type?
            (pattern-typing-p field.pattern
                              (type-option-some->val type?)
                              env)))
     :shorthand (and (fields-named-type (rust$::identifier->name field.name)
                                        fields)
                     t)
     :tuple-index-shorthand nil))

  (define struct-pattern-field-list-typing-p
    ((fields rust$::struct-pattern-field-listp)
     (item-fields fieldsp)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (or (endp fields)
        (and (struct-pattern-field-typing-p (car fields) item-fields env)
             (struct-pattern-field-list-typing-p (cdr fields)
                                                 item-fields
                                                 env))))

  ///

  (fty::deffixequiv-mutual pattern-typing))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Typings of parts.

(define default-node-typing ()
  :returns (typing node-typingp)
  :short "A typing for a part that is missing."
  (make-node-typing :type (type-unit) :diverges nil :escapes nil :parts nil))

(define part-0 ((parts node-typing-listp))
  :returns (typing node-typingp)
  :short "The first of some typings of parts,
          or a default one if there is none."
  (if (consp parts)
      (node-typing-fix (car parts))
    (default-node-typing)))

(define part-1 ((parts node-typing-listp))
  :returns (typing node-typingp)
  :short "The second of some typings of parts,
          or a default one if there is none."
  (if (and (consp parts) (consp (cdr parts)))
      (node-typing-fix (cadr parts))
    (default-node-typing)))

(define node-typing-list-prefix ((items true-listp)
                                 (typings node-typing-listp))
  :returns (prefix node-typing-listp)
  :short "The first typings of a list, as many as the items of a list,
          or all of them if there are fewer."
  (if (or (endp items) (endp typings))
      nil
    (cons (node-typing-fix (car typings))
          (node-typing-list-prefix (cdr items) (cdr typings)))))

(define node-typing-list-suffix ((items true-listp)
                                 (typings node-typing-listp))
  :returns (suffix node-typing-listp)
  :short "The typings of a list after as many as the items of a list."
  (if (or (endp items) (endp typings))
      (node-typing-list-fix typings)
    (node-typing-list-suffix (cdr items) (cdr typings))))

(define node-typing-list-escapes ((typings node-typing-listp))
  :returns (escapes escape-listp)
  :short "The @('break')s that leave the nodes of some typings, in order."
  (if (endp typings)
      nil
    (append (node-typing->escapes (car typings))
            (node-typing-list-escapes (cdr typings)))))

(define node-typing-list-any-diverges ((typings node-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if some node of some typings diverges."
  (and (consp typings)
       (or (node-typing->diverges (car typings))
           (node-typing-list-any-diverges (cdr typings)))))

(define node-typing-list-all-diverge ((typings node-typing-listp))
  :returns (yes/no booleanp)
  :short "Check if every node of some typings diverges."
  (or (endp typings)
      (and (node-typing->diverges (car typings))
           (node-typing-list-all-diverge (cdr typings)))))

(define node-typing-list-types ((typings node-typing-listp))
  :returns (types type-listp)
  :short "The types of the nodes of some typings."
  (if (endp typings)
      nil
    (cons (node-typing->type (car typings))
          (node-typing-list-types (cdr typings)))))

(define node-typing-list-inputs ((typings node-typing-listp))
  :returns (inputs coercion-input-listp)
  :short "The types of the nodes of some typings,
          as inputs of a coercion to a common type."
  (if (endp typings)
      nil
    (cons (coercion-input-value (node-typing->type (car typings)))
          (node-typing-list-inputs (cdr typings)))))

(define escape-list-captured ((escapes escape-listp) (labels string-listp))
  :returns (inputs coercion-input-listp)
  :short "The inputs of the @('break')s that leave a loop or labeled block:
          those with one of its labels."
  (b* (((when (endp escapes)) nil)
       (escape (car escapes))
       (rest (escape-list-captured (cdr escapes) labels)))
    (if (member-equal (escape->label escape) (str::string-list-fix labels))
        (cons (escape->input escape) rest)
      rest)))

(define escape-list-uncaptured ((escapes escape-listp) (labels string-listp))
  :returns (others escape-listp)
  :short "The @('break')s that leave a loop or labeled block
          and go further: those without one of its labels."
  (b* (((when (endp escapes)) nil)
       (escape (car escapes))
       (rest (escape-list-uncaptured (cdr escapes) labels)))
    (if (member-equal (escape->label escape) (str::string-list-fix labels))
        rest
      (cons (escape-fix escape) rest))))

(define label-name ((label rust$::lifetime-optionp))
  :returns (name stringp)
  :short "The name of a label, or the empty string if there is none."
  (rust$::lifetime-option-case label
                               :some (rust$::lifetime->name label.val)
                               :none ""))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expected types, and automatic dereferences.

(define coercible-to-option-p ((type typep) (expected type-optionp))
  :returns (yes/no booleanp)
  :short "Check if a type coerces to an expected type, if there is one."
  (type-option-case expected
                    :some (coercible-p type expected.val)
                    :none t))

(define expected-referent ((expected type-optionp))
  :returns (inner type-optionp)
  :short "The expected type of the operand of a borrow,
          given the expected type of the borrow:
          the referenced type of an expected reference type."
  (b* ((expected (type-option-fix expected)))
    (and expected
         (type-case expected :reference)
         (type-reference->type expected))))

(define expected-array-element ((expected type-optionp))
  :returns (elem type-optionp)
  :short "The expected type of the elements of an array,
          given the expected type of the array."
  (b* ((expected (type-option-fix expected)))
    (and expected
         (type-case expected :array)
         (type-array->type expected))))

(define expected-tuple-elements ((expected type-optionp)
                                 (exprs rust$::expression-listp))
  :returns (expecteds type-option-listp)
  :short "The expected types of the elements of a tuple expression,
          given the expected type of the tuple."
  :long
  (xdoc::topstring
   (xdoc::p
    "An expected tuple type gives its elements to the first elements;
     the others have none."))
  (b* ((expected (type-option-fix expected))
       (elements (and expected
                      (type-case expected :tuple)
                      (type-tuple->elements expected))))
    (type-option-list-for elements exprs))
  :prepwork
  ((define type-option-list-for ((types type-listp)
                                 (exprs rust$::expression-listp))
     :returns (expecteds type-option-listp)
     (if (endp exprs)
         nil
       (cons (and (consp types) (type-fix (car types)))
             (type-option-list-for (and (consp types) (cdr types))
                                   (cdr exprs)))))))

(define tuple-element-types ((types type-listp)
                             (expecteds type-option-listp))
  :returns (mv (okp booleanp) (element-types type-listp))
  :short "The types of the elements of a tuple,
          given the types of its expressions and their expected types:
          an expression with an expected type is coerced to it."
  (b* (((when (endp types)) (mv t nil))
       (type (type-fix (car types)))
       (expected (and (consp expecteds)
                      (type-option-fix (car expecteds))))
       ((mv okp rest) (tuple-element-types (cdr types)
                                           (and (consp expecteds)
                                                (cdr expecteds))))
       ((unless okp) (mv nil nil)))
    (if expected
        (if (coercible-p type expected)
            (mv t (cons expected rest))
          (mv nil nil))
      (mv t (cons type rest)))))

(define type-list-coercible-p ((froms type-listp) (tos type-listp))
  :returns (yes/no booleanp)
  :short "Check if the types of a list coerce to those of another,
          one by one, and the lists have the same length."
  (if (endp froms)
      (endp tos)
    (and (consp tos)
         (coercible-p (car froms) (car tos))
         (type-list-coercible-p (cdr froms) (cdr tos)))))

(define type-list-options ((types type-listp))
  :returns (expecteds type-option-listp)
  :short "Types as expected types."
  (if (endp types)
      nil
    (cons (type-fix (car types))
          (type-list-options (cdr types)))))

(define type-autoderef-field ((type typep) (name stringp) (env typing-envp))
  :returns (field-type? type-optionp)
  :short "The type of a named field of a struct,
          dereferencing a type through references to get to it."
  :measure (type-count type)
  (type-case type
             :reference (type-autoderef-field type.type name env)
             :struct (b* (((mv found fields) (env-struct type.name env)))
                       (and found (fields-named-type name fields)))
             :otherwise nil))

(define type-autoderef-tuple-index ((type typep)
                                    (index nat-optionp)
                                    (env typing-envp))
  :returns (field-type? type-optionp)
  :short "The type of a tuple element or positional field,
          dereferencing a type through references to get to it,
          given its index, or none for a tuple index that names no field
          (see @(tsee tuple-index-value))."
  :measure (type-count type)
  (b* ((index (acl2::nat-option-fix index)))
    (type-case type
               :reference (type-autoderef-tuple-index type.type index env)
               :tuple (and (natp index)
                           (< (lnfix index) (len type.elements))
                           (type-fix (nth (lnfix index) type.elements)))
               :struct (b* (((mv found fields) (env-struct type.name env)))
                         (and found (fields-positional-type index fields)))
               :otherwise nil)))

(define type-autoderef-array ((type typep))
  :returns (elem? type-optionp)
  :short "The type of the elements of an array,
          dereferencing a type through references to get to it."
  :measure (type-count type)
  (type-case type
             :reference (type-autoderef-array type.type)
             :array type.type
             :otherwise nil))

(define path-expression-value-type ((path rust$::path-expressionp)
                                    (env typing-envp))
  :returns (type? type-optionp)
  :short "The type of a path used as a value, if R0 has one:
          a local, a unit struct, or a variant without fields."
  :long
  (xdoc::topstring
   (xdoc::p
    "A function, a struct with positional fields,
     or a variant with positional fields,
     used as a value and not called,
     has a type of functions, which R0 does not have."))
  (b* (((unless (rust$::path-expression-case path :path-in-expression)) nil)
       (names? (path-in-expression-names
                (rust$::path-expression-path-in-expression->path path)))
       ((unless names?) nil))
    (path-names-case
     names?
     :name (if names?.crate
               (b* (((mv found fields) (env-struct names?.name env)))
                 (and found
                      (fields-case fields :unit)
                      (make-type-struct :name names?.name)))
             (typed-local-list-lookup names?.name (typing-env->locals env)))
     :variant (b* (((unless names?.crate) nil)
                   ((mv found fields)
                    (env-variant names?.enum names?.variant env)))
                (and found
                     (fields-case fields :unit)
                     (make-type-enum :name names?.enum))))))

(define call-signature ((function rust$::expressionp) (env typing-envp))
  :returns (mv (found booleanp)
               (params type-listp)
               (result typep))
  :short "The types of the parameters and of the result of a callee:
          a function, a struct with positional fields,
          or a variant with positional fields."
  (b* (((unless (rust$::expression-case function :path-expression))
        (mv nil nil (type-unit)))
       (path (rust$::expression-path-expression->path function))
       ((unless (rust$::path-expression-case path :path-in-expression))
        (mv nil nil (type-unit)))
       (names? (path-in-expression-names
                (rust$::path-expression-path-in-expression->path path)))
       ((unless (and names? (path-names-case names? :name)
                     (path-names-name->crate names?)))
        (b* (((unless (and names?
                           (path-names-case names? :variant)
                           (path-names-variant->crate names?)))
              (mv nil nil (type-unit)))
             (enum (path-names-variant->enum names?))
             ((mv found fields)
              (env-variant enum (path-names-variant->variant names?) env))
             ((unless (and found (fields-case fields :tuple)))
              (mv nil nil (type-unit))))
          (mv t (fields-tuple->types fields) (make-type-enum :name enum))))
       (name (path-names-name->name names?))
       ((mv found sig) (env-function name env))
       ((when found)
        (mv t
            (function-signature->parameters sig)
            (function-signature->return-type sig)))
       ((mv found fields) (env-struct name env))
       ((unless (and found (fields-case fields :tuple)))
        (mv nil nil (type-unit))))
    (mv t (fields-tuple->types fields) (make-type-struct :name name))))

(define struct-expr-field-key ((field rust$::struct-expr-fieldp))
  :returns (key (or (stringp key) (natp key) (null key))
                :rule-classes :type-prescription)
  :short "The key of a field of a struct expression:
          its name, or its index,
          or @('nil') for a tuple index that names no field
          (see @(tsee tuple-index-value))."
  (rust$::struct-expr-field-case
   field
   :shorthand (rust$::identifier->name field.name)
   :identifier (rust$::identifier->name field.name)
   :tuple-index (tuple-index-value field.index)))

(define struct-expr-field-list-keys ((fields rust$::struct-expr-field-listp))
  :returns (keys true-listp)
  :short "Lift @(tsee struct-expr-field-key) to lists."
  (if (endp fields)
      nil
    (cons (struct-expr-field-key (car fields))
          (struct-expr-field-list-keys (cdr fields)))))

(define struct-expr-field-type ((field rust$::struct-expr-fieldp)
                                (fields fieldsp))
  :returns (type? type-optionp)
  :short "The type of the field of a struct or variant
          that a field of a struct expression gives, if there is one."
  (rust$::struct-expr-field-case
   field
   :shorthand (fields-named-type (rust$::identifier->name field.name) fields)
   :identifier (fields-named-type (rust$::identifier->name field.name) fields)
   :tuple-index (fields-positional-type (tuple-index-value field.index)
                                        fields)))

(define statement-list-env ((stmts rust$::statement-listp) (env typing-envp))
  :returns (new-env typing-envp)
  :short "The environment after some statements:
          with the locals that their @('let')s bind."
  (b* (((when (endp stmts)) (typing-env-fix env))
       (stmt (car stmts))
       (env (if (rust$::statement-case stmt :let-statement)
                (b* ((stype? (rust$::let-statement->type stmt))
                     ((unless (rust$::type-option-case stype? :some)) env)
                     (type (denoted-type (rust$::type-option-some->val stype?)
                                         (typing-env->structs env)
                                         (typing-env->enums env)))
                     ((when (fty::reserrp type)) env))
                  (env-add-locals (pattern-no-top-alt-binding-types
                                   (rust$::let-statement->pattern stmt)
                                   type
                                   env)
                                  env))
              env)))
    (statement-list-env (cdr stmts) env)))

(define conditions-env ((conditions rust$::conditionsp)
                        (typing node-typingp)
                        (env typing-envp))
  :returns (new-env typing-envp)
  :short "The environment of the block that conditions guard:
          with the locals that the pattern of a @('let') binds,
          with the type of its scrutinee, which the typing gives."
  (rust$::conditions-case
   conditions
   :expression (typing-env-fix env)
   :let-chain
   (b* ((lets conditions.conditions)
        ((unless (and (consp lets)
                      (rust$::let-chain-condition-case (car lets) :let)))
         (typing-env-fix env)))
     (env-add-locals (pattern-binding-types
                      (rust$::let-chain-condition-let->pattern (car lets))
                      (node-typing->type typing)
                      env)
                     env))))

(define statement-list-trailing-expression ((stmts rust$::statement-listp))
  :returns (expr? rust$::expression-optionp)
  :short "The expression of the last of some statements,
          if it is an expression statement without a semicolon."
  (b* (((when (endp stmts)) nil)
       ((when (consp (cdr stmts)))
        (statement-list-trailing-expression (cdr stmts)))
       (stmt (car stmts)))
    (and (rust$::statement-case stmt :expression-statement)
         (not (rust$::expression-statement->semicolon stmt))
         (rust$::expression-statement->expression stmt)))
  ///
  (defret expression-count-of-statement-list-trailing-expression
    (implies expr?
             (< (rust$::expression-count
                 (rust$::expression-option-some->val expr?))
                (rust$::statement-list-count stmts)))
    :rule-classes :linear
    :hints (("Goal" :induct t
                    :in-theory (enable rust$::expression-option-some->val)))))

(define statement-list-without-trailing-expression
  ((stmts rust$::statement-listp))
  :returns (new-stmts rust$::statement-listp)
  :short "Some statements without the last,
          if it is an expression statement without a semicolon."
  (b* (((when (endp stmts)) nil)
       (stmt (rust$::statement-fix (car stmts)))
       ((when (consp (cdr stmts)))
        (cons stmt (statement-list-without-trailing-expression (cdr stmts)))))
    (if (and (rust$::statement-case stmt :expression-statement)
             (not (rust$::expression-statement->semicolon stmt)))
        nil
      (list stmt)))
  ///
  (defret statement-list-count-of-statement-list-without-trailing-expression
    (<= (rust$::statement-list-count new-stmts)
        (rust$::statement-list-count stmts))
    :rule-classes :linear
    :hints (("Goal" :induct t
                    :in-theory (enable rust$::statement-list-count)))))

(define block-tail ((block rust$::block-expressionp))
  :returns (tail? rust$::expression-optionp)
  :short "The tail of a block, if it has one:
          its final operand,
          or else the expression of its last statement,
          if that is an expression statement without a semicolon."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the grammar of the Rust Reference, and so in the abstract syntax,
     an expression with a block, such as an @('if') or a @('match'),
     that ends a block without a semicolon is an expression statement,
     and the Reference says that the type of such a statement is @('()').
     rustc makes it the tail of the block instead,
     whose value is the value of the block:
     rustc 1.87.0 and 1.100.0 accept
     @('fn f(c: bool) -> u8 { if c { 1 } else { 2 } }')."))
  (b* (((rust$::block-expression block) block))
    (if (rust$::expression-option-case block.final-operand :some)
        block.final-operand
      (statement-list-trailing-expression block.statements)))
  ///
  (defret expression-count-of-block-tail
    (implies tail?
             (< (rust$::expression-count
                 (rust$::expression-option-some->val tail?))
                (rust$::block-expression-count block)))
    :rule-classes :linear))

(define block-statements ((block rust$::block-expressionp))
  :returns (stmts rust$::statement-listp)
  :short "The statements of a block without its tail
          (see @(tsee block-tail))."
  (b* (((rust$::block-expression block) block))
    (if (rust$::expression-option-case block.final-operand :some)
        block.statements
      (statement-list-without-trailing-expression block.statements)))
  ///
  (defret statement-list-count-of-block-statements
    (< (rust$::statement-list-count stmts)
       (rust$::block-expression-count block))
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Reads of places.

(defxdoc+ place-reads
  :parents (typing)
  :short "The places of type @('!') that are not read."
  :long
  (xdoc::topstring
   (xdoc::p
    "An expression of type @('!') diverges and coerces to any type,
     but not if it is a place that is not read:
     such a place diverges only if one of its parts does,
     and coerces only to @('!').
     For example, if @('r') is a reference to @('!'),
     @('*r') is read in @('let x: u8 = *r;'),
     which is well typed and diverges,
     and is not read in @('let _: u8 = *r;'), which is an error,
     nor in @('&*r') or @('let _ = *r;'), which do not diverge.")
   (xdoc::p
    "A place is not read when it is the operand of a borrow,
     the left side of an assignment,
     the initializer of a @('let') or the scrutinee of an @('if let')
     whose pattern does not read it (see @(tsee pattern-reads-p)),
     or the scrutinee of a @('match')
     the pattern of one of whose arms does not read it.
     These are the cases of rustc's
     @('expr_guaranteed_to_constitute_read_for_never'),
     the same in 1.87.0 and 1.100.0, that matter in R0:
     the base of a field is not read either,
     but it does not have the type @('!').
     See @(tsee expression-diverges-p) and @(tsee expression-coercible-p),
     which the rules of these expressions use.")))

(defines pattern-reads-p
  :short "Check if matching a place with a pattern reads the place."
  :long
  (xdoc::topstring
   (xdoc::p
    "The pattern @('_') does not read the place,
     and alternatives read it when each of them does.
     The other patterns read it.
     This is rustc's @('pat_guaranteed_to_constitute_read_for_never')
     (@('is_guaranteed_to_constitute_read_for_never') in 1.100.0)."))
  :flag-local nil

  (define pattern-reads-p ((pattern rust$::patternp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-reads-p (rust$::pattern->alternatives pattern)))

  (define pattern-no-top-alt-list-reads-p
    ((patterns rust$::pattern-no-top-alt-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (or (endp patterns)
        (and (pattern-no-top-alt-reads-p (car patterns))
             (pattern-no-top-alt-list-reads-p (cdr patterns)))))

  (define pattern-no-top-alt-reads-p ((pattern rust$::pattern-no-top-altp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :wildcard-pattern nil
     :grouped-pattern (pattern-reads-p pattern.pattern)
     :otherwise t))

  ///

  (fty::deffixequiv-mutual pattern-reads-p))

(define match-arm-list-reads-p ((arms rust$::match-arm-listp))
  :returns (yes/no booleanp)
  :short "Check if a @('match') with some arms reads its scrutinee,
          if it is a place:
          the pattern of each arm does (see @(tsee pattern-reads-p))."
  (or (endp arms)
      (and (pattern-reads-p (rust$::match-arm->pattern (car arms)))
           (match-arm-list-reads-p (cdr arms)))))

(define expression-diverges-p ((expr rust$::expressionp)
                               (read booleanp)
                               (typing node-typingp))
  :returns (yes/no booleanp)
  :short "Check if an expression with a typing diverges,
          given whether it is read, if it is a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "The divergence in the typing is that of the expression when it is read.
     A place that is not read diverges when a part of it does."))
  (cond (read (node-typing->diverges typing))
        ((rust$::expression-case expr :grouped-expression)
         (expression-diverges-p (rust$::grouped-expression->expression expr)
                                read
                                (part-0 (node-typing->parts typing))))
        ((expression-place-form-p expr)
         (node-typing-list-any-diverges (node-typing->parts typing)))
        (t (node-typing->diverges typing)))
  :measure (rust$::expression-count expr))

(define conditions-diverge-p ((conditions rust$::conditionsp)
                              (typing node-typingp))
  :returns (yes/no booleanp)
  :short "Check if the condition of an @('if') with a typing diverges."
  (b* (((unless (rust$::conditions-case conditions :let-chain))
        (node-typing->diverges typing))
       (lets (rust$::conditions-let-chain->conditions conditions))
       ((unless (and (consp lets)
                     (rust$::let-chain-condition-case (car lets) :let)))
        (node-typing->diverges typing))
       ((rust$::let-chain-condition-let condition) (car lets)))
    (expression-diverges-p condition.scrutinee
                           (pattern-reads-p condition.pattern)
                           typing)))

(define expression-coercible-p ((expr rust$::expressionp)
                                (read booleanp)
                                (from typep)
                                (to typep))
  :returns (yes/no booleanp)
  :short "Check if an expression of a type coerces to a type,
          given whether it is read, if it is a place."
  (if (and (type-case from :never)
           (not read)
           (expression-place-form-p expr))
      (type-case to :never)
    (coercible-p from to)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defines expression-typing
  :short "The judgment of typing for expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee expression-typing-p) relates an expression,
     in an environment and with an expected type or none,
     to its typing (see @(tsee node-typing)).
     The typings of the parts are those
     of the subexpressions, blocks, statements, match arms, and conditions,
     in the order of the tree,
     with the tail of a block (see @(tsee block-tail))
     in place of the statement that holds it;
     a type of the tree, a pattern, or a path has none.
     The divergence of an expression is rustc's:
     that of its parts that are always evaluated,
     or the type @('!'), but for a place that is not read
     (see @(see place-reads));
     an @('if') with an @('else') diverges when its condition does
     or both branches do,
     a @('match') when its scrutinee does or all its arms do,
     a @('loop') when no @('break') leaves it,
     and a labeled block when it diverges and no @('break') leaves it;
     the right operand of @('&&') and @('||') does not count.
     The type of a block without a tail is @('()'),
     or @('!') when its statements diverge.")
   (xdoc::p
    "A loop or labeled block coerces the values of the @('break')s
     that leave it to a common type, in the order of checking
     (see @(tsee coerce-many)), with its expected type.
     rustc checks the value of a @('break') of a loop without one
     with the type of the first such value as a hint;
     the judgment checks it with none,
     which changes a type only when two values of such @('break')s
     have different reference types that are themselves merged.")
   (xdoc::p
    "The target of a @('break') or of a @('continue') is around it
     (rustc's errors E0268 and E0426),
     that of a @('continue') is a loop, not a labeled block (E0696),
     and a labeled block has a label that is not empty,
     since the empty name stands for no label (see @(tsee label-name)).
     Resolution checks the targets (see @(tsee jump-valid-p)),
     and the text of a crate has no empty label;
     the judgment checks them as well, as it does for the names of locals
     (see @(tsee typed-local-list-names-valid-p)).")
   (xdoc::p
    "A struct expression does not end with @('..') without a base,
     as in @('S { a: 1u8, .. }') (E0797),
     which resolution also rejects.")
   (xdoc::p
    "A @('let') checks its initializer with its type as the expected type,
     and coerces the initializer to that type
     (but see @(see place-reads)).
     rustc does so only when the pattern has no @('ref') binding.
     With one, it checks the initializer with no expected type,
     and requires the initializer to have the type of the @('let'),
     so it rejects @('let ref a: &u8 = &mut 1u8;') (E0308),
     which the judgment accepts
     (rustc 1.87.0 and 1.100.0, in the editions 2021 and 2024).
     The elaboration of a crate writes @('ref') on the bindings
     that the default binding modes make references,
     and the coercion keeps its result well typed:
     rustc accepts @('let (a, b): &(u8, u8) = &mut (1, 2);'),
     but rejects its elaboration
     @('let &(ref a, ref b): &(u8, u8) = &mut (1u8, 2u8);'),
     which the judgment accepts."))
  :flag-local nil

  (define expression-typing-p ((expr rust$::expressionp)
                               (typing node-typingp)
                               (env typing-envp)
                               (expected type-optionp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-count expr)
    (b* ((parts (node-typing->parts typing)))
      (rust$::expression-case
       expr
       :literal-expression
       (b* ((type? (literal-type expr.literal)))
         (and type?
              (equal (node-typing-fix typing)
                     (make-node-typing :type type?
                                       :diverges nil
                                       :escapes nil
                                       :parts nil))))
       :path-expression
       (b* ((type? (path-expression-value-type expr.path env)))
         (and type?
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type?
                      :diverges (type-case (type-option-some->val type?)
                                           :never)
                      :escapes nil
                      :parts nil))))
       :borrow-expression
       (b* (((when expr.raw) nil)
            (sub (part-0 parts))
            (sub-expected (if expr.and-and
                              (expected-referent (expected-referent expected))
                            (expected-referent expected)))
            (ref-type (make-type-reference :mut expr.mut
                                           :type (node-typing->type sub)))
            (type (if expr.and-and
                      (make-type-reference :mut nil :type ref-type)
                    ref-type)))
         (and (expression-typing-p expr.expression sub env sub-expected)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type
                      :diverges (expression-diverges-p expr.expression nil sub)
                      :escapes (node-typing->escapes sub)
                      :parts (list sub)))))
       :dereference-expression
       (b* ((sub (part-0 parts))
            (sub-type (node-typing->type sub))
            ((unless (type-case sub-type :reference)) nil)
            (type (type-reference->type sub-type)))
         (and (expression-typing-p expr.expression sub env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type
                      :diverges (or (node-typing->diverges sub)
                                    (type-case type :never))
                      :escapes (node-typing->escapes sub)
                      :parts (list sub)))))
       :negation-expression
       (b* ((sub (part-0 parts))
            (operand (node-typing->type sub))
            (type? (or (negation-type expr.operator operand)
                       (and (typing-env->beyond-r0 env)
                            (negation-library-type expr.operator operand)))))
         (and type?
              (expression-typing-p expr.expression sub env expected)
              (equal (node-typing-fix typing)
                     (make-node-typing :type type?
                                       :diverges (node-typing->diverges sub)
                                       :escapes (node-typing->escapes sub)
                                       :parts (list sub)))))
       :arithmetic-or-logical-expression
       (b* ((left (part-0 parts))
            (right (part-1 parts))
            (left-type (node-typing->type left))
            (right-type (node-typing->type right))
            (type? (or (arithmetic-or-logical-type expr.operator
                                                   left-type
                                                   right-type)
                       (and (typing-env->beyond-r0 env)
                            (arithmetic-or-logical-library-type
                             expr.operator left-type right-type)))))
         (and type?
              (expression-typing-p expr.left left env nil)
              (expression-typing-p expr.right right env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type?
                      :diverges (or (node-typing->diverges left)
                                    (node-typing->diverges right))
                      :escapes (append (node-typing->escapes left)
                                       (node-typing->escapes right))
                      :parts (list left right)))))
       :comparison-expression
       (b* ((left (part-0 parts))
            (right (part-1 parts))
            (left-type (node-typing->type left))
            (right-type (node-typing->type right)))
         (and (or (comparison-operands-p left-type right-type)
                  (and (typing-env->beyond-r0 env)
                       (comparable-types-p left-type right-type)))
              (expression-typing-p expr.left left env nil)
              (expression-typing-p expr.right right env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (type-bool)
                      :diverges (or (node-typing->diverges left)
                                    (node-typing->diverges right))
                      :escapes (append (node-typing->escapes left)
                                       (node-typing->escapes right))
                      :parts (list left right)))))
       :lazy-boolean-expression
       (b* ((left (part-0 parts))
            (right (part-1 parts)))
         (and (expression-typing-p expr.left left env (type-bool))
              (coercible-p (node-typing->type left) (type-bool))
              (expression-typing-p expr.right right env (type-bool))
              (coercible-p (node-typing->type right) (type-bool))
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (type-bool)
                      :diverges (node-typing->diverges left)
                      :escapes (append (node-typing->escapes left)
                                       (node-typing->escapes right))
                      :parts (list left right)))))
       :type-cast-expression
       (b* ((sub (part-0 parts))
            (type (denoted-type expr.type
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type)) nil))
         (and (expression-typing-p expr.expression sub env nil)
              (or (cast-allowed-p (node-typing->type sub) type)
                  (and (typing-env->beyond-r0 env)
                       (enum-cast-library-p (node-typing->type sub)
                                            type
                                            env)))
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type
                      :diverges (or (node-typing->diverges sub)
                                    (type-case type :never))
                      :escapes (node-typing->escapes sub)
                      :parts (list sub)))))
       :assignment-expression
       (b* ((left (part-0 parts))
            (right (part-1 parts)))
         (and (expression-place-p expr.left env)
              (expression-typing-p expr.left left env nil)
              (expression-typing-p expr.right right env
                                   (node-typing->type left))
              (coercible-p (node-typing->type right) (node-typing->type left))
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (type-unit)
                      :diverges (or (expression-diverges-p expr.left nil left)
                                    (node-typing->diverges right))
                      :escapes (append (node-typing->escapes left)
                                       (node-typing->escapes right))
                      :parts (list left right)))))
       :compound-assignment-expression
       (b* ((left (part-0 parts))
            (right (part-1 parts)))
         (and (expression-place-p expr.left env)
              (or (arithmetic-or-logical-type expr.operator
                                              (node-typing->type left)
                                              (node-typing->type right))
                  (and (typing-env->beyond-r0 env)
                       (compound-assignment-library-p
                        expr.operator
                        (node-typing->type left)
                        (node-typing->type right))))
              (expression-typing-p expr.left left env nil)
              (expression-typing-p expr.right right env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (type-unit)
                      :diverges (or (node-typing->diverges left)
                                    (node-typing->diverges right))
                      :escapes (append (node-typing->escapes left)
                                       (node-typing->escapes right))
                      :parts (list left right)))))
       :grouped-expression
       (b* ((sub (part-0 parts)))
         (and (expression-typing-p expr.expression sub env expected)
              (equal (node-typing-fix typing)
                     (make-node-typing :type (node-typing->type sub)
                                       :diverges (node-typing->diverges sub)
                                       :escapes (node-typing->escapes sub)
                                       :parts (list sub)))))
       :array-expression
       (b* ((elem-expected (expected-array-element expected)))
         (rust$::array-elements-option-case
          expr.elements
          :none
          (and elem-expected
               (equal (node-typing-fix typing)
                      (make-node-typing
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
             (b* (((mv okp elem) (coerce-many (node-typing-list-inputs parts)
                                              elem-expected)))
               (and okp
                    (array-element-list-typing-p elements.elements
                                                 parts
                                                 env
                                                 elem-expected
                                                 nil)
                    (equal (node-typing-fix typing)
                           (make-node-typing
                            :type (make-type-array
                                   :type elem
                                   :length (len elements.elements))
                            :diverges (node-typing-list-any-diverges parts)
                            :escapes (node-typing-list-escapes parts)
                            :parts parts))))
             :repeat
             (b* ((sub (part-0 parts))
                  (length? (array-length-literal-value
                            elements.length-operand))
                  ((unless length?) nil)
                  ((when (literal-value-too-large-p length?)) nil)
                  (array-length (array-length-of-value length?))
                  (elem (type-option-case elem-expected
                                          :some elem-expected.val
                                          :none (node-typing->type sub))))
               (and (expression-typing-p elements.repeat-operand
                                         sub
                                         env
                                         elem-expected)
                    (coercible-to-option-p (node-typing->type sub)
                                           elem-expected)
                    (or (< array-length 2) (type-copy-p elem))
                    (equal (node-typing-fix typing)
                           (make-node-typing
                            :type (make-type-array :type elem
                                                   :length array-length)
                            :diverges (node-typing->diverges sub)
                            :escapes (node-typing->escapes sub)
                            :parts (list sub)))))))))
       :index-expression
       (b* ((base (part-0 parts))
            (index (part-1 parts))
            (elem? (type-autoderef-array (node-typing->type base))))
         (and elem?
              (equal (node-typing->type index)
                     (type-integer (integer-type-usize)))
              (expression-typing-p expr.expression base env nil)
              (expression-typing-p expr.index index env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type elem?
                      :diverges (or (node-typing->diverges base)
                                    (node-typing->diverges index)
                                    (type-case (type-option-some->val elem?)
                                               :never))
                      :escapes (append (node-typing->escapes base)
                                       (node-typing->escapes index))
                      :parts (list base index)))))
       :tuple-expression
       (b* ((expecteds (expected-tuple-elements expected expr.elements))
            ((mv okp types) (tuple-element-types
                             (node-typing-list-types parts)
                             expecteds)))
         (and okp
              (expression-list-typing-p expr.elements parts env expecteds)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (make-type-tuple :elements types)
                      :diverges (node-typing-list-any-diverges parts)
                      :escapes (node-typing-list-escapes parts)
                      :parts parts))))
       :tuple-indexing-expression
       (b* ((base (part-0 parts))
            (type? (type-autoderef-tuple-index
                    (node-typing->type base)
                    (tuple-index-value expr.index)
                    env)))
         (and type?
              (expression-typing-p expr.expression base env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type?
                      :diverges (or (node-typing->diverges base)
                                    (type-case (type-option-some->val type?)
                                               :never))
                      :escapes (node-typing->escapes base)
                      :parts (list base)))))
       :struct-expr-struct
       (b* (((mv found item-type fields)
             (path-in-expression-item expr.path env))
            ((unless found) nil)
            (keys (struct-expr-field-list-keys expr.fields))
            (field-typings (node-typing-list-prefix expr.fields parts))
            (base-typings (node-typing-list-suffix expr.fields parts)))
         (and (not expr.et-cetera)
              (no-duplicatesp-equal keys)
              (struct-expr-field-list-typing-p expr.fields
                                               field-typings
                                               env
                                               fields)
              (rust$::expression-option-case
               expr.base
               :some (and (type-case item-type :struct)
                          (consp base-typings)
                          (endp (cdr base-typings))
                          (expression-typing-p expr.base.val
                                               (car base-typings)
                                               env
                                               item-type)
                          (coercible-p (node-typing->type (car base-typings))
                                       item-type)
                          (or (equal (node-typing->type (car base-typings))
                                     item-type)
                              (type-case (node-typing->type
                                          (car base-typings))
                                         :never)))
               :none (and (endp base-typings)
                          (subsetp-equal (fields-keys fields) keys)))
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type item-type
                      :diverges (node-typing-list-any-diverges parts)
                      :escapes (node-typing-list-escapes parts)
                      :parts parts))))
       :call-expression
       (b* (((mv found params result) (call-signature expr.function env)))
         (and found
              (expression-list-typing-p expr.arguments
                                        parts
                                        env
                                        (type-list-options params))
              (type-list-coercible-p (node-typing-list-types parts) params)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type result
                      :diverges (or (node-typing-list-any-diverges parts)
                                    (type-case result :never))
                      :escapes (node-typing-list-escapes parts)
                      :parts parts))))
       :field-expression
       (b* ((base (part-0 parts))
            ((unless (rust$::path-ident-segment-case expr.name :identifier))
             nil)
            (name (rust$::identifier->name
                   (rust$::path-ident-segment-identifier->identifier
                    expr.name)))
            (type? (type-autoderef-field (node-typing->type base) name env)))
         (and type?
              (expression-typing-p expr.expression base env nil)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type?
                      :diverges (or (node-typing->diverges base)
                                    (type-case (type-option-some->val type?)
                                               :never))
                      :escapes (node-typing->escapes base)
                      :parts (list base)))))
       :continue-expression
       (b* (((mv found target)
             (breakable-list-target (label-name expr.label)
                                    (typing-env->breakables env))))
         (and found
              (not (label-kind-case (breakable->kind target) :block))
              (equal (node-typing-fix typing)
                     (make-node-typing :type (type-never)
                                       :diverges t
                                       :escapes nil
                                       :parts nil))))
       :break-expression
       (b* ((label (label-name expr.label))
            ((mv found target)
             (breakable-list-target label (typing-env->breakables env)))
            ((unless found) nil))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* ((sub (part-0 parts)))
            (and (not (label-kind-case (breakable->kind target) :while))
                 (expression-typing-p expr.expression.val
                                      sub
                                      env
                                      (breakable->expected target))
                 (equal (node-typing-fix typing)
                        (make-node-typing
                         :type (type-never)
                         :diverges t
                         :escapes (append
                                   (node-typing->escapes sub)
                                   (list (make-escape
                                          :label label
                                          :input (coercion-input-value
                                                  (node-typing->type sub)))))
                         :parts (list sub)))))
          :none
          (equal (node-typing-fix typing)
                 (make-node-typing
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
          (b* ((sub (part-0 parts)))
            (and (expression-typing-p expr.expression.val sub env return-type)
                 (coercible-p (node-typing->type sub) return-type)
                 (equal (node-typing-fix typing)
                        (make-node-typing
                         :type (type-never)
                         :diverges t
                         :escapes (node-typing->escapes sub)
                         :parts (list sub)))))
          :none
          (and (equal return-type (type-unit))
               (equal (node-typing-fix typing)
                      (make-node-typing :type (type-never)
                                        :diverges t
                                        :escapes nil
                                        :parts nil)))))
       :block-expression
       (b* ((sub (part-0 parts)))
         (and (block-expression-typing-p expr.block sub env expected "")
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (node-typing->type sub)
                      :diverges (or (node-typing->diverges sub)
                                    (type-case (node-typing->type sub)
                                               :never))
                      :escapes (node-typing->escapes sub)
                      :parts (list sub)))))
       :infinite-loop-expression
       (b* ((body (part-0 parts))
            (label (label-name expr.label))
            (env1 (env-enter-breakable label (label-kind-loop) expected env))
            (labels (if (equal label "") (list "") (list "" label)))
            (inputs (escape-list-captured (node-typing->escapes body) labels))
            ((mv okp type) (coerce-many inputs expected)))
         (and okp
              (block-expression-typing-p expr.block body env1 (type-unit) "")
              (or (equal (node-typing->type body) (type-unit))
                  (type-case (node-typing->type body) :never))
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (if (consp inputs) type (type-never))
                      :diverges (not (consp inputs))
                      :escapes (escape-list-uncaptured
                                (node-typing->escapes body)
                                labels)
                      :parts (list body)))))
       :predicate-loop-expression
       (b* ((condition (part-0 parts))
            (body (part-1 parts))
            (label (label-name expr.label))
            (env1 (env-enter-breakable label (label-kind-while) nil env))
            (labels (if (equal label "") (list "") (list "" label)))
            (escapes (append (node-typing->escapes condition)
                             (node-typing->escapes body))))
         (and (conditions-typing-p expr.conditions condition env1)
              (block-expression-typing-p
               expr.block
               body
               (conditions-env expr.conditions condition env1)
               (type-unit)
               "")
              (or (equal (node-typing->type body) (type-unit))
                  (type-case (node-typing->type body) :never))
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (type-unit)
                      :diverges nil
                      :escapes (escape-list-uncaptured escapes labels)
                      :parts (list condition body)))))
       :label-block-expression
       (b* ((sub (part-0 parts))
            (label (rust$::lifetime->name expr.label))
            (env1 (env-enter-breakable label (label-kind-block) expected env)))
         (and (not (equal label ""))
              (block-expression-typing-p expr.block sub env1 expected label)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (node-typing->type sub)
                      :diverges (or (node-typing->diverges sub)
                                    (type-case (node-typing->type sub)
                                               :never))
                      :escapes (node-typing->escapes sub)
                      :parts (list sub)))))
       :if-expression
       (b* ((condition (part-0 parts))
            (then (part-1 parts))
            (else? (cddr parts))
            (env1 (conditions-env expr.conditions condition env))
            (then-input (coercion-input-value (node-typing->type then))))
         (and (conditions-typing-p expr.conditions condition env)
              (block-expression-typing-p expr.block then env1 expected "")
              (rust$::expression-option-case
               expr.else
               :some
               (b* ((else (part-0 else?))
                    ((mv okp type)
                     (coerce-many (list then-input
                                        (coercion-input-value
                                         (node-typing->type else)))
                                  expected)))
                 (and okp
                      (consp else?)
                      (endp (cdr else?))
                      (expression-typing-p expr.else.val else env expected)
                      (equal (node-typing-fix typing)
                             (make-node-typing
                              :type type
                              :diverges (or (conditions-diverge-p
                                             expr.conditions
                                             condition)
                                            (and (node-typing->diverges then)
                                                 (node-typing->diverges else))
                                            (type-case type :never))
                              :escapes (append (node-typing->escapes condition)
                                               (node-typing->escapes then)
                                               (node-typing->escapes else))
                              :parts (list condition then else)))))
               :none
               (b* (((mv okp type)
                     (coerce-many (list then-input (coercion-input-unit))
                                  expected)))
                 (and okp
                      (equal (node-typing-fix typing)
                             (make-node-typing
                              :type type
                              :diverges (conditions-diverge-p expr.conditions
                                                              condition)
                              :escapes (append (node-typing->escapes condition)
                                               (node-typing->escapes then))
                              :parts (list condition then))))))))
       :match-expression
       (b* ((scrutinee (part-0 parts))
            (arms (rest parts))
            ((mv okp type) (coerce-many (node-typing-list-inputs arms)
                                        expected)))
         (and okp
              (expression-typing-p expr.scrutinee scrutinee env nil)
              (match-arm-list-typing-p expr.arms
                                       arms
                                       env
                                       (node-typing->type scrutinee)
                                       expected)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type type
                      :diverges (or (expression-diverges-p
                                     expr.scrutinee
                                     (match-arm-list-reads-p expr.arms)
                                     scrutinee)
                                    (node-typing-list-all-diverge arms)
                                    (type-case type :never))
                      :escapes (append (node-typing->escapes scrutinee)
                                       (node-typing-list-escapes arms))
                      :parts (cons scrutinee arms)))))
       :otherwise nil)))

  (define expression-list-typing-p ((exprs rust$::expression-listp)
                                    (typings node-typing-listp)
                                    (env typing-envp)
                                    (expecteds type-option-listp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-list-count exprs)
    (if (endp exprs)
        (endp typings)
      (and (consp typings)
           (expression-typing-p (car exprs)
                                (car typings)
                                env
                                (and (consp expecteds) (car expecteds)))
           (expression-list-typing-p (cdr exprs)
                                     (cdr typings)
                                     env
                                     (and (consp expecteds)
                                          (cdr expecteds))))))

  (define array-element-list-typing-p ((exprs rust$::expression-listp)
                                       (typings node-typing-listp)
                                       (env typing-envp)
                                       (expected type-optionp)
                                       (hint type-optionp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-list-count exprs)
    :short "Check the typing of the elements of an array."
    :long
    (xdoc::topstring
     (xdoc::p
      "Each element is checked with the expected type of the elements,
       if there is one, or else with the type of the first element
       that is not of type @('!'), as rustc does:
       it checks the elements with the inference variable
       of their common type, which the first such element fixes."))
    (if (endp exprs)
        (endp typings)
      (b* (((unless (consp typings)) nil)
           (element-expected (type-option-case expected
                                               :some expected
                                               :none hint))
           (type (node-typing->type (car typings))))
        (and (expression-typing-p (car exprs)
                                  (car typings)
                                  env
                                  element-expected)
             (array-element-list-typing-p
              (cdr exprs)
              (cdr typings)
              env
              expected
              (type-option-case hint
                                :some hint
                                :none (if (type-case type :never)
                                          nil
                                        type)))))))

  (define struct-expr-field-typing-p ((field rust$::struct-expr-fieldp)
                                      (typing node-typingp)
                                      (env typing-envp)
                                      (fields fieldsp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-expr-field-count field)
    (b* ((type? (struct-expr-field-type field fields))
         ((unless type?) nil)
         (field-type (type-option-some->val type?)))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (b* ((local? (typed-local-list-lookup
                     (rust$::identifier->name field.name)
                     (typing-env->locals env))))
         (and local?
              (coercible-p (type-option-some->val local?) field-type)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type local?
                      :diverges (type-case (type-option-some->val local?)
                                           :never)
                      :escapes nil
                      :parts nil))))
       :identifier
       (and (expression-typing-p field.expression typing env field-type)
            (coercible-p (node-typing->type typing) field-type))
       :tuple-index
       (and (expression-typing-p field.expression typing env field-type)
            (coercible-p (node-typing->type typing) field-type)))))

  (define struct-expr-field-list-typing-p
    ((fields rust$::struct-expr-field-listp)
     (typings node-typing-listp)
     (env typing-envp)
     (item-fields fieldsp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        (endp typings)
      (and (consp typings)
           (struct-expr-field-typing-p (car fields)
                                       (car typings)
                                       env
                                       item-fields)
           (struct-expr-field-list-typing-p (cdr fields)
                                            (cdr typings)
                                            env
                                            item-fields))))

  (define match-arm-typing-p ((arm rust$::match-armp)
                              (typing node-typingp)
                              (env typing-envp)
                              (scrutinee-type typep)
                              (expected type-optionp))
    :returns (yes/no booleanp)
    :measure (rust$::match-arm-count arm)
    (b* (((rust$::match-arm arm) arm)
         (parts (node-typing->parts typing))
         ((unless (pattern-typing-p arm.pattern scrutinee-type env)) nil)
         (env1 (env-add-locals (pattern-binding-types arm.pattern
                                                      scrutinee-type
                                                      env)
                               env)))
      (rust$::conditions-option-case
       arm.guard
       :some
       (b* ((guard (part-0 parts))
            (body (part-1 parts)))
         (and (rust$::conditions-case arm.guard.val :expression)
              (expression-typing-p (rust$::conditions-expression->expression
                                    arm.guard.val)
                                   guard
                                   env1
                                   (type-bool))
              (coercible-p (node-typing->type guard) (type-bool))
              (expression-typing-p arm.body body env1 expected)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (node-typing->type body)
                      :diverges (node-typing->diverges body)
                      :escapes (append (node-typing->escapes guard)
                                       (node-typing->escapes body))
                      :parts (list guard body)))))
       :none
       (b* ((body (part-0 parts)))
         (and (expression-typing-p arm.body body env1 expected)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (node-typing->type body)
                      :diverges (node-typing->diverges body)
                      :escapes (node-typing->escapes body)
                      :parts (list body))))))))

  (define match-arm-list-typing-p ((arms rust$::match-arm-listp)
                                   (typings node-typing-listp)
                                   (env typing-envp)
                                   (scrutinee-type typep)
                                   (expected type-optionp))
    :returns (yes/no booleanp)
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        (endp typings)
      (and (consp typings)
           (match-arm-typing-p (car arms)
                               (car typings)
                               env
                               scrutinee-type
                               expected)
           (match-arm-list-typing-p (cdr arms)
                                    (cdr typings)
                                    env
                                    scrutinee-type
                                    expected))))

  (define conditions-typing-p ((conditions rust$::conditionsp)
                               (typing node-typingp)
                               (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::conditions-count conditions)
    :short "Check the typing of the condition of an @('if') or a @('while'):
            an expression of type @('bool'),
            or the scrutinee of one @('let'), whose pattern has its type."
    (rust$::conditions-case
     conditions
     :expression
     (and (expression-typing-p conditions.expression typing env (type-bool))
          (coercible-p (node-typing->type typing) (type-bool)))
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (endp (cdr lets))
                        (rust$::let-chain-condition-case (car lets) :let)))
           nil)
          (let-condition (car lets)))
       (and (expression-typing-p (rust$::let-chain-condition-let->scrutinee
                                  let-condition)
                                 typing
                                 env
                                 nil)
            (pattern-typing-p (rust$::let-chain-condition-let->pattern
                               let-condition)
                              (node-typing->type typing)
                              env)))))

  (define block-expression-typing-p ((block rust$::block-expressionp)
                                     (typing node-typingp)
                                     (env typing-envp)
                                     (expected type-optionp)
                                     (label stringp))
    :returns (yes/no booleanp)
    :measure (rust$::block-expression-count block)
    :short "Check the typing of a block,
            the body of a labeled block when the label is not empty."
    (b* ((stmts (block-statements block))
         (tail? (block-tail block))
         (parts (node-typing->parts typing))
         (stmt-typings (node-typing-list-prefix stmts parts))
         (tail-typings (node-typing-list-suffix stmts parts))
         (stmts-diverge (node-typing-list-any-diverges stmt-typings))
         (escapes (node-typing-list-escapes parts))
         (label (acl2::str-fix label))
         (labels (if (equal label "") nil (list label)))
         (captured (escape-list-captured escapes labels))
         (env1 (statement-list-env stmts env)))
      (and (statement-list-typing-p stmts stmt-typings env)
           (rust$::expression-option-case
            tail?
            :some (and (consp tail-typings)
                       (endp (cdr tail-typings))
                       (expression-typing-p
                        (rust$::expression-option-some->val tail?)
                        (car tail-typings)
                        env1
                        expected))
            :none (endp tail-typings))
           (b* ((inputs (append captured
                                (if (consp tail-typings)
                                    (list (coercion-input-value
                                           (node-typing->type
                                            (car tail-typings))))
                                  (if stmts-diverge
                                      nil
                                    (list (coercion-input-unit))))))
                ((mv okp type) (coerce-many inputs expected)))
             (and okp
                  (equal (node-typing-fix typing)
                         (make-node-typing
                          :type type
                          :diverges (and (not (consp captured))
                                         (node-typing-list-any-diverges
                                          parts))
                          :escapes (escape-list-uncaptured escapes labels)
                          :parts parts)))))))

  (define statement-list-typing-p ((stmts rust$::statement-listp)
                                   (typings node-typing-listp)
                                   (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::statement-list-count stmts)
    (if (endp stmts)
        (endp typings)
      (b* ((stmt (car stmts)))
        (and (consp typings)
             (statement-typing-p stmt (car typings) env)
             (statement-list-typing-p (cdr stmts)
                                      (cdr typings)
                                      (statement-list-env (list stmt) env))))))

  (define statement-typing-p ((stmt rust$::statementp)
                              (typing node-typingp)
                              (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::statement-count stmt)
    (b* ((parts (node-typing->parts typing)))
      (rust$::statement-case
       stmt
       :empty (equal (node-typing-fix typing)
                     (make-node-typing :type (type-unit)
                                       :diverges nil
                                       :escapes nil
                                       :parts nil))
       :item nil
       :let-statement
       (b* (((unless (and (rust$::type-option-case stmt.type :some)
                          (rust$::expression-option-case stmt.expression
                                                         :some)
                          (rust$::block-expression-option-case stmt.else
                                                               :none)))
             nil)
            (type (denoted-type (rust$::type-option-some->val stmt.type)
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type)) nil)
            (init (rust$::expression-option-some->val stmt.expression))
            (read (pattern-no-top-alt-reads-p stmt.pattern))
            (sub (part-0 parts)))
         (and (expression-typing-p init sub env type)
              (expression-coercible-p init read (node-typing->type sub) type)
              (pattern-no-top-alt-typing-p stmt.pattern type env)
              (equal (node-typing-fix typing)
                     (make-node-typing
                      :type (type-unit)
                      :diverges (expression-diverges-p init read sub)
                      :escapes (node-typing->escapes sub)
                      :parts (list sub)))))
       :expression-statement
       (b* ((sub (part-0 parts)))
         (and (if stmt.semicolon
                  (expression-typing-p stmt.expression sub env nil)
                (and (expression-typing-p stmt.expression sub env (type-unit))
                     (or (equal (node-typing->type sub) (type-unit))
                         (type-case (node-typing->type sub) :never))))
              (equal (node-typing-fix typing)
                     (make-node-typing :type (type-unit)
                                       :diverges (node-typing->diverges sub)
                                       :escapes (node-typing->escapes sub)
                                       :parts (list sub))))))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Signatures.

(defines type-references
  :short "The number of reference types in types."
  (define type-references ((type typep))
    :returns (count natp)
    :measure (type-count type)
    (type-case type
               :reference (1+ (type-references type.type))
               :tuple (type-list-references type.elements)
               :array (type-references type.type)
               :otherwise 0))
  (define type-list-references ((types type-listp))
    :returns (count natp)
    :measure (type-list-count types)
    (if (endp types)
        0
      (+ (type-references (car types))
         (type-list-references (cdr types)))))
  ///
  (fty::deffixequiv-mutual type-references))

(defines type-adt-names
  :short "The names of the structs and enumerations
          that types contain, not behind references."
  (define type-adt-names ((type typep))
    :returns (names string-listp)
    :measure (type-count type)
    (type-case type
               :tuple (type-list-adt-names type.elements)
               :array (type-adt-names type.type)
               :struct (list type.name)
               :enum (list type.name)
               :otherwise nil))
  (define type-list-adt-names ((types type-listp))
    :returns (names string-listp)
    :measure (type-list-count types)
    (if (endp types)
        nil
      (append (type-adt-names (car types))
              (type-list-adt-names (cdr types)))))
  ///
  (fty::deffixequiv-mutual type-adt-names))

(define fields-types ((fields fieldsp))
  :returns (types type-listp)
  :short "The types of the fields of a struct or of a variant."
  (fields-case fields
               :named (field-list-types fields.fields)
               :tuple fields.types
               :unit nil)
  :prepwork
  ((define field-list-types ((fields field-listp))
     :returns (types type-listp)
     (if (endp fields)
         nil
       (cons (field->type (car fields))
             (field-list-types (cdr fields)))))))

(define enum-variant-list-types ((variants enum-variant-listp))
  :returns (types type-listp)
  :short "The types of the fields of all the variants of an enumeration."
  (if (endp variants)
      nil
    (append (fields-types (enum-variant->fields (car variants)))
            (enum-variant-list-types (cdr variants)))))

(define adt-field-types ((name stringp) (sigs signaturesp))
  :returns (types type-listp)
  :short "The types of the fields of a struct,
          or of all the variants of an enumeration, of a name."
  (b* ((name (acl2::str-fix name))
       (structs (signatures->structs sigs))
       (enums (signatures->enums sigs)))
    (cond ((omap::assoc name structs)
           (fields-types (omap::lookup name structs)))
          ((omap::assoc name enums)
           (enum-variant-list-types (omap::lookup name enums)))
          (t nil))))

(define adts-peelable ((names string-listp)
                       (remaining string-listp)
                       (sigs signaturesp))
  :returns (peelable string-listp)
  :short "The structs and enumerations among some
          that contain none of the remaining ones."
  (b* (((when (endp names)) nil)
       (name (str::str-fix (car names)))
       (rest (adts-peelable (cdr names) remaining sigs)))
    (if (intersectp-equal (type-list-adt-names (adt-field-types name sigs))
                          (str::string-list-fix remaining))
        rest
      (cons name rest))))

(define adts-acyclic-loop ((remaining string-listp)
                           (sigs signaturesp)
                           (fuel true-listp))
  :returns (yes/no booleanp)
  :short "Check if the remaining structs and enumerations
          contain each other without a cycle,
          by removing those that contain none of the others, repeatedly."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each round removes at least one, so as many rounds as there are
     structs and enumerations are enough: @('fuel') counts them."))
  :measure (acl2-count fuel)
  (b* ((remaining (str::string-list-fix remaining))
       ((when (endp remaining)) t)
       ((when (endp fuel)) nil)
       (peelable (adts-peelable remaining remaining sigs))
       ((when (endp peelable)) nil))
    (adts-acyclic-loop (set-difference-equal remaining peelable)
                       sigs
                       (cdr fuel))))

(define signatures-acyclic-p ((names string-listp) (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if no struct or enumeration contains itself,
          directly or through others, not behind references
          (rustc's error E0072),
          given the names of the structs and enumerations."
  (adts-acyclic-loop names sigs (str::string-list-fix names)))

(define fields-valid-p ((fields fieldsp))
  :returns (yes/no booleanp)
  :short "Check if the fields of a struct or of a variant are valid:
          their names are distinct (rustc's error E0124),
          and their types have no references,
          which would need lifetimes (E0106)."
  (and (no-duplicatesp-equal (fields-keys fields))
       (= (type-list-references (fields-types fields)) 0)))

(define enum-variant-list-valid-p ((variants enum-variant-listp))
  :returns (yes/no booleanp)
  :short "Check if the fields of the variants of an enumeration are valid."
  (or (endp variants)
      (and (fields-valid-p (enum-variant->fields (car variants)))
           (enum-variant-list-valid-p (cdr variants)))))

(define adts-valid-p ((names string-listp) (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the fields of the structs,
          and of the variants of the enumerations, of some names are valid."
  (b* (((when (endp names)) t)
       (name (str::str-fix (car names)))
       (structs (signatures->structs sigs))
       (enums (signatures->enums sigs)))
    (and (or (not (omap::assoc name structs))
             (fields-valid-p (omap::lookup name structs)))
         (or (not (omap::assoc name enums))
             (enum-variant-list-valid-p (omap::lookup name enums)))
         (adts-valid-p (cdr names) sigs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions, items, and crates.

(define function-param-list-env ((params rust$::function-param-listp)
                                 (env typing-envp))
  :returns (mv (okp booleanp) (new-env typing-envp))
  :short "Check the patterns of the parameters of a function
          against their types,
          and add the locals that they bind to an environment."
  (b* (((when (endp params)) (mv t (typing-env-fix env)))
       (param (car params))
       ((unless (rust$::function-param-case param :function-param-pattern))
        (mv nil (typing-env-fix env)))
       (stype? (rust$::function-param-pattern->type param))
       ((unless (rust$::type-option-case stype? :some))
        (mv nil (typing-env-fix env)))
       (type (denoted-type (rust$::type-option-some->val stype?)
                           (typing-env->structs env)
                           (typing-env->enums env)))
       ((when (fty::reserrp type)) (mv nil (typing-env-fix env)))
       (pattern (rust$::function-param-pattern->pattern param))
       ((unless (pattern-no-top-alt-typing-p pattern type env))
        (mv nil (typing-env-fix env))))
    (function-param-list-env
     (cdr params)
     (env-add-locals (pattern-no-top-alt-binding-types pattern type env)
                     env))))

(define function-elision-valid-p ((params type-listp) (return-type typep))
  :returns (yes/no booleanp)
  :short "Check the elision of the lifetimes of a signature:
          a return type with references needs exactly one reference
          in the types of the parameters (rustc's error E0106)."
  (or (= (type-references return-type) 0)
      (= (type-list-references params) 1)))

(define function-typing-p ((item rust$::itemp)
                           (typing node-typingp)
                           (env typing-envp))
  :guard (rust$::item-case item :function)
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the typing of a function:
          the typing of its body, with its parameters as locals,
          coerced to its return type."
  (b* ((body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some)) nil)
       (return-type (denoted-return-type (rust$::function->return-type item)
                                         (typing-env->structs env)
                                         (typing-env->enums env)))
       ((when (fty::reserrp return-type)) nil)
       ((mv okp env1) (function-param-list-env
                       (rust$::function->parameters item)
                       env))
       ((unless okp) nil)
       (env1 (change-typing-env env1
                                :return-type return-type
                                :breakables nil))
       ((mv found sig) (env-function
                        (rust$::identifier->name (rust$::function->name item))
                        env)))
    (and found
         (function-elision-valid-p (function-signature->parameters sig)
                                   return-type)
         (block-expression-typing-p (rust$::block-expression-option-some->val
                                     body?)
                                    typing
                                    env1
                                    return-type
                                    "")
         (coercible-p (node-typing->type typing) return-type)
         (endp (node-typing->escapes typing)))))

(define item-typing-p ((item rust$::itemp)
                       (typing node-typingp)
                       (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the typing of an item:
          that of the body of a function,
          and the default typing for a struct or an enumeration,
          whose fields are checked with the signatures."
  (rust$::item-case
   item
   :function (function-typing-p item typing env)
   :struct-struct (equal (node-typing-fix typing) (default-node-typing))
   :tuple-struct (equal (node-typing-fix typing) (default-node-typing))
   :enumeration (equal (node-typing-fix typing) (default-node-typing))
   :otherwise nil))

(define item-list-typing-p ((items rust$::item-listp)
                            (typings node-typing-listp)
                            (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Lift @(tsee item-typing-p) to lists."
  (if (endp items)
      (endp typings)
    (and (consp typings)
         (item-typing-p (car items) (car typings) env)
         (item-list-typing-p (cdr items) (cdr typings) env))))

(define attribute-list-library-p ((attrs rust$::attribute-listp))
  :returns (yes/no booleanp)
  :short "Check if attributes of a crate make it a library:
          @('crate_type = \"lib\"') or @('crate_type = \"rlib\"')."
  (and (consp attrs)
       (or (b* ((attribute (car attrs)))
             (and (rust$::attribute-case attribute :inner-attribute)
                  (b* ((attr (rust$::inner-attribute->attr attribute))
                       ((mv string? text)
                        (attr-input-plain-string (rust$::attr->input attr))))
                    (and (eq (attr-kind attr) :crate-type)
                         string?
                         (member-equal text '("lib" "rlib"))
                         t))))
           (attribute-list-library-p (cdr attrs)))))

(define main-function-valid-p ((sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a crate has a valid @('main') function:
          one (rustc's error E0601), without parameters (E0580),
          returning @('()') or @('!') (E0277)."
  (b* ((table (signatures->functions sigs))
       ((unless (omap::assoc "main" table)) nil)
       (sig (omap::lookup "main" table))
       (return-type (function-signature->return-type sig)))
    (and (endp (function-signature->parameters sig))
         (or (equal return-type (type-unit))
             (type-case return-type :never)))))

(define crate-env ((crate rust$::cratep)
                   (sigs signaturesp)
                   (beyond-r0 booleanp))
  :returns (env typing-envp)
  :short "The environment of the items of a crate,
          with or without the rules for the operations beyond R0."
  (b* ((items (rust$::crate->items crate)))
    (make-typing-env :sigs sigs
                     :structs (item-list-struct-names items)
                     :enums (item-list-enum-names items)
                     :locals nil
                     :return-type (type-unit)
                     :breakables nil
                     :beyond-r0 beyond-r0)))

(define crate-typing-mode-p ((crate rust$::cratep)
                             (typings node-typing-listp)
                             (beyond-r0 booleanp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment of typing for crates,
          with or without the rules for the operations beyond R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "A crate relates to the typings of its items, in order:
     its signatures are valid (see @(tsee crate-signatures)),
     the fields of its structs and variants are valid,
     no struct or enumeration contains itself,
     its functions are well typed,
     and it has a valid @('main') function,
     unless its type is a library."))
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) nil)
       (env (crate-env crate sigs beyond-r0))
       (names (append (typing-env->structs env) (typing-env->enums env))))
    (and (adts-valid-p names sigs)
         (signatures-acyclic-p names sigs)
         (item-list-typing-p (rust$::crate->items crate) typings env)
         (or (attribute-list-library-p (rust$::crate->attrs crate))
             (main-function-valid-p sigs)))))

(define crate-typing-p ((crate rust$::cratep) (typings node-typing-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment of typing for crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the judgment without the rules for the operations beyond R0
     (see @(tsee crate-typing-mode-p))."))
  (crate-typing-mode-p crate typings nil))

(define-sk crate-types-p ((crate rust$::cratep) (beyond-r0 booleanp))
  :returns (yes/no booleanp)
  :short "Check if a crate has typings,
          with or without the rules for the operations beyond R0."
  (exists (typings)
          (and (node-typing-listp typings)
               (crate-typing-mode-p crate typings beyond-r0))))

(define crate-operations-beyond-r0-p ((crate rust$::cratep))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the operations of an elaborated crate are beyond R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are when the crate has typings
     with the rules for the operations beyond R0, and not without them.
     Those rules give a type to
     what the standard library defines on the types of R0:
     the comparisons of references, of any mutability,
     of tuples, arrays, and @('()'), and with a right operand of type @('!')
     (see @(tsee comparable-types-p));
     the operators and compound assignments
     with shared references as operands,
     as in @('&1u8 + 2u8') and @('x += &1u8');
     and the negations of shared references, and @('!') on @('!');
     and to the casts of enumerations without fields to integer types.")
   (xdoc::p
    "An elaborated crate in R0 is one that the predicate of R0 admits
     (see @(tsee crate-r0p)),
     whose names are not beyond R0 (see @(tsee crate-names-beyond-r0-p)),
     and whose operations are not beyond R0."))
  (and (crate-types-p crate t)
       (not (crate-types-p crate nil))))
