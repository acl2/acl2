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
(include-book "../editions")
(include-book "../versions")

(include-book "centaur/fty/baselists" :dir :system)
(include-book "kestrel/fty/nat-set" :dir :system)
(include-book "std/strings/decimal" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; as in typing.lisp.

(fty::deftypes ity/ity-list

  (fty::deftagsum ity
    :short "Fixtype of the types of inference."
    :long
    (xdoc::topstring
     (xdoc::p
      "These are the types of R0 (see @(tsee type)),
       with variables of inference, each named by a natural number,
       which may stand for a type anywhere in a type,
       as in @('[?0; 2]').
       What is known of a variable is in the state of inference
       (see @(tsee infer-state))."))
    (:integer ((type integer-type)))
    (:bool ())
    (:char ())
    (:tuple ((elements ity-list)))
    (:array ((type ity)
             (length nat)))
    (:reference ((mut bool)
                 (type ity)))
    (:struct ((name string)))
    (:enum ((name string)))
    (:never ())
    (:var ((index nat)))
    :pred ityp)

  (fty::deflist ity-list
    :short "Fixtype of lists of types of inference."
    :elt-type ity
    :true-listp t
    :elementp-of-nil nil
    :pred ity-listp))

(fty::defoption ity-option
  ity
  :short "Fixtype of optional types of inference."
  :pred ity-optionp)

(fty::deftagsum var-kind
  :short "Fixtype of the kinds of the variables of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "As in rustc:
     a variable for the type of an integer literal without a suffix,
     which only an integer type can replace,
     and which falls back to @('i32');
     a variable for the type of a diverging expression,
     which falls back to @('()') or @('!'),
     depending on the version and the edition;
     and a general variable, which has no fallback."))
  (:general ())
  (:int ())
  (:diverging ())
  :pred var-kindp)

(fty::defprod ivar
  :short "Fixtype of the variables of inference,
          with what is known of them."
  :long
  (xdoc::topstring
   (xdoc::p
    "The index names the variable,
     and the binding is the type that replaces it, if one does.
     A binding has no variable that has a binding,
     so replacing the variables with bindings once
     gives a type whose variables have none."))
  ((index nat)
   (kind var-kind)
   (binding ity-option))
  :pred ivarp)

(fty::defoption ivar-option
  ivar
  :short "Fixtype of optional variables of inference."
  :pred ivar-optionp)

(fty::deflist ivar-list
  :short "Fixtype of lists of variables of inference."
  :elt-type ivar
  :true-listp t
  :elementp-of-nil nil
  :pred ivar-listp)

(fty::defprod infer-state
  :short "Fixtype of the states of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "The variables made so far, with what is known of them,
     and the index of the next one."))
  ((vars ivar-list)
   (next nat))
  :pred infer-statep)

(fty::deftagsum reborrow
  :short "Fixtype of the reborrows that a coercion makes."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where a value @('r') of a type @('&mut T')
     is coerced to a type known to be a reference to @('T'),
     rustc reborrows it instead of moving it:
     it takes @('&*r') or @('&mut *r').
     So @('r') can be used again after @('let s: &mut u8 = r;'),
     but not after @('let s = r;'),
     where the type of @('s') is not known when @('r') is coerced to it.
     The other coercions make none.
     Those that dereference more than once, as from @('&mut &mut T'),
     also borrow the place that they get to,
     but adjusting writes that (see @(see adjustments))."))
  (:none ())
  (:shared ())
  (:mut ())
  :pred reborrowp)

(fty::defoption reborrow-option
  reborrow
  :short "Fixtype of optional reborrows of coercions."
  :pred reborrow-optionp)

(fty::deflist reborrow-list
  :short "Fixtype of lists of reborrows of coercions."
  :elt-type reborrow
  :true-listp t
  :elementp-of-nil nil
  :pred reborrow-listp)

(fty::deftagsum expectation
  :short "Fixtype of the expectations of the judgment of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are rustc's expectations that R0 has:
     none; a type that the expression is to have,
     to which the rules that coerce it coerce it;
     and a type that it is cast to,
     which only the rules of integer literals and arrays use.
     The type is as rustc passes it, with its variables:
     some rules resolve them, and some do not."))
  (:none ())
  (:has-type ((type ity)))
  (:castable ((type ity)))
  :pred expectationp)

(fty::defprod ityped-local
  :short "Fixtype of the locals in scope, with their types of inference."
  ((name string)
   (type ity))
  :pred ityped-localp)

(fty::deflist ityped-local-list
  :short "Fixtype of lists of locals with their types of inference."
  :elt-type ityped-local
  :true-listp t
  :elementp-of-nil nil
  :pred ityped-local-listp)

(fty::deflist ityped-local-list-list
  :short "Fixtype of lists of lists of locals with their types of inference,
          such as those that the patterns of the arms of a @('match') bind."
  :elt-type ityped-local-list
  :true-listp t
  :elementp-of-nil t
  :pred ityped-local-list-listp)

(fty::defprod icoerce
  :short "Fixtype of the coercions of values to a common type
          in progress."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('CoerceMany'):
     the type that the values are coerced to,
     the common type so far, if a value or a forced @('()') gave one,
     whether a value has been coerced,
     and the numbers of the coercions of the values so far
     (see @(tsee istate)).
     The first value is coerced to the expected type,
     and each other one to the common type so far,
     or the values before it to its type."))
  ((expected ity)
   (final ity-option)
   (pushed bool)
   (coercions acl2::nat-list))
  :pred icoercep)

(fty::defoption icoerce-option
  icoerce
  :short "Fixtype of optional coercions of values to a common type."
  :pred icoerce-optionp)

(fty::defprod ibreakable
  :short "Fixtype of the loops and labeled blocks
          around an expression, in inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "A loop or labeled block has its label,
     or the empty string if it has none, its kind,
     the coercion of the values of the @('break')s that leave it
     to a common type, which a @('while') does not have,
     and whether a @('break') whose value does not diverge leaves it
     (rustc's @('may_break'))."))
  ((label string)
   (kind label-kind)
   (coerce icoerce-option)
   (may-break bool))
  :pred ibreakablep)

(fty::deflist ibreakable-list
  :short "Fixtype of lists of loops and labeled blocks in inference."
  :elt-type ibreakable
  :true-listp t
  :elementp-of-nil nil
  :pred ibreakable-listp)

(fty::deftagsum binding-mode
  :short "Fixtype of the default binding modes of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's default binding mode:
     by value, or by reference, shared or mutable,
     after a pattern has matched through a reference."))
  (:move ())
  (:ref ((mut bool)))
  :pred binding-modep)

(fty::deftagsum ideferred
  :short "Fixtype of the checks that wait until after the fallback."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc checks casts after the fallback,
     and an obligation of a trait of the standard library
     once the types that it is on are known.
     In R0 these are: a cast, from a type to a type;
     a negation with @('-') of an integer variable,
     whose type is then to be signed (the trait @('Neg'));
     an index whose type is not known when it is checked,
     which is then to be @('usize') (the trait @('Index'));
     and the elements of an array @('[e; n]') with @('n') above 1,
     whose type is then to be @('Copy')."))
  (:cast ((from ity)
          (to type)))
  (:neg ((operand ity)))
  (:index ((type ity)))
  (:copy ((type ity)))
  :pred ideferredp)

(fty::deflist ideferred-list
  :short "Fixtype of lists of checks that wait until after the fallback."
  :elt-type ideferred
  :true-listp t
  :elementp-of-nil nil
  :pred ideferred-listp)

(fty::defprod istate
  :short "Fixtype of the states that the judgment of inference threads."
  :long
  (xdoc::topstring
   (xdoc::p
    "The state of inference (see @(tsee infer-state)),
     the loops and labeled blocks around the expression,
     innermost first,
     whose @('break')s coerce their values to a common type
     as they are checked,
     the checks that wait until after the fallback, the last first,
     and the reborrows of the coercions made so far, the last first.")
   (xdoc::p
    "The number of a coercion is the number of those before it.
     An expression whose value is coerced is coerced
     right after it is checked,
     so the number of its coercion is how many its state after has.
     A value that could be coerced but is not, as in @('let ref x = e;'),
     counts as a coercion without a reborrow.
     Elaboration writes the reborrows (see @(tsee expression-elaborate))."))
  ((infer infer-state)
   (breakables ibreakable-list)
   (deferred ideferred-list)
   (reborrows reborrow-list))
  :pred istatep)

(fty::deftypes inode-typings
  (fty::defprod inode-typing
    :short "Fixtype of the typings with variables of the nodes of a tree."
    :long
    (xdoc::topstring
     (xdoc::p
      "The type with variables of the node,
       whether it diverges,
       the typings of its parts, in the order in which rustc checks them,
       and the state after the node,
       from which the judgment of inference reads
       the state after each part.
       A pattern has a typing too, without parts,
       whose type is the type that the pattern is checked against."))
    ((type ity)
     (diverges bool)
     (parts inode-typing-list)
     (after istate))
    :pred inode-typingp
    :measure (two-nats-measure (acl2-count x) 1))
  (fty::deflist inode-typing-list
    :short "Fixtype of lists of typings with variables of nodes."
    :elt-type inode-typing
    :true-listp t
    :elementp-of-nil nil
    :pred inode-typing-listp
    :measure (two-nats-measure (acl2-count x) 0)))

(fty::defprod ienv
  :short "Fixtype of the environments of the judgment of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "The signatures of the items of the crate,
     the names of its structs and enumerations,
     the locals in scope, innermost first,
     the return type of the function,
     and the version of rustc and the edition,
     on which the fallback and patterns depend."))
  ((sigs signatures)
   (structs str::string-list)
   (enums str::string-list)
   (locals ityped-local-list)
   (return-type type)
   (version version)
   (edition edition))
  :pred ienvp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable acl2::natp-when-result-not-error
                          typep-when-result-not-error
                          signaturesp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ elaboration
  :parents (type-system)
  :short "The rules of inference, and the elaboration of crates."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc infers the type of each integer literal without a suffix,
     the type of each @('let') without a type,
     what each placeholder @('_') in the type of a @('let') stands for,
     and the binding modes of patterns.
     It checks each body once, in order,
     giving each expression an expected type or none,
     with variables for the types that it does not know yet,
     which coercions and the other rules unify.
     After the body, a variable that nothing fixed falls back:
     to @('i32') for an integer literal,
     and to @('()') or @('!') for a diverging expression.
     The casts are checked after the fallback,
     so a cast does not fix the type of its operand.")
   (xdoc::p
    "Here are the types with variables of inference,
     the states of inference, unification,
     the coercions, the expectations, the rules of operators and patterns,
     the fallback and the checks that wait for it;
     the judgment of inference (see @(tsee crate-inference-p)),
     with a rule for each construct after rustc's checking,
     which inference computes (see @(see inference));
     and the elaboration of a crate:
     what inference finds is written in it,
     namely the suffixes of integer literals, the types of @('let')s,
     the binding modes of patterns,
     and the reborrows of mutable references."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types and types of inference.

(defines type-to-ity
  :short "The type of inference of a type."
  :flag-local nil

  (define type-to-ity ((type typep))
    :returns (ity ityp)
    :measure (type-count type)
    (type-case type
               :integer (ity-integer type.type)
               :bool (ity-bool)
               :char (ity-char)
               :tuple (ity-tuple (type-list-to-ity-list type.elements))
               :array (make-ity-array :type (type-to-ity type.type)
                                      :length type.length)
               :reference (make-ity-reference :mut type.mut
                                              :type (type-to-ity type.type))
               :struct (ity-struct type.name)
               :enum (ity-enum type.name)
               :never (ity-never)))

  (define type-list-to-ity-list ((types type-listp))
    :returns (itys ity-listp)
    :measure (type-list-count types)
    (if (endp types)
        nil
      (cons (type-to-ity (car types))
            (type-list-to-ity-list (cdr types)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual type-to-ity))

(defines ity-groundp
  :short "Check if a type of inference has no variables."
  :flag-local nil

  (define ity-groundp ((ity ityp))
    :returns (yes/no booleanp)
    :measure (ity-count ity)
    (ity-case ity
              :tuple (ity-list-groundp ity.elements)
              :array (ity-groundp ity.type)
              :reference (ity-groundp ity.type)
              :var nil
              :otherwise t))

  (define ity-list-groundp ((itys ity-listp))
    :returns (yes/no booleanp)
    :measure (ity-list-count itys)
    (or (endp itys)
        (and (ity-groundp (car itys))
             (ity-list-groundp (cdr itys)))))

  ///

  (fty::deffixequiv-mutual ity-groundp))

(defines ity-to-type
  :short "The type of a type of inference without variables."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variable gives @('()');
     the function is meant for types without variables
     (see @(tsee ity-groundp))."))
  :flag-local nil

  (define ity-to-type ((ity ityp))
    :returns (type typep)
    :measure (ity-count ity)
    (ity-case ity
              :integer (type-integer ity.type)
              :bool (type-bool)
              :char (type-char)
              :tuple (type-tuple (ity-list-to-type-list ity.elements))
              :array (make-type-array :type (ity-to-type ity.type)
                                      :length ity.length)
              :reference (make-type-reference :mut ity.mut
                                              :type (ity-to-type ity.type))
              :struct (type-struct ity.name)
              :enum (type-enum ity.name)
              :never (type-never)
              :var (type-unit)))

  (define ity-list-to-type-list ((itys ity-listp))
    :returns (types type-listp)
    :measure (ity-list-count itys)
    (if (endp itys)
        nil
      (cons (ity-to-type (car itys))
            (ity-list-to-type-list (cdr itys)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual ity-to-type))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The variables of a state.

(define ivar-list-lookup ((index natp) (vars ivar-listp))
  :returns (var? ivar-optionp)
  :short "The variable with an index, if there is one."
  (b* (((when (endp vars)) nil)
       (var (ivar-fix (car vars))))
    (if (equal (ivar->index var) (lnfix index))
        var
      (ivar-list-lookup index (cdr vars)))))

(define ivar-list-update ((var ivarp) (vars ivar-listp))
  :returns (new-vars ivar-listp)
  :short "Replace the variable with the index of a variable by it."
  (b* (((when (endp vars)) nil)
       (old (ivar-fix (car vars))))
    (if (equal (ivar->index old) (ivar->index var))
        (cons (ivar-fix var) (ivar-list-fix (cdr vars)))
      (cons old (ivar-list-update var (cdr vars))))))

(define fresh-var ((kind var-kindp) (ist infer-statep))
  :returns (mv (var ityp) (new-ist infer-statep))
  :short "A new variable of a kind."
  (b* ((index (infer-state->next ist)))
    (mv (ity-var index)
        (make-infer-state
         :vars (cons (make-ivar :index index :kind kind :binding nil)
                     (infer-state->vars ist))
         :next (1+ index)))))

(defines ity-resolve
  :short "Replace the variables of a type of inference
          with their bindings, if they have them."
  :flag-local nil

  (define ity-resolve ((ity ityp) (vars ivar-listp))
    :returns (new-ity ityp)
    :measure (ity-count ity)
    (ity-case ity
              :tuple (ity-tuple (ity-list-resolve ity.elements vars))
              :array (make-ity-array :type (ity-resolve ity.type vars)
                                     :length ity.length)
              :reference (make-ity-reference :mut ity.mut
                                             :type (ity-resolve ity.type vars))
              :var (b* ((var? (ivar-list-lookup ity.index vars)))
                     (if (and var?
                              (ity-option-case (ivar->binding var?) :some))
                         (ity-option-some->val (ivar->binding var?))
                       (ity-fix ity)))
              :otherwise (ity-fix ity)))

  (define ity-list-resolve ((itys ity-listp) (vars ivar-listp))
    :returns (new-itys ity-listp)
    :measure (ity-list-count itys)
    (if (endp itys)
        nil
      (cons (ity-resolve (car itys) vars)
            (ity-list-resolve (cdr itys) vars))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual ity-resolve))

(defines ity-vars
  :short "The variables of a type of inference."
  :flag-local nil

  (define ity-vars ((ity ityp))
    :returns (vars acl2::nat-setp)
    :measure (ity-count ity)
    (ity-case ity
              :tuple (ity-list-vars ity.elements)
              :array (ity-vars ity.type)
              :reference (ity-vars ity.type)
              :var (set::insert ity.index nil)
              :otherwise nil))

  (define ity-list-vars ((itys ity-listp))
    :returns (vars acl2::nat-setp)
    :measure (ity-list-count itys)
    (if (endp itys)
        nil
      (set::union (ity-vars (car itys))
                  (ity-list-vars (cdr itys)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual ity-vars)

  (defrule ity-list-vars-of-append
    (equal (ity-list-vars (append itys1 itys2))
           (set::union (ity-list-vars itys1) (ity-list-vars itys2)))
    :induct (len itys1)
    :enable (append len))

  (defrule in-ity-list-vars-when-car-var
    (implies (and (consp itys)
                  (ity-case (car itys) :var))
             (set::in (ity-var->index (car itys)) (ity-list-vars itys)))
    :enable (ity-vars ity-list-vars))

  (defrule subset-of-ity-vars-of-car
    (implies (consp itys)
             (and (set::subset (ity-vars (car itys))
                               (set::union (ity-list-vars itys) vars))
                  (set::subset (ity-vars (car itys))
                               (set::union vars (ity-list-vars itys)))))
    :expand (ity-list-vars itys)
    :enable set::expensive-rules))

(defines ity-subst
  :short "Replace a variable in a type of inference."
  :flag-local nil

  (define ity-subst ((index natp) (replacement ityp) (ity ityp))
    :returns (new-ity ityp)
    :measure (ity-count ity)
    (ity-case ity
              :tuple (ity-tuple (ity-list-subst index replacement ity.elements))
              :array (make-ity-array
                      :type (ity-subst index replacement ity.type)
                      :length ity.length)
              :reference (make-ity-reference
                          :mut ity.mut
                          :type (ity-subst index replacement ity.type))
              :var (if (equal ity.index (lnfix index))
                       (ity-fix replacement)
                     (ity-fix ity))
              :otherwise (ity-fix ity)))

  (define ity-list-subst ((index natp) (replacement ityp) (itys ity-listp))
    :returns (new-itys ity-listp)
    :measure (ity-list-count itys)
    (if (endp itys)
        nil
      (cons (ity-subst index replacement (car itys))
            (ity-list-subst index replacement (cdr itys)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual ity-subst
    :hints (("Goal" :in-theory (enable nfix))))

  (defthm-ity-subst-flag
    (defthm in-ity-vars-of-ity-subst
      (equal (set::in var (ity-vars (ity-subst index replacement ity)))
             (or (and (set::in (nfix index) (ity-vars ity))
                      (set::in var (ity-vars replacement)))
                 (and (set::in var (ity-vars ity))
                      (not (equal var (nfix index))))))
      :flag ity-subst)
    (defthm in-ity-list-vars-of-ity-list-subst
      (equal (set::in var
                      (ity-list-vars (ity-list-subst index replacement itys)))
             (or (and (set::in (nfix index) (ity-list-vars itys))
                      (set::in var (ity-vars replacement)))
                 (and (set::in var (ity-list-vars itys))
                      (not (equal var (nfix index))))))
      :flag ity-list-subst)
    :hints (("Goal" :in-theory (enable ity-subst
                                       ity-list-subst
                                       ity-vars
                                       ity-list-vars)))))

(define ivar-list-subst ((index natp) (replacement ityp) (vars ivar-listp))
  :returns (new-vars ivar-listp)
  :short "Replace a variable in the bindings of variables."
  (b* (((when (endp vars)) nil)
       (var (ivar-fix (car vars)))
       (binding (ivar->binding var))
       (var (if (ity-option-case binding :some)
                (change-ivar var
                             :binding (ity-subst index
                                                 replacement
                                                 (ity-option-some->val
                                                  binding)))
              var)))
    (cons var (ivar-list-subst index replacement (cdr vars)))))

(define bind-var ((index natp) (ity ityp) (ist infer-statep))
  :returns (new-ist infer-statep)
  :short "Bind a variable to a type of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type has no variable with a binding,
     and not the variable itself.
     It replaces the variable in the other bindings,
     so that no binding has a variable with a binding."))
  (b* ((vars (ivar-list-subst index ity (infer-state->vars ist)))
       (var? (ivar-list-lookup index vars))
       ((unless var?) (infer-state-fix ist))
       (vars (ivar-list-update (change-ivar var? :binding (ity-fix ity))
                               vars)))
    (change-infer-state ist :vars vars)))

(define var-kind-of ((index natp) (ist infer-statep))
  :returns (kind var-kindp)
  :short "The kind of a variable, @(':general') if there is no such variable."
  (b* ((var? (ivar-list-lookup index (infer-state->vars ist))))
    (if var?
        (ivar->kind var?)
      (var-kind-general))))

(define set-var-kind ((index natp) (kind var-kindp) (ist infer-statep))
  :returns (new-ist infer-statep)
  :short "Change the kind of a variable."
  (b* ((vars (infer-state->vars ist))
       (var? (ivar-list-lookup index vars))
       ((unless var?) (infer-state-fix ist)))
    (change-infer-state
     ist
     :vars (ivar-list-update (change-ivar var? :kind kind) vars))))

(define var-kind-join ((kind1 var-kindp) (kind2 var-kindp))
  :returns (kind var-kindp)
  :short "The kind of the variable that two unified variables become."
  (cond ((or (var-kind-case kind1 :int)
             (var-kind-case kind2 :int))
         (var-kind-int))
        ((or (var-kind-case kind1 :diverging)
             (var-kind-case kind2 :diverging))
         (var-kind-diverging))
        (t (var-kind-general))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Unification.

(define unify-var ((index natp) (ity ityp) (ist infer-statep))
  :returns (mv (okp booleanp) (new-ist infer-statep))
  :short "Unify a variable without a binding with a type of inference
          that has no variable with a binding."
  :long
  (xdoc::topstring
   (xdoc::p
    "This binds the variable to the type,
     but fails if the variable occurs in the type,
     or if it is an integer variable
     and the type is neither an integer type nor a variable.
     If the type is a variable,
     it keeps the kinds of both (see @(tsee var-kind-join))."))
  (b* (((when (set::in (lnfix index) (ity-vars ity)))
        (mv nil (infer-state-fix ist)))
       (kind (var-kind-of index ist))
       ((when (ity-case ity :var))
        (b* ((other (ity-var->index ity))
             (new-kind (var-kind-join kind (var-kind-of other ist))))
          (mv t (bind-var index ity (set-var-kind other new-kind ist)))))
       ((when (and (var-kind-case kind :int)
                   (not (ity-case ity :integer))))
        (mv nil (infer-state-fix ist))))
    (mv t (bind-var index ity ist)))
  ///

  (defret not-in-ity-vars-when-unify-var
    (implies (and okp
                  (natp index))
             (not (set::in index (ity-vars ity))))
    :hints (("Goal" :in-theory (enable nfix)))))

(define ity-parts ((a ityp) (b ityp))
  :returns (mv (okp booleanp) (as ity-listp) (bs ity-listp))
  :short "The parts of two different types of inference, neither a variable,
          whose unification unifies the types,
          if the types have the same form."
  (ity-case
   a
   :tuple (if (and (ity-case b :tuple)
                   (equal (len a.elements) (len (ity-tuple->elements b))))
              (mv t a.elements (ity-tuple->elements b))
            (mv nil nil nil))
   :array (if (and (ity-case b :array)
                   (equal a.length (ity-array->length b)))
              (mv t (list a.type) (list (ity-array->type b)))
            (mv nil nil nil))
   :reference (if (and (ity-case b :reference)
                       (equal a.mut (ity-reference->mut b)))
                  (mv t (list a.type) (list (ity-reference->type b)))
                (mv nil nil nil))
   :otherwise (mv nil nil nil))
  ///

  (defret true-listp-of-ity-parts.as
    (true-listp as)
    :rule-classes :type-prescription)

  (defret true-listp-of-ity-parts.bs
    (true-listp bs)
    :rule-classes :type-prescription)

  (defret ity-list-count-of-ity-parts
    (implies okp
             (and (< (ity-list-count as) (ity-count a))
                  (< (ity-list-count bs) (ity-count b))))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable ity-count ity-list-count))))

  (defret ity-list-vars-of-ity-parts
    (implies okp
             (and (equal (ity-list-vars as) (ity-vars a))
                  (equal (ity-list-vars bs) (ity-vars b))))
    :hints (("Goal" :in-theory (enable ity-vars ity-list-vars)))))

(define ity-lists-var-count ((as ity-listp) (bs ity-listp))
  :returns (count natp :rule-classes :type-prescription)
  :short "The number of variables in two lists of types of inference,
          for the measure of @(tsee unify-lists)."
  (set::cardinality (set::union (ity-list-vars as) (ity-list-vars bs)))
  ///

  (local (in-theory (disable set::expand-cardinality-of-union)))

  (defrule ity-lists-var-count-of-cdrs
    (<= (ity-lists-var-count (cdr as) (cdr bs))
        (ity-lists-var-count as bs))
    :rule-classes :linear
    :prep-lemmas
    ((defrule lemma
       (set::subset (set::union (ity-list-vars (cdr as))
                                (ity-list-vars (cdr bs)))
                    (set::union (ity-list-vars as) (ity-list-vars bs)))
       :enable (ity-list-vars set::expensive-rules))))

  (defrule ity-lists-var-count-of-ity-parts
    (b* (((mv okp a-parts b-parts) (ity-parts (car as) (car bs))))
      (implies (and (consp as)
                    (consp bs)
                    okp)
               (equal (ity-lists-var-count (append a-parts (cdr as))
                                           (append b-parts (cdr bs)))
                      (ity-lists-var-count as bs))))
    :expand ((ity-list-vars as) (ity-list-vars bs)))

  ; Replacing a variable by a type without it leaves fewer variables.

  (defruledl subset-of-ity-list-vars-of-ity-list-subst
    (b* ((vars (set::union (ity-list-vars as) (ity-list-vars bs)))
         (as1 (ity-list-subst index ity (cdr as)))
         (bs1 (ity-list-subst index ity (cdr bs))))
      (implies (and (consp as)
                    (consp bs)
                    (natp index)
                    (set::subset (ity-vars ity) vars)
                    (not (set::in index (ity-vars ity))))
               (set::subset (set::union (ity-list-vars as1)
                                        (ity-list-vars bs1))
                            (set::delete index vars))))
    :expand ((ity-list-vars as) (ity-list-vars bs))
    :enable (nfix set::expensive-rules))

  (defrule ity-lists-var-count-of-ity-list-subst
    (b* ((vars (set::union (ity-list-vars as) (ity-list-vars bs))))
      (implies (and (consp as)
                    (consp bs)
                    (natp index)
                    (set::in index vars)
                    (set::subset (ity-vars ity) vars)
                    (not (set::in index (ity-vars ity))))
               (< (ity-lists-var-count (ity-list-subst index ity (cdr as))
                                       (ity-list-subst index ity (cdr bs)))
                  (ity-lists-var-count as bs))))
    :rule-classes :linear
    :use (subset-of-ity-list-vars-of-ity-list-subst
          (:instance set::subset-cardinality
                     (x (set::union
                         (ity-list-vars (ity-list-subst index ity (cdr as)))
                         (ity-list-vars (ity-list-subst index ity (cdr bs)))))
                     (y (set::delete index
                                     (set::union (ity-list-vars as)
                                                 (ity-list-vars bs))))))
    :enable set::delete-cardinality
    :disable set::subset-cardinality))

(define unify-lists ((as ity-listp) (bs ity-listp) (ist infer-statep))
  :returns (mv (okp booleanp) (new-ist infer-statep))
  :short "Unify the types of inference of two lists, in order,
          when no variable in them has a binding."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two lists are the pairs of types that are still to be unified.
     If the first two types are equal, there is nothing to do for them.
     If one of them is a variable, it is bound to the other type,
     which replaces it in the rest of the lists.
     Otherwise their parts, if they have the same form,
     take their place in the lists (see @(tsee ity-parts)).")
   (xdoc::p
    "This terminates because, at each step,
     the number of variables in the lists decreases,
     as it does when one is bound,
     since it does not occur in the type that replaces it;
     or it does not increase, and the size of the first list decreases.")
   (xdoc::p
    "If the unification fails, the state has the bindings made before that."))
  (b* (((when (endp as)) (mv (endp bs) (infer-state-fix ist)))
       ((when (endp bs)) (mv nil (infer-state-fix ist)))
       (a (ity-fix (car as)))
       (b (ity-fix (car bs)))
       ((when (equal a b)) (unify-lists (cdr as) (cdr bs) ist))
       ((when (or (ity-case a :var) (ity-case b :var)))
        (b* (((mv index ity) (if (ity-case a :var)
                                 (mv (ity-var->index a) b)
                               (mv (ity-var->index b) a)))
             ((mv okp ist1) (unify-var index ity ist))
             ((unless okp) (mv nil ist1)))
          (unify-lists (ity-list-subst index ity (cdr as))
                       (ity-list-subst index ity (cdr bs))
                       ist1)))
       ((mv okp a-parts b-parts) (ity-parts a b))
       ((unless okp) (mv nil (infer-state-fix ist))))
    (unify-lists (append a-parts (cdr as))
                 (append b-parts (cdr bs))
                 ist))
  :measure (two-nats-measure (ity-lists-var-count as bs) (ity-list-count as))
  :hints (("Goal" :in-theory (enable nfix ity-list-count)))
  :prepwork
  ((defrulel ity-list-count-of-append
     (equal (ity-list-count (append itys1 itys2))
            (+ (ity-list-count itys1) (ity-list-count itys2) -1))
     :induct (len itys1)
     :enable (append len fix ity-list-count))))

(define unify-types ((a ityp) (b ityp) (ist infer-statep))
  :returns (mv (okp booleanp) (new-ist infer-statep))
  :short "Unify two types of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "This binds variables so that the two types become equal,
     if it can; otherwise it fails, and returns the state unchanged."))
  (b* ((vars (infer-state->vars ist))
       ((mv okp ist1) (unify-lists (list (ity-resolve a vars))
                                   (list (ity-resolve b vars))
                                   ist)))
    (if okp
        (mv t ist1)
      (mv nil (infer-state-fix ist)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Coercions.

(define ity-ty-var-p ((ity ityp) (ist infer-statep))
  :returns (yes/no booleanp)
  :short "Check if a type of inference, resolved,
          is a variable without a binding that is not an integer variable."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_ty_var') after the resolution of the variables:
     an integer variable is not one."))
  (b* ((ity (ity-resolve ity (infer-state->vars ist))))
    (and (ity-case ity :var)
         (not (var-kind-case (var-kind-of (ity-var->index ity) ist) :int)))))

(define mark-diverging ((ity ityp) (ist infer-statep))
  :returns (new-ist infer-statep)
  :short "Make diverging the variable that a type of inference resolves to,
          if it is a general variable without a binding."
  :long
  (xdoc::topstring
   (xdoc::p
    "A coercion from @('!') does this to its target:
     rustc records such a target among the diverging variables,
     which fall back to @('()') or @('!')."))
  (b* ((ity (ity-resolve ity (infer-state->vars ist)))
       ((unless (ity-case ity :var)) (infer-state-fix ist))
       (index (ity-var->index ity)))
    (if (var-kind-case (var-kind-of index ist) :general)
        (set-var-kind index (var-kind-diverging) ist)
      (infer-state-fix ist))))

(define coerce-autoderef ((referent ityp) (target ityp) (ist infer-statep))
  :returns (mv (okp booleanp) (directp booleanp) (new-ist infer-statep))
  :short "Find the first referent, through references,
          that unifies with the referent of the target of a coercion,
          and say if it is the one given."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc coerces a reference to a reference type
     by trying the referents of the source in turn:
     its referent, the referent of that if it is a reference, and so on,
     until one unifies with the referent of the target,
     failing at one that is not a reference.
     The referent given here is part of a resolved type."))
  :measure (ity-count referent)
  (b* (((mv okp ist1) (unify-types referent target ist))
       ((when okp) (mv t t ist1)))
    (ity-case referent
              :reference (b* (((mv okp & ist1)
                               (coerce-autoderef referent.type target ist)))
                           (mv okp nil ist1))
              :otherwise (mv nil nil (infer-state-fix ist)))))

(define reference-reborrow ((from-mut booleanp) (to-mut booleanp))
  :returns (reborrow reborrowp)
  :short "The reborrow of a coercion of a reference
          to a reference type with the same referent,
          given which of the two are mutable."
  :long
  (xdoc::topstring
   (xdoc::p
    "A shared reference is copied.
     rustc reborrows it too, which makes no difference:
     it can be used again after either."))
  (cond ((not from-mut) (reborrow-none))
        (to-mut (reborrow-mut))
        (t (reborrow-shared))))

(define coerce-ity ((from ityp) (to ityp) (ist infer-statep))
  :returns (mv (okp booleanp) (reborrow reborrowp) (new-ist infer-statep))
  :short "Coerce a type of inference to another, as rustc does."
  :long
  (xdoc::topstring
   (xdoc::p
    "The coerced value has the second type.
     The reborrow is the one that the coercion makes
     (see @(tsee reborrow)).
     As rustc's @('Coerce::coerce') on the types of R0:
     @('!') coerces to any type,
     and makes diverging a variable that it coerces to;
     a variable is unified with the other type;
     a reference coerces to a reference type
     with no more mutability (see @(tsee coerce-autoderef));
     and other types are unified.")
   (xdoc::p
    "This differs from rustc in one way.
     When both types are variables without bindings,
     rustc records a coercion that it makes
     once one of them has a binding;
     here they are unified,
     which differs only where rustc needs to know a type
     before either variable has a binding.")
   (xdoc::p
    "A place of type @('!') that is not read is not coerced
     (see @(tsee istate-coerce-expression))."))
  (b* ((vars (infer-state->vars ist))
       (from (ity-resolve from vars))
       (to (ity-resolve to vars))
       ((when (ity-case from :never))
        (mv t (reborrow-none) (mark-diverging to ist)))
       ((unless (and (not (ity-ty-var-p from ist))
                     (ity-case to :reference)
                     (ity-case from :reference)))
        (b* (((mv okp ist1) (unify-types from to ist)))
          (mv okp (reborrow-none) ist1)))
       ((ity-reference from) from)
       ((ity-reference to) to)
       ((when (and (not from.mut) to.mut))
        (mv nil (reborrow-none) (infer-state-fix ist)))
       ((mv okp directp ist1) (coerce-autoderef from.type to.type ist)))
    (mv okp
        (if directp
            (reference-reborrow from.mut to.mut)
          (reborrow-none))
        ist1)))

(define coerce-lub ((prev ityp) (new ityp) (ist infer-statep))
  :returns (mv (okp booleanp)
               (type ityp)
               (reborrow reborrowp)
               (prev-reborrow reborrow-optionp)
               (new-ist infer-statep))
  :short "The common type of the values so far and of a new value,
          as rustc's @('try_find_coercion_lub') finds it."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the two types are equal, it is that type.
     Otherwise the new value is coerced to the type so far, if it can be;
     otherwise the values so far are coerced to the new type.")
   (xdoc::p
    "The reborrows are that of the new value,
     and that of the values so far if they are coerced now,
     in place of what their coercions before made.
     The types that rustc compares have lifetimes,
     so two mutable references have different types there,
     and the new one is reborrowed also if the types are equal here:
     @('[q, r]') moves @('q') and reborrows @('r').
     This differs from rustc where the two have the same lifetime.
     For example, in rustc 1.87.0,
     @('(p, 1u8).0 = loop { if c { break q; } break p; };')
     moves @('p') if it is a parameter of the function."))
  (b* ((vars (infer-state->vars ist))
       (prev (ity-resolve prev vars))
       (new (ity-resolve new vars))
       ((when (equal prev new))
        (mv t
            prev
            (ity-case new
                      :reference (reference-reborrow new.mut new.mut)
                      :otherwise (reborrow-none))
            nil
            (infer-state-fix ist)))
       ((mv okp reborrow ist1) (coerce-ity new prev ist))
       ((when okp) (mv t prev reborrow nil ist1))
       ((mv okp reborrow ist2) (coerce-ity prev new ist))
       ((when okp) (mv t new (reborrow-none) reborrow ist2)))
    (mv nil prev (reborrow-none) nil (infer-state-fix ist))))

(define icoerce-merged ((coerce icoercep))
  :returns (type ityp)
  :short "The common type so far of a coercion to a common type,
          or its expected type if it has none."
  (b* ((final (icoerce->final coerce)))
    (ity-option-case final
                     :some final.val
                     :none (icoerce->expected coerce))))

(define icoerce-push ((type ityp) (coerce icoercep) (ist infer-statep))
  :returns (mv (okp booleanp)
               (new-coerce icoercep)
               (reborrow reborrowp)
               (prev-reborrow reborrow-optionp)
               (new-ist infer-statep))
  :short "Coerce a value of a type in a coercion to a common type."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('CoerceMany::coerce'):
     the first value is coerced to the expected type,
     which becomes the common type;
     a later one is merged with the common type so far
     (see @(tsee coerce-lub), also for the reborrows)."))
  (b* (((icoerce coerce) coerce)
       ((unless coerce.pushed)
        (b* (((mv okp reborrow ist1)
              (coerce-ity type coerce.expected ist)))
          (if okp
              (mv t
                  (change-icoerce coerce :final coerce.expected :pushed t)
                  reborrow
                  nil
                  ist1)
            (mv nil
                (icoerce-fix coerce)
                (reborrow-none)
                nil
                (infer-state-fix ist)))))
       ((mv okp merged reborrow prev-reborrow ist1)
        (coerce-lub (icoerce-merged coerce) type ist)))
    (if okp
        (mv t
            (change-icoerce coerce :final merged)
            reborrow
            prev-reborrow
            ist1)
      (mv nil
          (icoerce-fix coerce)
          (reborrow-none)
          nil
          (infer-state-fix ist)))))

(define icoerce-forced-unit ((coerce icoercep) (ist infer-statep))
  :returns (mv (okp booleanp) (new-coerce icoercep) (new-ist infer-statep))
  :short "Make @('()') the common type of a coercion to a common type."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('coerce_forced_unit'),
     for a @('break') without a value, an @('if') without an @('else'),
     and a block without a tail that does not diverge:
     the common type so far, or the expected type, is unified with @('()'),
     which does not count as a coerced value."))
  (b* (((mv okp ist1) (unify-types (icoerce-merged coerce)
                                   (ity-tuple nil)
                                   ist)))
    (if okp
        (mv t (change-icoerce coerce :final (ity-tuple nil)) ist1)
      (mv nil (icoerce-fix coerce) (infer-state-fix ist)))))

(define icoerce-complete ((coerce icoercep))
  :returns (type ityp)
  :short "The common type of a coercion to a common type,
          which is @('!') if no value and no forced @('()') has given one."
  (b* ((final (icoerce->final coerce)))
    (ity-option-case final
                     :some final.val
                     :none (ity-never))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expectations and literals.

(define expectation-to-option ((expected expectationp) (ist infer-statep))
  :returns (type? ity-optionp)
  :short "The type of an expectation to have or to be cast to, resolved."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('Expectation::to_option'),
     which the rules of integer literals and arrays use."))
  (expectation-case expected
                    :none nil
                    :has-type (ity-resolve expected.type
                                           (infer-state->vars ist))
                    :castable (ity-resolve expected.type
                                           (infer-state->vars ist))))

(define expectation-only-has-type ((expected expectationp)
                                   (ist infer-statep))
  :returns (type? ity-optionp)
  :short "The type of an expectation to have, resolved."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('Expectation::only_has_type')."))
  (expectation-case expected
                    :has-type (ity-resolve expected.type
                                           (infer-state->vars ist))
                    :otherwise nil))

(define expectation-for-branches ((expected expectationp) (ist infer-statep))
  :returns (new-expected expectationp)
  :short "The expectation of the branches of an @('if') or a @('match')."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('try_structurally_resolve_and_adjust_for_branches'):
     a type to have, resolved,
     unless it is a variable that is not an integer variable;
     and otherwise none, even for a type to be cast to."))
  (expectation-case
   expected
   :has-type (b* ((type (ity-resolve expected.type (infer-state->vars ist))))
               (if (ity-ty-var-p type ist)
                   (expectation-none)
                 (expectation-has-type type)))
   :otherwise (expectation-none)))

(define expectation-coercion-target ((expected expectationp)
                                     (ist infer-statep))
  :returns (mv (type ityp) (new-ist infer-statep))
  :short "The type that a construct coerces its values to:
          the type of an expectation to have, resolved,
          or else a new variable."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('Expectation::coercion_target_type')."))
  (b* ((type? (expectation-only-has-type expected ist)))
    (if type?
        (mv type? (infer-state-fix ist))
      (fresh-var (var-kind-general) ist))))

(define int-lit-ity ((lit rust$::int-litp)
                     (expected expectationp)
                     (ist infer-statep))
  :returns (mv (type? ity-optionp) (new-ist infer-statep))
  :short "The type of an integer literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_lit'):
     a literal with a suffix has the type of its suffix,
     if that names an integer type;
     one without a suffix has the type of its expectation
     if that is an integer type, @('u8') if that is @('char')
     (as in @('65 as char')),
     and otherwise the type of a new integer variable.
     A literal of @('2^128') or more has no type
     (see @(tsee literal-value-too-large-p))."))
  (b* (((when (literal-value-too-large-p (rust$::int-lit-value lit)))
        (mv nil (infer-state-fix ist)))
       (suffix (rust$::int-lit->suffix lit))
       ((unless (equal suffix ""))
        (b* ((type? (integer-type-from-name suffix)))
          (mv (and type? (ity-integer type?)) (infer-state-fix ist))))
       (type? (expectation-to-option expected ist))
       ((when (and type? (ity-case type? :integer)))
        (mv type? (infer-state-fix ist)))
       ((when (and type? (ity-case type? :char)))
        (mv (ity-integer (integer-type-u8)) (infer-state-fix ist))))
    (fresh-var (var-kind-int) ist)))

(define literal-ity ((literal rust$::literalp)
                     (expected expectationp)
                     (ist infer-statep))
  :returns (mv (type? ity-optionp) (new-ist infer-statep))
  :short "The type of a literal, if it has one in R0."
  (rust$::literal-case
   literal
   :bool (mv (ity-bool) (infer-state-fix ist))
   :lit (b* ((lit literal.lit))
          (rust$::lit-case
           lit
           :int (int-lit-ity lit.int expected ist)
           :char (mv (and (not (rust$::char-lit->byte lit.char))
                          (equal (rust$::char-lit->suffix lit.char) "")
                          (ity-char))
                     (infer-state-fix ist))
           :otherwise (mv nil (infer-state-fix ist))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; States and environments.

(define istate-resolve ((ity ityp) (ist istatep))
  :returns (new-ity ityp)
  :short "Resolve a type of inference in a state."
  (ity-resolve ity (infer-state->vars (istate->infer ist))))

(define istate-ty-var-p ((ity ityp) (ist istatep))
  :returns (yes/no booleanp)
  :short "Check if a type of inference, resolved in a state,
          is a variable without a binding that is not an integer variable."
  (ity-ty-var-p ity (istate->infer ist)))

(define istate-fresh-var ((kind var-kindp) (ist istatep))
  :returns (mv (var ityp) (new-ist istatep))
  :short "A new variable of a kind, in a state."
  (b* (((mv var infer) (fresh-var kind (istate->infer ist))))
    (mv var (change-istate ist :infer infer))))

(define istate-fresh-vars ((patterns rust$::pattern-listp) (ist istatep))
  :returns (mv (vars ity-listp) (new-ist istatep))
  :short "New general variables, one for each pattern of a list,
          in a state."
  (b* (((when (endp patterns)) (mv nil (istate-fix ist)))
       ((mv var ist1) (istate-fresh-var (var-kind-general) ist))
       ((mv vars ist2) (istate-fresh-vars (cdr patterns) ist1)))
    (mv (cons var vars) ist2)))

(defines denoted-itys
  :short "The types of inference that syntactic types denote."
  :flag-local nil

  (define denoted-ity ((stype rust$::typep)
                       (structs string-listp)
                       (enums string-listp)
                       (ist istatep))
    :returns (mv (err fty::reserr-optionp)
                 (ity ityp)
                 (new-ist istatep))
    :parents (elaboration denoted-itys)
    :short "The type of inference that the type of a @('let') denotes."
    :long
    (xdoc::topstring
     (xdoc::p
      "This is the type that the syntactic type denotes
       (see @(tsee denoted-type)),
       with a new variable for each placeholder @('_').
       When there is no type,
       the error is that of @(tsee denoted-type)."))
    :no-function nil ; for fty::reserrf
    :measure (rust$::type-count stype)
    (rust$::type-case
     stype
     :parenthesized-type (denoted-ity stype.type structs enums ist)
     :tuple-type
     (b* (((mv err itys ist1)
           (denoted-ity-list stype.elements structs enums ist)))
       (mv err (ity-tuple itys) ist1))
     :reference-type
     (b* (((when (rust$::lifetime-option-case stype.lifetime :some))
           (mv (fty::reserrf (list :outside-r0
                                   (rust$::node-info->span stype.info)
                                   "a lifetime"))
               (ity-tuple nil)
               (istate-fix ist)))
          ((mv err ity ist1) (denoted-ity stype.type structs enums ist))
          (ity (make-ity-reference :mut stype.mut :type ity)))
       (mv err
           (if stype.and-and (make-ity-reference :mut nil :type ity) ity)
           ist1))
     :array-type
     (b* ((length (denoted-array-length stype.length
                                        (rust$::node-info->span stype.info)))
          ((when (fty::reserrp length))
           (mv length (ity-tuple nil) (istate-fix ist)))
          ((mv err ity ist1) (denoted-ity stype.type structs enums ist)))
       (mv err (make-ity-array :type ity :length length) ist1))
     :inferred-type
     (b* (((mv var ist1) (istate-fresh-var (var-kind-general) ist)))
       (mv nil var ist1))
     :otherwise
     (b* ((type (denoted-type stype structs enums))
          ((when (fty::reserrp type))
           (mv type (ity-tuple nil) (istate-fix ist))))
       (mv nil (type-to-ity type) (istate-fix ist)))))

  (define denoted-ity-list ((stypes rust$::type-listp)
                            (structs string-listp)
                            (enums string-listp)
                            (ist istatep))
    :returns (mv (err fty::reserr-optionp)
                 (itys ity-listp)
                 (new-ist istatep))
    :parents (elaboration denoted-itys)
    :short "The types of inference that syntactic types denote, in order."
    :measure (rust$::type-list-count stypes)
    (b* (((when (endp stypes)) (mv nil nil (istate-fix ist)))
         ((mv err ity ist1) (denoted-ity (car stypes) structs enums ist))
         ((when err) (mv err nil ist1))
         ((mv err itys ist2) (denoted-ity-list (cdr stypes)
                                               structs
                                               enums
                                               ist1)))
      (mv err (cons ity itys) ist2)))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual denoted-itys)

  ; Without placeholders, this is the type that the syntactic type denotes.

  (defthm-denoted-itys-flag
    (defthm denoted-ity-when-no-placeholder
      (b* ((type (denoted-type stype structs enums)))
        (implies (and (not (type-has-placeholder-p stype))
                      (not (fty::reserrp type)))
                 (equal (denoted-ity stype structs enums ist)
                        (mv nil (type-to-ity type) (istate-fix ist)))))
      :flag denoted-ity)
    (defthm denoted-ity-list-when-no-placeholder
      (b* ((types (denoted-type-list stypes structs enums)))
        (implies (and (not (type-list-has-placeholder-p stypes))
                      (not (fty::reserrp types)))
                 (equal (denoted-ity-list stypes structs enums ist)
                        (mv nil
                            (type-list-to-ity-list types)
                            (istate-fix ist)))))
      :flag denoted-ity-list)
    :hints (("Goal"
             :in-theory (enable denoted-type
                                denoted-type-list
                                type-has-placeholder-p
                                type-list-has-placeholder-p
                                type-to-ity
                                type-list-to-ity-list)
             :expand ((:free (types) (type-to-ity (type-tuple types))))))))

(define istate-unify ((a ityp) (b ityp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Unify two types of inference, in a state."
  (b* (((mv okp infer) (unify-types a b (istate->infer ist))))
    (mv okp (change-istate ist :infer infer))))

(define istate-add-reborrow ((reborrow reborrowp) (ist istatep))
  :returns (new-ist istatep)
  :short "Record the reborrow of a coercion, in a state."
  (change-istate ist :reborrows (cons reborrow (istate->reborrows ist))))

(define istate-coerce ((from ityp) (to ityp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Coerce a type of inference to another, in a state,
          which records the reborrow."
  (b* (((mv okp reborrow infer) (coerce-ity from to (istate->infer ist))))
    (mv okp
        (istate-add-reborrow reborrow (change-istate ist :infer infer)))))

(define istate-not-coerced ((ist istatep))
  :returns (new-ist istatep)
  :short "Record, in a state, that a value that could be coerced is not."
  (istate-add-reborrow (reborrow-none) ist))

(define istate-defer ((check ideferredp) (ist istatep))
  :returns (new-ist istatep)
  :short "Add a check that waits until after the fallback to a state."
  (change-istate ist :deferred (cons check (istate->deferred ist))))

(define ienv-typing-env ((env ienvp))
  :returns (tenv typing-envp)
  :short "The environment of typing with the items of an environment
          of inference, for the functions that look up items."
  (b* (((ienv env) env))
    (make-typing-env :sigs env.sigs
                     :structs env.structs
                     :enums env.enums
                     :locals nil
                     :return-type env.return-type
                     :breakables nil
                     :beyond-r0 nil)))

(define ityped-local-list-lookup ((name stringp)
                                  (locals ityped-local-listp))
  :returns (type? ity-optionp)
  :short "The type of the first local with a name, if there is one."
  (b* (((when (endp locals)) nil)
       (local (ityped-local-fix (car locals))))
    (if (equal (ityped-local->name local) (acl2::str-fix name))
        (ityped-local->type local)
      (ityped-local-list-lookup name (cdr locals)))))

(define ienv-add-locals ((locals ityped-local-listp) (env ienvp))
  :returns (new-env ienvp)
  :short "Add locals to an environment of inference."
  (change-ienv env :locals (append (ityped-local-list-fix locals)
                                   (ienv->locals env))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

; For the guards of the appends of the locals that the patterns bind.
(local
 (defrule true-listp-when-ityped-local-listp
   (implies (ityped-local-listp x)
            (true-listp x))))

(define peel-references ((expected ityp) (mode binding-modep))
  :returns (mv (new-expected ityp) (new-mode binding-modep))
  :short "Match a pattern through the references of the type
          that it is checked against, as rustc's default binding modes do."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each reference makes the default binding mode @('ref mut')
     if it is @('&mut') and the mode is by value or @('ref mut'),
     and @('ref') otherwise.
     The type given here is resolved."))
  :measure (ity-count expected)
  (ity-case expected
            :reference (peel-references
                        expected.type
                        (binding-mode-case
                         mode
                         :move (binding-mode-ref expected.mut)
                         :ref (binding-mode-ref (and mode.mut expected.mut))))
            :otherwise (mv (ity-fix expected) (binding-mode-fix mode))))

(define pattern-no-top-alt-peels-p ((pattern rust$::pattern-no-top-altp))
  :returns (yes/no booleanp)
  :short "Check if a pattern matches through references by default."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('calc_adjust_mode'):
     literal, range, path, struct, tuple-struct, tuple, and slice patterns
     do, and bindings, wildcards, and reference patterns do not."))
  (rust$::pattern-no-top-alt-case pattern
                                  :literal-pattern t
                                  :struct-pattern t
                                  :tuple-struct-pattern t
                                  :tuple-pattern t
                                  :slice-pattern t
                                  :path-pattern t
                                  :range-exclusive-pattern t
                                  :range-inclusive-pattern t
                                  :range-from-pattern t
                                  :range-to-exclusive-pattern t
                                  :range-to-inclusive-pattern t
                                  :otherwise nil))

(define binding-infer ((name stringp)
                       (ref booleanp)
                       (mut booleanp)
                       (expected ityp)
                       (mode binding-modep)
                       (edition editionp))
  :returns (mv (okp booleanp) (local ityped-localp))
  :short "The local that a binding makes, with its type,
          given the type of what it binds."
  :long
  (xdoc::topstring
   (xdoc::p
    "The binding is @('x'), possibly with @('ref') and @('mut').
     The edition 2024 rejects @('mut') and @('ref')
     under a default binding mode that is not by value."))
  (b* ((type (cond (ref (make-ity-reference :mut mut :type expected))
                   (mut (ity-fix expected))
                   (t (binding-mode-case
                       mode
                       :move (ity-fix expected)
                       :ref (make-ity-reference :mut mode.mut
                                                :type expected))))))
    (mv (not (and (edition-case edition :2024)
                  (binding-mode-case mode :ref)
                  (or ref mut)))
        (make-ityped-local :name name :type type))))

(define ity-list-last ((m natp) (itys ity-listp))
  :returns (suffix ity-listp)
  :short "The last types of a list, as many as a number,
          or all of them if there are fewer."
  (if (or (endp itys) (<= (len itys) (lnfix m)))
      (ity-list-fix itys)
    (ity-list-last m (cdr itys)))
  :measure (acl2-count itys))

(define literal-pattern-infer ((negative booleanp)
                               (literal rust$::literalp)
                               (expected ityp)
                               (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Check a literal pattern, possibly negated."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_pat_lit'):
     the literal is typed with no expectation,
     and its type is unified with the expected type.
     A negated literal needs the trait @('Neg') on its type,
     which is checked after the fallback."))
  (b* (((mv type? infer) (literal-ity literal
                                      (expectation-none)
                                      (istate->infer ist)))
       ((unless type?) (mv nil (istate-fix ist)))
       ((mv okp ist1) (istate-unify expected
                                    type?
                                    (change-istate ist :infer infer)))
       ((unless okp) (mv nil (istate-fix ist))))
    (mv t (if negative (istate-defer (ideferred-neg type?) ist1) ist1))))

(define range-pattern-bound-infer ((bound rust$::range-pattern-boundp)
                                   (expected ityp)
                                   (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Check a bound of a range pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_pat_range'):
     the bound is typed with no expectation,
     is to be an integer, a character, or a variable (rustc's E0029),
     and its type is unified with the expected type."))
  (rust$::range-pattern-bound-case
   bound
   :literal
   (b* (((mv type? infer) (literal-ity bound.literal
                                       (expectation-none)
                                       (istate->infer ist)))
        ((unless (and type?
                      (or (ity-case type? :integer)
                          (ity-case type? :char)
                          (ity-case type? :var))))
         (mv nil (istate-fix ist)))
        ((mv okp ist1) (istate-unify expected
                                     type?
                                     (change-istate ist :infer infer)))
        ((unless okp) (mv nil (istate-fix ist))))
     (mv t (if bound.negative (istate-defer (ideferred-neg type?) ist1) ist1)))
   :path-expression (mv nil (istate-fix ist))))

(define range-pattern-type-infer-p ((expected ityp) (ist istatep))
  :returns (yes/no booleanp)
  :short "Check if the type of a range pattern, once its bounds are checked,
          is an integer type, an integer variable, or @('char')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc needs to know the type then (its E0282)."))
  (b* ((type (istate-resolve expected ist)))
    (or (ity-case type :integer)
        (ity-case type :char)
        (and (ity-case type :var)
             (not (istate-ty-var-p type ist))))))

(define reference-pattern-inner ((expected ityp)
                                 (mut booleanp)
                                 (ist istatep))
  :returns (mv (okp booleanp) (inner ityp) (new-ist istatep))
  :short "The type that the pattern under a reference pattern
          is checked against."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_pat_ref'):
     the referent of the expected type,
     if it is a reference with the mutability of the pattern;
     otherwise a new variable,
     whose reference is unified with the expected type."))
  (b* ((resolved (istate-resolve expected ist))
       ((when (and (ity-case resolved :reference)
                   (equal (ity-reference->mut resolved) (acl2::bool-fix mut))))
        (mv t (ity-reference->type resolved) (istate-fix ist)))
       ((mv var ist1) (istate-fresh-var (var-kind-general) ist))
       ((mv okp ist2) (istate-unify resolved
                                    (make-ity-reference :mut mut :type var)
                                    ist1)))
    (if okp
        (mv t var ist2)
      (mv nil (ity-fix expected) (istate-fix ist)))))

(define ityped-local-lists-unify ((locals ityped-local-listp)
                                  (firsts ityped-local-listp)
                                  (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Unify the types of the locals of an alternative of a pattern
          with those of the locals of the first alternative."
  (b* (((when (endp locals)) (mv t (istate-fix ist)))
       (local (ityped-local-fix (car locals)))
       (type? (ityped-local-list-lookup (ityped-local->name local) firsts))
       ((unless type?) (mv nil (istate-fix ist)))
       ((mv okp ist1) (istate-unify (ityped-local->type local) type? ist))
       ((unless okp) (mv nil (istate-fix ist))))
    (ityped-local-lists-unify (cdr locals) firsts ist1)))

(defines pattern-infer
  :short "The judgment of inference for patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern is checked against a type, the expected type,
     with a default binding mode and in a state,
     as rustc's @('check_pat') checks it.
     It gives the locals that it binds, with their types,
     and the state after it.
     A pattern that matches through references by default
     (see @(tsee pattern-no-top-alt-peels-p))
     first goes through the references of the expected type
     (see @(tsee peel-references)).
     A binding binds by the default binding mode,
     unless it is written with @('ref') or @('ref mut'),
     and @('mut x') binds by value;
     a reference pattern makes the default binding mode by value.
     The edition 2024 rejects @('mut'), @('ref'), and reference patterns
     under a default binding mode that is not by value.")
   (xdoc::p
    "Each construct unifies the expected type
     with the type that it matches:
     a literal and the bound of a range with the type of the literal,
     a path, a struct pattern, and a tuple-struct pattern
     with the type of the struct or of the enumeration,
     a tuple pattern without @('..') with a tuple of new variables
     if the expected type is a variable,
     and a reference pattern with a reference.
     A tuple pattern with @('..'), a range pattern, and a slice pattern
     need to know the expected type (rustc's E0282),
     except a slice pattern without @('..') in a @('let'),
     which unifies it with an array of a new variable.
     The alternatives of a pattern bind the same locals,
     whose types are unified."))
  :flag-local nil

  (define pattern-infer ((pattern rust$::patternp)
                         (expected ityp)
                         (mode binding-modep)
                         (in-let booleanp)
                         (env ienvp)
                         (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::pattern-count pattern)
    (b* ((alternatives (rust$::pattern->alternatives pattern))
         ((unless (consp alternatives)) (mv nil nil (istate-fix ist)))
         ((mv okp locals ist1) (pattern-no-top-alt-infer (car alternatives)
                                                         expected
                                                         mode
                                                         in-let
                                                         env
                                                         ist))
         ((unless okp) (mv nil nil (istate-fix ist)))
         ((mv okp ist2) (pattern-alternatives-infer (cdr alternatives)
                                                    locals
                                                    expected
                                                    mode
                                                    in-let
                                                    env
                                                    ist1))
         ((unless okp) (mv nil nil (istate-fix ist))))
      (mv t locals ist2)))

  (define pattern-alternatives-infer
    ((patterns rust$::pattern-no-top-alt-listp)
     (firsts ityped-local-listp)
     (expected ityp)
     (mode binding-modep)
     (in-let booleanp)
     (env ienvp)
     (ist istatep))
    :returns (mv (okp booleanp) (new-ist istatep))
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (b* (((when (endp patterns)) (mv t (istate-fix ist)))
         ((mv okp locals ist1) (pattern-no-top-alt-infer (car patterns)
                                                         expected
                                                         mode
                                                         in-let
                                                         env
                                                         ist))
         ((unless (and okp (= (len locals) (len firsts))))
          (mv nil (istate-fix ist)))
         ((mv okp ist2) (ityped-local-lists-unify locals firsts ist1))
         ((unless okp) (mv nil (istate-fix ist))))
      (pattern-alternatives-infer (cdr patterns)
                                  firsts
                                  expected
                                  mode
                                  in-let
                                  env
                                  ist2)))

  (define pattern-no-top-alt-infer ((pattern rust$::pattern-no-top-altp)
                                    (expected ityp)
                                    (mode binding-modep)
                                    (in-let booleanp)
                                    (env ienvp)
                                    (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::pattern-no-top-alt-count pattern)
    (b* (((mv expected mode)
          (if (pattern-no-top-alt-peels-p pattern)
              (peel-references (istate-resolve expected ist) mode)
            (mv (ity-fix expected) (binding-mode-fix mode))))
         (edition-2024 (edition-case (ienv->edition env) :2024))
         (mode-ref (binding-mode-case mode :ref))
         (tenv (ienv-typing-env env)))
      (rust$::pattern-no-top-alt-case
       pattern
       :wildcard-pattern (mv t nil (istate-fix ist))
       :identifier-pattern
       (b* (((mv okp local) (binding-infer
                             (rust$::identifier->name pattern.name)
                             pattern.ref
                             pattern.mut
                             expected
                             mode
                             (ienv->edition env)))
            ((unless okp) (mv nil nil (istate-fix ist)))
            ((mv okp locals ist1) (pattern-no-top-alt-option-infer
                                   pattern.subpattern
                                   expected
                                   mode
                                   in-let
                                   env
                                   ist))
            ((unless okp) (mv nil nil (istate-fix ist))))
         (mv t (cons local locals) ist1))
       :literal-pattern
       (b* (((mv okp ist1) (literal-pattern-infer pattern.negative
                                                  pattern.literal
                                                  expected
                                                  ist)))
         (mv okp nil ist1))
       :range-exclusive-pattern
       (b* (((mv okp ist1) (range-pattern-bound-infer pattern.lower
                                                      expected
                                                      ist))
            ((unless okp) (mv nil nil (istate-fix ist)))
            ((mv okp ist2) (range-pattern-bound-infer pattern.upper
                                                      expected
                                                      ist1))
            ((unless (and okp (range-pattern-type-infer-p expected ist2)))
             (mv nil nil (istate-fix ist))))
         (mv t nil ist2))
       :range-inclusive-pattern
       (b* (((mv okp ist1) (range-pattern-bound-infer pattern.lower
                                                      expected
                                                      ist))
            ((unless okp) (mv nil nil (istate-fix ist)))
            ((mv okp ist2) (range-pattern-bound-infer pattern.upper
                                                      expected
                                                      ist1))
            ((unless (and okp (range-pattern-type-infer-p expected ist2)))
             (mv nil nil (istate-fix ist))))
         (mv t nil ist2))
       :range-from-pattern
       (b* (((mv okp ist1) (range-pattern-bound-infer pattern.lower
                                                      expected
                                                      ist))
            ((unless (and okp (range-pattern-type-infer-p expected ist1)))
             (mv nil nil (istate-fix ist))))
         (mv t nil ist1))
       :range-to-exclusive-pattern
       (b* (((mv okp ist1) (range-pattern-bound-infer pattern.upper
                                                      expected
                                                      ist))
            ((unless (and okp (range-pattern-type-infer-p expected ist1)))
             (mv nil nil (istate-fix ist))))
         (mv t nil ist1))
       :range-to-inclusive-pattern
       (b* (((mv okp ist1) (range-pattern-bound-infer pattern.upper
                                                      expected
                                                      ist))
            ((unless (and okp (range-pattern-type-infer-p expected ist1)))
             (mv nil nil (istate-fix ist))))
         (mv t nil ist1))
       :path-pattern
       (b* (((unless (rust$::path-expression-case pattern.path
                                                  :path-in-expression))
             (mv nil nil (istate-fix ist)))
            ((mv found item-type fields)
             (path-in-expression-item
              (rust$::path-expression-path-in-expression->path pattern.path)
              tenv))
            ((unless (and found (fields-case fields :unit)))
             (mv nil nil (istate-fix ist)))
            ((mv okp ist1) (istate-unify expected (type-to-ity item-type) ist)))
         (mv okp nil ist1))
       :tuple-pattern
       (b* ((items pattern.items)
            (rest (< 0 (pattern-list-rest-count items)))
            (resolved (istate-resolve expected ist))
            ((mv okp types ist1)
             (cond ((ity-case resolved :tuple)
                    (mv t (ity-tuple->elements resolved) (istate-fix ist)))
                   ((and (not rest) (istate-ty-var-p resolved ist))
                    (b* (((mv vars ist1) (istate-fresh-vars items ist))
                         ((mv okp ist2) (istate-unify resolved
                                                      (ity-tuple vars)
                                                      ist1)))
                      (mv okp vars ist2)))
                   (t (mv nil nil (istate-fix ist)))))
            ((unless okp) (mv nil nil (istate-fix ist))))
         (tuple-pattern-list-infer items types mode in-let env ist1))
       :tuple-struct-pattern
       (b* (((mv found item-type fields)
             (path-in-expression-item pattern.path tenv))
            ((unless (and found (fields-case fields :tuple)))
             (mv nil nil (istate-fix ist)))
            ((mv okp ist1) (istate-unify expected (type-to-ity item-type) ist))
            ((unless okp) (mv nil nil (istate-fix ist))))
         (tuple-pattern-list-infer pattern.items
                                   (type-list-to-ity-list
                                    (fields-tuple->types fields))
                                   mode
                                   in-let
                                   env
                                   ist1))
       :struct-pattern
       (b* (((mv found item-type fields)
             (path-in-expression-item pattern.path tenv))
            (keys (struct-pattern-field-list-keys pattern.fields))
            ((unless (and found
                          (no-duplicatesp-equal keys)
                          (or pattern.et-cetera
                              (subsetp-equal (fields-keys fields) keys))))
             (mv nil nil (istate-fix ist)))
            ((mv okp ist1) (istate-unify expected (type-to-ity item-type) ist))
            ((unless okp) (mv nil nil (istate-fix ist))))
         (struct-pattern-field-list-infer pattern.fields
                                          fields
                                          mode
                                          in-let
                                          env
                                          ist1))
       :reference-pattern
       (b* (((when (and edition-2024 mode-ref)) (mv nil nil (istate-fix ist)))
            ((mv okp inner ist1)
             (reference-pattern-inner expected
                                      (and (not pattern.and-and) pattern.mut)
                                      ist))
            ((unless okp) (mv nil nil (istate-fix ist)))
            ((mv okp inner ist2)
             (if pattern.and-and
                 (reference-pattern-inner inner pattern.mut ist1)
               (mv t inner ist1)))
            ((unless okp) (mv nil nil (istate-fix ist))))
         (pattern-no-top-alt-infer pattern.pattern
                                   inner
                                   (binding-mode-move)
                                   in-let
                                   env
                                   ist2))
       :slice-pattern
       (b* ((items pattern.items)
            (count (pattern-list-rest-count items))
            (n (len items))
            ((unless (<= count 1)) (mv nil nil (istate-fix ist)))
            (resolved (istate-resolve expected ist))
            ((mv okp ist1)
             (if (and in-let
                      (= count 0)
                      (istate-ty-var-p resolved ist))
                 (b* (((mv var ist1)
                       (istate-fresh-var (var-kind-general) ist)))
                   (istate-unify resolved
                                 (make-ity-array :type var :length n)
                                 ist1))
               (mv t (istate-fix ist))))
            ((unless okp) (mv nil nil (istate-fix ist)))
            (resolved (istate-resolve expected ist1))
            ((unless (ity-case resolved :array)) (mv nil nil (istate-fix ist)))
            (elem (ity-array->type resolved))
            (length (ity-array->length resolved))
            ((unless (if (= count 0) (= n length) (<= (1- n) length)))
             (mv nil nil (istate-fix ist)))
            (rest-type (make-ity-array :type elem
                                       :length (nfix (- length (1- n))))))
         (slice-pattern-list-infer items elem rest-type mode in-let env ist1))
       :grouped-pattern
       (pattern-infer pattern.pattern expected mode in-let env ist)
       :rest-pattern (mv nil nil (istate-fix ist))
       :macro-invocation (mv nil nil (istate-fix ist))
       :obsolete-range-pattern (mv nil nil (istate-fix ist)))))

  (define pattern-no-top-alt-option-infer
    ((pattern? rust$::pattern-no-top-alt-optionp)
     (expected ityp)
     (mode binding-modep)
     (in-let booleanp)
     (env ienvp)
     (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-infer pattern?.val expected mode in-let env ist)
     :none (mv t nil (istate-fix ist))))

  (define tuple-pattern-list-infer ((patterns rust$::pattern-listp)
                                    (types ity-listp)
                                    (mode binding-modep)
                                    (in-let booleanp)
                                    (env ienvp)
                                    (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) (mv (endp types) nil (istate-fix ist)))
         ((when (pattern-rest-p (car patterns)))
          (b* ((after (cdr patterns)))
            (if (and (<= (len after) (len types))
                     (= (pattern-list-rest-count after) 0))
                (tuple-pattern-list-infer after
                                          (ity-list-last (len after) types)
                                          mode
                                          in-let
                                          env
                                          ist)
              (mv nil nil (istate-fix ist)))))
         ((unless (consp types)) (mv nil nil (istate-fix ist)))
         ((mv okp locals1 ist1) (pattern-infer (car patterns)
                                               (car types)
                                               mode
                                               in-let
                                               env
                                               ist))
         ((unless okp) (mv nil nil (istate-fix ist)))
         ((mv okp locals2 ist2) (tuple-pattern-list-infer (cdr patterns)
                                                          (cdr types)
                                                          mode
                                                          in-let
                                                          env
                                                          ist1))
         ((unless okp) (mv nil nil (istate-fix ist))))
      (mv t (append locals1 locals2) ist2)))

  (define slice-pattern-list-infer ((patterns rust$::pattern-listp)
                                    (elem ityp)
                                    (rest-type ityp)
                                    (mode binding-modep)
                                    (in-let booleanp)
                                    (env ienvp)
                                    (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) (mv t nil (istate-fix ist)))
         ((when (pattern-rest-p (car patterns)))
          (slice-pattern-list-infer (cdr patterns)
                                    elem
                                    rest-type
                                    mode
                                    in-let
                                    env
                                    ist))
         ((mv rest-binding name ref mut) (pattern-rest-binding (car patterns)))
         ((mv okp locals1 ist1)
          (if rest-binding
              (b* (((mv okp local) (binding-infer name
                                                  ref
                                                  mut
                                                  rest-type
                                                  mode
                                                  (ienv->edition env))))
                (mv okp (list local) (istate-fix ist)))
            (pattern-infer (car patterns) elem mode in-let env ist)))
         ((unless okp) (mv nil nil (istate-fix ist)))
         ((mv okp locals2 ist2) (slice-pattern-list-infer (cdr patterns)
                                                          elem
                                                          rest-type
                                                          mode
                                                          in-let
                                                          env
                                                          ist1))
         ((unless okp) (mv nil nil (istate-fix ist))))
      (mv t (append locals1 locals2) ist2)))

  (define struct-pattern-field-infer ((field rust$::struct-pattern-fieldp)
                                      (fields fieldsp)
                                      (mode binding-modep)
                                      (in-let booleanp)
                                      (env ienvp)
                                      (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (b* ((type? (fields-positional-type (tuple-index-value field.index)
                                         fields))
          ((unless type?) (mv nil nil (istate-fix ist))))
       (pattern-infer field.pattern
                      (type-to-ity (type-option-some->val type?))
                      mode
                      in-let
                      env
                      ist))
     :identifier
     (b* ((type? (fields-named-type (rust$::identifier->name field.name)
                                    fields))
          ((unless type?) (mv nil nil (istate-fix ist))))
       (pattern-infer field.pattern
                      (type-to-ity (type-option-some->val type?))
                      mode
                      in-let
                      env
                      ist))
     :shorthand
     (b* ((name (rust$::identifier->name field.name))
          (type? (fields-named-type name fields))
          ((unless type?) (mv nil nil (istate-fix ist)))
          ((when (and (edition-case (ienv->edition env) :2024)
                      (binding-mode-case mode :ref)
                      (or field.ref field.mut)))
           (mv nil nil (istate-fix ist)))
          (expected (type-to-ity (type-option-some->val type?)))
          (type (cond (field.ref (make-ity-reference :mut field.mut
                                                     :type expected))
                      (field.mut expected)
                      (t (binding-mode-case
                          mode
                          :move expected
                          :ref (make-ity-reference :mut mode.mut
                                                   :type expected))))))
       (mv t
           (list (make-ityped-local :name name :type type))
           (istate-fix ist)))
     :tuple-index-shorthand (mv nil nil (istate-fix ist))))

  (define struct-pattern-field-list-infer
    ((fields rust$::struct-pattern-field-listp)
     (item-fields fieldsp)
     (mode binding-modep)
     (in-let booleanp)
     (env ienvp)
     (ist istatep))
    :returns (mv (okp booleanp) (locals ityped-local-listp) (new-ist istatep))
    :measure (rust$::struct-pattern-field-list-count fields)
    (b* (((when (endp fields)) (mv t nil (istate-fix ist)))
         ((mv okp locals1 ist1) (struct-pattern-field-infer (car fields)
                                                            item-fields
                                                            mode
                                                            in-let
                                                            env
                                                            ist))
         ((unless okp) (mv nil nil (istate-fix ist)))
         ((mv okp locals2 ist2) (struct-pattern-field-list-infer (cdr fields)
                                                                 item-fields
                                                                 mode
                                                                 in-let
                                                                 env
                                                                 ist1))
         ((unless okp) (mv nil nil (istate-fix ist))))
      (mv t (append locals1 locals2) ist2)))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual pattern-infer))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Operators, and automatic dereferences.

(define ity-integral-p ((ity ityp) (ist istatep))
  :returns (yes/no booleanp)
  :short "Check if a type of inference, resolved,
          is an integer type or an integer variable."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_integral') on the types of R0."))
  (b* ((ity (istate-resolve ity ist)))
    (or (ity-case ity :integer)
        (and (ity-case ity :var)
             (var-kind-case (var-kind-of (ity-var->index ity)
                                         (istate->infer ist))
                            :int)))))

(define ity-scalar-p ((ity ityp) (ist istatep))
  :returns (yes/no booleanp)
  :short "Check if a type of inference, resolved,
          is an integer type, an integer variable, @('bool'), or @('char')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('is_scalar') on the types of R0."))
  (b* ((type (istate-resolve ity ist)))
    (or (ity-integral-p type ist)
        (ity-case type :bool)
        (ity-case type :char))))

(define binary-operands-start ((left-type ityp) (ist istatep))
  :returns (mv (okp booleanp) (lhs ityp) (rhs ityp) (new-ist istatep))
  :short "Start a binary operation, after its left operand."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_overloaded_binop'):
     the type of the left operand is coerced to a new variable,
     the left type of the operation,
     and a new variable is made for the right type,
     which the right operand is expected to have and is coerced to."))
  (b* (((mv lhs ist1) (istate-fresh-var (var-kind-general) ist))
       ((mv okp ist2) (istate-coerce left-type lhs ist1))
       ((unless okp) (mv nil lhs lhs (istate-fix ist)))
       ((mv rhs ist3) (istate-fresh-var (var-kind-general) ist2)))
    (mv t lhs rhs ist3)))

(define arithmetic-or-logical-infer
  ((op rust$::arithmetic-or-logical-operatorp)
   (left ityp)
   (right ityp)
   (ist istatep))
  :returns (mv (type? ity-optionp) (new-ist istatep))
  :short "The type of a built-in arithmetic or logical operation,
          if there is one."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('is_builtin_binop') and @('enforce_builtin_binop_types')
     on the types of R0,
     when neither operand has a variable type
     that is not an integer variable:
     arithmetic on integers, and bitwise operators on integers or @('bool')s,
     which unify the types of the operands,
     and shifts on integers, which do not.
     The type is that of the left operand.
     rustc checks the other operations
     with the traits of the standard library,
     which R0 leaves out."))
  (b* ((left (istate-resolve left ist))
       (right (istate-resolve right ist))
       ((when (or (istate-ty-var-p left ist) (istate-ty-var-p right ist)))
        (mv nil (istate-fix ist)))
       (integral (and (ity-integral-p left ist) (ity-integral-p right ist)))
       (shift (or (rust$::arithmetic-or-logical-operator-case op :shl)
                  (rust$::arithmetic-or-logical-operator-case op :shr)))
       (bitwise (or (rust$::arithmetic-or-logical-operator-case op :bit-and)
                    (rust$::arithmetic-or-logical-operator-case op :bit-or)
                    (rust$::arithmetic-or-logical-operator-case op :bit-xor)))
       ((when shift)
        (if integral
            (mv left (istate-fix ist))
          (mv nil (istate-fix ist))))
       ((unless (or integral
                    (and bitwise
                         (ity-case left :bool)
                         (ity-case right :bool))))
        (mv nil (istate-fix ist)))
       ((mv okp ist1) (istate-unify left right ist)))
    (if okp
        (mv left ist1)
      (mv nil (istate-fix ist)))))

(define comparison-infer ((left ityp) (right ityp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Check a built-in comparison."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('is_builtin_binop') and @('enforce_builtin_binop_types')
     on the types of R0:
     the operands are integers, @('bool')s, or @('char')s,
     and their types are unified."))
  (b* ((left (istate-resolve left ist))
       (right (istate-resolve right ist))
       ((when (or (istate-ty-var-p left ist) (istate-ty-var-p right ist)))
        (mv nil (istate-fix ist)))
       ((unless (and (ity-scalar-p left ist) (ity-scalar-p right ist)))
        (mv nil (istate-fix ist))))
    (istate-unify left right ist)))

(define negation-infer ((op rust$::negation-operatorp)
                        (operand ityp)
                        (ist istatep))
  :returns (mv (type? ity-optionp) (new-ist istatep))
  :short "The type of a built-in negation, if there is one."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_unop') on the types of R0:
     the type of the operand is to be known (rustc's E0282);
     @('-') needs a signed integer type,
     which for an integer variable is checked after the fallback;
     @('!') needs an integer or @('bool').
     The type is that of the operand."))
  (b* ((operand (istate-resolve operand ist))
       ((when (istate-ty-var-p operand ist)) (mv nil (istate-fix ist))))
    (rust$::negation-operator-case
     op
     :neg (cond ((ity-case operand :integer)
                 (if (integer-type-signedp (ity-integer->type operand))
                     (mv operand (istate-fix ist))
                   (mv nil (istate-fix ist))))
                ((ity-integral-p operand ist)
                 (mv operand (istate-defer (ideferred-neg operand) ist)))
                (t (mv nil (istate-fix ist))))
     :not (if (or (ity-integral-p operand ist)
                  (ity-case operand :bool))
              (mv operand (istate-fix ist))
            (mv nil (istate-fix ist))))))

(define ity-autoderef-field ((type ityp) (name stringp) (env ienvp))
  :returns (field-type? ity-optionp)
  :short "The type of a named field of a struct,
          through the references of a resolved type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variable, before or after references,
     is not known to have the field (rustc's E0282)."))
  :measure (ity-count type)
  (ity-case type
            :reference (ity-autoderef-field type.type name env)
            :struct (b* (((mv found fields)
                          (env-struct type.name (ienv-typing-env env)))
                         (field? (and found (fields-named-type name fields))))
                      (and field?
                           (type-to-ity (type-option-some->val field?))))
            :otherwise nil))

(define ity-autoderef-tuple-index ((type ityp)
                                   (index nat-optionp)
                                   (env ienvp))
  :returns (field-type? ity-optionp)
  :short "The type of a tuple element or of a positional field,
          through the references of a resolved type,
          given its index, or none for a tuple index that names no field
          (see @(tsee tuple-index-value))."
  :measure (ity-count type)
  (b* ((index (acl2::nat-option-fix index)))
    (ity-case type
              :reference (ity-autoderef-tuple-index type.type index env)
              :tuple (and (natp index)
                          (< (lnfix index) (len type.elements))
                          (ity-fix (nth (lnfix index) type.elements)))
              :struct (b* (((mv found fields)
                            (env-struct type.name (ienv-typing-env env)))
                           (field? (and found
                                        (fields-positional-type index
                                                                fields))))
                        (and field?
                             (type-to-ity (type-option-some->val field?))))
              :otherwise nil)))

(define ity-autoderef-array ((type ityp))
  :returns (elem? ity-optionp)
  :short "The type of the elements of an array,
          through the references of a resolved type."
  :measure (ity-count type)
  (ity-case type
            :reference (ity-autoderef-array type.type)
            :array type.type
            :otherwise nil))

(define index-type-infer ((type ityp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Check the type of an index."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_index') on the arrays of R0:
     the index is coerced to a new variable,
     which the trait @('Index') of arrays makes @('usize')
     if it is an integer variable or @('usize') then;
     if it is a variable that is not an integer variable,
     the check waits until after the fallback."))
  (b* (((mv var ist1) (istate-fresh-var (var-kind-general) ist))
       ((mv okp ist2) (istate-coerce type var ist1))
       ((unless okp) (mv nil (istate-fix ist)))
       ((when (istate-ty-var-p var ist2))
        (mv t (istate-defer (ideferred-index var) ist2)))
       ((unless (ity-integral-p var ist2)) (mv nil (istate-fix ist)))
       ((mv okp ist3) (istate-unify var
                                    (ity-integer (integer-type-usize))
                                    ist2))
       ((unless okp) (mv nil (istate-fix ist))))
    (mv t ist3)))

(define expectation-referent ((expected expectationp) (ist istatep))
  :returns (new-expected expectationp)
  :short "The expectation of the operand of a borrow,
          given the expectation of the borrow."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_addr_of'):
     the referent of an expected reference type, resolved,
     and none otherwise."))
  (b* ((type? (expectation-only-has-type expected (istate->infer ist))))
    (if (and type? (ity-case type? :reference))
        (expectation-has-type (ity-reference->type type?))
      (expectation-none))))

(define ityped-local-list-place-p ((name stringp) (env ienvp))
  :returns (yes/no booleanp)
  :short "Check if a name is that of a local of an environment."
  (and (not (equal (acl2::str-fix name) ""))
       (ityped-local-list-lookup name (ienv->locals env))
       t))

(define expression-place-infer-p ((expr rust$::expressionp) (env ienvp))
  :returns (yes/no booleanp)
  :short "Check if an expression is a place, for an assignment."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('is_syntactic_place_expr') (see @(tsee expression-place-p)):
     a local, a dereference, a field, a tuple index, an index,
     or one of these in parentheses."))
  :measure (rust$::expression-count expr)
  (rust$::expression-case
   expr
   :path-expression (ityped-local-list-place-p (path-local-name expr.path) env)
   :dereference-expression t
   :field-expression t
   :tuple-indexing-expression t
   :index-expression t
   :grouped-expression (expression-place-infer-p expr.expression env)
   :otherwise nil))

(define path-expression-value-ity ((path rust$::path-expressionp)
                                   (env ienvp))
  :returns (type? ity-optionp)
  :short "The type of a path used as a value, if R0 has one:
          a local, a unit struct, or a variant without fields."
  (b* ((name (path-local-name path))
       (local? (and (not (equal name ""))
                    (ityped-local-list-lookup name (ienv->locals env))))
       ((when local?) local?)
       (type? (path-expression-value-type path (ienv-typing-env env))))
    (and type? (type-to-ity type?))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Typings, loops, and the expectations of parts.

; For the guards of the appends of typings.
(local
 (defrule true-listp-when-inode-typing-listp
   (implies (inode-typing-listp x)
            (true-listp x))))

(define make-ityping ((type ityp)
                      (diverges booleanp)
                      (parts inode-typing-listp)
                      (after istatep))
  :returns (typing inode-typingp)
  :short "A typing with variables,
          whose type is resolved in the state after the node."
  (make-inode-typing :type (istate-resolve type after)
                     :diverges diverges
                     :parts parts
                     :after after))

(define initial-istate ()
  :returns (ist istatep)
  :short "The state at the start of a body:
          no variables, no loops or labeled blocks around,
          no checks that wait, and no coercions."
  (make-istate :infer (make-infer-state :vars nil :next 0)
               :breakables nil
               :deferred nil
               :reborrows nil))

(define default-inode-typing ()
  :returns (typing inode-typingp)
  :short "The typing with variables of a struct or an enumeration,
          and of a part that is missing."
  (make-inode-typing :type (ity-tuple nil)
                     :diverges nil
                     :parts nil
                     :after (initial-istate)))

(define inode-typing-list-first ((typings inode-typing-listp))
  :returns (typing inode-typingp)
  :short "The first typing of a list,
          or the default one if there is none
          (see @(tsee default-inode-typing))."
  (if (consp typings)
      (inode-typing-fix (car typings))
    (default-inode-typing)))

(define inode-typing-list-prefix ((items true-listp)
                                  (typings inode-typing-listp))
  :returns (prefix inode-typing-listp)
  :short "The first typings of a list, as many as the items of a list,
          or all of them if there are fewer."
  (if (or (endp items) (endp typings))
      nil
    (cons (inode-typing-fix (car typings))
          (inode-typing-list-prefix (cdr items) (cdr typings)))))

(define inode-typing-list-suffix ((items true-listp)
                                  (typings inode-typing-listp))
  :returns (suffix inode-typing-listp)
  :short "The typings of a list after as many as the items of a list."
  (if (or (endp items) (endp typings))
      (inode-typing-list-fix typings)
    (inode-typing-list-suffix (cdr items) (cdr typings))))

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

(define ity-never-p ((type ityp) (ist istatep))
  :returns (yes/no booleanp)
  :short "Check if a type of inference, resolved in a state, is @('!')."
  (ity-case (istate-resolve type ist) :never))

(define has-type-or-error ((type ityp) (expected ityp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Require an expression of a type to have a type,
          without a coercion."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_has_type_or_error')
     once it has checked the expression with the type as expectation:
     an expression of type @('!') gets a new diverging variable as its type,
     which is unified with the type;
     another type is unified with it
     (rustc's @('demand_suptype'), which on the types of R0 is that).
     rustc checks so the conditions of @('if')s and @('while')s,
     the guards of the arms of @('match')es,
     the expression statements without semicolons,
     the scrutinees of @('match')es,
     the elements of arrays @('[e; n]') without an expected type,
     and the bases of struct expressions."))
  (b* (((unless (ity-never-p type ist)) (istate-unify expected type ist))
       ((mv var ist1) (istate-fresh-var (var-kind-diverging) ist)))
    (istate-unify expected var ist1)))

(define expression-idiverges-p ((expr rust$::expressionp)
                                (read booleanp)
                                (typing inode-typingp))
  :returns (yes/no booleanp)
  :short "Check if an expression with a typing of inference diverges,
          given whether it is read, if it is a place
          (see @(tsee expression-diverges-p))."
  (cond (read (inode-typing->diverges typing))
        ((rust$::expression-case expr :grouped-expression)
         (expression-idiverges-p (rust$::grouped-expression->expression expr)
                                 read
                                 (inode-typing-list-first
                                  (inode-typing->parts typing))))
        ((expression-place-form-p expr)
         (inode-typing-list-any-diverges (inode-typing->parts typing)))
        (t (inode-typing->diverges typing)))
  :measure (rust$::expression-count expr))

(define expression-unread-never-p ((expr rust$::expressionp)
                                   (read booleanp)
                                   (type ityp)
                                   (ist istatep))
  :returns (yes/no booleanp)
  :short "Check if an expression with a type is a place of type @('!')
          that is not read (see @(see place-reads)),
          given whether a place is read where the expression is."
  (and (not read)
       (expression-place-form-p expr)
       (ity-never-p type ist)))

(define istate-coerce-expression ((expr rust$::expressionp)
                                  (read booleanp)
                                  (from ityp)
                                  (to ityp)
                                  (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Coerce an expression of a type to a type,
          given whether it is read, if it is a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "A place of type @('!') that is not read (see @(see place-reads))
     is not coerced: its type is unified with the other type,
     so the other type is @('!') or a variable that becomes @('!')."))
  (if (expression-unread-never-p expr read from ist)
      (istate-unify from to (istate-not-coerced ist))
    (istate-coerce from to ist)))

(define ibreakable-target-p ((label stringp) (breakable ibreakablep))
  :returns (yes/no booleanp)
  :short "Check if a @('break') with a label, or with none if it is empty,
          can leave a loop or labeled block."
  (b* ((name (acl2::str-fix label)))
    (if (equal name "")
        (not (label-kind-case (ibreakable->kind breakable) :block))
      (equal (ibreakable->label breakable) name))))

(define ibreakable-list-target ((label stringp)
                                (breakables ibreakable-listp))
  :returns (mv (found booleanp) (target ibreakablep))
  :short "The loop or labeled block that a @('break') leaves:
          the innermost with its label, if it has one,
          or else the innermost loop."
  (b* (((when (endp breakables))
        (mv nil (make-ibreakable :label ""
                                 :kind (label-kind-loop)
                                 :coerce nil
                                 :may-break nil)))
       ((when (ibreakable-target-p label (car breakables)))
        (mv t (ibreakable-fix (car breakables)))))
    (ibreakable-list-target label (cdr breakables))))

(define ibreakable-list-replace-target ((label stringp)
                                        (new ibreakablep)
                                        (breakables ibreakable-listp))
  :returns (new-breakables ibreakable-listp)
  :short "Replace the loop or labeled block that a @('break') leaves
          (see @(tsee ibreakable-list-target))."
  (b* (((when (endp breakables)) nil)
       ((when (ibreakable-target-p label (car breakables)))
        (cons (ibreakable-fix new) (ibreakable-list-fix (cdr breakables)))))
    (cons (ibreakable-fix (car breakables))
          (ibreakable-list-replace-target label new (cdr breakables)))))

(defines pattern-explicit-ref-p
  :short "Check if a pattern has a binding written with @('ref')."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('contains_explicit_ref_binding'):
     such a pattern makes a @('let') check its initializer
     with no expectation and without a coercion,
     and a @('match') its scrutinee."))
  :flag-local nil

  (define pattern-explicit-ref-p ((pattern rust$::patternp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-explicit-ref-p
     (rust$::pattern->alternatives pattern)))

  (define pattern-no-top-alt-list-explicit-ref-p
    ((patterns rust$::pattern-no-top-alt-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (and (consp patterns)
         (or (pattern-no-top-alt-explicit-ref-p (car patterns))
             (pattern-no-top-alt-list-explicit-ref-p (cdr patterns)))))

  (define pattern-no-top-alt-explicit-ref-p
    ((pattern rust$::pattern-no-top-altp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern
     (or pattern.ref
         (pattern-no-top-alt-option-explicit-ref-p pattern.subpattern))
     :reference-pattern (pattern-no-top-alt-explicit-ref-p pattern.pattern)
     :struct-pattern (struct-pattern-field-list-explicit-ref-p pattern.fields)
     :tuple-struct-pattern (pattern-list-explicit-ref-p pattern.items)
     :tuple-pattern (pattern-list-explicit-ref-p pattern.items)
     :grouped-pattern (pattern-explicit-ref-p pattern.pattern)
     :slice-pattern (pattern-list-explicit-ref-p pattern.items)
     :otherwise nil))

  (define pattern-no-top-alt-option-explicit-ref-p
    ((pattern? rust$::pattern-no-top-alt-optionp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-explicit-ref-p pattern?.val)
     :none nil))

  (define pattern-list-explicit-ref-p ((patterns rust$::pattern-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    (and (consp patterns)
         (or (pattern-explicit-ref-p (car patterns))
             (pattern-list-explicit-ref-p (cdr patterns)))))

  (define struct-pattern-field-explicit-ref-p
    ((field rust$::struct-pattern-fieldp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index (pattern-explicit-ref-p field.pattern)
     :identifier (pattern-explicit-ref-p field.pattern)
     :shorthand field.ref
     :tuple-index-shorthand nil))

  (define struct-pattern-field-list-explicit-ref-p
    ((fields rust$::struct-pattern-field-listp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (and (consp fields)
         (or (struct-pattern-field-explicit-ref-p (car fields))
             (struct-pattern-field-list-explicit-ref-p (cdr fields)))))

  ///

  (fty::deffixequiv-mutual pattern-explicit-ref-p))

(define match-arm-list-explicit-ref-p ((arms rust$::match-arm-listp))
  :returns (yes/no booleanp)
  :short "Check if the pattern of an arm of a @('match')
          has a binding written with @('ref')."
  (and (consp arms)
       (or (pattern-explicit-ref-p (rust$::match-arm->pattern (car arms)))
           (match-arm-list-explicit-ref-p (cdr arms)))))

(define scrutinee-type-infer ((expr rust$::expressionp)
                              (read booleanp)
                              (explicit-ref booleanp)
                              (var ityp)
                              (type ityp)
                              (ist istatep))
  :returns (mv (okp booleanp) (scrutinee-type ityp) (new-ist istatep))
  :short "The type of the scrutinee of a @('match')
          against which the patterns are checked."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('demand_scrutinee_type'):
     if a pattern has a binding written with @('ref'),
     it is the type of the expression;
     otherwise it is the variable given here,
     which the type of the expression is required to have
     (see @(tsee has-type-or-error)),
     or is unified with
     if the expression is a place of type @('!') that is not read
     (see @(see place-reads))."))
  (b* (((when explicit-ref) (mv t (ity-fix type) (istate-fix ist)))
       ((mv okp ist1) (if (expression-unread-never-p expr read type ist)
                          (istate-unify var type ist)
                        (has-type-or-error type var ist))))
    (mv okp (ity-fix var) ist1)))

(define istate-coercion-target ((expected expectationp) (ist istatep))
  :returns (mv (type ityp) (new-ist istatep))
  :short "The type that a construct coerces its values to, in a state
          (see @(tsee expectation-coercion-target))."
  (b* (((mv type infer) (expectation-coercion-target expected
                                                     (istate->infer ist))))
    (mv type (change-istate ist :infer infer))))

(define istate-icoerce-push ((type ityp) (coerce icoercep) (ist istatep))
  :returns (mv (okp booleanp) (new-coerce icoercep) (new-ist istatep))
  :short "Coerce a value in a coercion to a common type, in a state
          (see @(tsee icoerce-push)), which records the reborrows."
  (b* (((istate ist) ist)
       (coercions (icoerce->coercions coerce))
       ((mv okp coerce reborrow prev-reborrow infer)
        (icoerce-push type coerce ist.infer))
       (coerce (change-icoerce coerce
                               :coercions (cons (len ist.reborrows)
                                                coercions)))
       (reborrows (if prev-reborrow
                      (reborrow-list-update coercions
                                            prev-reborrow
                                            ist.reborrows)
                    ist.reborrows)))
    (mv okp
        coerce
        (change-istate ist
                       :infer infer
                       :reborrows (cons reborrow reborrows))))
  :prepwork
  ((define reborrow-list-update ((coercions nat-listp)
                                 (reborrow reborrowp)
                                 (reborrows reborrow-listp))
     :returns (new-reborrows reborrow-listp)
     :short "Replace the reborrows of the coercions with some numbers
             in a list that has the last one first."
     (b* (((when (endp reborrows)) nil)
          (number (len (cdr reborrows))))
       (cons (if (member-equal number (acl2::nat-list-fix coercions))
                 (reborrow-fix reborrow)
               (reborrow-fix (car reborrows)))
             (reborrow-list-update coercions reborrow (cdr reborrows)))))))

(define istate-icoerce-forced-unit ((coerce icoercep) (ist istatep))
  :returns (mv (okp booleanp) (new-coerce icoercep) (new-ist istatep))
  :short "Make @('()') the common type of a coercion, in a state
          (see @(tsee icoerce-forced-unit))."
  (b* (((mv okp coerce infer) (icoerce-forced-unit coerce (istate->infer ist))))
    (mv okp coerce (change-istate ist :infer infer))))

(define block-no-value ((type ityp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Require the body of a @('loop') to have type @('()')."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_block_no_value'):
     the type of the body, unless it is @('!'),
     is unified with @('()')."))
  (if (ity-never-p type ist)
      (mv t (istate-fix ist))
    (istate-unify (ity-tuple nil) type ist)))

(define expectation-tuple-elements ((expected expectationp) (ist istatep))
  :returns (types ity-listp)
  :short "The types of the elements of an expected tuple type, resolved,
          or none if the expectation is not that of a tuple."
  (b* ((type? (expectation-only-has-type expected (istate->infer ist))))
    (if (and type? (ity-case type? :tuple))
        (ity-tuple->elements type?)
      nil)))

(define array-element-target ((expected expectationp)
                              (version versionp)
                              (ist istatep))
  :returns (mv (type ityp) (new-ist istatep))
  :short "The type that the elements of an array @('[e1, ..., en]')
          are coerced to."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_array'):
     the element type of an expected array type,
     to have or to be cast to, resolved;
     otherwise a new variable.
     rustc 1.100.0 also makes a new variable
     when that element type is a variable
     that is not an integer variable."))
  (b* ((type? (expectation-to-option expected (istate->infer ist)))
       (elem? (and type? (ity-case type? :array) (ity-array->type type?)))
       ((when (and elem?
                   (not (and (version-case version :|1.100.0|)
                             (istate-ty-var-p elem? ist)))))
        (mv elem? (istate-fix ist))))
    (istate-fresh-var (var-kind-general) ist)))

(define repeat-element-expected ((expected expectationp))
  :returns (type? ity-optionp)
  :short "The type of the elements of an expected array type,
          for an array @('[e; n]')."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_repeat'),
     which does not resolve the expected type:
     an expected variable with an array type as its binding gives none."))
  (expectation-case expected
                    :has-type (ity-case expected.type
                                        :array expected.type.type
                                        :otherwise nil)
                    :otherwise nil))

(define match-coercion-target ((expected expectationp) (ist istatep))
  :returns (mv (type ityp) (new-ist istatep))
  :short "The type that a @('match') coerces its arms to."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_match'):
     the type of its expectation for branches
     (see @(tsee expectation-for-branches)),
     unless that is @('()') or there is none,
     in which case a new variable."))
  (b* ((expected (expectation-for-branches expected (istate->infer ist))))
    (if (and (expectation-case expected :has-type)
             (not (equal (expectation-has-type->type expected)
                         (ity-tuple nil))))
        (mv (expectation-has-type->type expected) (istate-fix ist))
      (istate-fresh-var (var-kind-general) ist))))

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

(define istate-break-value ((label stringp)
                            (type ityp)
                            (diverges booleanp)
                            (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Coerce the value of a @('break'), in the state after it,
          to the common type of the values of the @('break')s
          that leave its loop or labeled block."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_break') after the value:
     the coercion is that of the loop or labeled block
     that the @('break') leaves (see @(tsee ibreakable-list-target))
     as the state after the value has it,
     and the @('break') may leave it if the value does not diverge."))
  (b* (((mv found target) (ibreakable-list-target label
                                                  (istate->breakables ist)))
       (coerce? (ibreakable->coerce target))
       ((unless (and found coerce?)) (mv nil (istate-fix ist)))
       ((mv okp coerce ist1) (istate-icoerce-push type coerce? ist))
       ((unless okp) (mv nil (istate-fix ist)))
       (target (change-ibreakable target
                                  :coerce coerce
                                  :may-break (or (ibreakable->may-break target)
                                                 (not diverges)))))
    (mv t (change-istate ist1
                         :breakables (ibreakable-list-replace-target
                                      label
                                      target
                                      (istate->breakables ist1))))))

(define istate-break-no-value ((label stringp) (ist istatep))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Make @('()') the common type of the values of the @('break')s
          that leave the loop or labeled block of a @('break')
          without a value."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_expr_break') without a value.
     A @('while') has no such coercion.
     The @('break') may leave the loop or labeled block."))
  (b* (((mv found target) (ibreakable-list-target label
                                                  (istate->breakables ist)))
       ((unless found) (mv nil (istate-fix ist)))
       (coerce? (ibreakable->coerce target))
       ((mv okp coerce? ist1) (if coerce?
                                  (istate-icoerce-forced-unit coerce? ist)
                                (mv t nil (istate-fix ist))))
       ((unless okp) (mv nil (istate-fix ist)))
       (target (change-ibreakable target :coerce coerce? :may-break t)))
    (mv t (change-istate ist1
                         :breakables (ibreakable-list-replace-target
                                      label
                                      target
                                      (istate->breakables ist1))))))

(define block-finish ((stmt-typings inode-typing-listp)
                      (tail-typings inode-typing-listp)
                      (labeled booleanp)
                      (coerce icoercep)
                      (ist istatep))
  :returns (mv (okp booleanp) (typing inode-typingp))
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
  (b* (((mv breakable ist1) (if labeled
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
       ((unless okp) (mv nil (default-inode-typing)))
       (parts (append stmt-typings tail-typings)))
    (mv t (make-ityping (icoerce-complete coerce)
                        (and (not (ibreakable->may-break breakable))
                             (inode-typing-list-any-diverges parts))
                        parts
                        ist2))))

(define match-patterns-infer ((arms rust$::match-arm-listp)
                              (scrutinee-type ityp)
                              (env ienvp)
                              (ist istatep))
  :returns (mv (okp booleanp)
               (typings inode-typing-listp)
               (localss ityped-local-list-listp)
               (new-ist istatep))
  :short "Check the patterns of the arms of a @('match')
          against the type of the scrutinee,
          all before the guards and the bodies, as rustc does."
  :long
  (xdoc::topstring
   (xdoc::p
    "This gives a typing for each pattern,
     with the type of the scrutinee and the state after the pattern,
     and the locals that each pattern binds, for its arm."))
  (b* (((when (endp arms)) (mv t nil nil (istate-fix ist)))
       ((mv okp locals ist1) (pattern-infer
                              (rust$::match-arm->pattern (car arms))
                              scrutinee-type
                              (binding-mode-move)
                              nil
                              env
                              ist))
       ((unless okp) (mv nil nil nil (istate-fix ist)))
       ((mv okp typings localss ist2) (match-patterns-infer (cdr arms)
                                                            scrutinee-type
                                                            env
                                                            ist1))
       ((unless okp) (mv nil nil nil (istate-fix ist))))
    (mv t
        (cons (make-ityping scrutinee-type nil nil ist1) typings)
        (cons locals localss)
        ist2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Fallback.

(define ivar-list-fallback ((vars ivar-listp)
                            (never-fallback typep)
                            (ist infer-statep))
  :returns (new-ist infer-statep)
  :short "Bind each variable without a binding to its fallback:
          @('i32') for an integer variable,
          and the fallback of the never type for a diverging variable."
  :long
  (xdoc::topstring
   (xdoc::p
    "A general variable has no fallback, and keeps no binding:
     it is an error only if a type of the body has it
     (see @(tsee inode-typing-ground-p))."))
  (b* (((when (endp vars)) (infer-state-fix ist))
       (index (ivar->index (car vars)))
       (var? (ivar-list-lookup index (infer-state->vars ist)))
       ((unless (and var? (ity-option-case (ivar->binding var?) :none)))
        (ivar-list-fallback (cdr vars) never-fallback ist))
       (kind (ivar->kind var?))
       ((when (var-kind-case kind :general))
        (ivar-list-fallback (cdr vars) never-fallback ist))
       (ity (if (var-kind-case kind :int)
                (ity-integer (integer-type-i32))
              (type-to-ity never-fallback))))
    (ivar-list-fallback (cdr vars)
                        never-fallback
                        (bind-var index ity ist))))

(define infer-state-fallback ((never-fallback typep) (ist infer-statep))
  :returns (new-ist infer-statep)
  :short "Bind the variables without bindings to their fallbacks."
  (ivar-list-fallback (infer-state->vars ist) never-fallback ist))

(define never-fallback ((version versionp) (edition editionp))
  :returns (type typep)
  :short "The type that a diverging variable falls back to:
          @('()') in 1.87.0 with the edition 2021,
          and @('!') otherwise."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what @('let x = return;') gives @('x')
     in rustc 1.87.0 and 1.100.0, in the editions 2021 and 2024
     (checked with @('-Zunpretty=thir-tree'))."))
  (if (and (version-case version :|1.87.0|)
           (edition-case edition :2021))
      (type-unit)
    (type-never)))

(define ideferred-check-p ((check ideferredp) (vars ivar-listp))
  :returns (yes/no booleanp)
  :short "Make a check that waited until after the fallback,
          with the variables after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cast is one of R0 (see @(tsee cast-allowed-p)):
     so @('let a = 65; a as char') is rustc's error E0604,
     since @('a') falls back to @('i32') before the cast is checked.
     A negated integer variable is signed,
     an index whose type was not known is @('usize'),
     and the elements of an array @('[e; n]') with @('n') above 1
     are @('Copy')."))
  (ideferred-case
   check
   :cast (b* ((from (ity-resolve check.from vars)))
           (and (ity-groundp from)
                (cast-allowed-p (ity-to-type from) check.to)))
   :neg (b* ((type (ity-resolve check.operand vars)))
          (and (ity-case type :integer)
               (integer-type-signedp (ity-integer->type type))))
   :index (equal (ity-resolve check.type vars)
                 (ity-integer (integer-type-usize)))
   :copy (b* ((type (ity-resolve check.type vars)))
           (and (ity-groundp type)
                (type-copy-p (ity-to-type type))))))

(define ideferred-list-check-p ((checks ideferred-listp) (vars ivar-listp))
  :returns (yes/no booleanp)
  :short "Lift @(tsee ideferred-check-p) to lists."
  (or (endp checks)
      (and (ideferred-check-p (car checks) vars)
           (ideferred-list-check-p (cdr checks) vars))))

(define istate-finish ((ist istatep) (version versionp) (edition editionp))
  :returns (mv (okp booleanp) (new-ist istatep))
  :short "Finish the inference of a body:
          the fallback, then the checks that waited for it."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc after it checks a body:
     the variables without bindings fall back
     (see @(tsee infer-state-fallback)),
     and then the casts and the other waiting checks are made."))
  (b* ((infer (infer-state-fallback (never-fallback version edition)
                                    (istate->infer ist)))
       ((unless (ideferred-list-check-p (istate->deferred ist)
                                        (infer-state->vars infer)))
        (mv nil (istate-fix ist))))
    (mv t (change-istate ist :infer infer :deferred nil))))

(defines inode-typing-ground-p
  :short "Check if the types of a typing with variables,
          with the variables after the fallback,
          have no variables."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's write-back, which reports a type of the body
     that still has a variable (rustc's E0282).
     A variable that no type of the body has,
     such as one that a @('loop') without a @('break')
     made for the values of its @('break')s,
     is not an error."))
  :flag-local nil

  (define inode-typing-ground-p ((typing inode-typingp) (vars ivar-listp))
    :returns (yes/no booleanp)
    :measure (inode-typing-count typing)
    (and (ity-groundp (ity-resolve (inode-typing->type typing) vars))
         (inode-typing-list-ground-p (inode-typing->parts typing) vars)))

  (define inode-typing-list-ground-p ((typings inode-typing-listp)
                                      (vars ivar-listp))
    :returns (yes/no booleanp)
    :measure (inode-typing-list-count typings)
    (or (endp typings)
        (and (inode-typing-ground-p (car typings) vars)
             (inode-typing-list-ground-p (cdr typings) vars))))

  ///

  (fty::deffixequiv-mutual inode-typing-ground-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment of inference for expressions, blocks, and statements.

(defines expression-inference
  :short "The judgment of inference for expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee expression-inference-p) relates an expression,
     in an environment, with an expectation, and in a state,
     to its typing with variables (see @(tsee inode-typing)),
     whose state after is the state after the expression.
     The rule of each construct follows rustc's checking:
     it checks the parts in rustc's order,
     each with its expectation, in the state after the part before it
     and after what the rule does then,
     such as making a variable, a coercion, or a unification;
     it reads the state after each part from the part's typing.
     The typing of a part has the state
     before what the rule does with the part.")
   (xdoc::p
    "A list of parts, an arm of a @('match'), a statement,
     and the condition of an @('if') or a @('while')
     have no typing that records all that they give,
     so their judgments return it:
     the state after a list or an arm,
     the types of the elements of a tuple,
     the coercion of the elements of an array
     or of the arms of a @('match') to a common type,
     and the environment after a statement or a condition,
     with the locals that a @('let') binds.
     The judgment of patterns is @(tsee pattern-infer).
     Inference (see @(see inference)) computes the typings
     that the judgment relates the expressions to."))
  :flag-local nil

  (define expression-inference-p ((expr rust$::expressionp)
                                  (typing inode-typingp)
                                  (env ienvp)
                                  (expected expectationp)
                                  (ist istatep))
    :returns (yes/no booleanp)
    :measure (rust$::expression-count expr)
    (b* ((typing (inode-typing-fix typing))
         (parts (inode-typing->parts typing)))
      (rust$::expression-case
       expr
       :literal-expression
       (b* (((mv type? infer) (literal-ity expr.literal
                                           expected
                                           (istate->infer ist))))
         (and type?
              (equal typing
                     (make-ityping type?
                                   nil
                                   nil
                                   (change-istate ist :infer infer)))))
       :path-expression
       (b* ((type? (path-expression-value-ity expr.path env)))
         (and type?
              (equal typing
                     (make-ityping type? (ity-never-p type? ist) nil ist))))
       :borrow-expression
       (b* (((when expr.raw) nil)
            (sub (inode-typing-list-first parts))
            (sub-expected (if expr.and-and
                              (expectation-referent
                               (expectation-referent expected ist)
                               ist)
                            (expectation-referent expected ist)))
            ((unless (expression-inference-p expr.expression
                                             sub
                                             env
                                             sub-expected
                                             ist))
             nil)
            (ref-type (make-ity-reference :mut expr.mut
                                          :type (inode-typing->type sub)))
            (type (if expr.and-and
                      (make-ity-reference :mut nil :type ref-type)
                    ref-type)))
         (equal typing
                (make-ityping type
                              (expression-idiverges-p expr.expression nil sub)
                              (list sub)
                              (inode-typing->after sub))))
       :dereference-expression
       (b* ((sub (inode-typing-list-first parts))
            ((unless (expression-inference-p expr.expression
                                             sub
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            (after (inode-typing->after sub))
            (sub-type (istate-resolve (inode-typing->type sub) after))
            ((unless (ity-case sub-type :reference)) nil)
            (type (ity-reference->type sub-type)))
         (equal typing
                (make-ityping type
                              (or (inode-typing->diverges sub)
                                  (ity-never-p type after))
                              (list sub)
                              after)))
       :negation-expression
       (b* ((sub (inode-typing-list-first parts))
            ((unless (expression-inference-p expr.expression
                                             sub
                                             env
                                             expected
                                             ist))
             nil)
            ((mv type? after) (negation-infer expr.operator
                                              (inode-typing->type sub)
                                              (inode-typing->after sub))))
         (and type?
              (equal typing
                     (make-ityping type?
                                   (inode-typing->diverges sub)
                                   (list sub)
                                   after))))
       :arithmetic-or-logical-expression
       (b* ((left (inode-typing-list-first parts))
            (right (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p expr.left
                                             left
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            ((mv okp lhs rhs ist1) (binary-operands-start
                                    (inode-typing->type left)
                                    (inode-typing->after left)))
            ((unless okp) nil)
            ((unless (expression-inference-p expr.right
                                             right
                                             env
                                             (expectation-has-type rhs)
                                             ist1))
             nil)
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          rhs
                                          (inode-typing->after right)))
            ((unless okp) nil)
            ((mv type? ist3) (arithmetic-or-logical-infer expr.operator
                                                          lhs
                                                          rhs
                                                          ist2)))
         (and type?
              (equal typing
                     (make-ityping type?
                                   (or (inode-typing->diverges left)
                                       (inode-typing->diverges right))
                                   (list left right)
                                   ist3))))
       :comparison-expression
       (b* ((left (inode-typing-list-first parts))
            (right (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p expr.left
                                             left
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            ((mv okp lhs rhs ist1) (binary-operands-start
                                    (inode-typing->type left)
                                    (inode-typing->after left)))
            ((unless okp) nil)
            ((unless (expression-inference-p expr.right
                                             right
                                             env
                                             (expectation-has-type rhs)
                                             ist1))
             nil)
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          rhs
                                          (inode-typing->after right)))
            ((unless okp) nil)
            ((mv okp ist3) (comparison-infer lhs rhs ist2)))
         (and okp
              (equal typing
                     (make-ityping (ity-bool)
                                   (or (inode-typing->diverges left)
                                       (inode-typing->diverges right))
                                   (list left right)
                                   ist3))))
       :lazy-boolean-expression
       (b* ((left (inode-typing-list-first parts))
            (right (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p expr.left
                                             left
                                             env
                                             (expectation-has-type (ity-bool))
                                             ist))
             nil)
            ((mv okp ist1) (istate-coerce (inode-typing->type left)
                                          (ity-bool)
                                          (inode-typing->after left)))
            ((unless okp) nil)
            ((unless (expression-inference-p expr.right
                                             right
                                             env
                                             (expectation-has-type (ity-bool))
                                             ist1))
             nil)
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          (ity-bool)
                                          (inode-typing->after right))))
         (and okp
              (equal typing
                     (make-ityping (ity-bool)
                                   (inode-typing->diverges left)
                                   (list left right)
                                   ist2))))
       :type-cast-expression
       (b* ((type (denoted-type expr.type
                                (ienv->structs env)
                                (ienv->enums env)))
            ((when (fty::reserrp type)) nil)
            (to (type-to-ity type))
            (sub (inode-typing-list-first parts))
            ((unless (expression-inference-p expr.expression
                                             sub
                                             env
                                             (expectation-castable to)
                                             ist))
             nil)
            (after (istate-defer (ideferred-cast (inode-typing->type sub) type)
                                 (inode-typing->after sub))))
         (equal typing
                (make-ityping to
                              (or (inode-typing->diverges sub)
                                  (type-case type :never))
                              (list sub)
                              after)))
       :assignment-expression
       (b* (((unless (expression-place-infer-p expr.left env)) nil)
            (left (inode-typing-list-first parts))
            (right (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p expr.left
                                             left
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            (left-type (inode-typing->type left))
            ((unless (expression-inference-p expr.right
                                             right
                                             env
                                             (expectation-has-type left-type)
                                             (inode-typing->after left)))
             nil)
            ((mv okp ist1) (istate-coerce (inode-typing->type right)
                                          left-type
                                          (inode-typing->after right))))
         (and okp
              (equal typing
                     (make-ityping (ity-tuple nil)
                                   (or (expression-idiverges-p expr.left
                                                               nil
                                                               left)
                                       (inode-typing->diverges right))
                                   (list left right)
                                   ist1))))
       :compound-assignment-expression
       (b* (((unless (expression-place-infer-p expr.left env)) nil)
            (left (inode-typing-list-first parts))
            (right (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p expr.left
                                             left
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            ((mv rhs ist1) (istate-fresh-var (var-kind-general)
                                             (inode-typing->after left)))
            ((unless (expression-inference-p expr.right
                                             right
                                             env
                                             (expectation-has-type rhs)
                                             ist1))
             nil)
            ((mv okp ist2) (istate-coerce (inode-typing->type right)
                                          rhs
                                          (inode-typing->after right)))
            ((unless okp) nil)
            ((mv type? ist3) (arithmetic-or-logical-infer
                              expr.operator
                              (inode-typing->type left)
                              rhs
                              ist2)))
         (and type?
              (equal typing
                     (make-ityping (ity-tuple nil)
                                   (or (inode-typing->diverges left)
                                       (inode-typing->diverges right))
                                   (list left right)
                                   ist3))))
       :grouped-expression
       (b* ((sub (inode-typing-list-first parts)))
         (and (expression-inference-p expr.expression sub env expected ist)
              (equal typing
                     (make-ityping (inode-typing->type sub)
                                   (inode-typing->diverges sub)
                                   (list sub)
                                   (inode-typing->after sub)))))
       :array-expression
       (rust$::array-elements-option-case
        expr.elements
        :none
        (b* (((mv var ist1) (istate-fresh-var (var-kind-general) ist)))
          (equal typing
                 (make-ityping (make-ity-array :type var :length 0)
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
                ((mv okp coerce ist2)
                 (array-element-list-inference elements.elements
                                               parts
                                               env
                                               target
                                               (make-icoerce :expected target
                                                             :final nil
                                                             :pushed nil)
                                               ist1)))
             (and okp
                  (equal typing
                         (make-ityping (make-ity-array
                                        :type (icoerce-complete coerce)
                                        :length (len elements.elements))
                                       (inode-typing-list-any-diverges parts)
                                       parts
                                       ist2))))
           :repeat
           (b* ((length? (array-length-literal-value elements.length-operand))
                ((unless length?) nil)
                ((when (literal-value-too-large-p length?)) nil)
                (length (array-length-of-value length?))
                (uty? (repeat-element-expected expected))
                ((mv elem ist1) (if uty?
                                    (mv uty? (istate-fix ist))
                                  (istate-fresh-var (var-kind-general) ist)))
                (sub (inode-typing-list-first parts))
                ((unless (expression-inference-p elements.repeat-operand
                                                 sub
                                                 env
                                                 (expectation-has-type elem)
                                                 ist1))
                 nil)
                ((mv okp ist2) (if uty?
                                   (istate-coerce (inode-typing->type sub)
                                                  elem
                                                  (inode-typing->after sub))
                                 (has-type-or-error (inode-typing->type sub)
                                                    elem
                                                    (istate-not-coerced
                                                     (inode-typing->after
                                                      sub)))))
                ((unless okp) nil)
                (ist3 (if (< 1 length)
                          (istate-defer (ideferred-copy elem) ist2)
                        ist2)))
             (equal typing
                    (make-ityping (make-ity-array :type elem :length length)
                                  (inode-typing->diverges sub)
                                  (list sub)
                                  ist3))))))
       :index-expression
       (b* ((base (inode-typing-list-first parts))
            (index (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p expr.expression
                                             base
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            ((unless (expression-inference-p expr.index
                                             index
                                             env
                                             (expectation-none)
                                             (inode-typing->after base)))
             nil)
            (after (inode-typing->after index))
            (elem? (ity-autoderef-array
                    (istate-resolve (inode-typing->type base) after)))
            ((unless elem?) nil)
            ((mv okp ist1) (index-type-infer (inode-typing->type index) after)))
         (and okp
              (equal typing
                     (make-ityping elem?
                                   (or (inode-typing->diverges base)
                                       (inode-typing->diverges index)
                                       (ity-never-p elem? ist1))
                                   (list base index)
                                   ist1))))
       :tuple-expression
       (b* (((mv okp types ist1)
             (tuple-element-list-inference expr.elements
                                           parts
                                           env
                                           (expectation-tuple-elements expected
                                                                       ist)
                                           (ienv->version env)
                                           ist)))
         (and okp
              (equal typing
                     (make-ityping (ity-tuple types)
                                   (inode-typing-list-any-diverges parts)
                                   parts
                                   ist1))))
       :tuple-indexing-expression
       (b* ((base (inode-typing-list-first parts))
            ((unless (expression-inference-p expr.expression
                                             base
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            (after (inode-typing->after base))
            (type? (ity-autoderef-tuple-index
                    (istate-resolve (inode-typing->type base) after)
                    (tuple-index-value expr.index)
                    env)))
         (and type?
              (equal typing
                     (make-ityping type?
                                   (or (inode-typing->diverges base)
                                       (ity-never-p type? after))
                                   (list base)
                                   after))))
       :struct-expr-struct
       (b* (((mv found item-type fields)
             (path-in-expression-item expr.path (ienv-typing-env env)))
            ((unless found) nil)
            (keys (struct-expr-field-list-keys expr.fields))
            ((unless (no-duplicatesp-equal keys)) nil)
            (field-typings (inode-typing-list-prefix expr.fields parts))
            ((mv okp ist1) (struct-expr-field-list-inference expr.fields
                                                             field-typings
                                                             env
                                                             fields
                                                             ist))
            ((unless okp) nil)
            (adt (type-to-ity item-type)))
         (rust$::expression-option-case
          expr.base
          :some
          (b* (((unless (type-case item-type :struct)) nil)
               (base (inode-typing-list-first
                      (inode-typing-list-suffix expr.fields parts)))
               ((unless (expression-inference-p expr.base.val
                                                base
                                                env
                                                (expectation-has-type adt)
                                                ist1))
                nil)
               ((mv okp ist2) (has-type-or-error (inode-typing->type base)
                                                 adt
                                                 (inode-typing->after base)))
               ((unless okp) nil)
               (parts (append field-typings (list base))))
            (equal typing
                   (make-ityping adt
                                 (inode-typing-list-any-diverges parts)
                                 parts
                                 ist2)))
          :none
          (and (subsetp-equal (fields-keys fields) keys)
               (equal typing
                      (make-ityping adt
                                    (inode-typing-list-any-diverges
                                     field-typings)
                                    field-typings
                                    ist1)))))
       :call-expression
       (b* (((mv found params result) (call-signature expr.function
                                                      (ienv-typing-env env)))
            ((unless (and found (= (len expr.arguments) (len params)))) nil)
            ((mv okp ist1) (argument-list-inference
                            expr.arguments
                            parts
                            env
                            (type-list-to-ity-list params)
                            ist))
            ((unless okp) nil)
            (result (type-to-ity result)))
         (equal typing
                (make-ityping result
                              (or (inode-typing-list-any-diverges parts)
                                  (ity-case result :never))
                              parts
                              ist1)))
       :field-expression
       (b* (((unless (rust$::path-ident-segment-case expr.name :identifier))
             nil)
            (name (rust$::identifier->name
                   (rust$::path-ident-segment-identifier->identifier
                    expr.name)))
            (base (inode-typing-list-first parts))
            ((unless (expression-inference-p expr.expression
                                             base
                                             env
                                             (expectation-none)
                                             ist))
             nil)
            (after (inode-typing->after base))
            (type? (ity-autoderef-field
                    (istate-resolve (inode-typing->type base) after)
                    name
                    env)))
         (and type?
              (equal typing
                     (make-ityping type?
                                   (or (inode-typing->diverges base)
                                       (ity-never-p type? after))
                                   (list base)
                                   after))))
       :continue-expression
       (equal typing (make-ityping (ity-never) t nil ist))
       :break-expression
       (b* ((label (label-name expr.label))
            ((mv found target) (ibreakable-list-target
                                label
                                (istate->breakables ist)))
            ((unless found) nil)
            (coerce? (ibreakable->coerce target)))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* (((unless coerce?) nil)
               (sub (inode-typing-list-first parts))
               ((unless (expression-inference-p expr.expression.val
                                                sub
                                                env
                                                (expectation-has-type
                                                 (icoerce->expected coerce?))
                                                ist))
                nil)
               ((mv okp after) (istate-break-value
                                label
                                (inode-typing->type sub)
                                (inode-typing->diverges sub)
                                (inode-typing->after sub))))
            (and okp
                 (equal typing
                        (make-ityping (ity-never) t (list sub) after))))
          :none
          (b* (((mv okp after) (istate-break-no-value label ist)))
            (and okp
                 (equal typing (make-ityping (ity-never) t nil after))))))
       :return-expression
       (b* ((return-type (type-to-ity (ienv->return-type env))))
         (rust$::expression-option-case
          expr.expression
          :some
          (b* ((sub (inode-typing-list-first parts))
               ((unless (expression-inference-p expr.expression.val
                                                sub
                                                env
                                                (expectation-has-type
                                                 return-type)
                                                ist))
                nil)
               ((mv okp ist1) (istate-coerce (inode-typing->type sub)
                                             return-type
                                             (inode-typing->after sub))))
            (and okp
                 (equal typing
                        (make-ityping (ity-never) t (list sub) ist1))))
          :none
          (and (equal return-type (ity-tuple nil))
               (equal typing (make-ityping (ity-never) t nil ist)))))
       :block-expression
       (b* ((sub (inode-typing-list-first parts))
            ((unless (block-inference-p expr.block sub env expected "" ist))
             nil)
            (after (inode-typing->after sub)))
         (equal typing
                (make-ityping (inode-typing->type sub)
                              (or (inode-typing->diverges sub)
                                  (ity-never-p (inode-typing->type sub)
                                               after))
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
            (body (inode-typing-list-first parts))
            ((unless (block-inference-p expr.block
                                        body
                                        env
                                        (expectation-has-type (ity-tuple nil))
                                        ""
                                        ist2))
             nil)
            ((mv okp ist3) (block-no-value (inode-typing->type body)
                                           (inode-typing->after body)))
            ((unless okp) nil)
            ((mv breakable ist4) (istate-pop-breakable ist3))
            (coerce? (ibreakable->coerce breakable))
            (type (if coerce? (icoerce-complete coerce?) (ity-never))))
         (equal typing
                (make-ityping type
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
            (condition (inode-typing-list-first parts))
            (body (inode-typing-list-first (cdr parts)))
            ((mv okp env1) (conditions-inference expr.conditions
                                                 condition
                                                 env
                                                 ist1))
            ((unless okp) nil)
            ((unless (block-inference-p expr.block
                                        body
                                        env1
                                        (expectation-has-type (ity-tuple nil))
                                        ""
                                        (inode-typing->after condition)))
             nil)
            ((mv okp ist2) (istate-coerce (inode-typing->type body)
                                          (ity-tuple nil)
                                          (inode-typing->after body)))
            ((unless okp) nil)
            ((mv & ist3) (istate-pop-breakable ist2)))
         (equal typing
                (make-ityping (ity-tuple nil) nil (list condition body) ist3)))
       :label-block-expression
       (b* ((label (rust$::lifetime->name expr.label))
            (sub (inode-typing-list-first parts))
            ((unless (block-inference-p expr.block sub env expected label ist))
             nil)
            (after (inode-typing->after sub)))
         (equal typing
                (make-ityping (inode-typing->type sub)
                              (or (inode-typing->diverges sub)
                                  (ity-never-p (inode-typing->type sub)
                                               after))
                              (list sub)
                              after)))
       :if-expression
       (b* ((condition (inode-typing-list-first parts))
            (then (inode-typing-list-first (cdr parts)))
            ((mv okp env1) (conditions-inference expr.conditions
                                                 condition
                                                 env
                                                 ist))
            ((unless okp) nil)
            (ist1 (inode-typing->after condition))
            (branch-expected (expectation-for-branches expected
                                                       (istate->infer ist1)))
            ((unless (block-inference-p expr.block
                                        then
                                        env1
                                        branch-expected
                                        ""
                                        ist1))
             nil)
            ((mv target ist2) (istate-coercion-target
                               branch-expected
                               (inode-typing->after then)))
            ((mv okp coerce ist3)
             (istate-icoerce-push (inode-typing->type then)
                                  (make-icoerce :expected target
                                                :final nil
                                                :pushed nil)
                                  ist2))
            ((unless okp) nil))
         (rust$::expression-option-case
          expr.else
          :some
          (b* ((else (inode-typing-list-first (cddr parts)))
               ((unless (expression-inference-p expr.else.val
                                                else
                                                env
                                                branch-expected
                                                ist3))
                nil)
               ((mv okp coerce ist4) (istate-icoerce-push
                                      (inode-typing->type else)
                                      coerce
                                      (inode-typing->after else)))
               ((unless okp) nil)
               (type (icoerce-complete coerce)))
            (equal typing
                   (make-ityping type
                                 (or (inode-typing->diverges condition)
                                     (and (inode-typing->diverges then)
                                          (inode-typing->diverges else))
                                     (ity-never-p type ist4))
                                 (list condition then else)
                                 ist4)))
          :none
          (b* (((mv okp coerce ist4) (istate-icoerce-forced-unit coerce ist3))
               ((unless okp) nil)
               (type (icoerce-complete coerce)))
            (equal typing
                   (make-ityping type
                                 (inode-typing->diverges condition)
                                 (list condition then)
                                 ist4)))))
       :match-expression
       (b* ((scrutinee (inode-typing-list-first parts))
            ((when (endp expr.arms))
             (and (expression-inference-p expr.scrutinee
                                          scrutinee
                                          env
                                          (expectation-none)
                                          ist)
                  (equal typing
                         (make-ityping (ity-never)
                                       t
                                       (list scrutinee)
                                       (inode-typing->after scrutinee)))))
            (explicit-ref (match-arm-list-explicit-ref-p expr.arms))
            (read (match-arm-list-reads-p expr.arms))
            ((mv scrutinee-var ist1) (if explicit-ref
                                         (mv (ity-never) (istate-fix ist))
                                       (istate-fresh-var (var-kind-general)
                                                         ist)))
            ((unless (expression-inference-p expr.scrutinee
                                             scrutinee
                                             env
                                             (if explicit-ref
                                                 (expectation-none)
                                               (expectation-has-type
                                                scrutinee-var))
                                             ist1))
             nil)
            ((mv okp scrutinee-type ist2)
             (scrutinee-type-infer expr.scrutinee
                                   read
                                   explicit-ref
                                   scrutinee-var
                                   (inode-typing->type scrutinee)
                                   (inode-typing->after scrutinee)))
            ((unless okp) nil)
            ((mv okp pattern-typings localss ist3)
             (match-patterns-infer expr.arms scrutinee-type env ist2))
            ((unless okp) nil)
            (arm-expected (expectation-for-branches expected
                                                    (istate->infer ist3)))
            ((mv target ist4) (match-coercion-target expected ist3))
            (arm-typings (inode-typing-list-suffix expr.arms (cdr parts)))
            ((mv okp coerce ist5)
             (match-arm-list-inference expr.arms
                                       localss
                                       arm-typings
                                       env
                                       arm-expected
                                       (make-icoerce :expected target
                                                     :final nil
                                                     :pushed nil)
                                       ist4))
            ((unless okp) nil)
            (type (icoerce-complete coerce)))
         (equal typing
                (make-ityping type
                              (or (expression-idiverges-p expr.scrutinee
                                                          read
                                                          scrutinee)
                                  (inode-typing-list-all-diverge arm-typings)
                                  (ity-never-p type ist5))
                              (cons scrutinee
                                    (append pattern-typings arm-typings))
                              ist5)))
       :otherwise nil)))

  (define argument-list-inference ((exprs rust$::expression-listp)
                                   (typings inode-typing-listp)
                                   (env ienvp)
                                   (params ity-listp)
                                   (ist istatep))
    :returns (mv (yes/no booleanp) (new-ist istatep))
    :measure (rust$::expression-list-count exprs)
    :short "The judgment of inference for the arguments of a call,
            each coerced to the type of its parameter."
    (b* (((when (endp exprs)) (mv (endp typings) (istate-fix ist)))
         ((unless (consp typings)) (mv nil (istate-fix ist)))
         (typing (inode-typing-fix (car typings)))
         (param (if (consp params) (ity-fix (car params)) (ity-tuple nil)))
         ((unless (expression-inference-p (car exprs)
                                          typing
                                          env
                                          (expectation-has-type param)
                                          ist))
          (mv nil (istate-fix ist)))
         ((mv okp ist1) (istate-coerce (inode-typing->type typing)
                                       param
                                       (inode-typing->after typing)))
         ((unless okp) (mv nil (istate-fix ist))))
      (argument-list-inference (cdr exprs)
                               (cdr typings)
                               env
                               (if (consp params) (cdr params) nil)
                               ist1)))

  (define tuple-element-list-inference ((exprs rust$::expression-listp)
                                        (typings inode-typing-listp)
                                        (env ienvp)
                                        (fields ity-listp)
                                        (version versionp)
                                        (ist istatep))
    :returns (mv (yes/no booleanp)
                 (types ity-listp)
                 (new-ist istatep))
    :measure (rust$::expression-list-count exprs)
    :short "The judgment of inference for the elements of a tuple."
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
    (b* (((when (endp exprs)) (mv (endp typings) nil (istate-fix ist)))
         ((unless (consp typings)) (mv nil nil (istate-fix ist)))
         (typing (inode-typing-fix (car typings)))
         (coerce (or (consp fields) (version-case version :|1.100.0|)))
         ((mv field ist1) (cond ((consp fields)
                                 (mv (ity-fix (car fields)) (istate-fix ist)))
                                (coerce (istate-fresh-var (var-kind-general)
                                                          ist))
                                (t (mv (ity-tuple nil) (istate-fix ist)))))
         ((unless (expression-inference-p (car exprs)
                                          typing
                                          env
                                          (if coerce
                                              (expectation-has-type field)
                                            (expectation-none))
                                          ist1))
          (mv nil nil (istate-fix ist)))
         ((mv okp ist2) (if coerce
                            (istate-coerce (inode-typing->type typing)
                                           field
                                           (inode-typing->after typing))
                          (mv t
                              (istate-not-coerced
                               (inode-typing->after typing)))))
         ((unless okp) (mv nil nil (istate-fix ist)))
         ((mv okp types ist3) (tuple-element-list-inference
                               (cdr exprs)
                               (cdr typings)
                               env
                               (if (consp fields) (cdr fields) nil)
                               version
                               ist2))
         ((unless okp) (mv nil nil (istate-fix ist))))
      (mv t
          (cons (if coerce field (inode-typing->type typing)) types)
          ist3)))

  (define array-element-list-inference ((exprs rust$::expression-listp)
                                        (typings inode-typing-listp)
                                        (env ienvp)
                                        (target ityp)
                                        (coerce icoercep)
                                        (ist istatep))
    :returns (mv (yes/no booleanp)
                 (new-coerce icoercep)
                 (new-ist istatep))
    :measure (rust$::expression-list-count exprs)
    :short "The judgment of inference for the elements of an array
            @('[e1, ..., en]'),
            each with the type that they are coerced to as expectation,
            coerced to a common type."
    (b* (((when (endp exprs))
          (mv (endp typings) (icoerce-fix coerce) (istate-fix ist)))
         ((unless (consp typings))
          (mv nil (icoerce-fix coerce) (istate-fix ist)))
         (typing (inode-typing-fix (car typings)))
         ((unless (expression-inference-p (car exprs)
                                          typing
                                          env
                                          (expectation-has-type target)
                                          ist))
          (mv nil (icoerce-fix coerce) (istate-fix ist)))
         ((mv okp new-coerce ist1) (istate-icoerce-push
                                    (inode-typing->type typing)
                                    coerce
                                    (inode-typing->after typing)))
         ((unless okp) (mv nil (icoerce-fix coerce) (istate-fix ist))))
      (array-element-list-inference (cdr exprs)
                                    (cdr typings)
                                    env
                                    target
                                    new-coerce
                                    ist1)))

  (define struct-expr-field-inference ((field rust$::struct-expr-fieldp)
                                       (typing inode-typingp)
                                       (env ienvp)
                                       (item-fields fieldsp)
                                       (ist istatep))
    :returns (mv (yes/no booleanp) (new-ist istatep))
    :measure (rust$::struct-expr-field-count field)
    :short "The judgment of inference for a field of a struct expression,
            coerced to the type of the field."
    :long
    (xdoc::topstring
     (xdoc::p
      "The typing of a field is that of its expression;
       a shorthand has the typing of a path to its local."))
    (b* ((typing (inode-typing-fix typing))
         (type? (struct-expr-field-type field item-fields))
         ((unless type?) (mv nil (istate-fix ist)))
         (field-type (type-to-ity (type-option-some->val type?))))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (b* ((local? (ityped-local-list-lookup
                     (rust$::identifier->name field.name)
                     (ienv->locals env)))
            ((unless local?) (mv nil (istate-fix ist)))
            ((unless (equal typing
                            (make-ityping local?
                                          (ity-never-p local? ist)
                                          nil
                                          ist)))
             (mv nil (istate-fix ist)))
            ((mv okp ist1) (istate-coerce local? field-type ist))
            ((unless okp) (mv nil (istate-fix ist))))
         (mv t ist1))
       :identifier
       (b* (((unless (expression-inference-p field.expression
                                             typing
                                             env
                                             (expectation-has-type field-type)
                                             ist))
             (mv nil (istate-fix ist)))
            ((mv okp ist1) (istate-coerce (inode-typing->type typing)
                                          field-type
                                          (inode-typing->after typing)))
            ((unless okp) (mv nil (istate-fix ist))))
         (mv t ist1))
       :tuple-index
       (b* (((unless (expression-inference-p field.expression
                                             typing
                                             env
                                             (expectation-has-type field-type)
                                             ist))
             (mv nil (istate-fix ist)))
            ((mv okp ist1) (istate-coerce (inode-typing->type typing)
                                          field-type
                                          (inode-typing->after typing)))
            ((unless okp) (mv nil (istate-fix ist))))
         (mv t ist1)))))

  (define struct-expr-field-list-inference
    ((fields rust$::struct-expr-field-listp)
     (typings inode-typing-listp)
     (env ienvp)
     (item-fields fieldsp)
     (ist istatep))
    :returns (mv (yes/no booleanp) (new-ist istatep))
    :measure (rust$::struct-expr-field-list-count fields)
    :short "Lift @(tsee struct-expr-field-inference) to lists."
    (b* (((when (endp fields)) (mv (endp typings) (istate-fix ist)))
         ((unless (consp typings)) (mv nil (istate-fix ist)))
         ((mv okp ist1) (struct-expr-field-inference (car fields)
                                                     (car typings)
                                                     env
                                                     item-fields
                                                     ist))
         ((unless okp) (mv nil (istate-fix ist))))
      (struct-expr-field-list-inference (cdr fields)
                                        (cdr typings)
                                        env
                                        item-fields
                                        ist1)))

  (define match-arm-inference ((arm rust$::match-armp)
                               (typing inode-typingp)
                               (env ienvp)
                               (expected expectationp)
                               (coerce icoercep)
                               (ist istatep))
    :returns (mv (yes/no booleanp)
                 (new-coerce icoercep)
                 (new-ist istatep))
    :measure (rust$::match-arm-count arm)
    :short "The judgment of inference for the guard and the body
            of an arm of a @('match'),
            whose body is coerced to the common type of the arms."
    :long
    (xdoc::topstring
     (xdoc::p
      "The environment has the locals that the pattern binds.
       The typing of the arm has the typings of the guard and the body
       as parts, and the type of the body."))
    (b* ((typing (inode-typing-fix typing))
         (parts (inode-typing->parts typing))
         ((rust$::match-arm arm) arm))
      (rust$::conditions-option-case
       arm.guard
       :some
       (b* (((unless (rust$::conditions-case arm.guard.val :expression))
             (mv nil (icoerce-fix coerce) (istate-fix ist)))
            (guard (inode-typing-list-first parts))
            (body (inode-typing-list-first (cdr parts)))
            ((unless (expression-inference-p
                      (rust$::conditions-expression->expression arm.guard.val)
                      guard
                      env
                      (expectation-has-type (ity-bool))
                      ist))
             (mv nil (icoerce-fix coerce) (istate-fix ist)))
            ((mv okp ist1) (has-type-or-error (inode-typing->type guard)
                                              (ity-bool)
                                              (inode-typing->after guard)))
            ((unless okp) (mv nil (icoerce-fix coerce) (istate-fix ist)))
            ((unless (expression-inference-p arm.body body env expected ist1))
             (mv nil (icoerce-fix coerce) (istate-fix ist)))
            ((unless (equal typing
                            (make-ityping (inode-typing->type body)
                                          (inode-typing->diverges body)
                                          (list guard body)
                                          (inode-typing->after body))))
             (mv nil (icoerce-fix coerce) (istate-fix ist)))
            ((mv okp new-coerce ist2) (istate-icoerce-push
                                       (inode-typing->type body)
                                       coerce
                                       (inode-typing->after body)))
            ((unless okp) (mv nil (icoerce-fix coerce) (istate-fix ist))))
         (mv t new-coerce ist2))
       :none
       (b* ((body (inode-typing-list-first parts))
            ((unless (expression-inference-p arm.body body env expected ist))
             (mv nil (icoerce-fix coerce) (istate-fix ist)))
            ((unless (equal typing
                            (make-ityping (inode-typing->type body)
                                          (inode-typing->diverges body)
                                          (list body)
                                          (inode-typing->after body))))
             (mv nil (icoerce-fix coerce) (istate-fix ist)))
            ((mv okp new-coerce ist2) (istate-icoerce-push
                                       (inode-typing->type body)
                                       coerce
                                       (inode-typing->after body)))
            ((unless okp) (mv nil (icoerce-fix coerce) (istate-fix ist))))
         (mv t new-coerce ist2)))))

  (define match-arm-list-inference ((arms rust$::match-arm-listp)
                                    (localss ityped-local-list-listp)
                                    (typings inode-typing-listp)
                                    (env ienvp)
                                    (expected expectationp)
                                    (coerce icoercep)
                                    (ist istatep))
    :returns (mv (yes/no booleanp)
                 (new-coerce icoercep)
                 (new-ist istatep))
    :measure (rust$::match-arm-list-count arms)
    :short "Lift @(tsee match-arm-inference) to lists,
            with the locals that the pattern of each arm binds."
    (b* (((when (endp arms))
          (mv (endp typings) (icoerce-fix coerce) (istate-fix ist)))
         ((unless (consp typings))
          (mv nil (icoerce-fix coerce) (istate-fix ist)))
         (locals (if (consp localss)
                     (ityped-local-list-fix (car localss))
                   nil))
         ((mv okp new-coerce ist1) (match-arm-inference
                                    (car arms)
                                    (car typings)
                                    (ienv-add-locals locals env)
                                    expected
                                    coerce
                                    ist))
         ((unless okp) (mv nil (icoerce-fix coerce) (istate-fix ist))))
      (match-arm-list-inference (cdr arms)
                                (if (consp localss) (cdr localss) nil)
                                (cdr typings)
                                env
                                expected
                                new-coerce
                                ist1)))

  (define conditions-inference ((conditions rust$::conditionsp)
                                (typing inode-typingp)
                                (env ienvp)
                                (ist istatep))
    :returns (mv (yes/no booleanp) (new-env ienvp))
    :measure (rust$::conditions-count conditions)
    :short "The judgment of inference for the condition
            of an @('if') or a @('while')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The condition is an expression of type @('bool'),
       or one @('let'), checked as rustc checks a @('let') expression:
       a new variable is the type of the scrutinee,
       which is coerced to it,
       or unified with it if the pattern has a binding written with @('ref')
       (see @(tsee pattern-explicit-ref-p)),
       and the pattern is checked against it.
       The typing of a @('let') has the typings of the scrutinee
       and of the pattern as parts,
       and the environment after it has the locals that the pattern binds."))
    (b* ((typing (inode-typing-fix typing))
         (parts (inode-typing->parts typing)))
      (rust$::conditions-case
       conditions
       :expression
       (b* ((sub (inode-typing-list-first parts))
            ((unless (expression-inference-p conditions.expression
                                             sub
                                             env
                                             (expectation-has-type (ity-bool))
                                             ist))
             (mv nil (ienv-fix env)))
            ((mv okp ist1) (has-type-or-error (inode-typing->type sub)
                                              (ity-bool)
                                              (inode-typing->after sub))))
         (mv (and okp
                  (equal typing
                         (make-ityping (ity-bool)
                                       (inode-typing->diverges sub)
                                       (list sub)
                                       ist1)))
             (ienv-fix env)))
       :let-chain
       (b* ((lets conditions.conditions)
            ((unless (and (consp lets)
                          (endp (cdr lets))
                          (rust$::let-chain-condition-case (car lets) :let)))
             (mv nil (ienv-fix env)))
            (pattern (rust$::let-chain-condition-let->pattern (car lets)))
            (scrutinee (rust$::let-chain-condition-let->scrutinee (car lets)))
            ((mv decl ist1) (istate-fresh-var (var-kind-general) ist))
            (explicit-ref (pattern-explicit-ref-p pattern))
            (read (pattern-reads-p pattern))
            (init (inode-typing-list-first parts))
            ((unless (expression-inference-p scrutinee
                                             init
                                             env
                                             (if explicit-ref
                                                 (expectation-none)
                                               (expectation-has-type decl))
                                             ist1))
             (mv nil (ienv-fix env)))
            ((mv okp ist2) (if explicit-ref
                               (istate-unify decl
                                             (inode-typing->type init)
                                             (istate-not-coerced
                                              (inode-typing->after init)))
                             (istate-coerce-expression
                              scrutinee
                              read
                              (inode-typing->type init)
                              decl
                              (inode-typing->after init))))
            ((unless okp) (mv nil (ienv-fix env)))
            ((mv okp locals ist3) (pattern-infer pattern
                                                 decl
                                                 (binding-mode-move)
                                                 nil
                                                 env
                                                 ist2))
            ((unless okp) (mv nil (ienv-fix env))))
         (mv (equal typing
                    (make-ityping (ity-bool)
                                  (expression-idiverges-p scrutinee read init)
                                  (list init (make-ityping decl nil nil ist3))
                                  ist3))
             (ienv-add-locals locals env))))))

  (define block-inference-p ((block rust$::block-expressionp)
                             (typing inode-typingp)
                             (env ienvp)
                             (expected expectationp)
                             (label stringp)
                             (ist istatep))
    :returns (yes/no booleanp)
    :measure (rust$::block-expression-count block)
    :short "The judgment of inference for blocks,
            the body of a labeled block when the label is not empty."
    :long
    (xdoc::topstring
     (xdoc::p
      "The statements are checked in order,
       each in the environment after the one before it,
       and then the tail, with the expectation of the block;
       the typing is then as @(tsee block-finish) gives it."))
    (b* ((typing (inode-typing-fix typing))
         (parts (inode-typing->parts typing))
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
         (stmt-typings (inode-typing-list-prefix stmts parts))
         ((mv okp env1 ist3) (statement-list-inference stmts
                                                       stmt-typings
                                                       env
                                                       ist2))
         ((unless okp) nil)
         ((when (rust$::expression-option-case tail? :none))
          (b* (((mv okp typing1) (block-finish stmt-typings
                                               nil
                                               labeled
                                               coerce
                                               ist3)))
            (and okp (equal typing typing1))))
         (tail (inode-typing-list-first
                (inode-typing-list-suffix stmts parts)))
         ((unless (expression-inference-p (rust$::expression-option-some->val
                                           tail?)
                                          tail
                                          env1
                                          expected
                                          ist3))
          nil)
         ((mv okp typing1) (block-finish stmt-typings
                                         (list tail)
                                         labeled
                                         coerce
                                         (inode-typing->after tail))))
      (and okp (equal typing typing1))))

  (define statement-list-inference ((stmts rust$::statement-listp)
                                    (typings inode-typing-listp)
                                    (env ienvp)
                                    (ist istatep))
    :returns (mv (yes/no booleanp)
                 (new-env ienvp)
                 (new-ist istatep))
    :measure (rust$::statement-list-count stmts)
    :short "The judgment of inference for the statements of a block,
            each in the environment and the state after the one before it."
    (b* (((when (endp stmts))
          (mv (endp typings) (ienv-fix env) (istate-fix ist)))
         ((unless (consp typings))
          (mv nil (ienv-fix env) (istate-fix ist)))
         (typing (inode-typing-fix (car typings)))
         ((mv okp env1) (statement-inference (car stmts) typing env ist))
         ((unless okp) (mv nil (ienv-fix env) (istate-fix ist))))
      (statement-list-inference (cdr stmts)
                                (cdr typings)
                                env1
                                (inode-typing->after typing))))

  (define statement-inference ((stmt rust$::statementp)
                               (typing inode-typingp)
                               (env ienvp)
                               (ist istatep))
    :returns (mv (yes/no booleanp) (new-env ienvp))
    :measure (rust$::statement-count stmt)
    :short "The judgment of inference for statements."
    :long
    (xdoc::topstring
     (xdoc::p
      "A @('let') has a type, with a new variable for each @('_') in it
       (see @(tsee denoted-ity)), or a new variable for one;
       its initializer is checked with it as expectation
       and coerced to it,
       or checked with no expectation and unified with it
       if the pattern has a binding written with @('ref'),
       as rustc's @('check_decl_initializer') does
       (see also @(see place-reads));
       and the pattern is checked against it.
       The typing of a @('let') has the typings of the initializer
       and of the pattern as parts,
       and the environment after it has the locals that the pattern binds.
       An expression statement without a semicolon
       has type @('()'), or @('!').")
     (xdoc::p
      "The typing of a statement has the state after it:
       no rule does anything with a statement after it."))
    (b* ((typing (inode-typing-fix typing))
         (parts (inode-typing->parts typing)))
      (rust$::statement-case
       stmt
       :empty
       (mv (equal typing (make-ityping (ity-tuple nil) nil nil ist))
           (ienv-fix env))
       :item (mv nil (ienv-fix env))
       :let-statement
       (b* (((unless (and (rust$::expression-option-case stmt.expression :some)
                          (rust$::block-expression-option-case stmt.else
                                                               :none)))
             (mv nil (ienv-fix env)))
            ((mv err decl ist1)
             (rust$::type-option-case
              stmt.type
              :some (denoted-ity stmt.type.val
                                 (ienv->structs env)
                                 (ienv->enums env)
                                 ist)
              :none (b* (((mv var ist1) (istate-fresh-var (var-kind-general)
                                                          ist)))
                      (mv nil var ist1))))
            ((when err) (mv nil (ienv-fix env)))
            (expr (rust$::expression-option-some->val stmt.expression))
            (explicit-ref (pattern-no-top-alt-explicit-ref-p stmt.pattern))
            (read (pattern-no-top-alt-reads-p stmt.pattern))
            (init (inode-typing-list-first parts))
            ((unless (expression-inference-p expr
                                             init
                                             env
                                             (if explicit-ref
                                                 (expectation-none)
                                               (expectation-has-type decl))
                                             ist1))
             (mv nil (ienv-fix env)))
            ((mv okp ist2) (if explicit-ref
                               (istate-unify decl
                                             (inode-typing->type init)
                                             (istate-not-coerced
                                              (inode-typing->after init)))
                             (istate-coerce-expression
                              expr
                              read
                              (inode-typing->type init)
                              decl
                              (inode-typing->after init))))
            ((unless okp) (mv nil (ienv-fix env)))
            ((mv okp locals ist3) (pattern-no-top-alt-infer stmt.pattern
                                                            decl
                                                            (binding-mode-move)
                                                            t
                                                            env
                                                            ist2))
            ((unless okp) (mv nil (ienv-fix env))))
         (mv (equal typing
                    (make-ityping (ity-tuple nil)
                                  (expression-idiverges-p expr read init)
                                  (list init (make-ityping decl nil nil ist3))
                                  ist3))
             (ienv-add-locals locals env)))
       :expression-statement
       (b* ((sub (inode-typing-list-first parts)))
         (if stmt.semicolon
             (mv (and (expression-inference-p stmt.expression
                                              sub
                                              env
                                              (expectation-none)
                                              ist)
                      (equal typing
                             (make-ityping (ity-tuple nil)
                                           (inode-typing->diverges sub)
                                           (list sub)
                                           (inode-typing->after sub))))
                 (ienv-fix env))
           (b* (((unless (expression-inference-p stmt.expression
                                                 sub
                                                 env
                                                 (expectation-has-type
                                                  (ity-tuple nil))
                                                 ist))
                 (mv nil (ienv-fix env)))
                ((mv okp ist1) (has-type-or-error (inode-typing->type sub)
                                                  (ity-tuple nil)
                                                  (inode-typing->after sub))))
             (mv (and okp
                      (equal typing
                             (make-ityping (ity-tuple nil)
                                           (inode-typing->diverges sub)
                                           (list sub)
                                           ist1)))
                 (ienv-fix env))))))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions and crates.

(define function-param-list-infer ((params rust$::function-param-listp)
                                   (env ienvp)
                                   (ist istatep))
  :returns (mv (okp booleanp)
               (typings inode-typing-listp)
               (new-env ienvp)
               (new-ist istatep))
  :short "Check the patterns of the parameters of a function
          against their types, in order,
          and add the locals that they bind to an environment."
  :long
  (xdoc::topstring
   (xdoc::p
    "This gives a typing for each pattern,
     with the type of its parameter and the state after the pattern."))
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
       ((mv okp typings env1 ist2) (function-param-list-infer
                                    (cdr params)
                                    (ienv-add-locals locals env)
                                    ist1))
       ((unless okp) (mv nil nil (ienv-fix env) (istate-fix ist))))
    (mv t (cons (make-ityping ity nil nil ist1) typings) env1 ist2)))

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

(define function-inference-p ((item rust$::itemp)
                              (typing inode-typingp)
                              (env ienvp))
  :guard (rust$::item-case item :function)
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment of inference for functions."
  :long
  (xdoc::topstring
   (xdoc::p
    "As rustc's @('check_fn'), and then its fallback and its write-back:
     in the state at the start of a body (see @(tsee initial-istate)),
     the patterns of the parameters are checked against their types
     (see @(tsee function-param-list-infer)),
     and the body with the return type as expectation,
     and coerced to it;
     then come the fallback and the checks that wait for it
     (see @(tsee istate-finish)),
     after which the types of the typings have no variables
     (see @(tsee inode-typing-list-ground-p)).
     The typing has the typings of the patterns of the parameters
     and of the body as parts,
     and the state after the fallback."))
  (b* ((typing (inode-typing-fix typing))
       (body? (rust$::function->body item))
       ((unless (rust$::block-expression-option-case body? :some)) nil)
       (return-type (denoted-return-type (rust$::function->return-type item)
                                         (ienv->structs env)
                                         (ienv->enums env)))
       ((when (fty::reserrp return-type)) nil)
       ((mv found sig) (env-function
                        (rust$::identifier->name (rust$::function->name item))
                        (ienv-typing-env env)))
       ((unless found) nil)
       ((unless (function-elision-valid-p (function-signature->parameters sig)
                                          return-type))
        nil)
       (params (rust$::function->parameters item))
       ((mv okp param-typings env1 ist1)
        (function-param-list-infer params env (initial-istate)))
       ((unless okp) nil)
       (env1 (change-ienv env1 :return-type return-type))
       (return-ity (type-to-ity return-type))
       (body (inode-typing-list-first
              (inode-typing-list-suffix params (inode-typing->parts typing))))
       ((unless (block-inference-p (rust$::block-expression-option-some->val
                                    body?)
                                   body
                                   env1
                                   (expectation-has-type return-ity)
                                   ""
                                   ist1))
        nil)
       ((mv okp ist2) (istate-coerce (inode-typing->type body)
                                     return-ity
                                     (inode-typing->after body)))
       ((unless okp) nil)
       ((mv okp ist3) (istate-finish ist2
                                     (ienv->version env)
                                     (ienv->edition env)))
       ((unless okp) nil)
       (parts (append param-typings (list body))))
    (and (inode-typing-list-ground-p parts
                                     (infer-state->vars (istate->infer ist3)))
         (equal typing (make-ityping return-ity nil parts ist3)))))

(define item-inference-p ((item rust$::itemp)
                          (typing inode-typingp)
                          (env ienvp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment of inference for items:
          that of functions,
          and the default typing for a struct or an enumeration
          (see @(tsee default-inode-typing))."
  (rust$::item-case
   item
   :function (function-inference-p item typing env)
   :struct-struct (equal (inode-typing-fix typing) (default-inode-typing))
   :tuple-struct (equal (inode-typing-fix typing) (default-inode-typing))
   :enumeration (equal (inode-typing-fix typing) (default-inode-typing))
   :otherwise nil))

(define item-list-inference-p ((items rust$::item-listp)
                               (typings inode-typing-listp)
                               (env ienvp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Lift @(tsee item-inference-p) to lists."
  (if (endp items)
      (endp typings)
    (and (consp typings)
         (item-inference-p (car items) (car typings) env)
         (item-list-inference-p (cdr items) (cdr typings) env))))

(define crate-inference-p ((crate rust$::cratep)
                           (version versionp)
                           (edition editionp)
                           (typings inode-typing-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment of inference for crates,
          in a version of rustc and an edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "A crate relates to the typings with variables of its items, in order.
     Its items satisfy the conditions of the judgment of typing
     (see @(tsee crate-typing-mode-p)):
     the signatures are valid,
     the fields of the structs and the variants are valid,
     no struct or enumeration contains itself,
     and the crate has a valid @('main') function,
     unless its type is a library.
     The elaboration of the crate is what the typings write in it
     (see @(tsee crate-elaborate))."))
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) nil)
       (env (crate-ienv crate sigs version edition))
       (names (append (ienv->structs env) (ienv->enums env))))
    (and (adts-valid-p names sigs)
         (signatures-acyclic-p names sigs)
         (item-list-inference-p (rust$::crate->items crate) typings env)
         (or (attribute-list-library-p (rust$::crate->attrs crate))
             (main-function-valid-p sigs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Writing in the syntax what inference finds.
; The nodes that the elaboration writes have no text,
; so their node information is rust$::irr-node-info.

(define syntax-name-type ((name stringp) (crate booleanp))
  :returns (stype rust$::typep)
  :short "The syntactic type @('T'), or @('crate::T'), of a name."
  (b* ((info (rust$::irr-node-info))
       (segment (rust$::make-type-path-segment
                 :info info
                 :ident (rust$::path-ident-segment-identifier
                         (rust$::make-identifier :info info
                                                 :name name
                                                 :raw nil
                                                 :spelling name))
                 :colons nil
                 :generic-args nil
                 :type-path-fn nil)))
    (rust$::type-type-path
     (rust$::make-type-path
      :info info
      :leading-colons nil
      :segments (if crate
                    (list (crate-type-path-segment) segment)
                  (list segment))))))

(define length-literal-expression ((length natp))
  :returns (expr rust$::expressionp)
  :short "The integer literal without a suffix, in decimal,
          that the elaboration writes as the length of an array type."
  (rust$::make-literal-expression
   :info (rust$::irr-node-info)
   :attrs nil
   :literal (rust$::literal-lit
             (rust$::lit-int
              (rust$::make-int-lit :radix (rust$::radix-dec)
                                   :digits (str::nat-to-dec-string
                                            (lnfix length))
                                   :suffix "")))))

(defines type-to-syntax
  :short "The syntactic type that the elaboration writes for a type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A struct or an enumeration is written @('crate::T'),
     as name resolution writes it,
     and a tuple of one element with its final comma."))
  :flag-local nil

  (define type-to-syntax ((type typep))
    :returns (stype rust$::typep)
    :measure (type-count type)
    (type-case
     type
     :integer (syntax-name-type (integer-type-name type.type) nil)
     :bool (syntax-name-type "bool" nil)
     :char (syntax-name-type "char" nil)
     :tuple (rust$::make-tuple-type
             :info (rust$::irr-node-info)
             :elements (type-list-to-syntax type.elements)
             :final-comma (and (consp type.elements)
                               (endp (cdr type.elements))))
     :array (rust$::make-array-type
             :info (rust$::irr-node-info)
             :type (type-to-syntax type.type)
             :length (length-literal-expression type.length))
     :reference (rust$::make-reference-type
                 :info (rust$::irr-node-info)
                 :and-and nil
                 :lifetime nil
                 :mut type.mut
                 :type (type-to-syntax type.type))
     :struct (syntax-name-type type.name t)
     :enum (syntax-name-type type.name t)
     :never (rust$::never-type (rust$::irr-node-info))))

  (define type-list-to-syntax ((types type-listp))
    :returns (stypes rust$::type-listp)
    :measure (type-list-count types)
    (if (endp types)
        nil
      (cons (type-to-syntax (car types))
            (type-list-to-syntax (cdr types)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual type-to-syntax
    :hints (("Goal" :in-theory (enable (:e rust$::irr-node-info))))))

(define int-lit-with-suffix ((lit rust$::int-litp) (type integer-typep))
  :returns (new-lit rust$::int-litp)
  :short "An integer literal with the suffix of an integer type,
          which the elaboration writes
          for an integer literal without a suffix."
  (rust$::change-int-lit lit :suffix (integer-type-name type)))

(define literal-elaborate ((literal rust$::literalp) (type typep))
  :returns (new-literal rust$::literalp)
  :short "Write the suffix of an integer type
          on an integer literal without a suffix."
  (b* (((unless (type-case type :integer)) (rust$::literal-fix literal)))
    (rust$::literal-case
     literal
     :lit (b* ((lit literal.lit))
            (rust$::lit-case
             lit
             :int (if (equal (rust$::int-lit->suffix lit.int) "")
                      (rust$::literal-lit
                       (rust$::lit-int (int-lit-with-suffix
                                        lit.int
                                        (type-integer->type type))))
                    (rust$::literal-fix literal))
             :otherwise (rust$::literal-fix literal)))
     :otherwise (rust$::literal-fix literal))))

(define typing-final-type ((typing inode-typingp) (ist istatep))
  :returns (type typep)
  :short "The type of a typing with variables,
          given the state after the fallback."
  (ity-to-type (istate-resolve (inode-typing->type typing) ist)))

(define typing-final-reborrow ((typing inode-typingp) (ist istatep))
  :returns (reborrow reborrowp)
  :short "The reborrow of the coercion of an expression with a typing,
          given the state at the end of the body (see @(tsee istate))."
  (b* ((number (len (istate->reborrows (inode-typing->after typing))))
       (reborrows (istate->reborrows ist)))
    (reborrow-list-nth (nfix (- (len reborrows) (1+ number)))
                       reborrows))
  :prepwork
  ((define reborrow-list-nth ((index natp) (reborrows reborrow-listp))
     :returns (reborrow reborrowp)
     :short "The reborrow at an index of a list, or none if it has fewer."
     (cond ((endp reborrows) (reborrow-none))
           ((zp index) (reborrow-fix (car reborrows)))
           (t (reborrow-list-nth (1- index) (cdr reborrows))))
     :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))))

(define cast-reborrow ((from typep) (to typep))
  :returns (reborrow reborrowp)
  :short "The reborrow of a cast, which coerces its operand if it can."
  (if (and (type-case from :reference)
           (type-case to :reference)
           (equal (type-reference->type from)
                  (type-reference->type to)))
      (reference-reborrow (type-reference->mut from)
                          (type-reference->mut to))
    (reborrow-none)))

(define expression-borrow-of-place-p ((expr rust$::expressionp))
  :returns (yes/no booleanp)
  :short "Check if an expression is the borrow of an expression
          that has the form of a place."
  (rust$::expression-case
   expr
   :borrow-expression (expression-place-form-p expr.expression)
   :grouped-expression (expression-borrow-of-place-p expr.expression)
   :otherwise nil)
  :measure (rust$::expression-count expr))

(define expression-reborrow ((reborrow reborrowp)
                             (argument booleanp)
                             (expr rust$::expressionp))
  :returns (new-expr rust$::expressionp)
  :short "Write the reborrow of a coercion of an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is written on an expression that has the form of a place,
     such as @('r'), which is moved without it.
     Any other expression has its value in a temporary.
     Since nothing else uses that temporary,
     whether it is moved or reborrowed makes no difference;
     and a block is checked with the type that it is coerced to,
     which it would not be after a @('*').")
   (xdoc::p
    "The argument of a function also gets a reborrow
     if it is the borrow of a place.
     rustc makes the implicit reborrow of an argument a two-phase borrow:
     @('f(r, *r)') is valid, and @('f(&mut *r, *r)') is not.
     So in an elaborated crate the outermost @('&mut') of an argument
     is always the implicit one:
     the two calls become @('f(&mut *r, *r)') and @('f(&mut *&mut *r, *r)').
     As the text of a crate, the first of these is not valid,
     so rustc rejects the elaborations of some valid crates."))
  (if (and (not (reborrow-case reborrow :none))
           (or (expression-place-form-p expr)
               (and argument
                    (expression-borrow-of-place-p expr))))
      (rust$::make-borrow-expression
       :info (rust$::irr-node-info)
       :attrs nil
       :and-and nil
       :raw nil
       :mut (reborrow-case reborrow :mut)
       :expression (rust$::make-dereference-expression
                    :info (rust$::irr-node-info)
                    :attrs nil
                    :expression expr))
    (rust$::expression-fix expr)))

(define expression-coercion-reborrow ((expr rust$::expressionp)
                                      (typing inode-typingp)
                                      (argument booleanp)
                                      (ist istatep))
  :returns (new-expr rust$::expressionp)
  :short "Write the reborrow of the coercion of an expression,
          which has been elaborated,
          given its typing and the state at the end of the body."
  (expression-reborrow (typing-final-reborrow typing ist) argument expr))

(define type-peel-references ((type typep) (mode binding-modep))
  :returns (mv (muts boolean-listp)
               (inner typep)
               (new-mode binding-modep))
  :short "The mutabilities of the references
          that a pattern matches through by default,
          the type under them, and the default binding mode then
          (see @(tsee peel-references))."
  :measure (type-count type)
  (type-case type
             :reference
             (b* (((mv muts inner new-mode)
                   (type-peel-references
                    type.type
                    (binding-mode-case
                     mode
                     :move (binding-mode-ref type.mut)
                     :ref (binding-mode-ref (and mode.mut type.mut))))))
               (mv (cons type.mut muts) inner new-mode))
             :otherwise (mv nil (type-fix type) (binding-mode-fix mode))))

(define wrap-reference-patterns ((muts boolean-listp)
                                 (pattern rust$::pattern-no-top-altp))
  :returns (new-pattern rust$::pattern-no-top-altp)
  :short "Put reference patterns, with mutabilities, around a pattern."
  :verify-guards :after-returns
  (if (endp muts)
      (rust$::pattern-no-top-alt-fix pattern)
    (rust$::make-reference-pattern :info (rust$::irr-node-info)
                                   :and-and nil
                                   :mut (acl2::bool-fix (car muts))
                                   :pattern (wrap-reference-patterns
                                             (cdr muts)
                                             pattern))))

(define binding-elaborate-mode ((ref booleanp)
                                (mut booleanp)
                                (mode binding-modep))
  :returns (mv (new-ref booleanp) (new-mut booleanp))
  :short "The @('ref') and @('mut') that the elaboration writes on a binding,
          given those written and the default binding mode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A binding written with @('ref') keeps it;
     @('mut x') binds by value;
     and @('x') binds by the default binding mode."))
  (cond (ref (mv t (acl2::bool-fix mut)))
        (mut (mv nil t))
        (t (binding-mode-case mode
                              :move (mv nil nil)
                              :ref (mv t mode.mut)))))

(define range-pattern-bound-elaborate ((bound rust$::range-pattern-boundp)
                                       (type typep))
  :returns (new-bound rust$::range-pattern-boundp)
  :short "Write the suffix of the type of a range pattern on a bound."
  (rust$::range-pattern-bound-case
   bound
   :literal (rust$::change-range-pattern-bound-literal
             bound
             :literal (literal-elaborate bound.literal type))
   :path-expression (rust$::range-pattern-bound-fix bound)))

(defines pattern-elaborate
  :short "The elaboration of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern is elaborated against the type that it was checked against,
     with the variables after the fallback,
     and a default binding mode, starting by value.
     Where a default binding mode matches through a reference,
     the elaboration writes a reference pattern,
     and on a binding that it makes a reference,
     @('ref') or @('ref mut');
     it writes the suffixes of integer literals.
     The elaborated pattern binds the same locals, with the same types,
     with a default binding mode by value throughout."))
  :flag-local nil
  :ruler-extenders :all

  (define pattern-elaborate ((pattern rust$::patternp)
                             (type typep)
                             (mode binding-modep)
                             (tenv typing-envp))
    :returns (new-pattern rust$::patternp)
    :measure (rust$::pattern-count pattern)
    (rust$::change-pattern pattern
                           :alternatives (pattern-no-top-alt-list-elaborate
                                          (rust$::pattern->alternatives pattern)
                                          type
                                          mode
                                          tenv)))

  (define pattern-no-top-alt-list-elaborate
    ((patterns rust$::pattern-no-top-alt-listp)
     (type typep)
     (mode binding-modep)
     (tenv typing-envp))
    :returns (new-patterns rust$::pattern-no-top-alt-listp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (if (endp patterns)
        nil
      (cons (pattern-no-top-alt-elaborate (car patterns) type mode tenv)
            (pattern-no-top-alt-list-elaborate (cdr patterns) type mode tenv))))

  (define pattern-no-top-alt-elaborate ((pattern rust$::pattern-no-top-altp)
                                        (type typep)
                                        (mode binding-modep)
                                        (tenv typing-envp))
    :returns (new-pattern rust$::pattern-no-top-altp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (b* (((mv muts type mode)
          (if (pattern-no-top-alt-peels-p pattern)
              (type-peel-references type mode)
            (mv nil (type-fix type) (binding-mode-fix mode))))
         (new
          (rust$::pattern-no-top-alt-case
           pattern
           :identifier-pattern
           (b* (((mv ref mut) (binding-elaborate-mode pattern.ref
                                                      pattern.mut
                                                      mode)))
             (rust$::change-identifier-pattern
              pattern
              :ref ref
              :mut mut
              :subpattern (pattern-no-top-alt-option-elaborate
                           pattern.subpattern
                           type
                           mode
                           tenv)))
           :literal-pattern
           (rust$::change-literal-pattern
            pattern
            :literal (literal-elaborate pattern.literal type))
           :range-exclusive-pattern
           (rust$::change-range-exclusive-pattern
            pattern
            :lower (range-pattern-bound-elaborate pattern.lower type)
            :upper (range-pattern-bound-elaborate pattern.upper type))
           :range-inclusive-pattern
           (rust$::change-range-inclusive-pattern
            pattern
            :lower (range-pattern-bound-elaborate pattern.lower type)
            :upper (range-pattern-bound-elaborate pattern.upper type))
           :range-from-pattern
           (rust$::change-range-from-pattern
            pattern
            :lower (range-pattern-bound-elaborate pattern.lower type))
           :range-to-exclusive-pattern
           (rust$::change-range-to-exclusive-pattern
            pattern
            :upper (range-pattern-bound-elaborate pattern.upper type))
           :range-to-inclusive-pattern
           (rust$::change-range-to-inclusive-pattern
            pattern
            :upper (range-pattern-bound-elaborate pattern.upper type))
           :tuple-pattern
           (rust$::change-tuple-pattern
            pattern
            :items (tuple-pattern-list-elaborate pattern.items
                                                 (if (type-case type :tuple)
                                                     (type-tuple->elements type)
                                                   nil)
                                                 mode
                                                 tenv))
           :tuple-struct-pattern
           (b* (((mv & & fields) (path-in-expression-item pattern.path tenv)))
             (rust$::change-tuple-struct-pattern
              pattern
              :items (tuple-pattern-list-elaborate
                      pattern.items
                      (fields-case fields :tuple fields.types :otherwise nil)
                      mode
                      tenv)))
           :struct-pattern
           (b* (((mv & & fields) (path-in-expression-item pattern.path tenv)))
             (rust$::change-struct-pattern
              pattern
              :fields (struct-pattern-field-list-elaborate pattern.fields
                                                           fields
                                                           mode
                                                           tenv)))
           :reference-pattern
           (b* ((inner (if (type-case type :reference)
                           (type-reference->type type)
                         (type-unit)))
                (inner (if (and pattern.and-and (type-case inner :reference))
                           (type-reference->type inner)
                         inner)))
             (rust$::change-reference-pattern
              pattern
              :pattern (pattern-no-top-alt-elaborate pattern.pattern
                                                     inner
                                                     (binding-mode-move)
                                                     tenv)))
           :slice-pattern
           (b* (((unless (type-case type :array))
                 (rust$::pattern-no-top-alt-fix pattern))
                (elem (type-array->type type))
                (rest-type (make-type-array
                            :type elem
                            :length (nfix (- (type-array->length type)
                                             (1- (len pattern.items)))))))
             (rust$::change-slice-pattern
              pattern
              :items (slice-pattern-list-elaborate pattern.items
                                                   elem
                                                   rest-type
                                                   mode
                                                   tenv)))
           :grouped-pattern
           (rust$::change-grouped-pattern
            pattern
            :pattern (pattern-elaborate pattern.pattern type mode tenv))
           :otherwise (rust$::pattern-no-top-alt-fix pattern))))
      (wrap-reference-patterns muts new)))

  (define pattern-no-top-alt-option-elaborate
    ((pattern? rust$::pattern-no-top-alt-optionp)
     (type typep)
     (mode binding-modep)
     (tenv typing-envp))
    :returns (new-pattern? rust$::pattern-no-top-alt-optionp)
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-elaborate pattern?.val type mode tenv)
     :none nil))

  (define tuple-pattern-list-elaborate ((patterns rust$::pattern-listp)
                                        (types type-listp)
                                        (mode binding-modep)
                                        (tenv typing-envp))
    :returns (new-patterns rust$::pattern-listp)
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) nil)
         ((when (pattern-rest-p (car patterns)))
          (cons (rust$::pattern-fix (car patterns))
                (tuple-pattern-list-elaborate (cdr patterns)
                                              (type-list-last
                                               (len (cdr patterns))
                                               types)
                                              mode
                                              tenv))))
      (cons (pattern-elaborate (car patterns)
                               (if (consp types) (car types) (type-unit))
                               mode
                               tenv)
            (tuple-pattern-list-elaborate (cdr patterns)
                                          (if (consp types) (cdr types) nil)
                                          mode
                                          tenv))))

  (define slice-pattern-list-elaborate ((patterns rust$::pattern-listp)
                                        (elem typep)
                                        (rest-type typep)
                                        (mode binding-modep)
                                        (tenv typing-envp))
    :returns (new-patterns rust$::pattern-listp)
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) nil)
         (pattern (car patterns)))
      (cons (cond ((pattern-rest-p pattern) (rust$::pattern-fix pattern))
                  ((pattern-rest-binding-p pattern)
                   (pattern-elaborate pattern rest-type mode tenv))
                  (t (pattern-elaborate pattern elem mode tenv)))
            (slice-pattern-list-elaborate (cdr patterns)
                                          elem
                                          rest-type
                                          mode
                                          tenv))))

  (define struct-pattern-field-elaborate ((field rust$::struct-pattern-fieldp)
                                          (fields fieldsp)
                                          (mode binding-modep)
                                          (tenv typing-envp))
    :returns (new-field rust$::struct-pattern-fieldp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (b* ((type? (fields-positional-type (tuple-index-value field.index)
                                         fields)))
       (rust$::change-struct-pattern-field-tuple-index
        field
        :pattern (pattern-elaborate field.pattern
                                    (if type?
                                        (type-option-some->val type?)
                                      (type-unit))
                                    mode
                                    tenv)))
     :identifier
     (b* ((type? (fields-named-type (rust$::identifier->name field.name)
                                    fields)))
       (rust$::change-struct-pattern-field-identifier
        field
        :pattern (pattern-elaborate field.pattern
                                    (if type?
                                        (type-option-some->val type?)
                                      (type-unit))
                                    mode
                                    tenv)))
     :shorthand
     (b* (((mv ref mut) (binding-elaborate-mode field.ref field.mut mode)))
       (rust$::change-struct-pattern-field-shorthand field :ref ref :mut mut))
     :tuple-index-shorthand (rust$::struct-pattern-field-fix field)))

  (define struct-pattern-field-list-elaborate
    ((fields rust$::struct-pattern-field-listp)
     (item-fields fieldsp)
     (mode binding-modep)
     (tenv typing-envp))
    :returns (new-fields rust$::struct-pattern-field-listp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (if (endp fields)
        nil
      (cons (struct-pattern-field-elaborate (car fields) item-fields mode tenv)
            (struct-pattern-field-list-elaborate (cdr fields)
                                                 item-fields
                                                 mode
                                                 tenv))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual pattern-elaborate))

(define statement-list-append ((stmts1 rust$::statement-listp)
                               (stmts2 rust$::statement-listp))
  :returns (stmts rust$::statement-listp)
  :short "Append two lists of statements."
  (if (endp stmts1)
      (rust$::statement-list-fix stmts2)
    (cons (rust$::statement-fix (car stmts1))
          (statement-list-append (cdr stmts1) stmts2))))

(define statement-list-trailing-statement ((stmts rust$::statement-listp)
                                           (new-expr rust$::expressionp))
  :returns (new-stmts rust$::statement-listp)
  :short "The last of some statements,
          with an expression in place of its own
          if it is an expression statement."
  (b* (((when (endp stmts)) nil)
       ((when (consp (cdr stmts)))
        (statement-list-trailing-statement (cdr stmts) new-expr))
       (stmt (rust$::statement-fix (car stmts))))
    (if (rust$::statement-case stmt :expression-statement)
        (list (rust$::change-expression-statement stmt :expression new-expr))
      (list stmt))))

(defines expression-elaborate
  :short "The elaboration of expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each tree is elaborated with its typing with variables
     and the state after the fallback:
     an integer literal without a suffix gets the suffix of its type,
     a @('let') without a type, or whose type has a placeholder @('_'),
     gets the type of its pattern,
     and patterns are elaborated (see @(tsee pattern-elaborate))
     against the types that they were checked against.")
   (xdoc::p
    "Where a value is coerced, the reborrow of the coercion is written
     (see @(tsee expression-reborrow)).
     So in @('let s: &mut u8 = r;') of an elaborated crate,
     @('r') is moved: the crate had @('let s = r;')."))
  :flag-local nil
  :ruler-extenders :all

  (define expression-elaborate ((expr rust$::expressionp)
                                (typing inode-typingp)
                                (ist istatep)
                                (tenv typing-envp))
    :returns (new-expr rust$::expressionp)
    :measure (rust$::expression-count expr)
    (b* ((parts (inode-typing->parts typing))
         (p0 (inode-typing-list-first parts))
         (p1 (inode-typing-list-first (cdr parts)))
         (p2 (inode-typing-list-first (cddr parts))))
      (rust$::expression-case
       expr
       :literal-expression
       (rust$::change-literal-expression
        expr
        :literal (literal-elaborate expr.literal
                                    (typing-final-type typing ist)))
       :borrow-expression
       (rust$::change-borrow-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv))
       :dereference-expression
       (rust$::change-dereference-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv))
       :negation-expression
       (rust$::change-negation-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv))
       :arithmetic-or-logical-expression
       (rust$::change-arithmetic-or-logical-expression
        expr
        :left (expression-elaborate expr.left p0 ist tenv)
        :right (expression-elaborate expr.right p1 ist tenv))
       :comparison-expression
       (rust$::change-comparison-expression
        expr
        :left (expression-elaborate expr.left p0 ist tenv)
        :right (expression-elaborate expr.right p1 ist tenv))
       :lazy-boolean-expression
       (rust$::change-lazy-boolean-expression
        expr
        :left (expression-elaborate expr.left p0 ist tenv)
        :right (expression-elaborate expr.right p1 ist tenv))
       :type-cast-expression
       (rust$::change-type-cast-expression
        expr
        :expression (expression-reborrow
                     (cast-reborrow (typing-final-type p0 ist)
                                    (typing-final-type typing ist))
                     nil
                     (expression-elaborate expr.expression p0 ist tenv)))
       :assignment-expression
       (rust$::change-assignment-expression
        expr
        :left (expression-elaborate expr.left p0 ist tenv)
        :right (expression-coercion-reborrow
                (expression-elaborate expr.right p1 ist tenv)
                p1
                nil
                ist))
       :compound-assignment-expression
       (rust$::change-compound-assignment-expression
        expr
        :left (expression-elaborate expr.left p0 ist tenv)
        :right (expression-elaborate expr.right p1 ist tenv))
       :grouped-expression
       (rust$::change-grouped-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv))
       :array-expression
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
                   :elements (expression-list-elaborate elements.elements
                                                        parts
                                                        nil
                                                        ist
                                                        tenv))
            :repeat (rust$::change-array-elements-repeat
                     elements
                     :repeat-operand (expression-coercion-reborrow
                                      (expression-elaborate
                                       elements.repeat-operand
                                       p0
                                       ist
                                       tenv)
                                      p0
                                      nil
                                      ist))))))
       :index-expression
       (rust$::change-index-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv)
        :index (expression-elaborate expr.index p1 ist tenv))
       :tuple-expression
       (rust$::change-tuple-expression
        expr
        :elements (expression-list-elaborate expr.elements parts nil ist tenv))
       :tuple-indexing-expression
       (rust$::change-tuple-indexing-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv))
       :struct-expr-struct
       (b* ((field-typings (inode-typing-list-prefix expr.fields parts))
            (base-typing (inode-typing-list-first
                          (inode-typing-list-suffix expr.fields parts))))
         (rust$::change-struct-expr-struct
          expr
          :fields (struct-expr-field-list-elaborate expr.fields
                                                    field-typings
                                                    ist
                                                    tenv)
          :base (rust$::expression-option-case
                 expr.base
                 :some (expression-elaborate expr.base.val
                                             base-typing
                                             ist
                                             tenv)
                 :none nil)))
       :call-expression
       (rust$::change-call-expression
        expr
        :arguments (expression-list-elaborate expr.arguments parts t ist tenv))
       :field-expression
       (rust$::change-field-expression
        expr
        :expression (expression-elaborate expr.expression p0 ist tenv))
       :break-expression
       (rust$::change-break-expression
        expr
        :expression (rust$::expression-option-case
                     expr.expression
                     :some (expression-coercion-reborrow
                            (expression-elaborate expr.expression.val
                                                  p0
                                                  ist
                                                  tenv)
                            p0
                            nil
                            ist)
                     :none nil))
       :return-expression
       (rust$::change-return-expression
        expr
        :expression (rust$::expression-option-case
                     expr.expression
                     :some (expression-coercion-reborrow
                            (expression-elaborate expr.expression.val
                                                  p0
                                                  ist
                                                  tenv)
                            p0
                            nil
                            ist)
                     :none nil))
       :block-expression
       (rust$::change-expression-block-expression
        expr
        :block (block-elaborate expr.block p0 ist tenv))
       :infinite-loop-expression
       (rust$::change-infinite-loop-expression
        expr
        :block (block-elaborate expr.block p0 ist tenv))
       :predicate-loop-expression
       (rust$::change-predicate-loop-expression
        expr
        :conditions (conditions-elaborate expr.conditions p0 ist tenv)
        :block (block-elaborate expr.block p1 ist tenv))
       :label-block-expression
       (rust$::change-label-block-expression
        expr
        :block (block-elaborate expr.block p0 ist tenv))
       :if-expression
       (rust$::change-if-expression
        expr
        :conditions (conditions-elaborate expr.conditions p0 ist tenv)
        :block (block-elaborate expr.block p1 ist tenv)
        :else (rust$::expression-option-case
               expr.else
               :some (expression-elaborate expr.else.val p2 ist tenv)
               :none nil))
       :match-expression
       (b* ((rest (cdr parts))
            (pattern-typings (inode-typing-list-prefix expr.arms rest))
            (arm-typings (inode-typing-list-suffix expr.arms rest)))
         (rust$::change-match-expression
          expr
          :scrutinee (expression-elaborate expr.scrutinee p0 ist tenv)
          :arms (match-arm-list-elaborate expr.arms
                                          pattern-typings
                                          arm-typings
                                          ist
                                          tenv)))
       :otherwise (rust$::expression-fix expr))))

  (define expression-list-elaborate ((exprs rust$::expression-listp)
                                     (typings inode-typing-listp)
                                     (arguments booleanp)
                                     (ist istatep)
                                     (tenv typing-envp))
    :returns (new-exprs rust$::expression-listp)
    :measure (rust$::expression-list-count exprs)
    :short "The elaboration of the arguments of a call,
            or of the elements of a tuple or of an array."
    (if (endp exprs)
        nil
      (cons (expression-coercion-reborrow
             (expression-elaborate (car exprs)
                                   (inode-typing-list-first typings)
                                   ist
                                   tenv)
             (inode-typing-list-first typings)
             arguments
             ist)
            (expression-list-elaborate (cdr exprs)
                                       (and (consp typings) (cdr typings))
                                       arguments
                                       ist
                                       tenv))))

  (define struct-expr-field-elaborate ((field rust$::struct-expr-fieldp)
                                       (typing inode-typingp)
                                       (ist istatep)
                                       (tenv typing-envp))
    :returns (new-field rust$::struct-expr-fieldp)
    :measure (rust$::struct-expr-field-count field)
    :short "The elaboration of a field of a struct expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "No type of a field in R0 has a reference,
       so its coercion makes no reborrow."))
    (rust$::struct-expr-field-case
     field
     :shorthand (rust$::struct-expr-field-fix field)
     :identifier (rust$::change-struct-expr-field-identifier
                  field
                  :expression (expression-elaborate field.expression
                                                    typing
                                                    ist
                                                    tenv))
     :tuple-index (rust$::change-struct-expr-field-tuple-index
                   field
                   :expression (expression-elaborate field.expression
                                                     typing
                                                     ist
                                                     tenv))))

  (define struct-expr-field-list-elaborate
    ((fields rust$::struct-expr-field-listp)
     (typings inode-typing-listp)
     (ist istatep)
     (tenv typing-envp))
    :returns (new-fields rust$::struct-expr-field-listp)
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        nil
      (cons (struct-expr-field-elaborate (car fields)
                                         (inode-typing-list-first typings)
                                         ist
                                         tenv)
            (struct-expr-field-list-elaborate (cdr fields)
                                              (and (consp typings)
                                                   (cdr typings))
                                              ist
                                              tenv))))

  (define match-arm-elaborate ((arm rust$::match-armp)
                               (pattern-typing inode-typingp)
                               (typing inode-typingp)
                               (ist istatep)
                               (tenv typing-envp))
    :returns (new-arm rust$::match-armp)
    :measure (rust$::match-arm-count arm)
    (b* (((rust$::match-arm arm) arm)
         (parts (inode-typing->parts typing))
         (pattern (pattern-elaborate arm.pattern
                                     (typing-final-type pattern-typing ist)
                                     (binding-mode-move)
                                     tenv)))
      (rust$::conditions-option-case
       arm.guard
       :some (b* (((unless (rust$::conditions-case arm.guard.val :expression))
                   (rust$::change-match-arm arm :pattern pattern))
                  (guard (inode-typing-list-first parts))
                  (body (inode-typing-list-first (cdr parts))))
               (rust$::change-match-arm
                arm
                :pattern pattern
                :guard (rust$::change-conditions-expression
                        arm.guard.val
                        :expression (expression-elaborate
                                     (rust$::conditions-expression->expression
                                      arm.guard.val)
                                     guard
                                     ist
                                     tenv))
                :body (expression-coercion-reborrow
                       (expression-elaborate arm.body body ist tenv)
                       body
                       nil
                       ist)))
       :none (b* ((body (inode-typing-list-first parts)))
               (rust$::change-match-arm
                arm
                :pattern pattern
                :body (expression-coercion-reborrow
                       (expression-elaborate arm.body body ist tenv)
                       body
                       nil
                       ist))))))

  (define match-arm-list-elaborate ((arms rust$::match-arm-listp)
                                    (pattern-typings inode-typing-listp)
                                    (typings inode-typing-listp)
                                    (ist istatep)
                                    (tenv typing-envp))
    :returns (new-arms rust$::match-arm-listp)
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        nil
      (cons (match-arm-elaborate (car arms)
                                 (inode-typing-list-first pattern-typings)
                                 (inode-typing-list-first typings)
                                 ist
                                 tenv)
            (match-arm-list-elaborate (cdr arms)
                                      (and (consp pattern-typings)
                                           (cdr pattern-typings))
                                      (and (consp typings) (cdr typings))
                                      ist
                                      tenv))))

  (define conditions-elaborate ((conditions rust$::conditionsp)
                                (typing inode-typingp)
                                (ist istatep)
                                (tenv typing-envp))
    :returns (new-conditions rust$::conditionsp)
    :measure (rust$::conditions-count conditions)
    (b* ((parts (inode-typing->parts typing)))
      (rust$::conditions-case
       conditions
       :expression (rust$::change-conditions-expression
                    conditions
                    :expression (expression-elaborate
                                 conditions.expression
                                 (inode-typing-list-first parts)
                                 ist
                                 tenv))
       :let-chain
       (b* ((lets conditions.conditions)
            ((unless (and (consp lets)
                          (endp (cdr lets))
                          (rust$::let-chain-condition-case (car lets) :let)))
             (rust$::conditions-fix conditions))
            (let-condition (car lets))
            (scrutinee (inode-typing-list-first parts)))
         (rust$::change-conditions-let-chain
          conditions
          :conditions
          (list (rust$::change-let-chain-condition-let
                 let-condition
                 :pattern (pattern-elaborate
                           (rust$::let-chain-condition-let->pattern
                            let-condition)
                           (typing-final-type (inode-typing-list-first
                                               (cdr parts))
                                              ist)
                           (binding-mode-move)
                           tenv)
                 :scrutinee (expression-coercion-reborrow
                             (expression-elaborate
                              (rust$::let-chain-condition-let->scrutinee
                               let-condition)
                              scrutinee
                              ist
                              tenv)
                             scrutinee
                             nil
                             ist))))))))

  (define block-elaborate ((block rust$::block-expressionp)
                           (typing inode-typingp)
                           (ist istatep)
                           (tenv typing-envp))
    :returns (new-block rust$::block-expressionp)
    :measure (rust$::block-expression-count block)
    (b* (((rust$::block-expression block) block)
         (parts (inode-typing->parts typing))
         (stmts (block-statements block))
         (new-stmts (statement-list-elaborate stmts
                                              (inode-typing-list-prefix stmts
                                                                        parts)
                                              ist
                                              tenv))
         (tail? (block-tail block))
         ((unless tail?)
          (rust$::change-block-expression block :statements new-stmts))
         (tail (inode-typing-list-first
                (inode-typing-list-suffix stmts parts)))
         (new-tail (expression-coercion-reborrow
                    (expression-elaborate
                     (rust$::expression-option-some->val tail?)
                     tail
                     ist
                     tenv)
                    tail
                    nil
                    ist)))
      (if (rust$::expression-option-case block.final-operand :some)
          (rust$::change-block-expression block
                                          :statements new-stmts
                                          :final-operand new-tail)
        (rust$::change-block-expression
         block
         :statements (statement-list-append
                      new-stmts
                      (statement-list-trailing-statement block.statements
                                                         new-tail))))))

  (define statement-list-elaborate ((stmts rust$::statement-listp)
                                    (typings inode-typing-listp)
                                    (ist istatep)
                                    (tenv typing-envp))
    :returns (new-stmts rust$::statement-listp)
    :measure (rust$::statement-list-count stmts)
    (if (endp stmts)
        nil
      (cons (statement-elaborate (car stmts)
                                 (inode-typing-list-first typings)
                                 ist
                                 tenv)
            (statement-list-elaborate (cdr stmts)
                                      (and (consp typings) (cdr typings))
                                      ist
                                      tenv))))

  (define statement-elaborate ((stmt rust$::statementp)
                               (typing inode-typingp)
                               (ist istatep)
                               (tenv typing-envp))
    :returns (new-stmt rust$::statementp)
    :measure (rust$::statement-count stmt)
    (b* ((parts (inode-typing->parts typing))
         (p0 (inode-typing-list-first parts)))
      (rust$::statement-case
       stmt
       :let-statement
       (b* ((type (typing-final-type (inode-typing-list-first (cdr parts))
                                     ist)))
         (rust$::change-let-statement
          stmt
          :pattern (pattern-no-top-alt-elaborate stmt.pattern
                                                 type
                                                 (binding-mode-move)
                                                 tenv)
          :type (rust$::type-option-case
                 stmt.type
                 :some (if (type-has-placeholder-p stmt.type.val)
                           (type-to-syntax type)
                         stmt.type.val)
                 :none (type-to-syntax type))
          :expression (rust$::expression-option-case
                       stmt.expression
                       :some (expression-coercion-reborrow
                              (expression-elaborate stmt.expression.val
                                                    p0
                                                    ist
                                                    tenv)
                              p0
                              nil
                              ist)
                       :none nil)))
       :expression-statement
       (rust$::change-expression-statement
        stmt
        :expression (expression-elaborate stmt.expression p0 ist tenv))
       :otherwise (rust$::statement-fix stmt))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual expression-elaborate))

(define function-param-list-elaborate ((params rust$::function-param-listp)
                                       (typings inode-typing-listp)
                                       (ist istatep)
                                       (tenv typing-envp))
  :returns (new-params rust$::function-param-listp)
  :short "The elaboration of the patterns of the parameters of a function."
  (b* (((when (endp params)) nil)
       (param (rust$::function-param-fix (car params)))
       (new-param
        (if (rust$::function-param-case param :function-param-pattern)
            (rust$::change-function-param-pattern
             param
             :pattern (pattern-no-top-alt-elaborate
                       (rust$::function-param-pattern->pattern param)
                       (typing-final-type (inode-typing-list-first typings)
                                          ist)
                       (binding-mode-move)
                       tenv))
          param)))
    (cons new-param
          (function-param-list-elaborate (cdr params)
                                         (and (consp typings) (cdr typings))
                                         ist
                                         tenv))))

(define function-elaborate ((item rust$::itemp)
                            (typing inode-typingp)
                            (tenv typing-envp))
  :guard (rust$::item-case item :function)
  :returns (new-item rust$::itemp)
  :short "The elaboration of a function,
          with its typing with variables, whose state after it
          has the variables after the fallback
          and the reborrows of all the coercions in the body."
  (b* ((ist (inode-typing->after typing))
       (params (rust$::function->parameters item))
       (parts (inode-typing->parts typing))
       (body? (rust$::function->body item)))
    (rust$::change-function
     item
     :parameters (function-param-list-elaborate
                  params
                  (inode-typing-list-prefix params parts)
                  ist
                  tenv)
     :body (rust$::block-expression-option-case
            body?
            :some (block-elaborate body?.val
                                   (inode-typing-list-first
                                    (inode-typing-list-suffix params parts))
                                   ist
                                   tenv)
            :none nil))))

(define item-list-elaborate ((items rust$::item-listp)
                             (typings inode-typing-listp)
                             (tenv typing-envp))
  :returns (new-items rust$::item-listp)
  :short "The elaboration of the items of a crate, with their typings."
  (b* (((when (endp items)) nil)
       (item (rust$::item-fix (car items)))
       (new-item (if (rust$::item-case item :function)
                     (function-elaborate item
                                         (inode-typing-list-first typings)
                                         tenv)
                   item)))
    (cons new-item
          (item-list-elaborate (cdr items)
                               (and (consp typings) (cdr typings))
                               tenv))))

(define crate-elaborate ((crate rust$::cratep) (typings inode-typing-listp))
  :returns (new-crate rust$::cratep)
  :short "The elaboration of a crate, with the typings of its items."
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) (rust$::crate-fix crate))
       (tenv (crate-env crate sigs nil)))
    (rust$::change-crate crate
                         :items (item-list-elaborate (rust$::crate->items crate)
                                                     typings
                                                     tenv))))

(define-sk crate-elaborates-to-p ((crate rust$::cratep)
                                  (version versionp)
                                  (edition editionp)
                                  (new-crate rust$::cratep))
  :returns (yes/no booleanp)
  :short "The judgment of elaboration for crates,
          for a version of rustc and an edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "A crate elaborates to the crate in which
     the typings that the judgment of inference relates it to are written,
     if that crate is well typed
     (see @(tsee crate-inference-p), @(tsee crate-elaborate),
     and @(tsee crate-types-p)).")
   (xdoc::p
    "That crate may not be well typed,
     since types are written only on @('let')s and integer literals,
     and rustc accepts some crates that need a type elsewhere:
     where only a use gives the type of the elements of an empty array,
     as in @('([], 1u8).0') where a @('[u8; 0]') is expected;
     where only a use gives the type of an expression that diverges,
     as in @('match (return) { 1u8 => {}, _ => {} }');
     where the type of the value of a @('break')
     is used to check the value of the next one,
     as in @('loop { if c { break (&1u8, 1u8); } break (&mut x, 1u8); };');
     and where a mutable reference is checked with its type
     before it is reborrowed as a shared one, as @('s') is in
     @('[{ r }, match c { true => s, false => &1u8 }]').
     Such a crate does not elaborate to any crate, and is outside R0."))
  (exists (typings)
          (and (inode-typing-listp typings)
               (crate-inference-p crate version edition typings)
               (equal (rust$::crate-fix new-crate)
                      (crate-elaborate crate typings))
               (crate-types-p new-crate nil))))
