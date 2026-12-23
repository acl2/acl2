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

(local (include-book "kestrel/utilities/ordinals" :dir :system))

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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ inference
  :parents (type-system)
  :short "The inference of the types that an elaborated crate states."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc infers the type of each integer literal without a suffix,
     the type of each @('let') without a type,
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
    "Here are the types with variables and their unification."))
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

(defines ity-occurs-p
  :short "Check if a variable occurs in a type of inference."
  :flag-local nil

  (define ity-occurs-p ((index natp) (ity ityp))
    :returns (yes/no booleanp)
    :measure (ity-count ity)
    (ity-case ity
              :tuple (ity-list-occurs-p index ity.elements)
              :array (ity-occurs-p index ity.type)
              :reference (ity-occurs-p index ity.type)
              :var (equal ity.index (lnfix index))
              :otherwise nil))

  (define ity-list-occurs-p ((index natp) (itys ity-listp))
    :returns (yes/no booleanp)
    :measure (ity-list-count itys)
    (and (consp itys)
         (or (ity-occurs-p index (car itys))
             (ity-list-occurs-p index (cdr itys)))))

  ///

  (fty::deffixequiv-mutual ity-occurs-p))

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
    :hints (("Goal" :in-theory (enable nfix)))))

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
          that is not a variable and has no variable with a binding."
  (b* ((kind (var-kind-of index ist))
       ((when (and (var-kind-case kind :int)
                   (not (ity-case ity :integer))))
        (mv nil (infer-state-fix ist)))
       ((when (ity-occurs-p index ity)) (mv nil (infer-state-fix ist))))
    (mv t (bind-var index ity ist))))

(defines unify
  :short "Unify two types of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "This binds variables so that the two types become equal,
     if it can; otherwise it fails, and returns the state unchanged.
     Unifying two variables binds the first to the second,
     which keeps the kinds of both (see @(tsee var-kind-join)).
     The fuel bounds the depth of the recursion;
     @(tsee unify-types) gives enough."))
  :flag-local nil

  (define unify ((a ityp) (b ityp) (ist infer-statep) (fuel natp))
    :returns (mv (okp booleanp) (new-ist infer-statep))
    :measure (two-nats-measure fuel 0)
    :hints (("Goal" :in-theory (enable nfix zp)))
    (b* (((when (zp fuel)) (mv nil (infer-state-fix ist)))
         (vars (infer-state->vars ist))
         (a (ity-resolve a vars))
         (b (ity-resolve b vars)))
      (cond
       ((and (ity-case a :var) (ity-case b :var))
        (b* ((i (ity-var->index a))
             (j (ity-var->index b))
             ((when (equal i j)) (mv t (infer-state-fix ist)))
             (kind (var-kind-join (var-kind-of i ist) (var-kind-of j ist)))
             (ist1 (set-var-kind j kind ist)))
          (mv t (bind-var i b ist1))))
       ((ity-case a :var) (unify-var (ity-var->index a) b ist))
       ((ity-case b :var) (unify-var (ity-var->index b) a ist))
       (t
        (ity-case
         a
         :integer (mv (and (ity-case b :integer)
                           (equal a.type (ity-integer->type b)))
                      (infer-state-fix ist))
         :bool (mv (ity-case b :bool) (infer-state-fix ist))
         :char (mv (ity-case b :char) (infer-state-fix ist))
         :never (mv (ity-case b :never) (infer-state-fix ist))
         :struct (mv (and (ity-case b :struct)
                          (equal a.name (ity-struct->name b)))
                     (infer-state-fix ist))
         :enum (mv (and (ity-case b :enum)
                        (equal a.name (ity-enum->name b)))
                   (infer-state-fix ist))
         :tuple (if (ity-case b :tuple)
                    (unify-list a.elements
                                (ity-tuple->elements b)
                                ist
                                (1- fuel))
                  (mv nil (infer-state-fix ist)))
         :array (if (and (ity-case b :array)
                         (equal a.length (ity-array->length b)))
                    (unify a.type (ity-array->type b) ist (1- fuel))
                  (mv nil (infer-state-fix ist)))
         :reference (if (and (ity-case b :reference)
                             (equal a.mut (ity-reference->mut b)))
                        (unify a.type (ity-reference->type b) ist (1- fuel))
                      (mv nil (infer-state-fix ist)))
         :var (mv nil (infer-state-fix ist)))))))

  (define unify-list ((as ity-listp)
                      (bs ity-listp)
                      (ist infer-statep)
                      (fuel natp))
    :returns (mv (okp booleanp) (new-ist infer-statep))
    :measure (two-nats-measure fuel (1+ (ity-list-count as)))
    (b* (((when (zp fuel)) (mv nil (infer-state-fix ist)))
         ((when (endp as)) (mv (endp bs) (infer-state-fix ist)))
         ((when (endp bs)) (mv nil (infer-state-fix ist)))
         ((mv okp ist1) (unify (car as) (car bs) ist fuel))
         ((unless okp) (mv nil (infer-state-fix ist)))
         ((mv okp ist2) (unify-list (cdr as) (cdr bs) ist1 fuel))
         ((unless okp) (mv nil (infer-state-fix ist))))
      (mv t ist2)))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual unify
    :hints (("Goal" :in-theory (enable nfix zp)))))

(define unify-types ((a ityp) (b ityp) (ist infer-statep))
  :returns (mv (okp booleanp) (new-ist infer-statep))
  :short "Unify two types of inference, with enough fuel."
  :long
  (xdoc::topstring
   (xdoc::p
    "A path of the recursion binds a variable at each step
     or goes into a smaller type,
     so its length is at most the number of variables
     times the size of the types once resolved, plus one."))
  (b* ((vars (infer-state->vars ist))
       (fuel (nfix (* (1+ (acl2-count vars))
                      (+ 1
                         (acl2-count (ity-resolve a vars))
                         (acl2-count (ity-resolve b vars)))))))
    (unify a b ist fuel)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Fallback.

(define ivar-list-fallback ((vars ivar-listp)
                            (never-fallback typep)
                            (ist infer-statep))
  :returns (mv (okp booleanp) (new-ist infer-statep))
  :short "Bind each variable without a binding to its fallback:
          @('i32') for an integer variable,
          the fallback of the never type for a diverging variable;
          fail on a general variable without a binding."
  (b* (((when (endp vars)) (mv t (infer-state-fix ist)))
       (index (ivar->index (car vars)))
       (var? (ivar-list-lookup index (infer-state->vars ist)))
       ((unless (and var? (ity-option-case (ivar->binding var?) :none)))
        (ivar-list-fallback (cdr vars) never-fallback ist))
       (kind (ivar->kind var?))
       ((when (var-kind-case kind :general)) (mv nil (infer-state-fix ist)))
       (ity (if (var-kind-case kind :int)
                (ity-integer (integer-type-i32))
              (type-to-ity never-fallback))))
    (ivar-list-fallback (cdr vars)
                        never-fallback
                        (bind-var index ity ist))))

(define infer-state-fallback ((never-fallback typep) (ist infer-statep))
  :returns (mv (okp booleanp) (new-ist infer-statep))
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
