; Remora Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "REMORA")

(include-book "ispace-validator-correctness")
(include-book "type-completion-and-validity")
(include-book "type-validator")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-validator-correctness
  :parents (validator-correctness)
  :short "Correctness of the type validator
          with respect to type completion and validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "We prove that the "
    (xdoc::seetopic "type-validator" "type validator")
    " is sound and complete with respect to
     the specification in @(see type-completion-and-validity):
     the validator succeeds exactly on
     the types that can be completed to valid ones,
     and on the lists of such types.
     When the validator succeeds,
     the type or list of types that it returns
     is one such valid completion.")
   (xdoc::p
    "The specification uses ispace contexts and type contexts,
     while the validator uses
     ispace static environments and type static environments.
     Ispace contexts and ispace static environments
     correspond as described in @(see ispace-validator-correctness).
     Type contexts and type static environments
     correspond in the same way.
     Type contexts are sets of type variables,
     while type static environments are
     maps from type variables to optional types,
     where a present type is the definition of the variable
     from a @('let') binding.
     The validator only checks whether a variable is in the map,
     i.e. it treats defined variables like all the other variables in scope.
     For the same reasons explained in @(see ispace-validator-correctness),
     for now we restrict the correspondence
     between type contexts and type static environments
     to the environments without definitions,
     which are isomorphic to the contexts:
     we define the mappings in the two directions,
     and we prove that they are inverses of each other.")
   (xdoc::p
    "As in @(see ispace-validator-correctness),
     we state soundness and completeness in two forms:
     over contexts,
     running the validator on
     the environments that correspond to the contexts;
     and over static environments,
     applying the specification to
     the contexts that correspond to the environments.
     Both soundness and completeness are proved over environments,
     by induction on the validator,
     and their forms over contexts follow by instantiation.
     Soundness over environments holds for all environments,
     because the validator ignores the definitions.
     Completeness over environments needs
     the ispace environment to have no definitions,
     because it relies on the completeness of the ispace validator
     over environments, which has that restriction;
     it needs no restriction on the type environment.
     We also combine soundness and completeness into equivalences,
     in both forms,
     where the one over environments has the same restriction
     as completeness.")
   (xdoc::p
    "We plan to generalize this correspondence
     to environments with definitions,
     along with the one in @(see ispace-validator-correctness)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define type-var-type-option-map-no-defs-p ((map type-var-type-option-mapp))
  :returns (yes/no booleanp)
  :short "Check if a map from type variables to optional types
          has no definitions, i.e. all its optional types are absent."
  (b* (((when (omap::emptyp (type-var-type-option-map-fix map))) t)
       ((mv & type?) (omap::head map)))
    (and (type-option-case type? :none)
         (type-var-type-option-map-no-defs-p (omap::tail map))))

  ///

  (defrule type-var-type-option-map-no-defs-p-of-update
    (implies (and (type-varp var)
                  (type-var-type-option-mapp map)
                  (type-var-type-option-map-no-defs-p map))
             (type-var-type-option-map-no-defs-p
              (omap::update var nil map)))
    :induct (type-var-type-option-map-no-defs-p map)
    :expand ((type-var-type-option-map-no-defs-p
              (omap::update var nil map)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define type-senv-no-defs-p ((tenv type-senvp))
  :returns (yes/no booleanp)
  :short "Check if a type static environment has no definitions."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case when no variable in the environment
     is associated to a type."))
  (type-var-type-option-map-no-defs-p (type-senv->types tenv)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define type-ctx-from-senv ((tenv type-senvp))
  :guard (type-senv-no-defs-p tenv)
  :returns (tvars type-var-setp)
  :short "Type context that corresponds to a type static environment."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is analogous to @(tsee ispace-ctx-from-senv)."))
  (omap::keys (type-senv->types tenv))
  :prepwork
  ((local
    (in-theory
     (enable type-var-setp-of-keys-when-type-var-type-option-mapp))))

  ///

  (defruled assoc-to-in-of-type-ctx-from-senv
    (iff (omap::assoc var (type-senv->types tenv))
         (set::in var (type-ctx-from-senv tenv)))
    :enable omap::assoc-to-in-of-keys)

  (defrule type-ctx-from-senv-of-type-senv-add-var
    (equal (type-ctx-from-senv (type-senv-add-var var tenv))
           (set::insert (type-var-fix var) (type-ctx-from-senv tenv)))
    :enable type-senv-add-var)

  (defrule type-ctx-from-senv-of-type-senv-add-vars
    (equal (type-ctx-from-senv (type-senv-add-vars vars tenv))
           (set::union (set::mergesort (type-var-list-fix vars))
                       (type-ctx-from-senv tenv)))
    :induct t
    :enable (type-senv-add-vars
             type-senv-add-var
             type-var-list-fix
             set::mergesort)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define type-senv-from-ctx ((tvars type-var-setp))
  :returns (tenv type-senvp)
  :short "Type static environment that corresponds to a type context."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is analogous to @(tsee ispace-senv-from-ctx),
     including the theorems that it is
     the inverse of @(tsee type-ctx-from-senv)."))
  (b* (((when (set::emptyp (type-var-set-fix tvars))) (init-type-senv)))
    (type-senv-add-var (set::head tvars)
                       (type-senv-from-ctx (set::tail tvars))))
  :prepwork ((local (in-theory (enable emptyp-of-type-var-set-fix))))
  :verify-guards :after-returns

  ///

  (defrule type-senv-no-defs-p-of-type-senv-from-ctx
    (type-senv-no-defs-p (type-senv-from-ctx tvars))
    :induct t
    :enable (type-senv-no-defs-p
             type-senv-add-var))

  (defrule type-ctx-from-senv-of-type-senv-from-ctx
    (equal (type-ctx-from-senv (type-senv-from-ctx tvars))
           (type-var-set-fix tvars))
    :induct t
    :enable (type-ctx-from-senv
             type-senv-add-var
             type-var-set-fix
             set::emptyp))

  (defruled type-senv-from-ctx-of-insert
    (implies (and (type-var-setp tvars)
                  (type-varp var))
             (equal (type-senv-from-ctx (set::insert var tvars))
                    (type-senv-add-var var (type-senv-from-ctx tvars))))
    :induct (type-senv-from-ctx tvars)
    :expand ((type-senv-from-ctx (set::insert var tvars)))
    :enable (type-senv-add-var
             set::head-insert
             set::tail-insert))

  (defruled type-senv-from-ctx-of-keys
    (implies (and (type-var-type-option-mapp map)
                  (type-var-type-option-map-no-defs-p map))
             (equal (type-senv-from-ctx (omap::keys map))
                    (type-senv map)))
    :induct (type-var-type-option-map-no-defs-p map)
    :enable (type-var-type-option-map-no-defs-p
             type-senv-from-ctx-of-insert
             type-senv-add-var
             omap::keys
             type-var-setp-of-keys-when-type-var-type-option-mapp))

  (defrule type-senv-from-ctx-of-type-ctx-from-senv
    (implies (type-senv-no-defs-p tenv)
             (equal (type-senv-from-ctx (type-ctx-from-senv tenv))
                    (type-senv-fix tenv)))
    :enable (type-senv-no-defs-p
             type-ctx-from-senv
             type-senv-from-ctx-of-keys)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-lift-if-atom-preserves-completion-and-validity
  :short "Lifting the types that are atom-kinded
          preserves completion and validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a type is a completion of another type,
     so is the result of applying @(tsee type-lift-if-atom) to it:
     when that function lifts the type, the @('lift') rule applies.
     If a type is valid,
     so is the result of applying @(tsee type-lift-if-atom) to it:
     when that function lifts the type, the @('scalar') rule applies.
     The same holds for lists of types and @(tsee type-list-lift-if-atom)."))

  ;; completion:

  (defruled type-comp-of-type-lift-if-atom
    (implies (type-comp type ctype)
             (type-comp type (type-lift-if-atom ctype)))
    :enable (type-lift-if-atom
             type-comp-lift!
             typep-when-type-comp))

  (local
   (defthm-type-comp-proof-validp-clique-flag
     (defthmd types-comp-of-type-list-lift-if-atom-when-proof-validp
       (implies (types-comp-proof-validp proof _types _ctypes)
                (types-comp _types (type-list-lift-if-atom _ctypes)))
       :flag types-comp-proof-validp)
     :skip-others t
     :hints
     (("Goal"
       :in-theory (enable* type-completion-definition-validp-defs
                           types-comp-nil
                           types-comp-cons!
                           type-comp-when-proof-validp
                           type-comp-of-type-lift-if-atom)))))

  (defruled types-comp-of-type-list-lift-if-atom
    (implies (types-comp types ctypes)
             (types-comp types (type-list-lift-if-atom ctypes)))
    :enable (types-comp
             types-comp-of-type-list-lift-if-atom-when-proof-validp))

  ;; validity:

  (defruled type-ok-of-type-lift-if-atom
    (implies (type-ok ivars tvars type)
             (type-ok ivars tvars (type-lift-if-atom type)))
    :enable (type-lift-if-atom
             type-ok-scalar!
             typep-when-type-ok))

  (defruled types-ok-of-type-list-lift-if-atom
    (implies (types-ok ivars tvars types)
             (types-ok ivars tvars (type-list-lift-if-atom types)))
    :induct t
    :enable (type-list-lift-if-atom
             types-ok-nil
             types-ok-of-cons
             type-ok-of-type-lift-if-atom
             ispace-var-setp-and-type-var-setp-when-types-ok)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-validator-sound
  :short "Soundness of the type validator."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the validator succeeds on a type,
     the type that it returns is a completion of that type,
     and it is valid according to the inference rules;
     therefore, the type can be completed to a valid one.
     The same holds for lists of types.
     Completion does not involve contexts;
     we state the facts that involve contexts in the two forms described in
     @(see type-validator-correctness).")
   (xdoc::p
    "The theorems about completion,
     and the theorems about validity over environments,
     are proved by induction on the validator.
     The latter hold for all environments,
     not just for the ones without definitions,
     for the same reason as in @(see ispace-validator-sound).
     The hypotheses that the ASTs have the right types are needed
     only where the ASTs are arguments of the predicates,
     which do not fix their arguments, while the validator does;
     thus, they are not needed for the validity of the returned ASTs.")
   (xdoc::p
    "Each case of the induction knows the type only by its kind,
     while the (stronger versions of the) defining rules,
     which close the cases,
     apply to types built with the constructors.
     In the theorems about validity,
     the type returned by the validator
     is built with the constructor for that kind,
     except for type variables and base types,
     for which it is the type itself, fixed.
     In the theorems about completion,
     the type that is completed
     is known only by its kind in every case,
     so we first prove a version of these theorems on the fixed type.
     In both situations,
     the fixing theorems by kind
     turn the fixed type into the constructor form;
     the reverse theorems,
     which turn the constructor form back into the fixed type,
     must be disabled to avoid loops.")
   (xdoc::p
    "The lifting performed by the validator is handled via
     @(see type-lift-if-atom-preserves-completion-and-validity);
     the lifted types are array-kinded, as the rules require.
     The rules also require
     the element type of a scalar, array, or bracket type
     to be atom-kinded,
     which the validator checks on the element type before validating it:
     the two are equivalent,
     because the validator preserves the kind of the type.")
   (xdoc::p
    "The theorems over contexts are instances of the ones over environments,
     with the environments that correspond to the contexts."))

  ;; completion:

  (local
   (defthm-check-types-flag
     (defthmd type-comp-of-type-fix-when-check-type
       (implies (not (reserrp (check-type type ienv tenv)))
                (type-comp (type-fix type) (check-type type ienv tenv)))
       :flag check-type)
     (defthmd types-comp-of-type-list-fix-when-check-type-list
       (implies (not (reserrp (check-type-list types ienv tenv)))
                (types-comp (type-list-fix types)
                            (check-type-list types ienv tenv)))
       :flag check-type-list)
     :hints
     (("Goal"
       :expand ((check-type type ienv tenv)
                (check-type-list types ienv tenv)
                (type-list-fix types))
       :in-theory (e/d (type-fix-when-var
                        type-fix-when-base
                        type-fix-when-scalar
                        type-fix-when-array
                        type-fix-when-bracket
                        type-fix-when-fun
                        type-fix-when-funn
                        type-fix-when-forall
                        type-fix-when-foralln
                        type-fix-when-pi
                        type-fix-when-pin
                        type-fix-when-sigma
                        type-fix-when-sigman
                        type-comp-nolift
                        type-comp-scalar!
                        type-comp-array!
                        type-comp-bracket!
                        type-comp-fun!
                        type-comp-funn!
                        type-comp-forall!
                        type-comp-foralln!
                        type-comp-pi!
                        type-comp-pin!
                        type-comp-sigma!
                        type-comp-sigman!
                        types-comp-nil
                        types-comp-cons!
                        type-comp-of-type-lift-if-atom
                        types-comp-of-type-list-lift-if-atom)
                       (type-var-of-fields
                        type-base-of-fields
                        type-scalar-of-fields
                        type-array-of-fields
                        type-bracket-of-fields
                        type-fun-of-fields
                        type-funn-of-fields
                        type-forall-of-fields
                        type-foralln-of-fields
                        type-pi-of-fields
                        type-pin-of-fields
                        type-sigma-of-fields
                        type-sigman-of-fields))))))

  (defruled type-comp-when-check-type
    (implies (and (typep type)
                  (not (reserrp (check-type type ienv tenv))))
             (type-comp type (check-type type ienv tenv)))
    :use type-comp-of-type-fix-when-check-type)

  (defruled types-comp-when-check-type-list
    (implies (and (type-listp types)
                  (not (reserrp (check-type-list types ienv tenv))))
             (types-comp types (check-type-list types ienv tenv)))
    :use types-comp-of-type-list-fix-when-check-type-list)

  ;; validity:

  (defthm-check-types-flag
    (defthmd type-ok-of-ctx-from-senv-when-check-type
      (implies (not (reserrp (check-type type ienv tenv)))
               (type-ok (ispace-ctx-from-senv ienv)
                        (type-ctx-from-senv tenv)
                        (check-type type ienv tenv)))
      :flag check-type)
    (defthmd types-ok-of-ctx-from-senv-when-check-type-list
      (implies (not (reserrp (check-type-list types ienv tenv)))
               (types-ok (ispace-ctx-from-senv ienv)
                         (type-ctx-from-senv tenv)
                         (check-type-list types ienv tenv)))
      :flag check-type-list)
    :hints
    (("Goal"
      :expand ((check-type type ienv tenv)
               (check-type-list types ienv tenv))
      :in-theory
      (e/d (type-fix-when-var
            type-fix-when-base
            type-ok-var!
            type-ok-base!
            type-ok-scalar!
            type-ok-array!
            type-ok-bracket!
            type-ok-fun!
            type-ok-fun0!
            type-ok-fun1m!
            type-ok-forall!
            type-ok-foralln!
            type-ok-pi!
            type-ok-pin!
            type-ok-sigma!
            type-ok-sigman!
            types-ok-nil
            types-ok-cons!
            type-ok-of-type-lift-if-atom
            types-ok-of-type-list-lift-if-atom
            assoc-to-in-of-type-ctx-from-senv
            ispace-ok-of-ispace-ctx-from-senv-when-check-ispace
            ispaces-ok-of-ispace-ctx-from-senv-when-check-ispace-list)
           (type-var-of-fields
            type-base-of-fields)))))

  (defruled type-ok-when-check-type-of-senv-from-ctx
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (not (reserrp (check-type type
                                            (ispace-senv-from-ctx ivars)
                                            (type-senv-from-ctx tvars)))))
             (type-ok ivars
                      tvars
                      (check-type type
                                  (ispace-senv-from-ctx ivars)
                                  (type-senv-from-ctx tvars))))
    :use (:instance type-ok-of-ctx-from-senv-when-check-type
                    (ienv (ispace-senv-from-ctx ivars))
                    (tenv (type-senv-from-ctx tvars))))

  (defruled types-ok-when-check-type-list-of-senv-from-ctx
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (not (reserrp (check-type-list types
                                                 (ispace-senv-from-ctx ivars)
                                                 (type-senv-from-ctx tvars)))))
             (types-ok ivars
                       tvars
                       (check-type-list types
                                        (ispace-senv-from-ctx ivars)
                                        (type-senv-from-ctx tvars))))
    :use (:instance types-ok-of-ctx-from-senv-when-check-type-list
                    (ienv (ispace-senv-from-ctx ivars))
                    (tenv (type-senv-from-ctx tvars))))

  ;; completion and validity:

  (defruled type-compok-of-ctx-from-senv-when-check-type
    (implies (and (typep type)
                  (not (reserrp (check-type type ienv tenv))))
             (type-compok (ispace-ctx-from-senv ienv)
                          (type-ctx-from-senv tenv)
                          type))
    :use (:instance type-compok-suff
                    (ivars (ispace-ctx-from-senv ienv))
                    (tvars (type-ctx-from-senv tenv))
                    (ctype (check-type type ienv tenv)))
    :enable (type-comp-when-check-type
             type-ok-of-ctx-from-senv-when-check-type))

  (defruled types-compok-of-ctx-from-senv-when-check-type-list
    (implies (and (type-listp types)
                  (not (reserrp (check-type-list types ienv tenv))))
             (types-compok (ispace-ctx-from-senv ienv)
                           (type-ctx-from-senv tenv)
                           types))
    :use (:instance types-compok-when-types-comp-and-types-ok
                    (ivars (ispace-ctx-from-senv ienv))
                    (tvars (type-ctx-from-senv tenv))
                    (ctypes (check-type-list types ienv tenv)))
    :enable (types-comp-when-check-type-list
             types-ok-of-ctx-from-senv-when-check-type-list))

  (defruled type-compok-when-check-type-of-senv-from-ctx
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (typep type)
                  (not (reserrp (check-type type
                                            (ispace-senv-from-ctx ivars)
                                            (type-senv-from-ctx tvars)))))
             (type-compok ivars tvars type))
    :use (:instance type-compok-of-ctx-from-senv-when-check-type
                    (ienv (ispace-senv-from-ctx ivars))
                    (tenv (type-senv-from-ctx tvars))))

  (defruled types-compok-when-check-type-list-of-senv-from-ctx
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (type-listp types)
                  (not (reserrp (check-type-list types
                                                 (ispace-senv-from-ctx ivars)
                                                 (type-senv-from-ctx tvars)))))
             (types-compok ivars tvars types))
    :use (:instance types-compok-of-ctx-from-senv-when-check-type-list
                    (ienv (ispace-senv-from-ctx ivars))
                    (tenv (type-senv-from-ctx tvars)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-validator-complete
  :short "Completeness of the type validator."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a type can be completed to a valid one,
     the validator succeeds on it.
     The same holds for lists of types.
     We state this in the two forms described in
     @(see type-validator-correctness).")
   (xdoc::p
    "Unlike in @(see ispace-validator-complete),
     the main theorems are the ones over environments,
     and they are proved by induction on the validator,
     not on proof trees:
     the specification involves two proof trees,
     one for completion and one for validity,
     which do not have the same structure,
     because of the @('lift') rule.
     Their relation to the recursive structure of the validator
     is captured by @(tsee type-compok-inversion),
     which each case of the induction uses
     to obtain the facts that the validator checks,
     as well as the fact that the component types
     can be completed to valid ones,
     which the induction hypotheses need;
     the extended contexts in that theorem are the ones that correspond to
     the environments extended by the validator.")
   (xdoc::p
    "The theorems over environments need
     the ispace environment to have no definitions,
     because they rely on the completeness of the ispace validator
     over environments (see @(see ispace-validator-complete)),
     which has that hypothesis;
     the extension of the ispace environment by the validator
     preserves that property.
     They need no hypothesis on the type environment,
     because the validator ignores the definitions in it.
     They also need no hypotheses on the ASTs,
     because the specification holds only on types
     and on lists whose elements are types.")
   (xdoc::p
    "The theorems over contexts are instances of the ones over environments,
     with the environments that correspond to the contexts."))

  (defthm-check-types-flag
    (defthmd check-type-when-type-compok-of-ctx-from-senv
      (implies (and (ispace-senv-no-defs-p ienv)
                    (type-compok (ispace-ctx-from-senv ienv)
                                 (type-ctx-from-senv tenv)
                                 type))
               (not (reserrp (check-type type ienv tenv))))
      :flag check-type)
    (defthmd check-type-list-when-types-compok-of-ctx-from-senv
      (implies (and (ispace-senv-no-defs-p ienv)
                    (types-compok (ispace-ctx-from-senv ienv)
                                  (type-ctx-from-senv tenv)
                                  types))
               (not (reserrp (check-type-list types ienv tenv))))
      :flag check-type-list)
    :hints
    (("Goal"
      :expand ((check-type type ienv tenv)
               (check-type-list types ienv tenv))
      :in-theory
      (enable types-compok
              assoc-to-in-of-type-ctx-from-senv
              check-ispace-when-ispace-ok-of-ispace-ctx-from-senv
              check-ispace-list-when-ispaces-ok-of-ispace-ctx-from-senv
              not-reserrp-when-typep
              not-reserrp-when-type-listp
              typep-when-result-not-error
              type-listp-when-result-not-error))
     (and stable-under-simplificationp
          '(:use (:instance type-compok-inversion
                            (ivars (ispace-ctx-from-senv ienv))
                            (tvars (type-ctx-from-senv tenv)))))))

  (defruled check-type-of-senv-from-ctx-when-type-compok
    (implies (type-compok ivars tvars type)
             (not (reserrp (check-type type
                                       (ispace-senv-from-ctx ivars)
                                       (type-senv-from-ctx tvars)))))
    :use (:instance check-type-when-type-compok-of-ctx-from-senv
                    (ienv (ispace-senv-from-ctx ivars))
                    (tenv (type-senv-from-ctx tvars)))
    :enable ispace-var-setp-and-type-var-setp-when-type-compok)

  (defruled check-type-list-of-senv-from-ctx-when-types-compok
    (implies (types-compok ivars tvars types)
             (not (reserrp (check-type-list types
                                            (ispace-senv-from-ctx ivars)
                                            (type-senv-from-ctx tvars)))))
    :use (:instance check-type-list-when-types-compok-of-ctx-from-senv
                    (ienv (ispace-senv-from-ctx ivars))
                    (tenv (type-senv-from-ctx tvars)))
    :expand (types-compok ivars tvars types)
    :enable ispace-var-setp-and-type-var-setp-when-type-compok))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-validator-correct
  :short "Equivalence of the type validator and
          the combination of type completion and validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "These combine
     @(see type-validator-sound) and
     @(see type-validator-complete),
     in the two forms described in @(see type-validator-correctness):
     the validator fails exactly on
     the types that cannot be completed to valid ones,
     and on the lists of types
     that include some type that cannot be completed to a valid one.
     The equalities hold because
     both the failure of the validator and the specification predicates
     are boolean-valued."))

  (defruled check-type-of-senv-from-ctx-to-type-compok
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (typep type))
             (equal (reserrp (check-type type
                                         (ispace-senv-from-ctx ivars)
                                         (type-senv-from-ctx tvars)))
                    (not (type-compok ivars tvars type))))
    :use (type-compok-when-check-type-of-senv-from-ctx
          check-type-of-senv-from-ctx-when-type-compok))

  (defruled check-type-list-of-senv-from-ctx-to-types-compok
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (type-listp types))
             (equal (reserrp (check-type-list types
                                              (ispace-senv-from-ctx ivars)
                                              (type-senv-from-ctx tvars)))
                    (not (types-compok ivars tvars types))))
    :use (types-compok-when-check-type-list-of-senv-from-ctx
          check-type-list-of-senv-from-ctx-when-types-compok))

  (defruled check-type-to-type-compok-of-ctx-from-senv
    (implies (and (ispace-senv-no-defs-p ienv)
                  (typep type))
             (equal (reserrp (check-type type ienv tenv))
                    (not (type-compok (ispace-ctx-from-senv ienv)
                                      (type-ctx-from-senv tenv)
                                      type))))
    :use (type-compok-of-ctx-from-senv-when-check-type
          check-type-when-type-compok-of-ctx-from-senv))

  (defruled check-type-list-to-types-compok-of-ctx-from-senv
    (implies (and (ispace-senv-no-defs-p ienv)
                  (type-listp types))
             (equal (reserrp (check-type-list types ienv tenv))
                    (not (types-compok (ispace-ctx-from-senv ienv)
                                       (type-ctx-from-senv tenv)
                                       types))))
    :use (types-compok-of-ctx-from-senv-when-check-type-list
          check-type-list-when-types-compok-of-ctx-from-senv)))
