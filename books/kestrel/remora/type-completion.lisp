; Remora Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "REMORA")

(include-book "abstract-syntax-structurals")

(include-book "std/util/definductive" :dir :system)

(local (include-book "std/lists/len" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-completion
  :parents (static-semantics)
  :short "Completion of types."
  :long
  (xdoc::topstring
   (xdoc::p
    "Remora allows atom-kinded types where array-kinded types are expected,
     by auto-lifting them to scalar (i.e. zero-ranked) array types.
     That is, the types in Remora code may be ``incomplete'' in this sense,
     but they get automatically ``completed'',
     so that they are properly structured between atom and array kinds,
     as indeed required by our formalized notion of "
    (xdoc::seetopic "type-validity" "type validity")
    ".")
   (xdoc::p
    "Here we formalize this notion of type completion,
     via inference rules that non-deterministically let
     any atom-kinded type be lifted to an array-kinded type,
     using the scalar type in our ASTs
     (whose purpose is to track this auto-lifting).
     As part of our static semantics,
     we combine type completion with type validity
     (see @(see type-completion-and-validity)):
     types in Remora code must be such that
     they can be completed in a way that satisfies type validity."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(definductive type-completion-definition
  :short "Inference rules that define type completion."
  :long
  (xdoc::topstring
   (xdoc::p
    "This has no counterpart in [thesis] [arxiv] [esop],
     which already assume that types are completed
     in the sense defined here.")
   (xdoc::p
    "We define type completion as a binary predicate
     from the original type to the completed type,
     which may be the same as the original type or not.
     We have a rule to leave the type as is,
     a rule to lift it to a scalar,
     and rules to turn completions of types that are part of larger types
     into completions of those larger types.
     Note that the @('lift') rule has a premise
     that allows types inside @('type') to be completed
     in addition to completing @('type') itself
     by wrapping it into the scalar type constructor.")
   (xdoc::p
    "We also have a companion predicate, with its own rules,
     for lists of types."))

  :preds ((type-comp type ctype)
          (types-comp types ctypes))

  :irules

  (;; allow any type to be left unchanged:

   (nolift ((typep type))
           (type-comp type type))

   ;; allow any atom type to be turned into a scalar type:

   (lift ((typep type)
          (typep ctype)
          (type-comp type ctype)
          (type-atom-kindp ctype))
         (type-comp type (type-scalar ctype)))

   ;; turn completions of types into completions of types containing them:

   (scalar ((typep type)
            (typep ctype)
            (type-comp type ctype))
           (type-comp (type-scalar type)
                      (type-scalar ctype)))

   (array ((typep type)
           (typep ctype)
           (ispacep ispace)
           (type-comp type ctype))
          (type-comp (type-array type ispace)
                     (type-array ctype ispace)))

   (bracket ((typep type)
             (typep ctype)
             (ispace-listp ispaces)
             (type-comp type ctype))
            (type-comp (type-bracket type ispaces)
                       (type-bracket ctype ispaces)))

   (fun ((typep type-in)
         (typep ctype-in)
         (typep type-out)
         (typep ctype-out)
         (type-comp type-in ctype-in)
         (type-comp type-out ctype-out))
        (type-comp (type-fun type-in type-out)
                   (type-fun ctype-in ctype-out)))

   (funn ((type-listp types-in)
          (type-listp ctypes-in)
          (typep type-out)
          (typep ctype-out)
          (types-comp types-in ctypes-in)
          (type-comp type-out ctype-out))
         (type-comp (type-funn types-in type-out)
                    (type-funn ctypes-in ctype-out)))

   (forall ((type-varp param)
            (typep type)
            (typep ctype)
            (type-comp type ctype))
           (type-comp (type-forall param type)
                      (type-forall param ctype)))

   (foralln ((type-var-listp params)
             (>= (len params) 2)
             (typep type)
             (typep ctype)
             (type-comp type ctype))
            (type-comp (type-foralln params type)
                       (type-foralln params ctype)))

   (pi ((ispace-varp param)
        (typep type)
        (typep ctype)
        (type-comp type ctype))
       (type-comp (type-pi param type)
                  (type-pi param ctype)))

   (pin ((ispace-var-listp params)
         (>= (len params) 2)
         (typep type)
         (typep ctype)
         (type-comp type ctype))
        (type-comp (type-pin params type)
                   (type-pin params ctype)))

   (sigma ((ispace-varp param)
           (typep type)
           (typep ctype)
           (type-comp type ctype))
          (type-comp (type-sigma param type)
                     (type-sigma param ctype)))

   (sigman ((ispace-var-listp params)
            (>= (len params) 2)
            (typep type)
            (typep ctype)
            (type-comp type ctype))
           (type-comp (type-sigman params type)
                      (type-sigman params ctype)))

   ;; lists of types:

   (nil ()
        (types-comp nil nil))

   (cons ((typep type)
          (typep ctype)
          (type-listp types)
          (type-listp ctypes)
          (type-comp type ctype)
          (types-comp types ctypes))
         (types-comp (cons type types)
                     (cons ctype ctypes)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-completion-holds-only-on-types
  :short "The completion of types and lists of types
          holds only on types and lists of types."

  (defthm-type-comp-proof-validp-clique-flag
    (defthmd typep-when-type-comp-proof-validp
      (implies (type-comp-proof-validp proof _type _ctype)
               (and (typep _type)
                    (typep _ctype)))
      :flag type-comp-proof-validp)
    (defthmd type-listp-when-types-comp-proof-validp
      (implies (types-comp-proof-validp proof _types _ctypes)
               (and (type-listp _types)
                    (type-listp _ctypes)))
      :flag types-comp-proof-validp)
    :hints
    (("Goal" :in-theory (enable* type-completion-definition-validp-defs))))

  (defruled typep-when-type-comp
    (implies (type-comp type ctype)
             (and (typep type)
                  (typep ctype)))
    :enable (type-comp typep-when-type-comp-proof-validp))

  (defruled type-listp-when-types-comp
    (implies (types-comp types ctypes)
             (and (type-listp types)
                  (type-listp ctypes)))
    :enable (types-comp type-listp-when-types-comp-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-list-completion-same-length
  :short "The completion of lists of types
          holds only on lists of the same length."

  (defthm-type-comp-proof-validp-clique-flag
    (defthmd same-len-when-types-comp-proof-validp
      (implies (types-comp-proof-validp proof _types _ctypes)
               (equal (len _types)
                      (len _ctypes)))
      :flag types-comp-proof-validp)
    :skip-others t
    :hints
    (("Goal" :in-theory (enable* type-completion-definition-validp-defs))))

  (defruled same-len-when-types-comp
    (implies (types-comp types ctypes)
             (equal (len types)
                    (len ctypes)))
    :enable (types-comp same-len-when-types-comp-proof-validp))

  (defruled consp-when-types-comp-proof-validp
    (implies (types-comp-proof-validp proof _types _ctypes)
             (equal (consp _ctypes)
                    (consp _types)))
    :use same-len-when-types-comp-proof-validp
    :expand ((len _types)
             (len _ctypes))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-completion-atom-kind
  :short "If a completion of a type is atom-kinded,
          the type is atom-kinded too."
  :long
  (xdoc::topstring
   (xdoc::p
    "Equivalently, a completion of an array-kinded type is array-kinded:
     completion may turn an atom-kinded type into an array-kinded one,
     via the @('lift') rule,
     but not an array-kinded type into an atom-kinded one.")
   (xdoc::p
    "The proof is by induction on proof trees.
     The induction hypothesis is needed for nullary function types,
     whose kind is the kind of their output type
     (see @(tsee type-atom-kindp))."))

  (defthm-type-comp-proof-validp-clique-flag
    (defthmd type-atom-kindp-when-type-comp-proof-validp
      (implies (and (type-comp-proof-validp proof _type _ctype)
                    (type-atom-kindp _ctype))
               (type-atom-kindp _type))
      :flag type-comp-proof-validp)
    :skip-others t
    :hints
    (("Goal"
      :in-theory (enable* type-completion-definition-validp-defs
                          consp-when-types-comp-proof-validp)
      :expand ((type-atom-kindp _type)
               (type-atom-kindp _ctype)))))

  (defruled type-atom-kindp-when-type-comp
    (implies (and (type-comp type ctype)
                  (type-atom-kindp ctype))
             (type-atom-kindp type))
    :enable (type-comp type-atom-kindp-when-type-comp-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-completion-stronger-rules
  :short "Stronger versions of some of the defining rules of type completion."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are analogous to @(see dim-validity-stronger-rules)."))

  ;; allow any atom type to be turned into a scalar type:

  (defruled type-comp-lift!
    (implies (and (type-comp type ctype)
                  (type-atom-kindp ctype))
             (type-comp type (type-scalar ctype)))
    :use type-comp-lift
    :enable typep-when-type-comp)

  ;; turn completions of types into completions of types containing them:

  (defruled type-comp-scalar!
    (implies (type-comp type ctype)
             (type-comp (type-scalar type)
                        (type-scalar ctype)))
    :use type-comp-scalar
    :enable typep-when-type-comp)

  (defruled type-comp-array!
    (implies (type-comp type ctype)
             (type-comp (type-array type ispace)
                        (type-array ctype ispace)))
    :use (:instance type-comp-array (ispace (ispace-fix ispace)))
    :enable typep-when-type-comp)

  (defruled type-comp-bracket!
    (implies (type-comp type ctype)
             (type-comp (type-bracket type ispaces)
                        (type-bracket ctype ispaces)))
    :use (:instance type-comp-bracket (ispaces (ispace-list-fix ispaces)))
    :enable typep-when-type-comp)

  (defruled type-comp-fun!
    (implies (and (type-comp type-in ctype-in)
                  (type-comp type-out ctype-out))
             (type-comp (type-fun type-in type-out)
                        (type-fun ctype-in ctype-out)))
    :use type-comp-fun
    :enable typep-when-type-comp)

  (defruled type-comp-funn!
    (implies (and (types-comp types-in ctypes-in)
                  (type-comp type-out ctype-out))
             (type-comp (type-funn types-in type-out)
                        (type-funn ctypes-in ctype-out)))
    :use type-comp-funn
    :enable (typep-when-type-comp type-listp-when-types-comp))

  (defruled type-comp-forall!
    (implies (type-comp type ctype)
             (type-comp (type-forall param type)
                        (type-forall param ctype)))
    :use (:instance type-comp-forall (param (type-var-fix param)))
    :enable typep-when-type-comp)

  (defruled type-comp-foralln!
    (implies (type-comp type ctype)
             (type-comp (type-foralln params type)
                        (type-foralln params ctype)))
    :use (:instance type-comp-foralln
                    (params (if (>= (len params) 2)
                                (type-var-list-fix params)
                              (list (type-var-fix nil)
                                    (type-var-fix nil)))))
    :enable (typep-when-type-comp type-foralln))

  (defruled type-comp-pi!
    (implies (type-comp type ctype)
             (type-comp (type-pi param type)
                        (type-pi param ctype)))
    :use (:instance type-comp-pi (param (ispace-var-fix param)))
    :enable typep-when-type-comp)

  (defruled type-comp-pin!
    (implies (type-comp type ctype)
             (type-comp (type-pin params type)
                        (type-pin params ctype)))
    :use (:instance type-comp-pin
                    (params (if (>= (len params) 2)
                                (ispace-var-list-fix params)
                              (list (ispace-var-fix nil)
                                    (ispace-var-fix nil)))))
    :enable (typep-when-type-comp type-pin))

  (defruled type-comp-sigma!
    (implies (type-comp type ctype)
             (type-comp (type-sigma param type)
                        (type-sigma param ctype)))
    :use (:instance type-comp-sigma (param (ispace-var-fix param)))
    :enable typep-when-type-comp)

  (defruled type-comp-sigman!
    (implies (type-comp type ctype)
             (type-comp (type-sigman params type)
                        (type-sigman params ctype)))
    :use (:instance type-comp-sigman
                    (params (if (>= (len params) 2)
                                (ispace-var-list-fix params)
                              (list (ispace-var-fix nil)
                                    (ispace-var-fix nil)))))
    :enable (typep-when-type-comp type-sigman))

  ;; lists of types:

  (defruled types-comp-cons!
    (implies (and (type-comp type ctype)
                  (types-comp types ctypes))
             (types-comp (cons type types)
                         (cons ctype ctypes)))
    :use types-comp-cons
    :enable (typep-when-type-comp type-listp-when-types-comp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled types-comp-of-cons
  :short "A completion of a non-empty list of types consists of
          a completion of its first type and
          a completion of its remaining types."
  (equal (types-comp (cons type types) ctypes)
         (and (consp ctypes)
              (type-comp type (car ctypes))
              (types-comp types (cdr ctypes))))
  :use ((:instance types-comp-proof-validp-when-types-comp
                   (types (cons type types)))
        (:instance types-comp-cons!
                   (ctype (car ctypes))
                   (ctypes (cdr ctypes))))
  :expand (:free (proof)
           (types-comp-proof-validp proof (cons type types) ctypes))
  :enable (types-comp-nil-validp
           types-comp-cons-validp
           type-comp-when-proof-validp
           types-comp-when-proof-validp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled types-comp-nolift
  :short "A list of types is a completion of itself."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the counterpart, for lists of types,
     of the @('nolift') rule for types."))
  (implies (type-listp types)
           (types-comp types types))
  :induct (len types)
  :enable (len
           types-comp-nil
           types-comp-of-cons
           type-comp-nolift))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule type-comp-inversion
  :short "Inversion of the rules of type completion."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a type is a completion of another type,
     the last rule used to derive that fact is
     the @('nolift') rule,
     the @('lift') rule,
     or the rule for the kind of the type that is completed,
     i.e. one of the rules from @('scalar') to @('sigman').
     With the @('lift') rule,
     the completion is a scalar type,
     whose element type is an atom-kinded completion
     of the type that is completed.
     With the other rules,
     the completion has the same kind as the type that is completed,
     its component types are completions of the corresponding component types
     (as they are, in particular, when they are the same,
     which is the case with the @('nolift') rule),
     and its other components are the same.
     Since type variables and base types have no component types,
     a completion of one of them not derived via the @('lift') rule
     is that same type.")
   (xdoc::p
    "The proof exposes the witness proof tree
     and expands its validity predicate by one step."))
  (implies (type-comp type ctype)
           (or (and (type-case ctype :scalar)
                    (type-comp type (type-scalar->elem ctype))
                    (type-atom-kindp (type-scalar->elem ctype)))
               (type-case
                type
                :var (equal ctype type)
                :base (equal ctype type)
                :scalar (and (type-case ctype :scalar)
                             (type-comp type.elem (type-scalar->elem ctype)))
                :array (and (type-case ctype :array)
                            (type-comp type.elem (type-array->elem ctype))
                            (equal (type-array->ispace ctype) type.ispace))
                :bracket (and (type-case ctype :bracket)
                              (type-comp type.elem (type-bracket->elem ctype))
                              (equal (type-bracket->ispaces ctype)
                                     type.ispaces))
                :fun (and (type-case ctype :fun)
                          (type-comp type.in (type-fun->in ctype))
                          (type-comp type.out (type-fun->out ctype)))
                :funn (and (type-case ctype :funn)
                           (types-comp type.in (type-funn->in ctype))
                           (type-comp type.out (type-funn->out ctype)))
                :forall (and (type-case ctype :forall)
                             (equal (type-forall->param ctype) type.param)
                             (type-comp type.body (type-forall->body ctype)))
                :foralln (and (type-case ctype :foralln)
                              (equal (type-foralln->params ctype) type.params)
                              (type-comp type.body
                                         (type-foralln->body ctype)))
                :pi (and (type-case ctype :pi)
                         (equal (type-pi->param ctype) type.param)
                         (type-comp type.body (type-pi->body ctype)))
                :pin (and (type-case ctype :pin)
                          (equal (type-pin->params ctype) type.params)
                          (type-comp type.body (type-pin->body ctype)))
                :sigma (and (type-case ctype :sigma)
                            (equal (type-sigma->param ctype) type.param)
                            (type-comp type.body (type-sigma->body ctype)))
                :sigman (and (type-case ctype :sigman)
                             (equal (type-sigman->params ctype) type.params)
                             (type-comp type.body
                                        (type-sigman->body ctype))))))
  :rule-classes nil
  :use type-comp-proof-validp-when-type-comp
  :expand (:free (proof) (type-comp-proof-validp proof type ctype))
  :enable (type-completion-definition-validp-defs
           type-comp-when-proof-validp
           types-comp-when-proof-validp
           type-comp-nolift
           types-comp-nolift)
  :disable (type-comp-proof-validp types-comp-proof-validp))
