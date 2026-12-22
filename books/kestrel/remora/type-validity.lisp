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
(include-book "ispace-validity")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-validity
  :parents (static-semantics)
  :short "Validity of types."
  :long
  (xdoc::topstring
   (xdoc::p
    "We formalize the validity of types via inference rules
     corresponding to the kinding rules in [thesis] [arxiv],
     which prove judgements of the form
     @($\\Theta; \\Delta \\vdash \\tau :: k$),
     where
     @($\\Theta$) is a sort environment that assigns sorts to variables,
     @($\\Delta$) is a kind environment that assigns kinds to variables,
     @($\\tau$) is a type, and
     @($k$) is a kind (`atom' or `array').
     ([esop] actually omits the kind in the judgement,
     but it is an earlier formulation than [thesis] [arxiv].)")
   (xdoc::p
    "Since our ASTs include kind information as part of the syntax,
     our inference rules prove judgements (i.e. define predicates)
     that omit explicit kind information,
     i.e. just include @($\\Theta$), @($\\Delta$), and @($\\tau$),
     but not @($k$):
     they say that the type satisfies all the static validity conditions
     in the sort and kind environments;
     but we call our counterparts of those environments
     `ispace context' (see @(see ispace-validity))
     and `type context',
     to emphasize that they provide information about ispace and type variables,
     and to distinguish them from the aforementioned environments.
     In some literature, `type context' may refer to
     an association of types to variables,
     but we call these `expression contexts'
     (see @(see expression-validity)).")
   (xdoc::p
    "We model ispace contexts as in @(see ispace-validity),
     and we similarly model type contexts as sets of type variables,
     which carry their own kinds
     similarly to ispace variables carrying their own sorts."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(definductive type-validity-definition
  :short "Inference rules that define type validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "Besides the predicate for individual types,
     we define one for lists of types,
     via the two rules @('nil') and @('cons');
     this corresponds to the use of @($\\cdots$) in [thesis] [arxiv] [esop].")
   (xdoc::p
    "The rules follow [thesis] [arxiv] [esop],
     with the necessary adaptations to the richer forms for our ASTs.
     Where those rules require types of atom or array kinds,
     we use @(tsee type-atom-kindp) and @(tsee type-array-kindp)
     on the types to check that.
     Although the ASTs allow atom-kinded types
     where array-kinded types are expected,
     by lifting atom types to scalar (i.e. zero-ranked) array types,
     our type validity rules are stricter,
     requiring the lifting to be explicit:
     the explicit lifting is specified as "
    (xdoc::seetopic "type-completion" "type completion")
    ".")
   (xdoc::p
    "Since nullary function types stand for their output types,
     we have a rule @('fun0') for nullary function types,
     separate from the rule @('fun1m') with one or more input types."))

  :preds ((type-ok ivars tvars type)
          (types-ok ivars tvars types))

  :irules

  (;; type variables:

   (var ((ispace-var-setp ivars)
         (type-var-setp tvars)
         (type-varp tvar)
         (set::in tvar tvars))
        (type-ok ivars tvars (type-var tvar)))

   ;; base types:

   (base ((ispace-var-setp ivars)
          (type-var-setp tvars)
          (base-typep btype))
         (type-ok ivars tvars (type-base btype)))

   ;; scalar, array, and bracket types:

   (scalar ((ispace-var-setp ivars)
            (type-var-setp tvars)
            (typep type)
            (type-ok ivars tvars type)
            (type-atom-kindp type))
           (type-ok ivars tvars (type-scalar type)))

   (array ((ispace-var-setp ivars)
           (type-var-setp tvars)
           (typep type)
           (ispacep ispace)
           (type-ok ivars tvars type)
           (type-atom-kindp type)
           (ispace-ok ivars ispace))
          (type-ok ivars tvars (type-array type ispace)))

   (bracket ((ispace-var-setp ivars)
             (type-var-setp tvars)
             (typep type)
             (ispace-listp ispaces)
             (type-ok ivars tvars type)
             (type-atom-kindp type)
             (ispaces-ok ivars ispaces))
            (type-ok ivars tvars (type-bracket type ispaces)))

   ;; function types:

   (fun ((ispace-var-setp ivars)
         (type-var-setp tvars)
         (typep type-in)
         (typep type-out)
         (type-ok ivars tvars type-in)
         (type-ok ivars tvars type-out)
         (type-array-kindp type-in)
         (type-array-kindp type-out))
        (type-ok ivars tvars (type-fun type-in type-out)))

   (fun0 ((ispace-var-setp ivars)
          (type-var-setp tvars)
          (typep type)
          (type-ok ivars tvars type))
         (type-ok ivars tvars (type-funn nil type)))

   (fun1m ((ispace-var-setp ivars)
           (type-var-setp tvars)
           (type-listp types-in)
           (consp types-in)
           (typep type-out)
           (types-ok ivars tvars types-in)
           (type-ok ivars tvars type-out)
           (type-list-array-kindp types-in)
           (type-array-kindp type-out))
          (type-ok ivars tvars (type-funn types-in type-out)))

   ;; universal types:

   (forall ((ispace-var-setp ivars)
            (type-var-setp tvars)
            (type-varp param)
            (typep type)
            (type-ok ivars (set::insert param tvars) type)
            (type-array-kindp type))
           (type-ok ivars tvars (type-forall param type)))

   (foralln ((ispace-var-setp ivars)
             (type-var-setp tvars)
             (type-var-listp params)
             (>= (len params) 2)
             (typep type)
             (type-ok ivars (set::union (set::mergesort params) tvars) type)
             (type-array-kindp type))
            (type-ok ivars tvars (type-foralln params type)))

   ;; product types:

   (pi ((ispace-var-setp ivars)
        (type-var-setp tvars)
        (ispace-varp param)
        (typep type)
        (type-ok (set::insert param ivars) tvars type)
        (type-array-kindp type))
       (type-ok ivars tvars (type-pi param type)))

   (pin ((ispace-var-setp ivars)
         (type-var-setp tvars)
         (ispace-var-listp params)
         (>= (len params) 2)
         (typep type)
         (type-ok (set::union (set::mergesort params) ivars) tvars type)
         (type-array-kindp type))
        (type-ok ivars tvars (type-pin params type)))

   ;; sum types:

   (sigma ((ispace-var-setp ivars)
           (type-var-setp tvars)
           (ispace-varp param)
           (typep type)
           (type-ok (set::insert param ivars) tvars type)
           (type-array-kindp type))
          (type-ok ivars tvars (type-sigma param type)))

   (sigman ((ispace-var-setp ivars)
            (type-var-setp tvars)
            (ispace-var-listp params)
            (>= (len params) 2)
            (typep type)
            (type-ok (set::union (set::mergesort params) ivars) tvars type)
            (type-array-kindp type))
           (type-ok ivars tvars (type-sigman params type)))

   ;; lists of types:

   (nil ((ispace-var-setp ivars)
         (type-var-setp tvars))
        (types-ok ivars tvars nil))

   (cons ((ispace-var-setp ivars)
          (type-var-setp tvars)
          (typep type)
          (type-listp types)
          (type-ok ivars tvars type)
          (types-ok ivars tvars types))
         (types-ok ivars tvars (cons type types))))

  :guard-hints
  (("Goal" :in-theory (enable* type-validity-definition-validp-defs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-validity-holds-only-on-types
  :short "The validity of types and lists of types
          holds only on types and lists of types."

  (defthm-type-ok-proof-validp-clique-flag
    (defthmd typep-when-type-ok-proof-validp
      (implies (type-ok-proof-validp proof _ivars _tvars _type)
               (typep _type))
      :flag type-ok-proof-validp)
    (defthmd type-listp-when-types-ok-proof-validp
      (implies (types-ok-proof-validp proof
                                      _ivars
                                      _tvars
                                      _types)
               (type-listp _types))
      :flag types-ok-proof-validp)
    :hints
    (("Goal" :in-theory (enable* type-validity-definition-validp-defs))))

  (defruled typep-when-type-ok
    (implies (type-ok ivars tvars type)
             (typep type))
    :enable (type-ok typep-when-type-ok-proof-validp))

  (defruled type-listp-when-types-ok
    (implies (types-ok ivars tvars types)
             (type-listp types))
    :enable (types-ok type-listp-when-types-ok-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-validity-holds-only-on-contexts
  :short "The validity of types and lists of types
          holds only on ispace and type contexts,
          i.e. sets of ispace variables and sets of type variables."

  (defthm-type-ok-proof-validp-clique-flag
    (defthmd ispace-var-setp-and-type-var-setp-when-type-ok-proof-validp
      (implies (type-ok-proof-validp proof _ivars _tvars _type)
               (and (ispace-var-setp _ivars)
                    (type-var-setp _tvars)))
      :flag type-ok-proof-validp)
    (defthmd ispace-var-setp-and-type-var-setp-when-types-ok-proof-validp
      (implies (types-ok-proof-validp proof
                                      _ivars
                                      _tvars
                                      _types)
               (and (ispace-var-setp _ivars)
                    (type-var-setp _tvars)))
      :flag types-ok-proof-validp)
    :hints
    (("Goal" :in-theory (enable* type-validity-definition-validp-defs))))

  (defruled ispace-var-setp-and-type-var-setp-when-type-ok
    (implies (type-ok ivars tvars type)
             (and (ispace-var-setp ivars)
                  (type-var-setp tvars)))
    :enable (type-ok
             ispace-var-setp-and-type-var-setp-when-type-ok-proof-validp))

  (defruled ispace-var-setp-and-type-var-setp-when-types-ok
    (implies (types-ok ivars tvars types)
             (and (ispace-var-setp ivars)
                  (type-var-setp tvars)))
    :enable (types-ok
             ispace-var-setp-and-type-var-setp-when-types-ok-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection type-validity-stronger-rules
  :short "Stronger versions of some of the defining rules of type validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are analogous to @(see dim-validity-stronger-rules)."))

  ;; type variables:

  (defruled type-ok-var!
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars)
                  (set::in tvar tvars))
             (type-ok ivars tvars (type-var tvar)))
    :use type-ok-var)

  ;; base types:

  (defruled type-ok-base!
    (implies (and (ispace-var-setp ivars)
                  (type-var-setp tvars))
             (type-ok ivars tvars (type-base btype)))
    :use (:instance type-ok-base (btype (base-type-fix btype))))

  ;; scalar, array, and bracket types:

  (defruled type-ok-scalar!
    (implies (and (type-ok ivars tvars type)
                  (type-atom-kindp type))
             (type-ok ivars tvars (type-scalar type)))
    :use type-ok-scalar
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             typep-when-type-ok))

  (defruled type-ok-array!
    (implies (and (type-ok ivars tvars type)
                  (type-atom-kindp type)
                  (ispace-ok ivars ispace))
             (type-ok ivars tvars (type-array type ispace)))
    :use type-ok-array
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             typep-when-type-ok
             ispacep-when-ispace-ok))

  (defruled type-ok-bracket!
    (implies (and (type-ok ivars tvars type)
                  (type-atom-kindp type)
                  (ispaces-ok ivars ispaces))
             (type-ok ivars tvars (type-bracket type ispaces)))
    :use type-ok-bracket
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             typep-when-type-ok
             ispace-listp-when-ispaces-ok))

  ;; function types:

  (defruled type-ok-fun!
    (implies (and (type-ok ivars tvars type-in)
                  (type-ok ivars tvars type-out)
                  (type-array-kindp type-in)
                  (type-array-kindp type-out))
             (type-ok ivars tvars (type-fun type-in type-out)))
    :use type-ok-fun
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             typep-when-type-ok))

  (defruled type-ok-fun0!
    (implies (type-ok ivars tvars type)
             (type-ok ivars tvars (type-funn nil type)))
    :use type-ok-fun0
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             typep-when-type-ok))

  (defruled type-ok-fun1m!
    (implies (and (consp types-in)
                  (types-ok ivars tvars types-in)
                  (type-ok ivars tvars type-out)
                  (type-list-array-kindp types-in)
                  (type-array-kindp type-out))
             (type-ok ivars tvars (type-funn types-in type-out)))
    :use type-ok-fun1m
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             type-listp-when-types-ok
             typep-when-type-ok))

  ;; universal types:

  (defruled type-ok-forall!
    (implies (and (type-var-setp tvars)
                  (type-ok ivars (set::insert param tvars) type)
                  (type-array-kindp type))
             (type-ok ivars tvars (type-forall param type)))
    :use (type-ok-forall
          (:instance ispace-var-setp-and-type-var-setp-when-type-ok
                     (tvars (set::insert param tvars))))
    :enable typep-when-type-ok)

  (defruled type-ok-foralln!
    (implies (and (type-var-setp tvars)
                  (type-var-listp params)
                  (>= (len params) 2)
                  (type-ok ivars
                           (set::union (set::mergesort params) tvars)
                           type)
                  (type-array-kindp type))
             (type-ok ivars tvars (type-foralln params type)))
    :use (type-ok-foralln
          (:instance ispace-var-setp-and-type-var-setp-when-type-ok
                     (tvars (set::union (set::mergesort params) tvars))))
    :enable typep-when-type-ok)

  ;; product types:

  (defruled type-ok-pi!
    (implies (and (ispace-var-setp ivars)
                  (type-ok (set::insert param ivars) tvars type)
                  (type-array-kindp type))
             (type-ok ivars tvars (type-pi param type)))
    :use (type-ok-pi
          (:instance ispace-var-setp-and-type-var-setp-when-type-ok
                     (ivars (set::insert param ivars))))
    :enable typep-when-type-ok)

  (defruled type-ok-pin!
    (implies (and (ispace-var-setp ivars)
                  (ispace-var-listp params)
                  (>= (len params) 2)
                  (type-ok (set::union (set::mergesort params) ivars)
                           tvars
                           type)
                  (type-array-kindp type))
             (type-ok ivars tvars (type-pin params type)))
    :use (type-ok-pin
          (:instance ispace-var-setp-and-type-var-setp-when-type-ok
                     (ivars (set::union (set::mergesort params) ivars))))
    :enable typep-when-type-ok)

  ;; sum types:

  (defruled type-ok-sigma!
    (implies (and (ispace-var-setp ivars)
                  (type-ok (set::insert param ivars) tvars type)
                  (type-array-kindp type))
             (type-ok ivars tvars (type-sigma param type)))
    :use (type-ok-sigma
          (:instance ispace-var-setp-and-type-var-setp-when-type-ok
                     (ivars (set::insert param ivars))))
    :enable typep-when-type-ok)

  (defruled type-ok-sigman!
    (implies (and (ispace-var-setp ivars)
                  (ispace-var-listp params)
                  (>= (len params) 2)
                  (type-ok (set::union (set::mergesort params) ivars)
                           tvars
                           type)
                  (type-array-kindp type))
             (type-ok ivars tvars (type-sigman params type)))
    :use (type-ok-sigman
          (:instance ispace-var-setp-and-type-var-setp-when-type-ok
                     (ivars (set::union (set::mergesort params) ivars))))
    :enable typep-when-type-ok)

  ;; lists of types:

  (defruled types-ok-cons!
    (implies (and (type-ok ivars tvars type)
                  (types-ok ivars tvars types))
             (types-ok ivars tvars (cons type types)))
    :use types-ok-cons
    :enable (ispace-var-setp-and-type-var-setp-when-type-ok
             typep-when-type-ok
             type-listp-when-types-ok)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled types-ok-of-cons
  :short "A non-empty list of types is valid exactly when
          its first type and its remaining types are valid."
  (equal (types-ok ivars tvars (cons type types))
         (and (type-ok ivars tvars type)
              (types-ok ivars tvars types)))
  :use ((:instance types-ok-proof-validp-when-types-ok
                   (types (cons type types)))
        types-ok-cons!)
  :expand (:free (proof)
           (types-ok-proof-validp proof ivars tvars (cons type types)))
  :enable (types-ok-nil-validp
           types-ok-cons-validp
           type-ok-when-proof-validp
           types-ok-when-proof-validp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule type-ok-inversion
  :short "Inversion of the rules of type validity."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a type is valid,
     the premises of the inference rule for its kind hold.
     There is exactly one inference rule for each kind of type,
     except for n-ary function types,
     which have two rules,
     according to whether there are input types or not.
     We omit the premises about the contexts and about the fixtypes,
     which follow from @(see type-validity-holds-only-on-contexts)
     and from the fixtype of the type.")
   (xdoc::p
    "The proof exposes the witness proof tree
     and expands its validity predicate by one step."))
  (implies (type-ok ivars tvars type)
           (type-case
            type
            :var (set::in type.var tvars)
            :base t
            :scalar (and (type-ok ivars tvars type.elem)
                         (type-atom-kindp type.elem))
            :array (and (type-ok ivars tvars type.elem)
                        (type-atom-kindp type.elem)
                        (ispace-ok ivars type.ispace))
            :bracket (and (type-ok ivars tvars type.elem)
                          (type-atom-kindp type.elem)
                          (ispaces-ok ivars type.ispaces))
            :fun (and (type-ok ivars tvars type.in)
                      (type-ok ivars tvars type.out)
                      (type-array-kindp type.in)
                      (type-array-kindp type.out))
            :funn (if (consp type.in)
                      (and (types-ok ivars tvars type.in)
                           (type-ok ivars tvars type.out)
                           (type-list-array-kindp type.in)
                           (type-array-kindp type.out))
                    (type-ok ivars tvars type.out))
            :forall (and (type-ok ivars
                                  (set::insert type.param tvars)
                                  type.body)
                         (type-array-kindp type.body))
            :foralln (and (type-ok ivars
                                   (set::union (set::mergesort type.params)
                                               tvars)
                                   type.body)
                          (type-array-kindp type.body))
            :pi (and (type-ok (set::insert type.param ivars)
                              tvars
                              type.body)
                     (type-array-kindp type.body))
            :pin (and (type-ok (set::union (set::mergesort type.params)
                                           ivars)
                               tvars
                               type.body)
                      (type-array-kindp type.body))
            :sigma (and (type-ok (set::insert type.param ivars)
                                 tvars
                                 type.body)
                        (type-array-kindp type.body))
            :sigman (and (type-ok (set::union (set::mergesort type.params)
                                              ivars)
                                  tvars
                                  type.body)
                         (type-array-kindp type.body))))
  :rule-classes nil
  :use type-ok-proof-validp-when-type-ok
  :expand (:free (proof) (type-ok-proof-validp proof ivars tvars type))
  :enable (type-validity-definition-validp-defs
           type-ok-when-proof-validp
           types-ok-when-proof-validp)
  :disable (type-ok-proof-validp types-ok-proof-validp))
