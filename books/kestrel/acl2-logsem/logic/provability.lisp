; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "substitutions")
(include-book "axioms")

(include-book "std/util/definductive" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ provability
  :parents (logic)
  :short "Provability in the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "[PDL] defines provability of formulas in the context of a history.
     Our formalization uses a more modular approach,
     where the provability of formulas is defined
     in the context of a set of formulas,
     which can be viewed as the axioms in the history.
     We formulate provability as judgments of the form")
   (xdoc::@[]
    "\\Phi \\vdash \\phi")
   (xdoc::p
    "where @($\\Phi$) is a set of formulas and @($\\phi$) is a formula:
     @($\\Phi$) are the axioms, and @($\\phi$) is the theorem;
     note that each axiom and the theorem are
     implicitly universally quantified over their own variables.
     We formalize these judgments via a binary predicate,
     inductively defined via inference rules.")
   (xdoc::p
    "Our inference rules capture
     what [PDL:5] and [PDL:11] call `rules of inference',
     as well as what [PDL:5] calls `axiom schemas';
     the latter are inference rules without provability premises
     (with the exception of reflexivity,
     which we capture as @(tsee axiom-reflexivity)).
     We also capture the built-in axioms of the ACL2 logic
     as inference rules without provability premises,
     which pick the axiom from a defined collection.
     (An alternative is to require these axioms
     to be always part of @($\\Phi$),
     but our current approach seems simpler.)")
   (xdoc::p
    "Our formalization of provability dispenses with the notion of arities,
     as explained in @(see logic-syntax).")
   (xdoc::p
    "We plan to formalize histories and admissibility of events separately,
     on top of provability."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-schema-equality-for-functions ((f lsymp) (n natp))
  :returns (form formp)
  :short "Formula of an equality axiom for a function [PDL:5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is parameterized over the function symbol and also over the arity.
     As explained in @(see logic-syntax),
     function symbols are regarded as overloaded."))
  (b* ((x1...xn (lvar-name-nums-from-to "X" 1 n))
       (y1...yn (lvar-name-nums-from-to "Y" 1 n))
       (antecedents (form-eq-list x1...xn y1...yn))
       (consequent (form-eq (lterm-call f x1...xn) (lterm-call f y1...yn))))
    (form-imp-list antecedents consequent)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define induction-base ((p ltermp) (qs lterm-listp))
  :returns (form formp)
  :short "Formula for the base case of
          the induction rule of inference [PDL:11]."
  (form-term (.implies (.and$ (.not-list qs)) p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define induction-step ((p ltermp) (q ltermp) (substs lsubst-listp))
  :returns (form formp)
  :short "Formula for an induction step of
          the induction rule of inference [PDL:11]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here @('substs') is the list of substitutions
     @($\\sigma_{i,1},\\ldots,\\sigma_{i,h_i}$) in [PDL:11]."))
  (form-term (.implies (.and$ (cons q (lterm-subst-list substs p))) p)))

;;;;;;;;;;;;;;;;;;;;

(define induction-steps ((p ltermp)
                         (qs lterm-listp)
                         (substss lsubst-list-listp))
  :guard (equal (len qs) (len substss))
  :returns (forms form-listp)
  :short "Formulas for the induction steps of
          the induction rule of inference [PDL:11]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here @('substss') is the list of lists of substitutions
     @($
     \\sigma_{1,1},\\ldots,\\sigma_{1,h_1},
     \\ldots,
     \\sigma_{k,1},\\ldots,\\sigma_{k,h_k}
     $)
     in [PDL:11]."))
  (cond ((endp qs) nil)
        ((endp substss) (impossible))
        (t (cons (induction-step p (car qs) (car substss))
                 (induction-steps p (cdr qs) (cdr substss))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define induction-ordinal ((m ltermp))
  :returns (form formp)
  :short "Formula for the ordinal condition of
          the induction rule of inference [PDL:11]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[PDL:11] uses @('e0-ordinalp'),
     but it is @(tsee o-p) in [impl],
     which has evolved since [PDL]."))
  (form-term (.o-p m)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define induction-measure ((m ltermp) (q ltermp) (subst lsubstp))
  :returns (form formp)
  :short "Formula for a measure condition of
          the induction rule of inference [PDL:11]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here @('subst') is the substitution @($\\sigma_{i,j}$) in [PDL:11].")
   (xdoc::p
    "[PDL:11] uses @('e0-ord-<'),
     but it is @(tsee o<) in [impl],
     which has evolved since [PDL]."))
  (form-term (.implies q (.o< (lterm-subst subst m) m))))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection induction-measure-list ((m ltermp)
                                            (q ltermp)
                                            (x lsubst-listp))
  :returns (forms form-listp)
  :short "Lift @(tsee induction-measure) to lists of substitutions."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here @('x') is the list of substitutions
     @($\\sigma_{i,1},\\ldots,\\sigma_{i,h_i}$) in [PDL:11]."))
  (induction-measure m q x))

;;;;;;;;;;;;;;;;;;;;

(define induction-measures ((m ltermp)
                            (qs lterm-listp)
                            (substss lsubst-list-listp))
  :guard (equal (len qs) (len substss))
  :returns (forms form-listp)
  :short "Formulas for the measure conditions of
          the induction rule of inference [PDL:11]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here @('substss') is the list of lists of substitutions
     @($
     \\sigma_{1,1},\\ldots,\\sigma_{1,h_1},
     \\ldots,
     \\sigma_{k,1},\\ldots,\\sigma_{k,h_k}
     $)
     in [PDL:11]."))
  (cond ((endp qs) nil)
        ((endp substss) (impossible))
        (t (append (induction-measure-list m (car qs) (car substss))
                   (induction-measures m (cdr qs) (cdr substss))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(definductive provability-definition

  :short "Definition of provability."

  :long
  (xdoc::topstring
   (xdoc::p
    "We formalize the judgment @($\\Phi \\vdash \\phi$) (see @(see provability))
     as @('(theoremp axioms theorem)'),
     where @('axioms') is @($\\Phi$)
     and @('theorem') is @($\\phi$).")
   (xdoc::p
    "The @('from-axiom') inference rule is implied by [PDL:2].
     It makes every axiom in the set a theorem.")
   (xdoc::p
    "The @('from-builtin-formula-axiom')
     and @('from-builtin-term-axiom')
     inference rules say that the built-in axioms are theorems.
     See @(see provability) for a discussion on this.")
   (xdoc::p
    "The @('propositional') inference rule captures
     the propositional axiom schema in [PDL:5].")
   (xdoc::p
    "The
     @('expansion'),
     @('contraction'),
     @('associativity'),
     @('cut'), and
     @('instantiation')
     inference rules capture the homonymous rules of inference in [PDL:5].")
   (xdoc::p
    "The @('equality-func') inference rule captures
     the equality axiom schema for functions in [PDL:5].")
   (xdoc::p
    "The @('induction') inference rule
     captures the homonymous rule of inference in [PDL:11].
     The quantification over the induction steps and measure conditions
     is realized via a companion provability predicate on lists,
     namely @('theoremsp').")
   (xdoc::p
    "The @('nil') and @('cons') inference rules are structural:
     they lift provability to lists of formulas."))

  :preds ((theoremp axioms theorem
                    :guard (and (form-setp axioms) (formp theorem)))
          (theoremsp axioms theorems
                     :guard (and (form-setp axioms) (form-listp theorems))))

  :irules

  ((from-axiom ((form-setp axioms)
                (set::in form axioms))
               (theoremp axioms form))

   (from-builtin-formula-axiom ((form-setp axioms)
                                (member-equal form (formula-axioms)))
                               (theoremp axioms form))

   (from-builtin-term-axiom ((form-setp axioms)
                             (member-equal term (term-axioms)))
                            (theoremp axioms (form-term term)))

   (propositional ((form-setp axioms)
                   (formp form))
                  (theoremp axioms (form-or (form-not form) form)))

   (expansion ((form-setp axioms)
               (formp form1)
               (formp form2)
               (theoremp axioms form2))
              (theoremp axioms (form-or form1 form2)))

   (contraction ((form-setp axioms)
                 (formp form)
                 (theoremp axioms (form-or form form)))
                (theoremp axioms form))

   (associativity ((form-setp axioms)
                   (formp form1)
                   (formp form2)
                   (formp form3)
                   (theoremp axioms (form-or form1 (form-or form2 form3))))
                  (theoremp axioms (form-or (form-or form1 form2) form3)))

   (cut ((form-setp axioms)
         (formp form1)
         (formp form2)
         (formp form3)
         (theoremp axioms (form-or form1 form2))
         (theoremp axioms (form-or (form-not form1) form3)))
        (theoremp axioms (form-or form2 form3)))

   (instantiation ((form-setp axioms)
                   (formp form)
                   (lsubstp subst)
                   (theoremp axioms form))
                  (theoremp axioms (form-subst subst form)))

   (equality-func ((form-setp axioms)
                   (lsymp f)
                   (natp n))
                  (theoremp axioms (axiom-schema-equality-for-functions f n)))

   (induction ((form-setp axioms)
               (ltermp p)
               (lterm-listp qs)
               (lsubst-list-listp substss)
               (ltermp m)
               (equal (len qs) (len substss))
               (theoremp axioms (induction-base p qs))
               (theoremsp axioms (induction-steps p qs substss))
               (theoremp axioms (induction-ordinal m))
               (theoremsp axioms (induction-measures m qs substss)))
              (theoremp axioms (form-term p)))

   (nil ((form-setp axioms))
        (theoremsp axioms nil))

   (cons ((form-setp axioms)
          (formp form)
          (form-listp forms)
          (theoremp axioms form)
          (theoremsp axioms forms))
         (theoremsp axioms (cons form forms))))

  :guard-hints
  (("Goal" :in-theory (enable* provability-definition-validp-defs)))

  :prepwork ((local (in-theory (enable formp-when-member-of-formula-axioms
                                       ltermp-when-member-of-term-axioms)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-proof-constructor-validity
  :short "Validity of the proof trees built by
          the constructors of the inference rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "A proof tree built by the constructor of an inference rule is valid
     exactly when the validity predicate of the rule holds
     and the proof trees of the premises of the rule are valid.
     Each theorem below says that for one inference rule;
     it amounts to the definition of proof tree validity
     for a proof tree of that kind.")
   (xdoc::p
    "The theorems are disabled by default.
     They are collected in a rule set,
     together with the validity predicates of the rules:
     the rule set serves to prove the validity of proof trees
     built from the constructors.")
   (xdoc::p
    "These theorems and this rule set
     could be generated by @(tsee definductive):
     we plan to extend @(tsee definductive) to do that."))

  (defruled theoremp-proof-validp-of-theoremp-proof-from-axiom
    (equal (theoremp-proof-validp (theoremp-proof-from-axiom axioms form)
                                  _axioms
                                  _theorem)
           (theoremp-from-axiom-validp _axioms _theorem axioms form))
    :expand (theoremp-proof-validp (theoremp-proof-from-axiom axioms form)
                                   _axioms
                                   _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-from-builtin-formula-axiom
    (equal (theoremp-proof-validp
            (theoremp-proof-from-builtin-formula-axiom axioms form)
            _axioms
            _theorem)
           (theoremp-from-builtin-formula-axiom-validp
            _axioms _theorem axioms form))
    :expand (theoremp-proof-validp
             (theoremp-proof-from-builtin-formula-axiom axioms form)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-from-builtin-term-axiom
    (equal (theoremp-proof-validp
            (theoremp-proof-from-builtin-term-axiom axioms term)
            _axioms
            _theorem)
           (theoremp-from-builtin-term-axiom-validp
            _axioms _theorem axioms term))
    :expand (theoremp-proof-validp
             (theoremp-proof-from-builtin-term-axiom axioms term)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-propositional
    (equal (theoremp-proof-validp (theoremp-proof-propositional axioms form)
                                  _axioms
                                  _theorem)
           (theoremp-propositional-validp _axioms _theorem axioms form))
    :expand (theoremp-proof-validp (theoremp-proof-propositional axioms form)
                                   _axioms
                                   _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-expansion
    (equal (theoremp-proof-validp
            (theoremp-proof-expansion axioms form1 form2 premise1-proof)
            _axioms
            _theorem)
           (and (theoremp-expansion-validp _axioms _theorem axioms form1 form2)
                (theoremp-proof-validp premise1-proof axioms form2)))
    :expand (theoremp-proof-validp
             (theoremp-proof-expansion axioms form1 form2 premise1-proof)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-contraction
    (equal (theoremp-proof-validp
            (theoremp-proof-contraction axioms form premise1-proof)
            _axioms
            _theorem)
           (and (theoremp-contraction-validp _axioms _theorem axioms form)
                (theoremp-proof-validp premise1-proof
                                       axioms
                                       (form-or form form))))
    :expand (theoremp-proof-validp
             (theoremp-proof-contraction axioms form premise1-proof)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-associativity
    (equal (theoremp-proof-validp
            (theoremp-proof-associativity
             axioms form1 form2 form3 premise1-proof)
            _axioms
            _theorem)
           (and (theoremp-associativity-validp
                 _axioms _theorem axioms form1 form2 form3)
                (theoremp-proof-validp premise1-proof
                                       axioms
                                       (form-or form1 (form-or form2 form3)))))
    :expand (theoremp-proof-validp
             (theoremp-proof-associativity
              axioms form1 form2 form3 premise1-proof)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-cut
    (equal (theoremp-proof-validp
            (theoremp-proof-cut
             axioms form1 form2 form3 premise1-proof premise2-proof)
            _axioms
            _theorem)
           (and (theoremp-cut-validp _axioms _theorem axioms form1 form2 form3)
                (theoremp-proof-validp premise1-proof
                                       axioms
                                       (form-or form1 form2))
                (theoremp-proof-validp premise2-proof
                                       axioms
                                       (form-or (form-not form1) form3))))
    :expand (theoremp-proof-validp
             (theoremp-proof-cut
              axioms form1 form2 form3 premise1-proof premise2-proof)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-instantiation
    (equal (theoremp-proof-validp
            (theoremp-proof-instantiation axioms form subst premise1-proof)
            _axioms
            _theorem)
           (and (theoremp-instantiation-validp
                 _axioms _theorem axioms form subst)
                (theoremp-proof-validp premise1-proof axioms form)))
    :expand (theoremp-proof-validp
             (theoremp-proof-instantiation axioms form subst premise1-proof)
             _axioms
             _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-equality-func
    (equal (theoremp-proof-validp (theoremp-proof-equality-func axioms f n)
                                  _axioms
                                  _theorem)
           (theoremp-equality-func-validp _axioms _theorem axioms f n))
    :expand (theoremp-proof-validp (theoremp-proof-equality-func axioms f n)
                                   _axioms
                                   _theorem))

  (defruled theoremp-proof-validp-of-theoremp-proof-induction
    (equal (theoremp-proof-validp
            (theoremp-proof-induction axioms
                                      m
                                      p
                                      qs
                                      substss
                                      premise1-proof
                                      premise2-proof
                                      premise3-proof
                                      premise4-proof)
            _axioms
            _theorem)
           (and (theoremp-induction-validp
                 _axioms _theorem axioms m p qs substss)
                (theoremp-proof-validp premise1-proof
                                       axioms
                                       (induction-base p qs))
                (theoremsp-proof-validp premise2-proof
                                        axioms
                                        (induction-steps p qs substss))
                (theoremp-proof-validp premise3-proof
                                       axioms
                                       (induction-ordinal m))
                (theoremsp-proof-validp premise4-proof
                                        axioms
                                        (induction-measures m qs substss))))
    :expand (theoremp-proof-validp
             (theoremp-proof-induction axioms
                                       m
                                       p
                                       qs
                                       substss
                                       premise1-proof
                                       premise2-proof
                                       premise3-proof
                                       premise4-proof)
             _axioms
             _theorem))

  (defruled theoremsp-proof-validp-of-theoremsp-proof-nil
    (equal (theoremsp-proof-validp (theoremsp-proof-nil axioms)
                                   _axioms
                                   _theorems)
           (theoremsp-nil-validp _axioms _theorems axioms))
    :expand (theoremsp-proof-validp (theoremsp-proof-nil axioms)
                                    _axioms
                                    _theorems))

  (defruled theoremsp-proof-validp-of-theoremsp-proof-cons
    (equal (theoremsp-proof-validp
            (theoremsp-proof-cons
             axioms form forms premise1-proof premise2-proof)
            _axioms
            _theorems)
           (and (theoremsp-cons-validp _axioms _theorems axioms form forms)
                (theoremp-proof-validp premise1-proof axioms form)
                (theoremsp-proof-validp premise2-proof axioms forms)))
    :expand (theoremsp-proof-validp
             (theoremsp-proof-cons
              axioms form forms premise1-proof premise2-proof)
             _axioms
             _theorems))

  ;; rule set:

  (acl2::def-ruleset provability-proof-validp-ruleset
    '(theoremp-proof-validp-of-theoremp-proof-from-axiom
      theoremp-proof-validp-of-theoremp-proof-from-builtin-formula-axiom
      theoremp-proof-validp-of-theoremp-proof-from-builtin-term-axiom
      theoremp-proof-validp-of-theoremp-proof-propositional
      theoremp-proof-validp-of-theoremp-proof-expansion
      theoremp-proof-validp-of-theoremp-proof-contraction
      theoremp-proof-validp-of-theoremp-proof-associativity
      theoremp-proof-validp-of-theoremp-proof-cut
      theoremp-proof-validp-of-theoremp-proof-instantiation
      theoremp-proof-validp-of-theoremp-proof-equality-func
      theoremp-proof-validp-of-theoremp-proof-induction
      theoremsp-proof-validp-of-theoremsp-proof-nil
      theoremsp-proof-validp-of-theoremsp-proof-cons
      theoremp-from-axiom-validp
      theoremp-from-builtin-formula-axiom-validp
      theoremp-from-builtin-term-axiom-validp
      theoremp-propositional-validp
      theoremp-expansion-validp
      theoremp-contraction-validp
      theoremp-associativity-validp
      theoremp-cut-validp
      theoremp-instantiation-validp
      theoremp-equality-func-validp
      theoremp-induction-validp
      theoremsp-nil-validp
      theoremsp-cons-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-holds-only-on-formulas
  :short "The provability predicates hold only on
          formulas, sets of formulas, and lists of formulas."

  (local (in-theory (enable formp-when-member-of-formula-axioms
                            ltermp-when-member-of-term-axioms)))

  (defthm-theoremp-proof-validp-clique-flag
    (defthmd form-setp-and-formp-when-theoremp-proof-validp
      (implies (theoremp-proof-validp proof _axioms _theorem)
               (and (form-setp _axioms)
                    (formp _theorem)))
      :flag theoremp-proof-validp)
    (defthmd form-setp-and-form-listp-when-theoremsp-proof-validp
      (implies (theoremsp-proof-validp proof _axioms _theorems)
               (and (form-setp _axioms)
                    (form-listp _theorems)))
      :flag theoremsp-proof-validp)
    :hints
    (("Goal" :in-theory (enable* provability-definition-validp-defs))))

  (defruled form-setp-and-formp-when-theoremp
    (implies (theoremp axioms form)
             (and (form-setp axioms)
                  (formp form)))
    :enable (theoremp form-setp-and-formp-when-theoremp-proof-validp))

  (defruled form-setp-and-form-listp-when-theoremsp
    (implies (theoremsp axioms forms)
             (and (form-setp axioms)
                  (form-listp forms)))
    :enable (theoremsp
             form-setp-and-form-listp-when-theoremsp-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-stronger-rules
  :short "Stronger versions of some of the defining rules of provability."
  :long
  (xdoc::topstring
   (xdoc::p
    "These omit hypotheses
     that follow from @(see provability-holds-only-on-formulas),
     or that are absorbed by the fixing operated by
     fixtype constructors and other functions.")
   (xdoc::p
    "The @('!') at the end of the name conveys the idea of `stronger'.
     These are not stronger in the logical sense,
     but just more easily applicable because of the fewer hypotheses.")
   (xdoc::p
    "The proof trees for these rules are the same as the weaker variants,
     up to the fixing of the variables in the rules proved via fixing."))

  (defruled theoremp-propositional!
    (implies (form-setp axioms)
             (theoremp axioms (form-or (form-not form) form)))
    :use (:instance theoremp-propositional (form (form-fix form))))

  (defruled theoremp-expansion!
    (implies (theoremp axioms form2)
             (theoremp axioms (form-or form1 form2)))
    :use (:instance theoremp-expansion (form1 (form-fix form1)))
    :enable form-setp-and-formp-when-theoremp)

  (defruled theoremp-contraction!
    (implies (and (formp form)
                  (theoremp axioms (form-or form form)))
             (theoremp axioms form))
    :use theoremp-contraction
    :enable form-setp-and-formp-when-theoremp)

  (defruled theoremp-associativity!
    (implies (theoremp axioms (form-or form1 (form-or form2 form3)))
             (theoremp axioms (form-or (form-or form1 form2) form3)))
    :use (:instance theoremp-associativity
                    (form1 (form-fix form1))
                    (form2 (form-fix form2))
                    (form3 (form-fix form3)))
    :enable form-setp-and-formp-when-theoremp)

  (defruled theoremp-cut!
    (implies (and (theoremp axioms (form-or form1 form2))
                  (theoremp axioms (form-or (form-not form1) form3)))
             (theoremp axioms (form-or form2 form3)))
    :use (:instance theoremp-cut
                    (form1 (form-fix form1))
                    (form2 (form-fix form2))
                    (form3 (form-fix form3)))
    :enable form-setp-and-formp-when-theoremp)

  (defruled theoremp-instantiation!
    (implies (theoremp axioms form)
             (theoremp axioms (form-subst subst form)))
    :use (:instance theoremp-instantiation (subst (lsubst-fix subst)))
    :enable form-setp-and-formp-when-theoremp)

  (defruled theoremp-equality-func!
    (implies (form-setp axioms)
             (theoremp axioms (axiom-schema-equality-for-functions f n)))
    :use (:instance theoremp-equality-func
                    (f (lsym-fix f))
                    (n (nfix n))))

  (defruled theoremp-induction!
    (implies (and (equal (len qs) (len substss))
                  (theoremp axioms (induction-base p qs))
                  (theoremsp axioms (induction-steps p qs substss))
                  (theoremp axioms (induction-ordinal m))
                  (theoremsp axioms (induction-measures m qs substss)))
             (theoremp axioms (form-term p)))
    :use (:instance theoremp-induction
                    (p (lterm-fix p))
                    (qs (lterm-list-fix qs))
                    (substss (lsubst-list-list-fix substss))
                    (m (lterm-fix m)))
    :enable form-setp-and-formp-when-theoremp)

  (defruled theoremsp-cons!
    (implies (and (theoremp axioms form)
                  (theoremsp axioms forms))
             (theoremsp axioms (cons form forms)))
    :use theoremsp-cons
    :enable (form-setp-and-formp-when-theoremp
             form-setp-and-form-listp-when-theoremsp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-monotonicity
  :short "Monotonicity of provability with respect to the axioms."
  :long
  (xdoc::topstring
   (xdoc::p
    "A theorem remains a theorem when more axioms are added:
     if @('axioms1') is a subset of @('axioms2'),
     every theorem of @('axioms1') is also a theorem of @('axioms2').
     The same holds for lists of theorems.")
   (xdoc::p
    "The proof is by induction on proof trees;
     the inclusion is only needed for the @('from-axiom') inference rule."))

  (local
   (defthm-theoremp-proof-validp-clique-flag
     (defthmd theoremp-mono-when-theoremp-proof-validp
       (implies (and (theoremp-proof-validp proof _axioms _theorem)
                     (form-setp axioms2)
                     (set::subset _axioms axioms2))
                (theoremp axioms2 _theorem))
       :flag theoremp-proof-validp)
     (defthmd theoremsp-mono-when-theoremsp-proof-validp
       (implies (and (theoremsp-proof-validp proof _axioms _theorems)
                     (form-setp axioms2)
                     (set::subset _axioms axioms2))
                (theoremsp axioms2 _theorems))
       :flag theoremsp-proof-validp)
     :hints
     (("Goal"
       :in-theory
       (acl2::e/d* (provability-definition-validp-defs
                    theoremp-from-axiom
                    theoremp-from-builtin-formula-axiom
                    theoremp-from-builtin-term-axiom
                    theoremp-propositional
                    theoremp-expansion
                    theoremp-contraction
                    theoremp-associativity
                    theoremp-cut
                    theoremp-instantiation
                    theoremp-equality-func
                    theoremp-induction
                    theoremsp-nil
                    theoremsp-cons
                    set::subset-in)
                   (equal-of-form-or))))))

  (defruled theoremp-mono
    (implies (and (form-setp axioms2)
                  (set::subset axioms1 axioms2)
                  (theoremp axioms1 form))
             (theoremp axioms2 form))
    :enable (theoremp theoremp-mono-when-theoremp-proof-validp))

  (defruled theoremsp-mono
    (implies (and (form-setp axioms2)
                  (set::subset axioms1 axioms2)
                  (theoremsp axioms1 forms))
             (theoremsp axioms2 forms))
    :enable (theoremsp theoremsp-mono-when-theoremsp-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-cons-inversion
  :short "Inversion of the @('cons') inference rule."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('cons') inference rule is the only one
     that derives @('theoremsp') for a non-empty list of formulas.
     Thus, if @('theoremsp') holds for a non-empty list of formulas,
     the premises of that rule hold:
     the first formula is a theorem,
     and @('theoremsp') holds for the rest of the list.
     The latter also holds for the empty list,
     whose rest is the empty list.
     The proof is by case analysis on the proof tree.")
   (xdoc::p
    "It follows, by induction on the list,
     that if @('theoremsp') holds for a list of formulas,
     every formula in the list is a theorem."))

  (defruledl cons-inversion-when-theoremsp-proof-validp
    (implies (and (theoremsp-proof-validp proof axioms theorems)
                  (consp theorems))
             (and (theoremp axioms (car theorems))
                  (theoremsp axioms (cdr theorems))))
    :expand (theoremsp-proof-validp proof axioms theorems)
    :enable (theoremsp-nil-validp
             theoremsp-cons-validp
             theoremp-when-proof-validp
             theoremsp-when-proof-validp))

  (defruled theoremp-of-car-when-theoremsp
    (implies (and (theoremsp axioms forms)
                  (consp forms))
             (theoremp axioms (car forms)))
    :use ((:instance theoremsp-proof-validp-when-theoremsp
                     (theorems forms))
          (:instance cons-inversion-when-theoremsp-proof-validp
                     (proof (theoremsp-proof axioms forms))
                     (theorems forms))))

  (defruled theoremsp-of-cdr-when-theoremsp
    (implies (theoremsp axioms forms)
             (theoremsp axioms (cdr forms)))
    :use ((:instance theoremsp-proof-validp-when-theoremsp
                     (theorems forms))
          (:instance cons-inversion-when-theoremsp-proof-validp
                     (proof (theoremsp-proof axioms forms))
                     (theorems forms))
          form-setp-and-form-listp-when-theoremsp
          theoremsp-nil))

  (defruled theoremp-when-theoremsp-and-member-equal
    (implies (and (theoremsp axioms forms)
                  (member-equal form forms))
             (theoremp axioms form))
    :induct t
    :enable (member-equal
             theoremp-of-car-when-theoremsp
             theoremsp-of-cdr-when-theoremsp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-transitivity
  :short "Transitivity of provability."
  :long
  (xdoc::topstring
   (xdoc::p
    "Theorems can be used as axioms:
     if the formulas in a list are theorems of a set of axioms,
     every theorem of the set of those formulas
     is also a theorem of the set of axioms.
     The same holds for lists of theorems.")
   (xdoc::p
    "The proof is by induction on proof trees;
     for the @('from-axiom') inference rule,
     the formula is in the list,
     and thus it is a theorem of the set of axioms."))

  (local
   (defthm-theoremp-proof-validp-clique-flag
     (defthmd theoremp-trans-when-theoremp-proof-validp
       (implies (and (theoremsp axioms theorems)
                     (theoremp-proof-validp proof _axioms _theorem)
                     (equal _axioms (set::mergesort theorems)))
                (theoremp axioms _theorem))
       :flag theoremp-proof-validp)
     (defthmd theoremsp-trans-when-theoremsp-proof-validp
       (implies (and (theoremsp axioms theorems)
                     (theoremsp-proof-validp proof _axioms _theorems)
                     (equal _axioms (set::mergesort theorems)))
                (theoremsp axioms _theorems))
       :flag theoremsp-proof-validp)
     :hints
     (("Goal"
       :in-theory
       (acl2::e/d* (provability-definition-validp-defs
                    theoremp-from-builtin-formula-axiom
                    theoremp-from-builtin-term-axiom
                    theoremp-propositional
                    theoremp-expansion
                    theoremp-contraction
                    theoremp-associativity
                    theoremp-cut
                    theoremp-instantiation
                    theoremp-equality-func
                    theoremp-induction
                    theoremsp-nil
                    theoremsp-cons
                    theoremp-when-theoremsp-and-member-equal
                    form-setp-and-form-listp-when-theoremsp)
                   (equal-of-form-or))))))

  (defruled theoremp-trans
    (implies (and (theoremsp axioms theorems)
                  (theoremp (set::mergesort theorems) form))
             (theoremp axioms form))
    :enable (theoremp theoremp-trans-when-theoremp-proof-validp))

  (defruled theoremsp-trans
    (implies (and (theoremsp axioms theorems)
                  (theoremsp (set::mergesort theorems) forms))
             (theoremsp axioms forms))
    :use ((:instance theoremsp-proof-validp-when-theoremsp
                     (axioms (set::mergesort theorems))
                     (theorems forms))
          (:instance theoremsp-trans-when-theoremsp-proof-validp
                     (proof (theoremsp-proof (set::mergesort theorems) forms))
                     (_axioms (set::mergesort theorems))
                     (_theorems forms)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines theoremp/theoremsp-proof-builtin-axioms
  :short "Built-in axioms used in proof trees."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the formulas introduced by the inference rules
     @('from-builtin-formula-axiom') and @('from-builtin-term-axiom')
     (see @(see provability-definition)).
     For the latter rule, the formula is
     the one that the term stands for (see @(tsee form-term)).
     Since the components of proof trees are untyped,
     we ignore the ones that are not formulas or terms,
     which cannot occur in valid proof trees.")
   (xdoc::p
    "We return the built-in axioms as a set of formulas."))

  (define theoremp-proof-builtin-axioms ((proof theoremp-proofp))
    :returns (forms form-setp)
    :parents (provability theoremp/theoremsp-proof-builtin-axioms)
    :short "Built-in axioms used in a proof tree for a formula."
    (theoremp-proof-case
     proof
     :from-axiom nil
     :from-builtin-formula-axiom (if (formp proof.form)
                                     (set::insert proof.form nil)
                                   nil)
     :from-builtin-term-axiom (if (ltermp proof.term)
                                  (set::insert (form-term proof.term) nil)
                                nil)
     :propositional nil
     :expansion (theoremp-proof-builtin-axioms proof.premise1-proof)
     :contraction (theoremp-proof-builtin-axioms proof.premise1-proof)
     :associativity (theoremp-proof-builtin-axioms proof.premise1-proof)
     :cut (set::union (theoremp-proof-builtin-axioms proof.premise1-proof)
                      (theoremp-proof-builtin-axioms proof.premise2-proof))
     :instantiation (theoremp-proof-builtin-axioms proof.premise1-proof)
     :equality-func nil
     :induction (set::union
                 (set::union
                  (theoremp-proof-builtin-axioms proof.premise1-proof)
                  (theoremsp-proof-builtin-axioms proof.premise2-proof))
                 (set::union
                  (theoremp-proof-builtin-axioms proof.premise3-proof)
                  (theoremsp-proof-builtin-axioms proof.premise4-proof))))
    :measure (theoremp-proof-count proof))

  (define theoremsp-proof-builtin-axioms ((proof theoremsp-proofp))
    :returns (forms form-setp)
    :parents (provability theoremp/theoremsp-proof-builtin-axioms)
    :short "Built-in axioms used in a proof tree for a list of formulas."
    (theoremsp-proof-case
     proof
     :nil nil
     :cons (set::union (theoremp-proof-builtin-axioms proof.premise1-proof)
                       (theoremsp-proof-builtin-axioms proof.premise2-proof)))
    :measure (theoremsp-proof-count proof))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual theoremp/theoremsp-proof-builtin-axioms))
