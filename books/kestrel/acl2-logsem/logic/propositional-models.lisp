; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "propositional-formula-derived-rules")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ propositional-models
  :parents (logic)
  :short "Propositional models for the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ACL2 logic is not just propositional,
     but here we prove certain meta properties of the logic
     that only concern its propositional structure."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod formatom
  :short "Fixtype of atomic formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is essentially the @(':eq') summand of @(tsee form).")
   (xdoc::p
    "The values of this fixtype correspond to the atomic formulas of the logic,
     which count as propositions for the propositional structure."))
  ((lhs lterm)
   (rhs lterm))
  :pred formatomp)

;;;;;;;;;;;;;;;;;;;;

(fty::defset formatom-set
  :short "Fixtype of sets of atomic formulas."
  :elt-type formatom
  :pred formatom-setp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod prop-interp
  :short "Fixtype of propositional interpretations."
  :long
  (xdoc::topstring
   (xdoc::p
    "Conceptually, this should be a function
     from atomic formulas (i.e. propositions)
     to truth values.
     We represent that as the set of atomic formulas
     to which the aforementioned function assigns `true'.
     This limits us to interpretations that assign `true'
     to only a finite set of atomic formulas;
     but this is not an actual restriction,
     because we deal with finite collections (of formulas etc.)."))
  ((trues formatom-set))
  :pred prop-interpp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define prop-form-truth ((form formp) (interp prop-interpp))
  :returns (yes/no booleanp)
  :short "Truth of a formula under a propositional interpretation."
  :long
  (xdoc::topstring
   (xdoc::p
    "An atomic formula is true iff it is so in the interpretation.
     Negations and disjunctions propagate truth values in the obvious way."))
  (form-case
   form
   :eq (set::in (formatom form.lhs form.rhs)
                (prop-interp->trues interp))
   :not (not (prop-form-truth form.arg interp))
   :or (or (prop-form-truth form.arg1 interp)
           (prop-form-truth form.arg2 interp)))
  :measure (form-count form)

  ///

  (defruled prop-form-truth-of-form-not
    (equal (prop-form-truth (form-not arg) interp)
           (not (prop-form-truth arg interp)))
    :expand ((prop-form-truth (form-fix arg) interp)
             (prop-form-truth arg interp)))

  (defruled prop-form-truth-of-form-or
    (equal (prop-form-truth (form-or arg1 arg2) interp)
           (or (prop-form-truth arg1 interp)
               (prop-form-truth arg2 interp)))
    :expand ((prop-form-truth (form-fix arg1) interp)
             (prop-form-truth arg1 interp)
             (prop-form-truth (form-fix arg2) interp)
             (prop-form-truth arg2 interp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define prop-form-modelp ((model prop-interpp) (form formp))
  :returns (yes/no booleanp)
  :short "Check if a propositional interpretation is a model of a formula."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case when the formula is true under the interpretation.")
   (xdoc::p
    "This is a synonym of @(tsee prop-form-truth) with swapped parameters;
     we introduce it for terminological clarity,
     and also because we extend it to sets in @(tsee prop-form-set-modelp)."))
  (prop-form-truth form model))

;;;;;;;;;;;;;;;;;;;;

(define prop-form-set-modelp ((model prop-interpp) (forms form-setp))
  :returns (yes/no booleanp)
  :short "Check if a propositional interpretation is
          a model of a set of formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case when the interpretation is
     a model of all the formulas in the set."))
  (or (set::emptyp (form-set-fix forms))
      (and (prop-form-modelp model (set::head forms))
           (prop-form-set-modelp model (set::tail forms))))
  :prepwork ((local (in-theory (enable emptyp-of-form-set-fix))))

  ///

  (defruled prop-form-truth-when-prop-form-set-modelp-and-in
    (implies (and (form-setp forms)
                  (prop-form-set-modelp model forms)
                  (set::in form forms))
             (prop-form-truth form model))
    :induct t
    :enable prop-form-modelp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk prop-conseqp ((forms form-setp) (form formp))
  :returns (yes/no booleanp)
  :short "Check if a formula is
          a propositional consequence of a set of formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case when
     every model of the set of formulas is also a model of the formula."))
  (forall (model)
          (implies (and (prop-interpp model)
                        (prop-form-set-modelp model forms))
                   (prop-form-modelp model form)))
  ///
  (fty::deffixequiv-sk prop-conseqp
    :args ((forms form-setp) (form formp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-propp ((proof theoremp-proofp))
  :returns (yes/no booleanp)
  :short "Check if a proof tree for a formula
          uses only propositional reasoning."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case when every node of the proof tree
     is for one of the inference rules
     @('propositional'),
     @('expansion'),
     @('contraction'),
     @('associativity'), and
     @('cut'),
     which capture the propositional calculus in [PDL:5],
     or for the inference rule @('from-axiom'),
     which makes every axiom in the set a theorem
     (see @(see provability-definition))."))
  (theoremp-proof-case
   proof
   :from-axiom t
   :from-builtin-formula-axiom nil
   :from-builtin-term-axiom nil
   :propositional t
   :expansion (theoremp-proof-propp proof.premise1-proof)
   :contraction (theoremp-proof-propp proof.premise1-proof)
   :associativity (theoremp-proof-propp proof.premise1-proof)
   :cut (and (theoremp-proof-propp proof.premise1-proof)
             (theoremp-proof-propp proof.premise2-proof))
   :instantiation nil
   :equality-func nil
   :induction nil)
  :measure (theoremp-proof-count proof))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define prop-theoremp-proof-validp ((proof theoremp-proofp)
                                    (axioms form-setp)
                                    (theorem formp))
  :returns (yes/no booleanp)
  :short "Check if a proof tree for a formula
          is valid and uses only propositional reasoning."
  (and (theoremp-proof-validp proof (form-set-fix axioms) (form-fix theorem))
       (theoremp-proof-propp proof)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk prop-theoremp ((axioms form-setp) (theorem formp))
  :returns (yes/no booleanp)
  :short "Check if a formula is a propositional theorem of a set of axioms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the case when there is a proof tree for the formula
     that is valid for the set of axioms
     and uses only propositional reasoning."))
  (exists (proof)
          (and (theoremp-proofp proof)
               (prop-theoremp-proof-validp proof axioms theorem)))
  ///
  (fty::deffixequiv-sk prop-theoremp
    :args ((axioms form-setp) (theorem formp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection propositional-soundness
  :short "Soundness of propositional reasoning
          with respect to propositional models."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every propositional theorem of a set of axioms
     is a propositional consequence of the axioms.")
   (xdoc::p
    "The proof is by induction on proof trees,
     showing that every model of the axioms is a model of the formula."))

  (local
   (defthm-theoremp-proof-validp-clique-flag
     (defthmd prop-form-modelp-when-theoremp-proof-validp
       (implies (and (theoremp-proof-validp proof _axioms _theorem)
                     (theoremp-proof-propp proof)
                     (prop-form-set-modelp model _axioms))
                (prop-form-modelp model _theorem))
       :flag theoremp-proof-validp)
     :skip-others t
     :hints
     (("Goal"
       :in-theory
       (enable* provability-definition-validp-defs
                theoremp-proof-propp
                prop-form-modelp
                prop-form-truth
                prop-form-truth-when-prop-form-set-modelp-and-in)))))

  (defruled prop-conseqp-when-prop-theoremp
    (implies (prop-theoremp axioms form)
             (prop-conseqp axioms form))
    :enable (prop-theoremp
             prop-theoremp-proof-validp
             prop-conseqp)
    :use (:instance prop-form-modelp-when-theoremp-proof-validp
                    (proof (prop-theoremp-witness axioms form))
                    (_axioms (form-set-fix axioms))
                    (_theorem (form-fix form))
                    (model (prop-conseqp-witness axioms form)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-proof-propp-of-constructors
  :short "Proof tree constructors that preserve propositional reasoning."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems below say that certain proof tree constructors
     preserve @(tsee theoremp-proof-propp).")
   (xdoc::p
    "The first six theorems are for the defining constructors.
     The other theorems are for certain derived constructors."))

  (defruled theoremp-proof-propp-of-theoremp-proof-from-axiom
    (theoremp-proof-propp (theoremp-proof-from-axiom axioms form))
    :expand (theoremp-proof-propp (theoremp-proof-from-axiom axioms form)))

  (defruled theoremp-proof-propp-of-theoremp-proof-propositional
    (theoremp-proof-propp (theoremp-proof-propositional axioms form))
    :expand (theoremp-proof-propp (theoremp-proof-propositional axioms form)))

  (defruled theoremp-proof-propp-of-theoremp-proof-expansion
    (equal (theoremp-proof-propp
            (theoremp-proof-expansion axioms form1 form2 proof))
           (theoremp-proof-propp proof))
    :expand (theoremp-proof-propp
             (theoremp-proof-expansion axioms form1 form2 proof)))

  (defruled theoremp-proof-propp-of-theoremp-proof-contraction
    (equal (theoremp-proof-propp
            (theoremp-proof-contraction axioms form proof))
           (theoremp-proof-propp proof))
    :expand (theoremp-proof-propp
             (theoremp-proof-contraction axioms form proof)))

  (defruled theoremp-proof-propp-of-theoremp-proof-associativity
    (equal (theoremp-proof-propp
            (theoremp-proof-associativity axioms form1 form2 form3 proof))
           (theoremp-proof-propp proof))
    :expand (theoremp-proof-propp
             (theoremp-proof-associativity axioms form1 form2 form3 proof)))

  (defruled theoremp-proof-propp-of-theoremp-proof-cut
    (equal (theoremp-proof-propp
            (theoremp-proof-cut axioms form1 form2 form3 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :expand (theoremp-proof-propp
             (theoremp-proof-cut axioms form1 form2 form3 proof1 proof2)))

  (defruled theoremp-proof-propp-of-theoremp-proof-or-comm
    (equal (theoremp-proof-propp
            (theoremp-proof-or-comm axioms form1 form2 proof))
           (theoremp-proof-propp proof))
    :enable (theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-cut
             theoremp-proof-propp-of-theoremp-proof-propositional))

  (defruled theoremp-proof-propp-of-theoremp-proof-expansion-right
    (equal (theoremp-proof-propp
            (theoremp-proof-expansion-right axioms form1 form2 proof))
           (theoremp-proof-propp proof))
    :enable (theoremp-proof-expansion-right
             theoremp-proof-propp-of-theoremp-proof-expansion
             theoremp-proof-propp-of-theoremp-proof-or-comm))

  (defruled theoremp-proof-propp-of-theoremp-proof-associativity-right
    (equal (theoremp-proof-propp
            (theoremp-proof-associativity-right
             axioms form1 form2 form3 proof))
           (theoremp-proof-propp proof))
    :enable (theoremp-proof-associativity-right
             theoremp-proof-propp-of-theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-associativity))

  (defruled theoremp-proof-propp-of-theoremp-proof-expansion-as-thm
    (theoremp-proof-propp
     (theoremp-proof-expansion-as-thm axioms form1 form2))
    :enable (theoremp-proof-expansion-as-thm
             theoremp-proof-propp-of-theoremp-proof-propositional
             theoremp-proof-propp-of-theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-expansion
             theoremp-proof-propp-of-theoremp-proof-associativity))

  (defruled theoremp-proof-propp-of-theoremp-proof-expansion-right-as-thm
    (theoremp-proof-propp
     (theoremp-proof-expansion-right-as-thm axioms form1 form2))
    :enable (theoremp-proof-expansion-right-as-thm
             theoremp-proof-propp-of-theoremp-proof-propositional
             theoremp-proof-propp-of-theoremp-proof-expansion-right
             theoremp-proof-propp-of-theoremp-proof-associativity-right))

  (defruled theoremp-proof-propp-of-theoremp-proof-disjunctive-syllogism
    (equal (theoremp-proof-propp
            (theoremp-proof-disjunctive-syllogism
             axioms form1 form2 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :enable (theoremp-proof-disjunctive-syllogism
             theoremp-proof-propp-of-theoremp-proof-expansion-right
             theoremp-proof-propp-of-theoremp-proof-cut
             theoremp-proof-propp-of-theoremp-proof-contraction))

  (defruled theoremp-proof-propp-of-theoremp-proof-or-elim
    (equal (theoremp-proof-propp
            (theoremp-proof-or-elim
             axioms form1 form2 form3 proof1 proof2 proof3))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)
                (theoremp-proof-propp proof3)))
    :enable (theoremp-proof-or-elim
             theoremp-proof-propp-of-theoremp-proof-cut
             theoremp-proof-propp-of-theoremp-proof-contraction))

  (defruled theoremp-proof-propp-of-theoremp-proof-or-mono
    (equal (theoremp-proof-propp
            (theoremp-proof-or-mono
             axioms form1 form2 form3 form4 proof1 proof2 proof3))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)
                (theoremp-proof-propp proof3)))
    :enable (theoremp-proof-or-mono
             theoremp-proof-propp-of-theoremp-proof-cut))

  (defruled theoremp-proof-propp-of-theoremp-proof-modus-ponens
    (equal (theoremp-proof-propp
            (theoremp-proof-modus-ponens axioms form1 form2 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :enable (theoremp-proof-modus-ponens
             theoremp-proof-propp-of-theoremp-proof-expansion-right
             theoremp-proof-propp-of-theoremp-proof-cut
             theoremp-proof-propp-of-theoremp-proof-contraction))

  (defruled theoremp-proof-propp-of-theoremp-proof-imp-refl
    (theoremp-proof-propp (theoremp-proof-imp-refl axioms form))
    :enable (theoremp-proof-imp-refl
             theoremp-proof-propp-of-theoremp-proof-propositional))

  (defruled theoremp-proof-propp-of-theoremp-proof-imp-trans
    (equal (theoremp-proof-propp
            (theoremp-proof-imp-trans axioms form1 form2 form3 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :enable (theoremp-proof-imp-trans
             theoremp-proof-propp-of-theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-cut))

  (defruled theoremp-proof-propp-of-theoremp-proof-not-not-intro
    (equal (theoremp-proof-propp
            (theoremp-proof-not-not-intro axioms form proof))
           (theoremp-proof-propp proof))
    :enable (theoremp-proof-not-not-intro
             theoremp-proof-propp-of-theoremp-proof-propositional
             theoremp-proof-propp-of-theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-modus-ponens))

  (defruled theoremp-proof-propp-of-theoremp-proof-not-not-intro-as-thm
    (theoremp-proof-propp (theoremp-proof-not-not-intro-as-thm axioms form))
    :enable (theoremp-proof-not-not-intro-as-thm
             theoremp-proof-propp-of-theoremp-proof-propositional
             theoremp-proof-propp-of-theoremp-proof-or-comm))

  (defruled theoremp-proof-propp-of-theoremp-proof-not-or-intro
    (equal (theoremp-proof-propp
            (theoremp-proof-not-or-intro axioms form1 form2 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :enable (theoremp-proof-not-or-intro
             theoremp-proof-propp-of-theoremp-proof-propositional
             theoremp-proof-propp-of-theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-associativity-right
             theoremp-proof-propp-of-theoremp-proof-disjunctive-syllogism))

  (defruled theoremp-proof-propp-of-theoremp-proof-or-imp-intro
    (equal (theoremp-proof-propp
            (theoremp-proof-or-imp-intro
             axioms form1 form2 form3 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :enable (theoremp-proof-or-imp-intro
             theoremp-proof-propp-of-theoremp-proof-propositional
             theoremp-proof-propp-of-theoremp-proof-or-comm
             theoremp-proof-propp-of-theoremp-proof-associativity-right
             theoremp-proof-propp-of-theoremp-proof-cut
             theoremp-proof-propp-of-theoremp-proof-imp-refl
             theoremp-proof-propp-of-theoremp-proof-expansion-as-thm
             theoremp-proof-propp-of-theoremp-proof-or-elim))

  (defruled theoremp-proof-propp-of-theoremp-proof-cases
    (equal (theoremp-proof-propp
            (theoremp-proof-cases axioms form1 form2 proof1 proof2))
           (and (theoremp-proof-propp proof1)
                (theoremp-proof-propp proof2)))
    :enable (theoremp-proof-cases
             theoremp-proof-propp-of-theoremp-proof-cut
             theoremp-proof-propp-of-theoremp-proof-contraction))

  (acl2::def-ruleset propositional-proof-propp-ruleset
    '(theoremp-proof-propp-of-theoremp-proof-from-axiom
      theoremp-proof-propp-of-theoremp-proof-propositional
      theoremp-proof-propp-of-theoremp-proof-expansion
      theoremp-proof-propp-of-theoremp-proof-contraction
      theoremp-proof-propp-of-theoremp-proof-associativity
      theoremp-proof-propp-of-theoremp-proof-cut
      theoremp-proof-propp-of-theoremp-proof-or-comm
      theoremp-proof-propp-of-theoremp-proof-expansion-right
      theoremp-proof-propp-of-theoremp-proof-associativity-right
      theoremp-proof-propp-of-theoremp-proof-expansion-as-thm
      theoremp-proof-propp-of-theoremp-proof-expansion-right-as-thm
      theoremp-proof-propp-of-theoremp-proof-disjunctive-syllogism
      theoremp-proof-propp-of-theoremp-proof-or-elim
      theoremp-proof-propp-of-theoremp-proof-or-mono
      theoremp-proof-propp-of-theoremp-proof-modus-ponens
      theoremp-proof-propp-of-theoremp-proof-imp-refl
      theoremp-proof-propp-of-theoremp-proof-imp-trans
      theoremp-proof-propp-of-theoremp-proof-not-not-intro
      theoremp-proof-propp-of-theoremp-proof-not-not-intro-as-thm
      theoremp-proof-propp-of-theoremp-proof-not-or-intro
      theoremp-proof-propp-of-theoremp-proof-or-imp-intro
      theoremp-proof-propp-of-theoremp-proof-cases)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-expansion-list-as-thm ((axioms form-setp)
                                              (form formp)
                                              (forms form-listp))
  :returns (proof theoremp-proofp)
  :short "Proof tree for the implication from a formula
          to a disjunction of formulas that include it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The disjunction is @(tsee form-or-list) of a list of formulas.
     If the list does not contain the formula, the result is irrelevant.")
   (xdoc::p
    "If the list consists of just the formula,
     @(tsee theoremp-imp-refl) applies.
     If the formula is the first one of a longer list,
     @(tsee theoremp-expansion-right-as-thm) applies.
     Otherwise, the implication from the formula
     to the disjunction of the rest of the list,
     obtained recursively,
     is extended to the first formula of the list
     via @(tsee theoremp-expansion-as-thm)
     and @(tsee theoremp-imp-trans)."))
  (b* (((when (or (endp forms) (endp (cdr forms))))
        ;; form ==> form, by reflexivity of implication:
        (theoremp-proof-imp-refl axioms form))
       (form1 (car forms))
       (disj (form-or-list (cdr forms)))
       ((when (equal (form-fix form) (form-fix form1)))
        ;; form ==> (form \/ disj), by expansion on the right as an implication:
        (theoremp-proof-expansion-right-as-thm axioms form disj))
       ;; form ==> disj, by recursion:
       (proof1 (theoremp-proof-expansion-list-as-thm axioms form (cdr forms)))
       ;; disj ==> (form1 \/ disj), by expansion as an implication:
       (proof2 (theoremp-proof-expansion-as-thm axioms form1 disj)))
    ;; form ==> (form1 \/ disj), by transitivity of implication:
    (theoremp-proof-imp-trans
     axioms form disj (form-or form1 disj) proof1 proof2))
  :verify-guards :after-returns

  ///

  (defruledl theoremp-proof-validp-of-theoremp-proof-expansion-list-as-thm-lemma
    (implies (and (form-setp axioms)
                  (formp form)
                  (form-listp forms)
                  (member-equal form forms))
             (theoremp-proof-validp
              (theoremp-proof-expansion-list-as-thm axioms form forms)
              axioms
              (form-imp form (form-or-list forms))))
    :induct t
    :enable form-or-list)

  (defret theoremp-proof-validp-of-theoremp-proof-expansion-list-as-thm
    (implies (and (form-setp axioms)
                  (formp form)
                  (form-listp forms)
                  (member-equal form forms))
             (equal (theoremp-proof-validp proof axioms theorem)
                    (equal theorem
                           (form-imp form (form-or-list forms)))))
    :hints
    (("Goal"
      :expand (form-or-list forms)
      :in-theory
      (enable
       theoremp-proof-validp-of-theoremp-proof-expansion-list-as-thm-lemma))))

  (defret theoremp-proof-propp-of-theoremp-proof-expansion-list-as-thm
    (theoremp-proof-propp proof)
    :hints
    (("Goal"
      :induct t
      :in-theory (enable* propositional-proof-propp-ruleset)))))

;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-or-list-subset-as-thm ((axioms form-setp)
                                              (forms1 form-listp)
                                              (forms2 form-listp))
  :guard (and (consp forms1) (consp forms2))
  :returns (proof theoremp-proofp)
  :short "Proof tree for the implication from a disjunction of formulas
          to a disjunction of formulas that include all of them."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two disjunctions are @(tsee form-or-list) of two lists of formulas.
     If the second list does not contain all the formulas of the first list,
     the result is irrelevant.")
   (xdoc::p
    "The first formula of the first list implies the second disjunction,
     via @(tsee theoremp-proof-expansion-list-as-thm).
     If the first list consists of just that formula, that is the result.
     Otherwise, the disjunction of the rest of the first list
     implies the second disjunction,
     via a proof tree obtained recursively,
     and @(tsee theoremp-or-imp-intro) applies."))
  (b* ((form (car forms1))
       (disj2 (form-or-list forms2))
       ;; form ==> disj2, by expansion to a list as an implication:
       (proof1 (theoremp-proof-expansion-list-as-thm axioms form forms2))
       ((when (or (endp forms1) (endp (cdr forms1)))) proof1)
       (disj1 (form-or-list (cdr forms1)))
       ;; disj1 ==> disj2, by recursion:
       (proof2 (theoremp-proof-or-list-subset-as-thm
                axioms (cdr forms1) forms2)))
    ;; (form \/ disj1) ==> disj2,
    ;; by introduction of implication from a disjunction:
    (theoremp-proof-or-imp-intro axioms form disj1 disj2 proof1 proof2))
  :verify-guards :after-returns

  ///

  (defruledl theoremp-proof-validp-of-theoremp-proof-or-list-subset-as-thm-lemma
    (implies (and (form-setp axioms)
                  (form-listp forms1)
                  (form-listp forms2)
                  (consp forms1)
                  (subsetp-equal forms1 forms2))
             (theoremp-proof-validp
              (theoremp-proof-or-list-subset-as-thm axioms forms1 forms2)
              axioms
              (form-imp (form-or-list forms1) (form-or-list forms2))))
    :induct t
    :enable form-or-list)

  (defret theoremp-proof-validp-of-theoremp-proof-or-list-subset-as-thm
    (implies (and (form-setp axioms)
                  (form-listp forms1)
                  (form-listp forms2)
                  (consp forms1)
                  (subsetp-equal forms1 forms2))
             (equal (theoremp-proof-validp proof axioms theorem)
                    (equal theorem
                           (form-imp (form-or-list forms1)
                                     (form-or-list forms2)))))
    :hints
    (("Goal"
      :expand (form-or-list forms1)
      :in-theory
      (enable
       theoremp-proof-validp-of-theoremp-proof-or-list-subset-as-thm-lemma))))

  (defret theoremp-proof-propp-of-theoremp-proof-or-list-subset-as-thm
    (theoremp-proof-propp proof)
    :hints
    (("Goal"
      :induct t
      :in-theory (enable* propositional-proof-propp-ruleset)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define prop-form-list-falsep ((forms form-listp) (interp prop-interpp))
  :returns (yes/no booleanp)
  :short "Check if all the formulas in a list are false
          under a propositional interpretation."
  (or (endp forms)
      (and (not (prop-form-truth (car forms) interp))
           (prop-form-list-falsep (cdr forms) interp)))

  ///

  (defruled prop-form-list-falsep-of-append
    (equal (prop-form-list-falsep (append forms1 forms2) interp)
           (and (prop-form-list-falsep forms1 interp)
                (prop-form-list-falsep forms2 interp)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-literalp ((form formp))
  :returns (yes/no booleanp)
  :short "Check if a formula is a literal,
          i.e. an atomic formula or the negation of an atomic formula."
  (form-case form
             :eq t
             :not (form-case form.arg :eq)
             :or nil))

;;;;;;;;;;;;;;;;;;;;

(define form-literal-listp ((forms form-listp))
  :returns (yes/no booleanp)
  :short "Check if all the formulas in a list are literals."
  (or (endp forms)
      (and (form-literalp (car forms))
           (form-literal-listp (cdr forms))))

  ///

  (defruled form-literalp-when-member-equal-of-form-literal-listp
    (implies (and (form-literal-listp forms)
                  (member-equal form forms))
             (form-literalp form))
    :induct t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-list-clashes ((forms1 form-listp) (forms2 form-listp))
  :returns (clashes form-listp)
  :short "Atomic formulas in a list whose negations are in another list."
  (b* (((when (endp forms1)) nil)
       (form (form-fix (car forms1)))
       (clashes (form-list-clashes (cdr forms1) forms2)))
    (if (and (form-case form :eq)
             (member-equal (form-not form) (form-list-fix forms2)))
        (cons form clashes)
      clashes))

  ///

  (defruled member-equal-of-form-list-clashes
    (implies (and (form-listp forms1)
                  (form-listp forms2))
             (iff (member-equal form (form-list-clashes forms1 forms2))
                  (and (member-equal form forms1)
                       (form-case form :eq)
                       (member-equal (form-not form) forms2))))
    :induct t)

  (defruled member-equal-of-car-of-form-list-clashes
    (implies (and (form-listp forms)
                  (consp (form-list-clashes forms forms)))
             (and (member-equal (car (form-list-clashes forms forms))
                                forms)
                  (member-equal (form-not
                                 (car (form-list-clashes forms forms)))
                                forms)))
    :use (:instance member-equal-of-form-list-clashes
                    (form (car (form-list-clashes forms forms)))
                    (forms1 forms)
                    (forms2 forms))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-list-negated-atoms ((forms form-listp))
  :returns (atoms formatom-setp)
  :short "Set of the atomic formulas
          whose negations are in a list of formulas."
  (b* (((when (endp forms)) nil)
       (form (form-fix (car forms)))
       (atoms (form-list-negated-atoms (cdr forms))))
    (form-case form
               :eq atoms
               :not (form-case form.arg
                               :eq (set::insert (formatom form.arg.lhs
                                                          form.arg.rhs)
                                                atoms)
                               :not atoms
                               :or atoms)
               :or atoms))
  :verify-guards :after-returns

  ///

  (defruled in-of-form-list-negated-atoms
    (implies (form-listp forms)
             (iff (set::in (formatom lhs rhs) (form-list-negated-atoms forms))
                  (member-equal (form-not (form-eq lhs rhs)) forms)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection prop-form-list-falsep-of-literals
  :short "A list of literals without clashes is false
          under the propositional interpretation
          that makes true exactly the atomic formulas
          whose negations are in the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "An atomic formula in the list is false
     because its negation is not in the list, there being no clashes.
     The negation of an atomic formula in the list is false
     because the atomic formula is true."))

  (defruledl not-prop-form-truth-when-member-equal-of-literals
    (implies (and (form-listp lits)
                  (form-literal-listp lits)
                  (not (consp (form-list-clashes lits lits)))
                  (formp lit)
                  (member-equal lit lits))
             (not (prop-form-truth
                   lit (prop-interp (form-list-negated-atoms lits)))))
    :enable (prop-form-truth
             form-literalp
             in-of-form-list-negated-atoms)
    :use ((:instance member-equal-of-form-list-clashes
                     (form lit)
                     (forms1 lits)
                     (forms2 lits))
          (:instance form-literalp-when-member-equal-of-form-literal-listp
                     (form lit)
                     (forms lits))))

  (defruledl prop-form-list-falsep-when-subsetp-equal-of-literals
    (implies (and (form-listp lits)
                  (form-literal-listp lits)
                  (not (consp (form-list-clashes lits lits)))
                  (form-listp forms)
                  (subsetp-equal forms lits))
             (prop-form-list-falsep
              forms (prop-interp (form-list-negated-atoms lits))))
    :induct t
    :enable (prop-form-list-falsep
             not-prop-form-truth-when-member-equal-of-literals))

  (defruled prop-form-list-falsep-of-literals
    (implies (and (form-listp lits)
                  (form-literal-listp lits)
                  (not (consp (form-list-clashes lits lits))))
             (prop-form-list-falsep
              lits (prop-interp (form-list-negated-atoms lits))))
    :enable prop-form-list-falsep-when-subsetp-equal-of-literals))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-list-size ((forms form-listp))
  :returns (size natp)
  :short "Sum of the sizes of the formulas in a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the measure of @(tsee prop-prove)."))
  (cond ((endp forms) 0)
        (t (+ (form-count (car forms))
              (form-list-size (cdr forms))))))

;;;;;;;;;;;;;;;;;;;;

(define prop-prove ((axioms form-setp)
                    (forms form-listp)
                    (lits form-listp))
  :guard (or (consp forms) (consp lits))
  :returns (mv (yes/no booleanp)
               (proof theoremp-proofp)
               (interp prop-interpp))
  :short "Prove a disjunction of formulas via propositional reasoning,
          or find a propositional interpretation
          under which the formulas are false."
  :long
  (xdoc::topstring
   (xdoc::p
    "The disjunction is @(tsee form-or-list) of
     the formulas in @('forms') followed by the ones in @('lits');
     there must be at least one formula.
     If the first result is @('t'),
     the second result is a proof tree for the disjunction
     that uses only propositional reasoning.
     If the first result is @('nil'),
     and @('lits') consists of literals,
     the third result is an interpretation
     under which all the formulas in @('forms') and @('lits') are false.
     The second result is irrelevant if the first result is @('nil'),
     and the third result is irrelevant if the first result is @('t').")
   (xdoc::p
    "The formulas in @('forms') are examined one at a time.
     A literal is moved to @('lits'),
     and the proof tree for the resulting disjunction
     is turned into one for the initial disjunction
     via @(tsee theoremp-proof-or-list-subset-as-thm)
     and @(tsee theoremp-modus-ponens).
     A disjunction is replaced with its two disjuncts,
     and the proof tree for the resulting disjunction
     is turned into one for the initial disjunction
     via the defining rule @('associativity').
     The negation of a negation is replaced with the negated formula,
     and the proof tree for the resulting disjunction
     is turned into one for the initial disjunction
     via @(tsee theoremp-or-mono)
     with @(tsee theoremp-not-not-intro-as-thm)
     and @(tsee theoremp-imp-refl).
     The negation of a disjunction is replaced
     first with the negation of the left disjunct,
     and then with the negation of the right disjunct:
     the proof trees for the two resulting disjunctions,
     which are implications,
     are turned into one for the initial disjunction
     via @(tsee theoremp-or-imp-intro);
     if either of the two resulting disjunctions cannot be proved,
     the interpretation found for it also works for the initial disjunction.")
   (xdoc::p
    "If the formula under examination is the only one,
     the disjunctions above are single formulas:
     nothing has to be done for a disjunction,
     @(tsee theoremp-not-not-intro) applies to the negation of a negation,
     and @(tsee theoremp-not-or-intro) applies
     to the negation of a disjunction.")
   (xdoc::p
    "When no formulas are left in @('forms'),
     if @('lits') contains an atomic formula and its negation,
     each of the two implies the disjunction,
     via @(tsee theoremp-proof-expansion-list-as-thm),
     and the disjunction follows via @(tsee theoremp-cases).
     Otherwise, the interpretation that makes true exactly
     the atomic formulas whose negations are in @('lits')
     is returned
     (see @(see prop-form-list-falsep-of-literals))."))
  (b* ((axioms (form-set-fix axioms))
       (forms (form-list-fix forms))
       (lits (form-list-fix lits))
       (irr-interp (prop-interp nil))
       ((when (endp forms))
        (b* ((clashes (form-list-clashes lits lits))
             ((unless (consp clashes))
              (mv nil
                  (theoremp-proof-imp-refl axioms (car lits))
                  (prop-interp (form-list-negated-atoms lits))))
             (form (car clashes))
             (disj (form-or-list lits))
             ;; form ==> disj, by expansion to a list as an implication:
             (proof1 (theoremp-proof-expansion-list-as-thm axioms form lits))
             ;; ~form ==> disj, by expansion to a list as an implication:
             (proof2 (theoremp-proof-expansion-list-as-thm
                      axioms (form-not form) lits)))
          ;; disj, by cases:
          (mv t
              (theoremp-proof-cases axioms form disj proof1 proof2)
              irr-interp)))
       (form (car forms))
       (rest (cdr forms))
       (others (append rest lits))
       ((when (form-literalp form))
        (b* (((mv yes/no proof interp)
              (prop-prove axioms rest (cons form lits)))
             ((unless yes/no) (mv nil proof interp))
             ;; proof is for disj1:
             (forms1 (append rest (cons form lits)))
             (disj1 (form-or-list forms1))
             (forms2 (cons form others))
             (disj2 (form-or-list forms2))
             ;; disj1 ==> disj2, by inclusion of disjuncts as an implication:
             (proof1 (theoremp-proof-or-list-subset-as-thm
                      axioms forms1 forms2)))
          ;; disj2, by modus ponens:
          (mv t
              (theoremp-proof-modus-ponens axioms disj1 disj2 proof proof1)
              irr-interp)))
       ((when (form-case form :or))
        (b* ((form1 (form-or->arg1 form))
             (form2 (form-or->arg2 form))
             ((mv yes/no proof interp)
              (prop-prove axioms (list* form1 form2 rest) lits))
             ((unless yes/no) (mv nil proof interp))
             ;; proof is for form1 \/ form2 if there are no other formulas:
             ((unless (consp others)) (mv t proof irr-interp))
             ;; proof is for form1 \/ (form2 \/ disj) otherwise:
             (disj (form-or-list others)))
          ;; (form1 \/ form2) \/ disj, by associativity:
          (mv t
              (theoremp-proof-associativity axioms form1 form2 disj proof)
              irr-interp)))
       ;; form is the negation of a negation or of a disjunction:
       (arg (form-not->arg form))
       ((when (form-case arg :not))
        (b* ((form1 (form-not->arg arg))
             ((mv yes/no proof interp)
              (prop-prove axioms (cons form1 rest) lits))
             ((unless yes/no) (mv nil proof interp))
             ;; proof is for form1 if there are no other formulas:
             ((unless (consp others))
              ;; ~~form1, by introduction of double negation:
              (mv t
                  (theoremp-proof-not-not-intro axioms form1 proof)
                  irr-interp))
             ;; proof is for form1 \/ disj otherwise:
             (disj (form-or-list others))
             ;; form1 ==> ~~form1,
             ;; by introduction of double negation as an implication:
             (proof1 (theoremp-proof-not-not-intro-as-thm axioms form1))
             ;; disj ==> disj, by reflexivity of implication:
             (proof2 (theoremp-proof-imp-refl axioms disj)))
          ;; ~~form1 \/ disj, by monotonicity of disjunction:
          (mv t
              (theoremp-proof-or-mono
               axioms
               form1
               disj
               (form-not (form-not form1))
               disj
               proof
               proof1
               proof2)
              irr-interp)))
       ;; arg is a disjunction:
       (form1 (form-or->arg1 arg))
       (form2 (form-or->arg2 arg))
       ((mv yes/no proof1 interp)
        (prop-prove axioms (cons (form-not form1) rest) lits))
       ((unless yes/no) (mv nil proof1 interp))
       ((mv yes/no proof2 interp)
        (prop-prove axioms (cons (form-not form2) rest) lits))
       ((unless yes/no) (mv nil proof2 interp))
       ;; proof1 is for ~form1 and proof2 is for ~form2
       ;; if there are no other formulas:
       ((unless (consp others))
        ;; ~(form1 \/ form2), by introduction of negated disjunction:
        (mv t
            (theoremp-proof-not-or-intro axioms form1 form2 proof1 proof2)
            irr-interp))
       ;; proof1 is for form1 ==> disj and proof2 is for form2 ==> disj
       ;; otherwise:
       (disj (form-or-list others)))
    ;; ~(form1 \/ form2) \/ disj,
    ;; by introduction of implication from a disjunction:
    (mv t
        (theoremp-proof-or-imp-intro axioms form1 form2 disj proof1 proof2)
        irr-interp))
  :measure (form-list-size forms)
  :hints (("Goal" :in-theory (enable form-list-size
                                     form-count
                                     form-literalp)))
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable form-literalp)))

  ///

  (defret prop-theoremp-proof-validp-of-prop-prove
    (implies (and (form-setp axioms)
                  (form-listp forms)
                  (form-listp lits)
                  yes/no)
             (prop-theoremp-proof-validp
              proof axioms (form-or-list (append forms lits))))
    :hints
    (("Goal"
      :induct t
      :in-theory (enable* propositional-proof-validp-ruleset
                          propositional-proof-propp-ruleset
                          prop-theoremp-proof-validp
                          form-or-list
                          form-literalp
                          member-equal-of-car-of-form-list-clashes))))

  (defret prop-form-list-falsep-of-prop-prove
    (implies (and (form-listp lits)
                  (form-literal-listp lits)
                  (not yes/no))
             (prop-form-list-falsep (append forms lits) interp))
    :hints
    (("Goal"
      :induct t
      :expand ((:free (interp) (prop-form-truth (car forms) interp))
               (:free (interp)
                (prop-form-truth (form-not->arg (car forms)) interp)))
      :in-theory (enable prop-form-list-falsep
                         prop-form-list-falsep-of-append
                         prop-form-list-falsep-of-literals
                         form-literalp
                         form-literal-listp
                         prop-form-truth-of-form-not)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-imp-set ((antecedents form-setp) (consequent formp))
  :returns (form formp)
  :short "Implication from a set of formulas to a formula."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a right-associated nest of implications
     from the antecedents, in the order of the set, to the consequent.
     If there are no antecedents, it is just the consequent."))
  (cond ((set::emptyp (form-set-fix antecedents)) (form-fix consequent))
        (t (form-imp (set::head antecedents)
                     (form-imp-set (set::tail antecedents) consequent))))
  :prepwork ((local (in-theory (enable emptyp-of-form-set-fix))))
  :verify-guards :after-returns

  ///

  (defruled prop-form-truth-of-form-imp-set
    (equal (prop-form-truth (form-imp-set forms form) interp)
           (or (not (prop-form-set-modelp interp forms))
               (prop-form-truth form interp)))
    :induct t
    :enable (form-imp
             prop-form-set-modelp
             prop-form-modelp
             prop-form-truth-of-form-not
             prop-form-truth-of-form-or)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-detach-axioms ((axioms form-setp)
                                      (forms form-setp)
                                      (form formp)
                                      (proof theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for the consequent of
          an implication whose antecedents are axioms."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication is @(tsee form-imp-set)
     of a subset of the axioms and of the consequent.
     The antecedents are detached one at a time
     from the proof tree for the implication,
     via @(tsee theoremp-modus-ponens)
     and the defining rule @('from-axiom')."))
  (b* ((axioms (form-set-fix axioms))
       ((when (set::emptyp (form-set-fix forms))) (theoremp-proof-fix proof))
       (form1 (set::head forms))
       (forms1 (set::tail forms))
       ;; form1, by the fact that it is an axiom:
       (proof1 (theoremp-proof-from-axiom axioms form1))
       ;; (form-imp-set forms1 form), by modus ponens:
       (proof (theoremp-proof-modus-ponens
               axioms form1 (form-imp-set forms1 form) proof1 proof)))
    (theoremp-proof-detach-axioms axioms forms1 form proof))
  :prepwork ((local (in-theory (enable emptyp-of-form-set-fix))))

  ///

  (defruledl subset-of-tail-when-subset
    (implies (set::subset forms1 forms2)
             (set::subset (set::tail forms1) forms2))
    :use (:instance set::subset-transitive
                    (acl2::x (set::tail forms1))
                    (acl2::y forms1)
                    (acl2::z forms2)))

  (defret theoremp-proof-validp-of-theoremp-proof-detach-axioms
    (implies (and (form-setp axioms)
                  (set::subset forms axioms)
                  (theoremp-proof-validp
                   proof axioms (form-imp-set forms form)))
             (theoremp-proof-validp new-proof axioms (form-fix form)))
    :hints
    (("Goal"
      :induct t
      :in-theory (enable* propositional-proof-validp-ruleset
                          form-imp-set
                          set::subset-in
                          subset-of-tail-when-subset))))

  (defret theoremp-proof-propp-of-theoremp-proof-detach-axioms
    (implies (theoremp-proof-propp proof)
             (theoremp-proof-propp new-proof))
    :hints
    (("Goal"
      :induct t
      :in-theory (enable* propositional-proof-propp-ruleset)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection propositional-completeness
  :short "Completeness of propositional reasoning
          with respect to propositional models."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every propositional consequence of a set of axioms
     is a propositional theorem of the axioms.")
   (xdoc::p
    "First, a propositional consequence of the empty set,
     i.e. a formula that is true under every interpretation,
     is a propositional theorem of any set of axioms:
     @(tsee prop-prove), applied to the formula,
     cannot return an interpretation under which the formula is false;
     thus, it returns a proof tree for the formula.")
   (xdoc::p
    "Then, if a formula is a propositional consequence of a set of axioms,
     the implication from the axioms to the formula
     (see @(tsee form-imp-set))
     is true under every interpretation,
     and is therefore a propositional theorem of the axioms;
     the axioms are detached from its proof tree
     via @(tsee theoremp-proof-detach-axioms)."))

  (defruledl prop-theoremp-when-prop-conseqp-of-nil
    (implies (and (form-setp axioms)
                  (formp form)
                  (prop-conseqp nil form))
             (prop-theoremp axioms form))
    :use ((:instance prop-theoremp-proof-validp-of-prop-prove
                     (forms (list form))
                     (lits nil))
          (:instance prop-form-list-falsep-of-prop-prove
                     (forms (list form))
                     (lits nil))
          (:instance prop-conseqp-necc
                     (forms nil)
                     (model (mv-nth 2 (prop-prove axioms (list form) nil))))
          (:instance prop-theoremp-suff
                     (proof (mv-nth 1 (prop-prove axioms (list form) nil)))
                     (theorem form)))
    :enable (prop-form-modelp
             prop-form-set-modelp
             prop-form-list-falsep
             form-or-list))

  (defruledl prop-theoremp-when-prop-conseqp-lemma
    (implies (and (form-setp axioms)
                  (prop-conseqp axioms form))
             (prop-theoremp axioms form))
    :use ((:instance prop-theoremp-when-prop-conseqp-of-nil
                     (form (form-imp-set axioms form)))
          (:instance prop-conseqp-necc
                     (forms axioms)
                     (model (prop-conseqp-witness
                             nil (form-imp-set axioms form))))
          (:instance prop-theoremp-suff
                     (proof (theoremp-proof-detach-axioms
                             axioms
                             axioms
                             form
                             (prop-theoremp-witness
                              axioms (form-imp-set axioms form))))
                     (theorem form)))
    :enable (prop-conseqp
             prop-theoremp
             prop-theoremp-proof-validp
             prop-form-modelp
             prop-form-truth-of-form-imp-set))

  (defruled prop-theoremp-when-prop-conseqp
    (implies (prop-conseqp axioms form)
             (prop-theoremp axioms form))
    :use (:instance prop-theoremp-when-prop-conseqp-lemma
                    (axioms (form-set-fix axioms)))))
