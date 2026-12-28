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
     but it has a propositional structure.
     We define notions of propositional interpretations and models,
     and we prove soundness and completeness
     of the propositional fragment of the logic.")
   (xdoc::p
    "We also prove that the theorems of the whole logic
     are closed under propositional consequence.
     This goes beyond the completeness of the propositional fragment,
     because the theorems may be proved by any means,
     not just by propositional reasoning.
     It is an important meta theorem:
     it justifies every inference
     that only depends on the propositional structure of the formulas,
     without the need to derive it from the inference rules.
     It is similar to what the literature sometimes calls
     the `tautology theorem'."))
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

(std::deflist prop-form-list-falsep (x interp)
  :guard (and (form-listp x) (prop-interpp interp))
  :short "Check if all the formulas in a list are false
          under a propositional interpretation."
  (prop-form-truth x interp)
  :negatedp t
  ///
  (fty::deffixequiv prop-form-list-falsep
    :args ((x form-listp) (interp prop-interpp))))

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
    :enable prop-form-modelp)

  (defruled prop-form-truth-of-form-imp-set
    (equal (prop-form-truth (form-imp-set forms form) interp)
           (or (not (prop-form-set-modelp interp forms))
               (prop-form-truth form interp)))
    :induct t
    :enable (form-imp-set
             form-imp
             prop-form-modelp
             prop-form-truth-of-form-not
             prop-form-truth-of-form-or)))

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

;;;;;;;;;;;;;;;;;;;;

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

  (defruled theoremp-proof-propp-of-theoremp-proof-detach-axioms
    (implies (theoremp-proof-propp proof)
             (theoremp-proof-propp
              (theoremp-proof-detach-axioms axioms forms form proof)))
    :induct t
    :enable (theoremp-proof-detach-axioms
             theoremp-proof-propp-of-theoremp-proof-from-axiom
             theoremp-proof-propp-of-theoremp-proof-modus-ponens))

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

  (defruled theoremp-proof-propp-of-theoremp-proof-or-list-from-member-as-thm
    (theoremp-proof-propp
     (theoremp-proof-or-list-from-member-as-thm axioms form forms))
    :induct t
    :enable (theoremp-proof-or-list-from-member-as-thm
             theoremp-proof-propp-of-theoremp-proof-imp-refl
             theoremp-proof-propp-of-theoremp-proof-expansion-right-as-thm
             theoremp-proof-propp-of-theoremp-proof-expansion-as-thm
             theoremp-proof-propp-of-theoremp-proof-imp-trans))

  (defruled theoremp-proof-propp-of-theoremp-proof-or-list-from-subset-as-thm
    (theoremp-proof-propp
     (theoremp-proof-or-list-from-subset-as-thm axioms forms1 forms2))
    :induct t
    :enable (theoremp-proof-or-list-from-subset-as-thm
             theoremp-proof-propp-of-theoremp-proof-or-list-from-member-as-thm
             theoremp-proof-propp-of-theoremp-proof-or-imp-intro))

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
      theoremp-proof-propp-of-theoremp-proof-detach-axioms
      theoremp-proof-propp-of-theoremp-proof-imp-refl
      theoremp-proof-propp-of-theoremp-proof-imp-trans
      theoremp-proof-propp-of-theoremp-proof-not-not-intro
      theoremp-proof-propp-of-theoremp-proof-not-not-intro-as-thm
      theoremp-proof-propp-of-theoremp-proof-not-or-intro
      theoremp-proof-propp-of-theoremp-proof-or-imp-intro
      theoremp-proof-propp-of-theoremp-proof-cases
      theoremp-proof-propp-of-theoremp-proof-or-list-from-member-as-thm
      theoremp-proof-propp-of-theoremp-proof-or-list-from-subset-as-thm)))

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
    :args ((axioms form-setp) (theorem formp)))

  (defruled theoremp-when-prop-theoremp
    (implies (and (form-setp axioms)
                  (formp form)
                  (prop-theoremp axioms form))
             (theoremp axioms form))
    :enable (prop-theoremp-proof-validp
             theoremp-when-proof-validp)))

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

(define prop-literal-clashes ((lits1 form-listp) (lits2 form-listp))
  :guard (and (form-list-literalp lits1)
              (form-list-literalp lits2))
  :returns (clashes form-listp)
  :short "Atomic formulas in a list of literals
          whose negations are in another list of literals."
  (b* (((when (endp lits1)) nil)
       (lit (form-fix (car lits1)))
       (clashes (prop-literal-clashes (cdr lits1) lits2)))
    (if (and (form-case lit :eq)
             (member-equal (form-not lit) (form-list-fix lits2)))
        (cons lit clashes)
      clashes))

  ///

  (defruled member-equal-of-prop-literal-clashes
    (implies (and (form-listp lits1)
                  (form-listp lits2))
             (iff (member-equal form (prop-literal-clashes lits1 lits2))
                  (and (member-equal form lits1)
                       (form-case form :eq)
                       (member-equal (form-not form) lits2))))
    :induct t)

  (defruled member-equal-of-car-of-prop-literal-clashes
    (implies (and (form-listp lits)
                  (consp (prop-literal-clashes lits lits)))
             (and (member-equal (car (prop-literal-clashes lits lits))
                                lits)
                  (member-equal (form-not
                                 (car (prop-literal-clashes lits lits)))
                                lits)))
    :use (:instance member-equal-of-prop-literal-clashes
                    (form (car (prop-literal-clashes lits lits)))
                    (lits1 lits)
                    (lits2 lits))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define formatoms-negated-in-literals ((lits form-listp))
  :guard (form-list-literalp lits)
  :returns (atoms formatom-setp)
  :short "Set of the atomic formulas
          whose negations are in a list of literals."
  (b* (((when (endp lits)) nil)
       (form (form-fix (car lits)))
       (atoms (formatoms-negated-in-literals (cdr lits))))
    (form-case form
               :eq atoms
               :not (form-case form.arg
                               :eq (set::insert (formatom form.arg.lhs
                                                          form.arg.rhs)
                                                atoms)
                               :not (impossible)
                               :or (impossible))
               :or (impossible)))
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable form-literalp)))

  ///

  (defruled in-of-formatoms-negated-in-literals
    (implies (and (form-listp lits)
                  (form-list-literalp lits))
             (iff (set::in (formatom lhs rhs)
                           (formatoms-negated-in-literals lits))
                  (member-equal (form-not (form-eq lhs rhs)) lits)))
    :induct t
    :enable form-literalp))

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
                  (form-list-literalp lits)
                  (not (consp (prop-literal-clashes lits lits)))
                  (member-equal lit lits))
             (not (prop-form-truth
                   lit (prop-interp (formatoms-negated-in-literals lits)))))
    :enable (prop-form-truth
             form-literalp
             in-of-formatoms-negated-in-literals)
    :disable form-literalp-when-member-equal-of-form-list-literalp
    :use ((:instance member-equal-of-prop-literal-clashes
                     (form lit)
                     (lits1 lits)
                     (lits2 lits))
          (:instance form-literalp-when-member-equal-of-form-list-literalp
                     (a lit)
                     (x lits))))

  (defruledl prop-form-list-falsep-when-subsetp-equal-of-literals
    (implies (and (form-listp lits)
                  (form-list-literalp lits)
                  (not (consp (prop-literal-clashes lits lits)))
                  (subsetp-equal lits0 lits))
             (prop-form-list-falsep
              lits0 (prop-interp (formatoms-negated-in-literals lits))))
    :induct t
    :enable (prop-form-list-falsep
             not-prop-form-truth-when-member-equal-of-literals))

  (defruled prop-form-list-falsep-of-literals
    (implies (and (form-listp lits)
                  (form-list-literalp lits)
                  (not (consp (prop-literal-clashes lits lits))))
             (prop-form-list-falsep
              lits (prop-interp (formatoms-negated-in-literals lits))))
    :enable prop-form-list-falsep-when-subsetp-equal-of-literals))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define prop-prove ((axioms form-setp)
                    (forms form-listp)
                    (lits form-listp))
  :guard (and (or (consp forms) (consp lits))
              (form-list-literalp lits))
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
     the third result is an interpretation
     under which all the formulas in @('forms') and @('lits') are false.
     The second result is irrelevant if the first result is @('nil'),
     and the third result is irrelevant if the first result is @('t').")
   (xdoc::p
    "The formulas in @('forms') are examined one at a time.
     A literal is moved to @('lits'),
     and the proof tree for the resulting disjunction
     is turned into one for the initial disjunction
     via @(tsee theoremp-or-list-from-subset-as-thm)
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
     via @(tsee theoremp-or-list-from-member-as-thm),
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
        (b* ((clashes (prop-literal-clashes lits lits))
             ((unless (consp clashes))
              (mv nil
                  (theoremp-proof-imp-refl axioms (car lits))
                  (prop-interp (formatoms-negated-in-literals lits))))
             (form (car clashes))
             (disj (form-or-list lits))
             ;; form ==> disj, by disjunction from a member as an implication:
             (proof1 (theoremp-proof-or-list-from-member-as-thm
                      axioms form lits))
             ;; ~form ==> disj, by disjunction from a member as an implication:
             (proof2 (theoremp-proof-or-list-from-member-as-thm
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
             ;; disj1 ==> disj2, by disjunction from a subset as an implication:
             (proof1 (theoremp-proof-or-list-from-subset-as-thm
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
  :measure (form-list-count forms)
  :hints (("Goal" :in-theory (enable form-list-count
                                     form-count
                                     form-literalp)))
  :verify-guards :after-returns
  :guard-hints
  (("Goal" :in-theory (enable form-literalp
                              member-equal-of-car-of-prop-literal-clashes)))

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
                          member-equal-of-car-of-prop-literal-clashes))))

  (defret prop-form-list-falsep-of-prop-prove
    (implies (and (form-listp lits)
                  (form-list-literalp lits)
                  (not yes/no))
             (prop-form-list-falsep (append forms lits) interp))
    :hints
    (("Goal"
      :induct t
      :expand ((:free (interp) (prop-form-truth (car forms) interp))
               (:free (interp)
                (prop-form-truth (form-not->arg (car forms)) interp)))
      :in-theory (enable prop-form-list-falsep
                         prop-form-list-falsep-of-literals
                         form-literalp
                         prop-form-truth-of-form-not)))))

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
     via @(tsee theoremp-detach-axioms)."))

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
             prop-form-truth-of-form-imp-set
             theoremp-proof-propp-of-theoremp-proof-detach-axioms))

  (defruled prop-theoremp-when-prop-conseqp
    (implies (prop-conseqp axioms form)
             (prop-theoremp axioms form))
    :use (:instance prop-theoremp-when-prop-conseqp-lemma
                    (axioms (form-set-fix axioms)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection propositional-closure
  :short "Closure of provability under propositional consequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the formulas in a list are theorems of a set of axioms,
     every propositional consequence of the set of those formulas
     is also a theorem of the set of axioms.
     The theorems are those of the whole logic,
     not just the propositional ones.")
   (xdoc::p
    "By @(see propositional-completeness),
     the propositional consequence is a propositional theorem,
     and thus a theorem,
     of the set of those formulas;
     by @(see provability-transitivity),
     it is a theorem of the set of axioms."))

  (defruled theoremp-when-theoremsp-and-prop-conseqp
    (implies (and (formp form)
                  (theoremsp axioms theorems)
                  (prop-conseqp (set::mergesort theorems) form))
             (theoremp axioms form))
    :use ((:instance prop-theoremp-when-prop-conseqp
                     (axioms (set::mergesort theorems)))
          (:instance theoremp-when-prop-theoremp
                     (axioms (set::mergesort theorems)))
          theoremp-trans)
    :enable (form-setp-of-mergesort
             form-setp-and-form-listp-when-theoremsp)))
