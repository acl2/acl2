; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "provability")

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
  :measure (form-count form))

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
