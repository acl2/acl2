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

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ propositional-rules
  :parents (logic)
  :short "Derived inference rules related to propositional reasoning."
  :long
  (xdoc::topstring
   (xdoc::p
    "We prove some derived inference rules that correspond to
     propositional reasoning patterns.
     We do that at the level of formulas;
     we plan to do that also at the level of terms.")
   (xdoc::p
    "Formulas only have negation and disjunction
     as propositional connectives (see @(see logic-syntax)),
     with conjunction, implication, and equivalence
     defined as abbreviations (see @(see logic-abbreviations)).
     Accordingly, the defining rules of provability
     that concern propositional reasoning,
     namely
     @('propositional'),
     @('expansion'),
     @('contraction'),
     @('associativity'),
     and @('cut')
     (see @(see provability-definition)),
     are only about negation and disjunction.
     From these, we derive rules for all five connectives:
     commutativity and associativity,
     introduction and elimination,
     modus ponens and other classical rules,
     De Morgan's laws,
     distributivity,
     and so on.")
   (xdoc::p
    "Each derived rule is a theorem saying that,
     if certain formulas are theorems (the premises of the rule),
     then a certain formula is a theorem (the conclusion of the rule),
     with the same axioms.
     Like the rules in @(see provability-stronger-rules),
     the derived rules have only the type hypotheses that they need:
     that a formula variable is a formula
     when it is the conclusion of the rule,
     and that the axioms are a set of formulas
     when the rule has no premises.")
   (xdoc::p
    "The documentation of each rule sketches its derivation
     from the defining rules and from the rules that precede it.
     In those sketches,
     words like `cut', `expanded', `contracted', and `associativity'
     refer to the defining rules
     @('cut'), @('expansion'), @('contraction'), and @('associativity'),
     and the `propositional axiom' for a formula
     is the conclusion of the defining rule @('propositional')
     for that formula,
     i.e. the disjunction of the negation of the formula with the formula.")
   (xdoc::p
    "The rules are grouped as follows:
     disjunction;
     implication;
     negation;
     conjunction;
     distributivity and absorption;
     implication combined with conjunction and disjunction;
     De Morgan's laws;
     contradiction and excluded middle;
     equivalence.")
   (xdoc::p
    "Some rules also have an implication form,
     named by adding @('-as-thm') to the name of the rule.
     The implication form has no premises:
     the premises of the rule become the antecedents of an implication,
     nested if there is more than one,
     whose consequent is the conclusion of the rule.
     For example, in the notation of @(see provability),
     @(tsee theoremp-and-elim-left) says that
     if @($\\Phi \\vdash \\phi_1 \\wedge \\phi_2$)
     then @($\\Phi \\vdash \\phi_1$),
     while @(tsee theoremp-and-elim-left-as-thm) says that
     @($\\Phi \\vdash (\\phi_1 \\wedge \\phi_2) \\rightarrow \\phi_1$);
     and @(tsee theoremp-and-intro-as-thm),
     whose rule has two premises, says that
     @($\\Phi \\vdash \\phi_1 \\rightarrow
        (\\phi_2 \\rightarrow (\\phi_1 \\wedge \\phi_2))$).")
   (xdoc::p
    "A rule follows from its implication form
     via @(tsee theoremp-modus-ponens).
     An implication form does not follow from its rule,
     and is derived on its own:
     the logic has no general deduction theorem,
     because of the @('instantiation') inference rule
     (all axioms and theorems are implicitly universally quantified).
     An implication form can be applied to a part of a theorem,
     which a rule cannot:
     for example, @(tsee theoremp-or-mono) applies implications
     to the disjuncts of a disjunction.
     When only the first premise of a rule becomes an antecedent,
     and the other premises remain,
     the name has @('-as-imp') instead:
     in @(tsee theoremp-or-mono-as-imp),
     only the disjunction premise of @(tsee theoremp-or-mono)
     becomes an antecedent."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-comm
  :short "Commutativity of disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via a cut between the premise
     and the propositional axiom for the left disjunct."))
  (implies (theoremp axioms (form-or form1 form2))
           (theoremp axioms (form-or form2 form1)))
  :use ((:instance theoremp-propositional! (form form1))
        (:instance theoremp-cut! (form3 form1)))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-expansion-right
  :short "Expansion on the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This complements the defining rule @('expansion'),
     which adds the new disjunct on the left.
     It is derived from that rule via @(tsee theoremp-or-comm)."))
  (implies (theoremp axioms form1)
           (theoremp axioms (form-or form1 form2)))
  :use ((:instance theoremp-expansion!
                   (form1 form2)
                   (form2 form1))
        (:instance theoremp-or-comm
                   (form1 form2)
                   (form2 form1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-associativity-right
  :short "Associativity to the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This complements the defining rule @('associativity'),
     which associates to the left.
     It is derived by alternating
     @(tsee theoremp-or-comm), three times,
     with that rule, twice."))
  (implies (theoremp axioms (form-or (form-or form1 form2) form3))
           (theoremp axioms (form-or form1 (form-or form2 form3))))
  :use ((:instance theoremp-or-comm
                   (form1 (form-or form1 form2))
                   (form2 form3))
        (:instance theoremp-associativity!
                   (form1 form3)
                   (form2 form1)
                   (form3 form2))
        (:instance theoremp-or-comm
                   (form1 (form-or form3 form1))
                   (form2 form2))
        (:instance theoremp-associativity!
                   (form1 form2)
                   (form2 form3)
                   (form3 form1))
        (:instance theoremp-or-comm
                   (form1 (form-or form2 form3))
                   (form2 form1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-expansion-as-thm
  :short "Expansion, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from the propositional axiom for the antecedent,
     via @(tsee theoremp-or-comm), expansion, associativity,
     and @(tsee theoremp-or-comm) again."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp form2 (form-or form1 form2))))
  :use ((:instance theoremp-propositional! (form form2))
        (:instance theoremp-or-comm
                   (form1 (form-not form2))
                   (form2 form2))
        (:instance theoremp-expansion!
                   (form2 (form-or form2 (form-not form2))))
        (:instance theoremp-associativity!
                   (form3 (form-not form2)))
        (:instance theoremp-or-comm
                   (form1 (form-or form1 form2))
                   (form2 (form-not form2))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-expansion-right-as-thm
  :short "Expansion on the right, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from the propositional axiom for the antecedent,
     via @(tsee theoremp-expansion-right)
     and @(tsee theoremp-associativity-right)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp form1 (form-or form1 form2))))
  :use ((:instance theoremp-propositional! (form form1))
        (:instance theoremp-expansion-right
                   (form1 (form-or (form-not form1) form1)))
        (:instance theoremp-associativity-right
                   (form1 (form-not form1))
                   (form2 form1)
                   (form3 form2)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-disjunctive-syllogism
  :short "Disjunctive syllogism."
  :long
  (xdoc::topstring
   (xdoc::p
    "The negation of the left disjunct
     is expanded on the right with the right disjunct,
     via @(tsee theoremp-expansion-right).
     A cut between the disjunction and that
     yields the disjunction of the right disjunct with itself,
     which is contracted."))
  (implies (and (formp form2)
                (theoremp axioms (form-or form1 form2))
                (theoremp axioms (form-not form1)))
           (theoremp axioms form2))
  :use ((:instance theoremp-expansion-right (form1 (form-not form1)))
        (:instance theoremp-cut! (form3 form2))
        (:instance theoremp-contraction! (form form2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-elim
  :short "Elimination of disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is proof by cases.
     A cut between the disjunction
     and the implication from the left disjunct
     yields the disjunction of the right disjunct with the consequent.
     A cut between that and the implication from the right disjunct
     yields the disjunction of the consequent with itself,
     which is contracted."))
  (implies (and (formp form3)
                (theoremp axioms (form-or form1 form2))
                (theoremp axioms (form-imp form1 form3))
                (theoremp axioms (form-imp form2 form3)))
           (theoremp axioms form3))
  :use (theoremp-cut!
        (:instance theoremp-cut!
                   (form1 form2)
                   (form2 form3))
        (:instance theoremp-contraction! (form form3)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-mono
  :short "Monotonicity of disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cut between the disjunction
     and the implication from the left disjunct
     yields the disjunction of the right disjunct
     with the consequent of that implication.
     A cut between that and the implication from the right disjunct
     yields the conclusion."))
  (implies (and (theoremp axioms (form-or form1 form2))
                (theoremp axioms (form-imp form1 form3))
                (theoremp axioms (form-imp form2 form4)))
           (theoremp axioms (form-or form3 form4)))
  :use (theoremp-cut!
        (:instance theoremp-cut!
                   (form1 form2)
                   (form2 form3)
                   (form3 form4)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-modus-ponens
  :short "Modus ponens."
  :long
  (xdoc::topstring
   (xdoc::p
    "The antecedent is expanded on the right with the consequent,
     via @(tsee theoremp-expansion-right).
     A cut between that and the implication
     yields the disjunction of the consequent with itself,
     which is contracted."))
  (implies (and (formp form2)
                (theoremp axioms form1)
                (theoremp axioms (form-imp form1 form2)))
           (theoremp axioms form2))
  :use (theoremp-expansion-right
        (:instance theoremp-cut! (form3 form2))
        (:instance theoremp-contraction! (form form2)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-modus-ponens-list
  :short "Modus ponens with a list of antecedents."
  :long
  (xdoc::topstring
   (xdoc::p
    "The proof is by induction on the list of antecedents.
     In the step case,
     the first antecedent is a theorem
     and @('theoremsp') holds for the other antecedents,
     by @(see provability-cons-inversion);
     thus @(tsee theoremp-modus-ponens) yields
     the implication from the other antecedents to the consequent,
     to which the induction hypothesis applies."))
  (implies (and (formp form)
                (theoremsp axioms forms)
                (theoremp axioms (form-imp-list forms form)))
           (theoremp axioms form))
  :induct t
  :enable (form-imp-list
           theoremsp-of-cdr-when-theoremsp
           lemma)
  :prep-lemmas
  ((defruled lemma
     (implies (and (consp forms)
                   (theoremsp axioms forms)
                   (theoremp axioms
                             (form-imp (car forms)
                                       (form-imp-list (cdr forms) form))))
              (theoremp axioms (form-imp-list (cdr forms) form)))
     :use (theoremp-of-car-when-theoremsp
           (:instance theoremp-modus-ponens
                      (form1 (car forms))
                      (form2 (form-imp-list (cdr forms) form)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-modus-tollens
  :short "Modus tollens."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication, which is a disjunction,
     is commuted via @(tsee theoremp-or-comm).
     Then @(tsee theoremp-disjunctive-syllogism) applies
     to that and to the negated consequent."))
  (implies (and (theoremp axioms (form-imp form1 form2))
                (theoremp axioms (form-not form2)))
           (theoremp axioms (form-not form1)))
  :use ((:instance theoremp-or-comm
                   (form1 (form-not form1))
                   (form2 form2))
        (:instance theoremp-disjunctive-syllogism
                   (form1 form2)
                   (form2 (form-not form1))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-imp-refl
  :short "Reflexivity of implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom, expressed as an implication."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp form form)))
  :use theoremp-propositional!
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-imp-trans
  :short "Transitivity of implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication to the middle formula, which is a disjunction,
     is commuted via @(tsee theoremp-or-comm),
     and then cut with the implication from the middle formula."))
  (implies (and (theoremp axioms (form-imp form1 form2))
                (theoremp axioms (form-imp form2 form3)))
           (theoremp axioms (form-imp form1 form3)))
  :use ((:instance theoremp-or-comm
                   (form1 (form-not form1))
                   (form2 form2))
        (:instance theoremp-cut!
                   (form1 form2)
                   (form2 (form-not form1))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-contraposition
  :short "Contraposition."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the negated consequent,
     commuted via @(tsee theoremp-or-comm),
     is the implication from the consequent to its double negation.
     That is composed with the premise via @(tsee theoremp-imp-trans),
     and the result is commuted via @(tsee theoremp-or-comm)."))
  (implies (theoremp axioms (form-imp form1 form2))
           (theoremp axioms (form-imp (form-not form2) (form-not form1))))
  :use ((:instance theoremp-propositional! (form (form-not form2)))
        (:instance theoremp-or-comm
                   (form1 (form-not (form-not form2)))
                   (form2 (form-not form2)))
        (:instance theoremp-imp-trans
                   (form3 (form-not (form-not form2))))
        (:instance theoremp-or-comm
                   (form1 (form-not form1))
                   (form2 (form-not (form-not form2)))))
  :enable (form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-contraposition-converse
  :short "Converse of contraposition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via a cut between
     the propositional axiom for the consequent of the conclusion
     and the premise,
     followed by @(tsee theoremp-or-comm)."))
  (implies (theoremp axioms (form-imp (form-not form2) (form-not form1)))
           (theoremp axioms (form-imp form1 form2)))
  :use ((:instance theoremp-propositional! (form form2))
        (:instance theoremp-cut!
                   (form1 (form-not form2))
                   (form2 form2)
                   (form3 (form-not form1)))
        (:instance theoremp-or-comm
                   (form1 form2)
                   (form2 (form-not form1))))
  :enable (form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-not-intro
  :short "Introduction of double negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the negated formula,
     commuted via @(tsee theoremp-or-comm),
     is the implication from the formula to its double negation,
     to which @(tsee theoremp-modus-ponens) applies."))
  (implies (theoremp axioms form)
           (theoremp axioms (form-not (form-not form))))
  :use ((:instance theoremp-propositional! (form (form-not form)))
        (:instance theoremp-or-comm
                   (form1 (form-not (form-not form)))
                   (form2 (form-not form)))
        (:instance theoremp-modus-ponens
                   (form1 form)
                   (form2 (form-not (form-not form)))))
  :enable (form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-not-intro-as-thm
  :short "Introduction of double negation, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom for the negated formula,
     commuted via @(tsee theoremp-or-comm)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp form (form-not (form-not form)))))
  :use ((:instance theoremp-propositional! (form (form-not form)))
        (:instance theoremp-or-comm
                   (form1 (form-not (form-not form)))
                   (form2 (form-not form))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-not-elim
  :short "Elimination of double negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via @(tsee theoremp-disjunctive-syllogism),
     applied to the propositional axiom for the formula
     and to the double negation."))
  (implies (and (formp form)
                (theoremp axioms (form-not (form-not form))))
           (theoremp axioms form))
  :use (theoremp-propositional!
        (:instance theoremp-disjunctive-syllogism
                   (form1 (form-not form))
                   (form2 form)))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-not-elim-as-thm
  :short "Elimination of double negation, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-not-not-intro-as-thm),
     for the negated formula,
     via @(tsee theoremp-contraposition-converse)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp (form-not (form-not form)) form)))
  :use ((:instance theoremp-not-not-intro-as-thm (form (form-not form)))
        (:instance theoremp-contraposition-converse
                   (form1 (form-not (form-not form)))
                   (form2 form))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-or-intro
  :short "Introduction of negated disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the disjunction,
     commuted via @(tsee theoremp-or-comm)
     and associated to the right via @(tsee theoremp-associativity-right),
     is the disjunction of the two disjuncts with the negated disjunction.
     Each disjunct is discharged via @(tsee theoremp-disjunctive-syllogism),
     since its negation is a theorem."))
  (implies (and (theoremp axioms (form-not form1))
                (theoremp axioms (form-not form2)))
           (theoremp axioms (form-not (form-or form1 form2))))
  :use ((:instance theoremp-propositional! (form (form-or form1 form2)))
        (:instance theoremp-or-comm
                   (form1 (form-not (form-or form1 form2)))
                   (form2 (form-or form1 form2)))
        (:instance theoremp-associativity-right
                   (form3 (form-not (form-or form1 form2))))
        (:instance theoremp-disjunctive-syllogism
                   (form2 (form-or form2 (form-not (form-or form1 form2)))))
        (:instance theoremp-disjunctive-syllogism
                   (form1 form2)
                   (form2 (form-not (form-or form1 form2)))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-or-elim-left
  :short "Left elimination of negated disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the left disjunct yields,
     via @(tsee theoremp-expansion-right),
     @(tsee theoremp-associativity-right),
     and @(tsee theoremp-or-comm),
     the disjunction of the non-negated disjunction
     with the negated left disjunct.
     The latter follows via @(tsee theoremp-disjunctive-syllogism)."))
  (implies (theoremp axioms (form-not (form-or form1 form2)))
           (theoremp axioms (form-not form1)))
  :use ((:instance theoremp-propositional! (form form1))
        (:instance theoremp-expansion-right
                   (form1 (form-or (form-not form1) form1)))
        (:instance theoremp-associativity-right
                   (form1 (form-not form1))
                   (form2 form1)
                   (form3 form2))
        (:instance theoremp-or-comm
                   (form1 (form-not form1))
                   (form2 (form-or form1 form2)))
        (:instance theoremp-disjunctive-syllogism
                   (form1 (form-or form1 form2))
                   (form2 (form-not form1))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-or-elim-right
  :short "Right elimination of negated disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the right disjunct yields,
     via @(tsee theoremp-or-comm), expansion, and associativity,
     the disjunction of the non-negated disjunction
     with the negated right disjunct.
     The latter follows via @(tsee theoremp-disjunctive-syllogism)."))
  (implies (theoremp axioms (form-not (form-or form1 form2)))
           (theoremp axioms (form-not form2)))
  :use ((:instance theoremp-propositional! (form form2))
        (:instance theoremp-or-comm
                   (form1 (form-not form2))
                   (form2 form2))
        (:instance theoremp-expansion!
                   (form2 (form-or form2 (form-not form2))))
        (:instance theoremp-associativity!
                   (form3 (form-not form2)))
        (:instance theoremp-disjunctive-syllogism
                   (form1 (form-or form1 form2))
                   (form2 (form-not form2))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-imp-intro
  :short "Introduction of negated implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The antecedent is doubly negated via @(tsee theoremp-not-not-intro).
     Then @(tsee theoremp-not-or-intro) applies,
     because an implication is
     the disjunction of the negated antecedent with the consequent."))
  (implies (and (theoremp axioms form1)
                (theoremp axioms (form-not form2)))
           (theoremp axioms (form-not (form-imp form1 form2))))
  :use ((:instance theoremp-not-not-intro (form form1))
        (:instance theoremp-not-or-intro (form1 (form-not form1))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-imp-elim-left
  :short "Left elimination of negated implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The double negation of the antecedent,
     derived via @(tsee theoremp-not-or-elim-left),
     is eliminated via @(tsee theoremp-not-not-elim)."))
  (implies (and (formp form1)
                (theoremp axioms (form-not (form-imp form1 form2))))
           (theoremp axioms form1))
  :use ((:instance theoremp-not-or-elim-left (form1 (form-not form1)))
        (:instance theoremp-not-not-elim (form form1)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-not-imp-elim-right
  :short "Right elimination of negated implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-not-or-elim-right)."))
  (implies (theoremp axioms (form-not (form-imp form1 form2)))
           (theoremp axioms (form-not form2)))
  :use (:instance theoremp-not-or-elim-right (form1 (form-not form1)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-intro
  :short "Introduction of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for
     the disjunction of the negations of the two formulas
     is the disjunction of the conjunction with those negations.
     Each negation is brought to the front,
     via associativity and @(tsee theoremp-or-comm),
     and discharged via @(tsee theoremp-modus-ponens),
     since the corresponding conjunct is a theorem."))
  (implies (and (theoremp axioms form1)
                (theoremp axioms form2))
           (theoremp axioms (form-and form1 form2)))
  :use ((:instance theoremp-propositional!
                   (form (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-associativity!
                   (form1 (form-and form1 form2))
                   (form2 (form-not form1))
                   (form3 (form-not form2)))
        (:instance theoremp-or-comm
                   (form1 (form-or (form-and form1 form2) (form-not form1)))
                   (form2 (form-not form2)))
        (:instance theoremp-modus-ponens
                   (form1 form2)
                   (form2 (form-or (form-and form1 form2) (form-not form1))))
        (:instance theoremp-or-comm
                   (form1 (form-and form1 form2))
                   (form2 (form-not form1)))
        (:instance theoremp-modus-ponens
                   (form2 (form-and form1 form2))))
  :enable (form-and form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-intro-as-thm
  :short "Introduction of conjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom for
     the disjunction of the negated conjuncts,
     commuted via @(tsee theoremp-or-comm)
     and associated to the right
     via @(tsee theoremp-associativity-right)."))
  (implies (form-setp axioms)
           (theoremp axioms
                     (form-imp form1
                               (form-imp form2 (form-and form1 form2)))))
  :use ((:instance theoremp-propositional!
                   (form (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-or-comm
                   (form1 (form-and form1 form2))
                   (form2 (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-associativity-right
                   (form1 (form-not form1))
                   (form2 (form-not form2))
                   (form3 (form-and form1 form2))))
  :enable (form-and form-imp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-elim-left
  :short "Left elimination of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conjunction is
     the negation of the disjunction of the negated conjuncts.
     The disjunction of that disjunction with the left conjunct
     is derived from the propositional axiom for the left conjunct,
     via expansion, associativity, and @(tsee theoremp-or-comm).
     The left conjunct follows
     via @(tsee theoremp-disjunctive-syllogism)."))
  (implies (and (formp form1)
                (theoremp axioms (form-and form1 form2)))
           (theoremp axioms form1))
  :use ((:instance theoremp-propositional! (form form1))
        (:instance theoremp-or-comm
                   (form1 (form-not form1))
                   (form2 form1))
        (:instance theoremp-expansion!
                   (form1 (form-not form2))
                   (form2 (form-or form1 (form-not form1))))
        (:instance theoremp-associativity!
                   (form1 (form-not form2))
                   (form2 form1)
                   (form3 (form-not form1)))
        (:instance theoremp-or-comm
                   (form1 (form-or (form-not form2) form1))
                   (form2 (form-not form1)))
        (:instance theoremp-associativity!
                   (form1 (form-not form1))
                   (form2 (form-not form2))
                   (form3 form1))
        (:instance theoremp-disjunctive-syllogism
                   (form1 (form-or (form-not form1) (form-not form2)))
                   (form2 form1)))
  :enable (form-and form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defruled theoremp-and-elim-left-as-thm
  :short "Left elimination of conjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "By @(tsee theoremp-expansion-right-as-thm),
     the negated left conjunct implies
     the disjunction of the negated conjuncts.
     By @(tsee theoremp-contraposition),
     the conjunction implies the double negation of the left conjunct,
     which implies the left conjunct
     by @(tsee theoremp-not-not-elim-as-thm).
     The two implications are composed via @(tsee theoremp-imp-trans)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp (form-and form1 form2) form1)))
  :use ((:instance theoremp-expansion-right-as-thm
                   (form1 (form-not form1))
                   (form2 (form-not form2)))
        (:instance theoremp-contraposition
                   (form1 (form-not form1))
                   (form2 (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-not-not-elim-as-thm (form form1))
        (:instance theoremp-imp-trans
                   (form1 (form-and form1 form2))
                   (form2 (form-not (form-not form1)))
                   (form3 form1)))
  :enable form-and)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-elim-right
  :short "Right elimination of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-and-elim-left),
     but without the need for @(tsee theoremp-or-comm)."))
  (implies (and (formp form2)
                (theoremp axioms (form-and form1 form2)))
           (theoremp axioms form2))
  :use ((:instance theoremp-propositional! (form form2))
        (:instance theoremp-expansion!
                   (form1 (form-not form1))
                   (form2 (form-or (form-not form2) form2)))
        (:instance theoremp-associativity!
                   (form1 (form-not form1))
                   (form2 (form-not form2))
                   (form3 form2))
        (:instance theoremp-disjunctive-syllogism
                   (form1 (form-or (form-not form1) (form-not form2)))))
  :enable (form-and form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defruled theoremp-and-elim-right-as-thm
  :short "Right elimination of conjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-and-elim-left-as-thm),
     but via @(tsee theoremp-expansion-as-thm)
     instead of @(tsee theoremp-expansion-right-as-thm)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-imp (form-and form1 form2) form2)))
  :use ((:instance theoremp-expansion-as-thm
                   (form1 (form-not form1))
                   (form2 (form-not form2)))
        (:instance theoremp-contraposition
                   (form1 (form-not form2))
                   (form2 (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-not-not-elim-as-thm (form form2))
        (:instance theoremp-imp-trans
                   (form1 (form-and form1 form2))
                   (form2 (form-not (form-not form2)))
                   (form3 form2)))
  :enable form-and)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-comm
  :short "Commutativity of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts are derived
     via @(tsee theoremp-and-elim-left) and @(tsee theoremp-and-elim-right),
     and recombined via @(tsee theoremp-and-intro)."))
  (implies (theoremp axioms (form-and form1 form2))
           (theoremp axioms (form-and form2 form1)))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-and-elim-right
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-and-intro
                   (form1 (form-fix form2))
                   (form2 (form-fix form1)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-associativity
  :short "Associativity of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is analogous to the defining rule @('associativity'),
     which is for disjunction.
     The three conjuncts,
     derived via @(tsee theoremp-and-elim-left)
     and @(tsee theoremp-and-elim-right),
     are recombined via @(tsee theoremp-and-intro)."))
  (implies (theoremp axioms (form-and form1 (form-and form2 form3)))
           (theoremp axioms (form-and (form-and form1 form2) form3)))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-fix form1))
                   (form2 (form-and form2 form3)))
        (:instance theoremp-and-elim-right
                   (form1 (form-fix form1))
                   (form2 (form-and form2 form3)))
        (:instance theoremp-and-elim-left
                   (form1 (form-fix form2))
                   (form2 (form-fix form3)))
        (:instance theoremp-and-elim-right
                   (form1 (form-fix form2))
                   (form2 (form-fix form3)))
        (:instance theoremp-and-intro
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-and-intro
                   (form1 (form-and form1 form2))
                   (form2 (form-fix form3)))))

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-associativity-right
  :short "Associativity of conjunction to the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This complements @(tsee theoremp-and-associativity),
     which associates to the left.
     It is derived in the same way."))
  (implies (theoremp axioms (form-and (form-and form1 form2) form3))
           (theoremp axioms (form-and form1 (form-and form2 form3))))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-and form1 form2))
                   (form2 (form-fix form3)))
        (:instance theoremp-and-elim-right
                   (form1 (form-and form1 form2))
                   (form2 (form-fix form3)))
        (:instance theoremp-and-elim-left
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-and-elim-right
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-and-intro
                   (form1 (form-fix form2))
                   (form2 (form-fix form3)))
        (:instance theoremp-and-intro
                   (form1 (form-fix form1))
                   (form2 (form-and form2 form3)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-contraction
  :short "Contraction of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is analogous to the defining rule @('contraction'),
     which is for disjunction.
     It is an instance of @(tsee theoremp-and-elim-left)."))
  (implies (and (formp form)
                (theoremp axioms (form-and form form)))
           (theoremp axioms form))
  :use (:instance theoremp-and-elim-left
                  (form1 form)
                  (form2 form)))

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-expansion
  :short "Expansion of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the converse of @(tsee theoremp-and-contraction).
     It is an instance of @(tsee theoremp-and-intro)."))
  (implies (theoremp axioms form)
           (theoremp axioms (form-and form form)))
  :use (:instance theoremp-and-intro
                  (form1 form)
                  (form2 form)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-mono
  :short "Monotonicity of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts,
     derived via @(tsee theoremp-and-elim-left)
     and @(tsee theoremp-and-elim-right),
     yield the two consequents via @(tsee theoremp-modus-ponens),
     which are combined via @(tsee theoremp-and-intro)."))
  (implies (and (theoremp axioms (form-and form1 form2))
                (theoremp axioms (form-imp form1 form3))
                (theoremp axioms (form-imp form2 form4)))
           (theoremp axioms (form-and form3 form4)))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-and-elim-right
                   (form1 (form-fix form1))
                   (form2 (form-fix form2)))
        (:instance theoremp-modus-ponens
                   (form1 (form-fix form1))
                   (form2 (form-fix form3)))
        (:instance theoremp-modus-ponens
                   (form1 (form-fix form2))
                   (form2 (form-fix form4)))
        (:instance theoremp-and-intro
                   (form1 (form-fix form3))
                   (form2 (form-fix form4)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-distrib
  :short "Distributivity of conjunction over disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The left conjunct, derived via @(tsee theoremp-and-elim-left),
     yields the implication from each disjunct
     to its conjunction with the left conjunct,
     via @(tsee theoremp-and-intro-as-thm) and @(tsee theoremp-modus-ponens).
     Then @(tsee theoremp-or-mono) applies
     to the disjunction, derived via @(tsee theoremp-and-elim-right),
     and to the two implications."))
  (implies (theoremp axioms (form-and form1 (form-or form2 form3)))
           (theoremp axioms (form-or (form-and form1 form2)
                                     (form-and form1 form3))))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-fix form1))
                   (form2 (form-or form2 form3)))
        (:instance theoremp-and-elim-right
                   (form1 (form-fix form1))
                   (form2 (form-or form2 form3)))
        (:instance theoremp-and-intro-as-thm
                   (form1 (form-fix form1))
                   (form2 form2))
        (:instance theoremp-modus-ponens
                   (form1 (form-fix form1))
                   (form2 (form-imp form2 (form-and form1 form2))))
        (:instance theoremp-and-intro-as-thm
                   (form1 (form-fix form1))
                   (form2 form3))
        (:instance theoremp-modus-ponens
                   (form1 (form-fix form1))
                   (form2 (form-imp form3 (form-and form1 form3))))
        (:instance theoremp-or-mono
                   (form1 form2)
                   (form2 form3)
                   (form3 (form-and form1 form2))
                   (form4 (form-and form1 form3))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-distrib-converse
  :short "Converse of distributivity of conjunction over disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each disjunct implies its left conjunct,
     by @(tsee theoremp-and-elim-left-as-thm),
     so that conjunct follows via @(tsee theoremp-or-elim).
     Each disjunct implies its right conjunct,
     by @(tsee theoremp-and-elim-right-as-thm),
     so the disjunction of the right conjuncts
     follows via @(tsee theoremp-or-mono).
     The two are combined via @(tsee theoremp-and-intro)."))
  (implies (theoremp axioms (form-or (form-and form1 form2)
                                     (form-and form1 form3)))
           (theoremp axioms (form-and form1 (form-or form2 form3))))
  :use ((:instance theoremp-and-elim-left-as-thm
                   (form1 (form-fix form1))
                   (form2 form2))
        (:instance theoremp-and-elim-left-as-thm
                   (form1 (form-fix form1))
                   (form2 form3))
        (:instance theoremp-or-elim
                   (form1 (form-and form1 form2))
                   (form2 (form-and form1 form3))
                   (form3 (form-fix form1)))
        (:instance theoremp-and-elim-right-as-thm
                   (form1 form1)
                   (form2 form2))
        (:instance theoremp-and-elim-right-as-thm
                   (form1 form1)
                   (form2 form3))
        (:instance theoremp-or-mono
                   (form1 (form-and form1 form2))
                   (form2 (form-and form1 form3))
                   (form3 form2)
                   (form4 form3))
        (:instance theoremp-and-intro
                   (form1 (form-fix form1))
                   (form2 (form-or form2 form3))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-distrib
  :short "Distributivity of disjunction over conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each conjunct of the conclusion
     follows from the premise via @(tsee theoremp-or-mono),
     with @(tsee theoremp-imp-refl) for the left disjunct,
     and with @(tsee theoremp-and-elim-left-as-thm)
     or @(tsee theoremp-and-elim-right-as-thm) for the right disjunct.
     The two conjuncts are combined via @(tsee theoremp-and-intro)."))
  (implies (theoremp axioms (form-or form1 (form-and form2 form3)))
           (theoremp axioms (form-and (form-or form1 form2)
                                      (form-or form1 form3))))
  :use ((:instance theoremp-imp-refl (form form1))
        (:instance theoremp-and-elim-left-as-thm
                   (form1 form2)
                   (form2 form3))
        (:instance theoremp-and-elim-right-as-thm
                   (form1 form2)
                   (form2 form3))
        (:instance theoremp-or-mono
                   (form1 form1)
                   (form2 (form-and form2 form3))
                   (form3 form1)
                   (form4 form2))
        (:instance theoremp-or-mono
                   (form1 form1)
                   (form2 (form-and form2 form3))
                   (form3 form1)
                   (form4 form3))
        (:instance theoremp-and-intro
                   (form1 (form-or form1 form2))
                   (form2 (form-or form1 form3))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-distrib-converse
  :short "Converse of distributivity of disjunction over conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts of the premise are derived
     via @(tsee theoremp-and-elim-left) and @(tsee theoremp-and-elim-right).
     From the left one, commuted via @(tsee theoremp-or-comm),
     @(tsee theoremp-or-mono) with @(tsee theoremp-and-intro-as-thm)
     and @(tsee theoremp-imp-refl) yields a disjunction that,
     associated to the right via @(tsee theoremp-associativity-right),
     is the implication from the right disjunct of the right conjunct
     to the conclusion, with the latter commuted.
     The left disjunct implies the same
     by @(tsee theoremp-expansion-as-thm).
     Thus @(tsee theoremp-or-elim) applies to the right conjunct,
     and the result is commuted via @(tsee theoremp-or-comm)."))
  (implies (theoremp axioms (form-and (form-or form1 form2)
                                      (form-or form1 form3)))
           (theoremp axioms (form-or form1 (form-and form2 form3))))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-or form1 form2))
                   (form2 (form-or form1 form3)))
        (:instance theoremp-and-elim-right
                   (form1 (form-or form1 form2))
                   (form2 (form-or form1 form3)))
        (:instance theoremp-or-comm
                   (form1 form1)
                   (form2 form2))
        (:instance theoremp-and-intro-as-thm
                   (form1 form2)
                   (form2 form3))
        (:instance theoremp-imp-refl (form form1))
        (:instance theoremp-or-mono
                   (form1 form2)
                   (form2 form1)
                   (form3 (form-imp form3 (form-and form2 form3)))
                   (form4 form1))
        (:instance theoremp-associativity-right
                   (form1 (form-not form3))
                   (form2 (form-and form2 form3))
                   (form3 form1))
        (:instance theoremp-expansion-as-thm
                   (form1 (form-and form2 form3))
                   (form2 form1))
        (:instance theoremp-or-elim
                   (form1 form1)
                   (form2 form3)
                   (form3 (form-or (form-and form2 form3) form1)))
        (:instance theoremp-or-comm
                   (form1 (form-and form2 form3))
                   (form2 form1)))
  :enable (form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-absorption
  :short "Absorption for disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via @(tsee theoremp-or-elim),
     with @(tsee theoremp-imp-refl) for the left disjunct
     and @(tsee theoremp-and-elim-left-as-thm) for the right disjunct."))
  (implies (and (formp form1)
                (theoremp axioms (form-or form1 (form-and form1 form2))))
           (theoremp axioms form1))
  :use ((:instance theoremp-imp-refl (form form1))
        theoremp-and-elim-left-as-thm
        (:instance theoremp-or-elim
                   (form1 form1)
                   (form2 (form-and form1 form2))
                   (form3 form1)))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-and-absorption
  :short "Absorption for conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-elim-left)."))
  (implies (and (formp form1)
                (theoremp axioms (form-and form1 (form-or form1 form2))))
           (theoremp axioms form1))
  :use (:instance theoremp-and-elim-left
                  (form2 (form-or form1 form2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-exportation
  :short "Exportation."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cut between
     the propositional axiom for the disjunction of the negated conjuncts
     and the premise
     yields the disjunction of those negations with the consequent,
     which is associated to the right
     via @(tsee theoremp-associativity-right)."))
  (implies (theoremp axioms (form-imp (form-and form1 form2) form3))
           (theoremp axioms (form-imp form1 (form-imp form2 form3))))
  :use ((:instance theoremp-propositional!
                   (form (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-cut!
                   (form1 (form-and form1 form2))
                   (form2 (form-or (form-not form1) (form-not form2)))
                   (form3 form3))
        (:instance theoremp-associativity-right
                   (form1 (form-not form1))
                   (form2 (form-not form2))
                   (form3 form3)))
  :enable (form-and form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-importation
  :short "Importation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The premise, associated to the left,
     has the disjunction of the negated conjuncts as left disjunct
     and the consequent as right disjunct.
     Doubly negating the left disjunct,
     via @(tsee theoremp-or-mono)
     with @(tsee theoremp-not-not-intro-as-thm) and @(tsee theoremp-imp-refl),
     yields the conclusion."))
  (implies (theoremp axioms (form-imp form1 (form-imp form2 form3)))
           (theoremp axioms (form-imp (form-and form1 form2) form3)))
  :use ((:instance theoremp-associativity!
                   (form1 (form-not form1))
                   (form2 (form-not form2))
                   (form3 form3))
        (:instance theoremp-not-not-intro-as-thm
                   (form (form-or (form-not form1) (form-not form2))))
        (:instance theoremp-imp-refl (form form3))
        (:instance theoremp-or-mono
                   (form1 (form-or (form-not form1) (form-not form2)))
                   (form2 form3)
                   (form3 (form-not (form-and form1 form2)))
                   (form4 form3)))
  :enable (form-and form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-imp-and-intro
  :short "Introduction of implication to a conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two implications, which are disjunctions,
     are combined via @(tsee theoremp-and-intro).
     Then @(tsee theoremp-or-distrib-converse) applies."))
  (implies (and (theoremp axioms (form-imp form1 form2))
                (theoremp axioms (form-imp form1 form3)))
           (theoremp axioms (form-imp form1 (form-and form2 form3))))
  :use ((:instance theoremp-and-intro
                   (form1 (form-imp form1 form2))
                   (form2 (form-imp form1 form3)))
        (:instance theoremp-or-distrib-converse
                   (form1 (form-not form1))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-imp-intro
  :short "Introduction of implication from a disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the disjunction,
     commuted via @(tsee theoremp-or-comm)
     and associated to the right via @(tsee theoremp-associativity-right),
     is the disjunction of the two disjuncts with the negated disjunction.
     Two cuts with the two implications,
     with @(tsee theoremp-associativity-right) in between,
     yield the disjunction of the conclusion with the consequent,
     from which the conclusion follows via @(tsee theoremp-or-elim),
     with @(tsee theoremp-imp-refl) and @(tsee theoremp-expansion-as-thm)."))
  (implies (and (theoremp axioms (form-imp form1 form3))
                (theoremp axioms (form-imp form2 form3)))
           (theoremp axioms (form-imp (form-or form1 form2) form3)))
  :use ((:instance theoremp-propositional! (form (form-or form1 form2)))
        (:instance theoremp-or-comm
                   (form1 (form-not (form-or form1 form2)))
                   (form2 (form-or form1 form2)))
        (:instance theoremp-associativity-right
                   (form3 (form-not (form-or form1 form2))))
        (:instance theoremp-cut!
                   (form2 (form-or form2 (form-not (form-or form1 form2)))))
        (:instance theoremp-associativity-right
                   (form1 form2)
                   (form2 (form-not (form-or form1 form2))))
        (:instance theoremp-cut!
                   (form1 form2)
                   (form2 (form-imp (form-or form1 form2) form3)))
        (:instance theoremp-imp-refl
                   (form (form-imp (form-or form1 form2) form3)))
        (:instance theoremp-expansion-as-thm
                   (form1 (form-not (form-or form1 form2)))
                   (form2 form3))
        (:instance theoremp-or-elim
                   (form1 (form-imp (form-or form1 form2) form3))
                   (form2 form3)
                   (form3 (form-imp (form-or form1 form2) form3))))
  :enable (form-imp form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-or-mono-as-imp
  :short "Monotonicity of disjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each disjunct of the antecedent implies the consequent,
     by @(tsee theoremp-imp-trans)
     with @(tsee theoremp-expansion-right-as-thm)
     or @(tsee theoremp-expansion-as-thm).
     Then @(tsee theoremp-or-imp-intro) applies."))
  (implies (and (theoremp axioms (form-imp form1 form3))
                (theoremp axioms (form-imp form2 form4)))
           (theoremp axioms (form-imp (form-or form1 form2)
                                      (form-or form3 form4))))
  :use ((:instance theoremp-expansion-right-as-thm
                   (form1 form3)
                   (form2 form4))
        (:instance theoremp-imp-trans
                   (form1 form1)
                   (form2 form3)
                   (form3 (form-or form3 form4)))
        (:instance theoremp-expansion-as-thm
                   (form1 form3)
                   (form2 form4))
        (:instance theoremp-imp-trans
                   (form1 form2)
                   (form2 form4)
                   (form3 (form-or form3 form4)))
        (:instance theoremp-or-imp-intro
                   (form3 (form-or form3 form4))))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-de-morgan-not-or-intro
  :short "De Morgan's law,
          from conjunction of negations to negated disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts,
     derived via @(tsee theoremp-and-elim-left)
     and @(tsee theoremp-and-elim-right),
     are combined via @(tsee theoremp-not-or-intro)."))
  (implies (theoremp axioms (form-and (form-not form1) (form-not form2)))
           (theoremp axioms (form-not (form-or form1 form2))))
  :use ((:instance theoremp-and-elim-left
                   (form1 (form-not form1))
                   (form2 (form-not form2)))
        (:instance theoremp-and-elim-right
                   (form1 (form-not form1))
                   (form2 (form-not form2)))
        theoremp-not-or-intro))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-de-morgan-not-or-elim
  :short "De Morgan's law,
          from negated disjunction to conjunction of negations."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts,
     derived via @(tsee theoremp-not-or-elim-left)
     and @(tsee theoremp-not-or-elim-right),
     are combined via @(tsee theoremp-and-intro)."))
  (implies (theoremp axioms (form-not (form-or form1 form2)))
           (theoremp axioms (form-and (form-not form1) (form-not form2))))
  :use (theoremp-not-or-elim-left
        theoremp-not-or-elim-right
        (:instance theoremp-and-intro
                   (form1 (form-not form1))
                   (form2 (form-not form2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-de-morgan-not-and-intro
  :short "De Morgan's law,
          from disjunction of negations to negated conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-not-not-intro),
     because a conjunction is
     the negation of the disjunction of the negated conjuncts."))
  (implies (theoremp axioms (form-or (form-not form1) (form-not form2)))
           (theoremp axioms (form-not (form-and form1 form2))))
  :use (:instance theoremp-not-not-intro
                  (form (form-or (form-not form1) (form-not form2))))
  :enable form-and)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-de-morgan-not-and-elim
  :short "De Morgan's law,
          from negated conjunction to disjunction of negations."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-not-not-elim)."))
  (implies (theoremp axioms (form-not (form-and form1 form2)))
           (theoremp axioms (form-or (form-not form1) (form-not form2))))
  :use (:instance theoremp-not-not-elim
                  (form (form-or (form-not form1) (form-not form2))))
  :enable form-and)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-explosion
  :short "Principle of explosion."
  :long
  (xdoc::topstring
   (xdoc::p
    "The formula is expanded on the right with the conclusion,
     via @(tsee theoremp-expansion-right).
     Then @(tsee theoremp-disjunctive-syllogism) applies
     to that and to the negation of the formula."))
  (implies (and (formp form2)
                (theoremp axioms form1)
                (theoremp axioms (form-not form1)))
           (theoremp axioms form2))
  :use (theoremp-expansion-right
        theoremp-disjunctive-syllogism))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-excluded-middle
  :short "Excluded middle."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom,
     commuted via @(tsee theoremp-or-comm)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-or form (form-not form))))
  :use (theoremp-propositional!
        (:instance theoremp-or-comm
                   (form1 (form-not form))
                   (form2 form))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-non-contradiction
  :short "Non-contradiction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-excluded-middle),
     for the negation of the formula,
     via @(tsee theoremp-de-morgan-not-and-intro)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-not (form-and form (form-not form)))))
  :use ((:instance theoremp-excluded-middle (form (form-not form)))
        (:instance theoremp-de-morgan-not-and-intro
                   (form1 form)
                   (form2 (form-not form)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-cases
  :short "Proof by cases on a formula."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cut between the two implications, which are disjunctions,
     yields the disjunction of the consequent with itself,
     which is contracted."))
  (implies (and (formp form2)
                (theoremp axioms (form-imp form1 form2))
                (theoremp axioms (form-imp (form-not form1) form2)))
           (theoremp axioms form2))
  :use ((:instance theoremp-cut!
                   (form1 (form-not form1))
                   (form2 form2)
                   (form3 form2))
        (:instance theoremp-contraction! (form form2)))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-consequentia-mirabilis
  :short "Consequentia mirabilis."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-cases),
     with @(tsee theoremp-imp-refl) for the non-negated case."))
  (implies (and (formp form)
                (theoremp axioms (form-imp (form-not form) form)))
           (theoremp axioms form))
  :use (theoremp-imp-refl
        (:instance theoremp-cases
                   (form1 form)
                   (form2 form)))
  :enable form-setp-and-formp-when-theoremp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-reductio-ad-absurdum
  :short "Reductio ad absurdum."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication to the negation, which is a disjunction,
     is commuted via @(tsee theoremp-or-comm),
     and composed with the other implication
     via @(tsee theoremp-imp-trans).
     The result is the disjunction of the conclusion with itself,
     which is contracted."))
  (implies (and (theoremp axioms (form-imp form1 form2))
                (theoremp axioms (form-imp form1 (form-not form2))))
           (theoremp axioms (form-not form1)))
  :use ((:instance theoremp-or-comm
                   (form1 (form-not form1))
                   (form2 (form-not form2)))
        (:instance theoremp-imp-trans
                   (form3 (form-not form1)))
        (:instance theoremp-contraction! (form (form-not form1))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-intro
  :short "Introduction of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-intro),
     because an equivalence is a conjunction of two implications."))
  (implies (and (theoremp axioms (form-imp form1 form2))
                (theoremp axioms (form-imp form2 form1)))
           (theoremp axioms (form-iff form1 form2)))
  :use (:instance theoremp-and-intro
                  (form1 (form-imp form1 form2))
                  (form2 (form-imp form2 form1)))
  :enable form-iff)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-elim-left
  :short "Left elimination of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-elim-left)."))
  (implies (theoremp axioms (form-iff form1 form2))
           (theoremp axioms (form-imp form1 form2)))
  :use (:instance theoremp-and-elim-left
                  (form1 (form-imp form1 form2))
                  (form2 (form-imp form2 form1)))
  :enable form-iff)

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-elim-right
  :short "Right elimination of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-elim-right)."))
  (implies (theoremp axioms (form-iff form1 form2))
           (theoremp axioms (form-imp form2 form1)))
  :use (:instance theoremp-and-elim-right
                  (form1 (form-imp form1 form2))
                  (form2 (form-imp form2 form1)))
  :enable form-iff)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-refl
  :short "Reflexivity of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-imp-refl)
     via @(tsee theoremp-iff-intro)."))
  (implies (form-setp axioms)
           (theoremp axioms (form-iff form form)))
  :use (theoremp-imp-refl
        (:instance theoremp-iff-intro
                   (form1 form)
                   (form2 form))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-symm
  :short "Symmetry of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-comm)."))
  (implies (theoremp axioms (form-iff form1 form2))
           (theoremp axioms (form-iff form2 form1)))
  :use (:instance theoremp-and-comm
                  (form1 (form-imp form1 form2))
                  (form2 (form-imp form2 form1)))
  :enable form-iff)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-trans
  :short "Transitivity of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implications in the two equivalences,
     derived via @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-iff-elim-right),
     are composed in each direction via @(tsee theoremp-imp-trans),
     and the results are recombined via @(tsee theoremp-iff-intro)."))
  (implies (and (theoremp axioms (form-iff form1 form2))
                (theoremp axioms (form-iff form2 form3)))
           (theoremp axioms (form-iff form1 form3)))
  :use (theoremp-iff-elim-left
        theoremp-iff-elim-right
        (:instance theoremp-iff-elim-left
                   (form1 form2)
                   (form2 form3))
        (:instance theoremp-iff-elim-right
                   (form1 form2)
                   (form2 form3))
        theoremp-imp-trans
        (:instance theoremp-imp-trans
                   (form1 form3)
                   (form3 form1))
        (:instance theoremp-iff-intro
                   (form2 form3))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-modus-ponens-left
  :short "Modus ponens with an equivalence, from left to right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-modus-ponens)."))
  (implies (and (formp form2)
                (theoremp axioms form1)
                (theoremp axioms (form-iff form1 form2)))
           (theoremp axioms form2))
  :use (theoremp-iff-elim-left
        theoremp-modus-ponens))

;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-modus-ponens-right
  :short "Modus ponens with an equivalence, from right to left."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-elim-right)
     and @(tsee theoremp-modus-ponens)."))
  (implies (and (formp form1)
                (theoremp axioms form2)
                (theoremp axioms (form-iff form1 form2)))
           (theoremp axioms form1))
  :use (theoremp-iff-elim-right
        (:instance theoremp-modus-ponens
                   (form1 form2)
                   (form2 form1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-cong-not
  :short "Congruence of equivalence with respect to negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two implications,
     derived via @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-iff-elim-right),
     are contraposed via @(tsee theoremp-contraposition),
     and recombined via @(tsee theoremp-iff-intro)."))
  (implies (theoremp axioms (form-iff form1 form2))
           (theoremp axioms (form-iff (form-not form1) (form-not form2))))
  :use (theoremp-iff-elim-left
        theoremp-iff-elim-right
        theoremp-contraposition
        (:instance theoremp-contraposition
                   (form1 form2)
                   (form2 form1))
        (:instance theoremp-iff-intro
                   (form1 (form-not form1))
                   (form2 (form-not form2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-cong-or
  :short "Congruence of equivalence with respect to disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implications in the two equivalences,
     derived via @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-iff-elim-right),
     are combined in each direction via @(tsee theoremp-or-mono-as-imp),
     and the results are recombined via @(tsee theoremp-iff-intro)."))
  (implies (and (theoremp axioms (form-iff form1 form2))
                (theoremp axioms (form-iff form3 form4)))
           (theoremp axioms (form-iff (form-or form1 form3)
                                      (form-or form2 form4))))
  :use (theoremp-iff-elim-left
        theoremp-iff-elim-right
        (:instance theoremp-iff-elim-left
                   (form1 form3)
                   (form2 form4))
        (:instance theoremp-iff-elim-right
                   (form1 form3)
                   (form2 form4))
        (:instance theoremp-or-mono-as-imp
                   (form1 form1)
                   (form2 form3)
                   (form3 form2)
                   (form4 form4))
        (:instance theoremp-or-mono-as-imp
                   (form1 form2)
                   (form2 form4)
                   (form3 form1)
                   (form4 form3))
        (:instance theoremp-iff-intro
                   (form1 (form-or form1 form3))
                   (form2 (form-or form2 form4)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-cong-and
  :short "Congruence of equivalence with respect to conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-cong-not)
     and @(tsee theoremp-iff-cong-or),
     because a conjunction is
     the negation of the disjunction of the negated conjuncts."))
  (implies (and (theoremp axioms (form-iff form1 form2))
                (theoremp axioms (form-iff form3 form4)))
           (theoremp axioms (form-iff (form-and form1 form3)
                                      (form-and form2 form4))))
  :use (theoremp-iff-cong-not
        (:instance theoremp-iff-cong-not
                   (form1 form3)
                   (form2 form4))
        (:instance theoremp-iff-cong-or
                   (form1 (form-not form1))
                   (form2 (form-not form2))
                   (form3 (form-not form3))
                   (form4 (form-not form4)))
        (:instance theoremp-iff-cong-not
                   (form1 (form-or (form-not form1) (form-not form3)))
                   (form2 (form-or (form-not form2) (form-not form4)))))
  :enable form-and)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-cong-imp
  :short "Congruence of equivalence with respect to implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-cong-not)
     and @(tsee theoremp-iff-cong-or),
     because an implication is
     the disjunction of the negated antecedent with the consequent."))
  (implies (and (theoremp axioms (form-iff form1 form2))
                (theoremp axioms (form-iff form3 form4)))
           (theoremp axioms (form-iff (form-imp form1 form3)
                                      (form-imp form2 form4))))
  :use (theoremp-iff-cong-not
        (:instance theoremp-iff-cong-or
                   (form1 (form-not form1))
                   (form2 (form-not form2))))
  :enable form-imp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled theoremp-iff-cong-iff
  :short "Congruence of equivalence with respect to equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-cong-imp)
     and @(tsee theoremp-iff-cong-and),
     because an equivalence is a conjunction of two implications."))
  (implies (and (theoremp axioms (form-iff form1 form2))
                (theoremp axioms (form-iff form3 form4)))
           (theoremp axioms (form-iff (form-iff form1 form3)
                                      (form-iff form2 form4))))
  :use (theoremp-iff-cong-imp
        (:instance theoremp-iff-cong-imp
                   (form1 form3)
                   (form2 form4)
                   (form3 form1)
                   (form4 form2))
        (:instance theoremp-iff-cong-and
                   (form1 (form-imp form1 form3))
                   (form2 (form-imp form2 form4))
                   (form3 (form-imp form3 form1))
                   (form4 (form-imp form4 form2))))
  :enable form-iff)
