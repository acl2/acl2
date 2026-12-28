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

(defxdoc+ propositional-formula-derived-rules
  :parents (provability-derived-rules)
  :short "Derived inference rules for propositional reasoning on formulas."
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
    "The validity theorems of the proof tree constructors of these rules
     (see @(see provability-derived-rules))
     are proved via the rule set in
     @(see propositional-proof-validp-ruleset).
     The only exceptions are
     @(tsee theoremp-modus-ponens-list),
     @(tsee theoremp-detach-axioms),
     @(tsee theoremp-or-list-from-member-as-thm), and
     @(tsee theoremp-or-list-from-subset-as-thm),
     whose validity theorems are proved by induction.")
   (xdoc::p
    "In the derivation sketches in the documentation of these rules,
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
     equivalence."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection propositional-proof-validp-ruleset
  :short "Rule set for the validity theorems
          of the proof tree constructors of the derived rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "It consists of the rule set in
     @(see provability-proof-constructor-validity)
     and of the definitions of the formula abbreviations
     for implication, conjunction, and equivalence.")
   (xdoc::p
    "The validity theorem of each proof tree constructor
     is proved via this rule set,
     except the ones of
     @(tsee theoremp-modus-ponens-list),
     @(tsee theoremp-detach-axioms),
     @(tsee theoremp-or-list-from-member-as-thm), and
     @(tsee theoremp-or-list-from-subset-as-thm).
     The validity theorems are enabled by default:
     thus, each proof also uses the validity theorems
     of the proof tree constructors that precede it."))

  (acl2::def-ruleset propositional-proof-validp-ruleset
    '(provability-proof-validp-ruleset
      form-imp
      form-and
      form-iff)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-comm
  :short "Commutativity of disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via a cut between the premise
     and the propositional axiom for the left disjunct."))

  (define theoremp-proof-or-comm ((axioms form-setp)
                                  (form1 formp)
                                  (form2 formp)
                                  (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      (theoremp-proof-cut axioms form1 form2 form1
                          proof
                          (theoremp-proof-propositional axioms form1)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-comm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-or form2 form1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-or form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-comm
    (implies (theoremp axioms (form-or form1 form2))
             (theoremp axioms (form-or form2 form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-comm
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-or form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-or form2 form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-expansion-right
  :short "Expansion on the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This complements the defining rule @('expansion'),
     which adds the new disjunct on the left.
     It is derived from that rule via @(tsee theoremp-or-comm)."))

  (define theoremp-proof-expansion-right ((axioms form-setp)
                                          (form1 formp)
                                          (form2 formp)
                                          (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form2 \/ form1, by expansion:
         (proof (theoremp-proof-expansion axioms form2 form1 proof)))
      ;; form1 \/ form2, by commutativity:
      (theoremp-proof-or-comm axioms form2 form1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-expansion-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-or form1 form2))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-fix form1)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-expansion-right
    (implies (theoremp axioms form1)
             (theoremp axioms (form-or form1 form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form1))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-expansion-right
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form1)))
                     (_axioms axioms)
                     (_theorem (form-or form1 form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-associativity-right
  :short "Associativity to the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This complements the defining rule @('associativity'),
     which associates to the left.
     It is derived by alternating
     @(tsee theoremp-or-comm), three times,
     with that rule, twice."))

  (define theoremp-proof-associativity-right ((axioms form-setp)
                                              (form1 formp)
                                              (form2 formp)
                                              (form3 formp)
                                              (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form3 \/ (form1 \/ form2), by commutativity:
         (proof (theoremp-proof-or-comm
                 axioms (form-or form1 form2) form3 proof))
         ;; (form3 \/ form1) \/ form2, by associativity:
         (proof (theoremp-proof-associativity axioms form3 form1 form2 proof))
         ;; form2 \/ (form3 \/ form1), by commutativity:
         (proof (theoremp-proof-or-comm
                 axioms (form-or form3 form1) form2 proof))
         ;; (form2 \/ form3) \/ form1, by associativity:
         (proof (theoremp-proof-associativity axioms form2 form3 form1 proof)))
      ;; form1 \/ (form2 \/ form3), by commutativity:
      (theoremp-proof-or-comm axioms (form-or form2 form3) form1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-associativity-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-or form1 (form-or form2 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-or (form-or form1 form2) form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-associativity-right
    (implies (theoremp axioms (form-or (form-or form1 form2) form3))
             (theoremp axioms (form-or form1 (form-or form2 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or (form-or form1 form2) form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-associativity-right
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-or (form-or form1 form2) form3))))
                     (_axioms axioms)
                     (_theorem (form-or form1 (form-or form2 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-expansion-as-thm
  :short "Expansion, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from the propositional axiom for the antecedent,
     via @(tsee theoremp-or-comm), expansion, associativity,
     and @(tsee theoremp-or-comm) again."))

  (define theoremp-proof-expansion-as-thm ((axioms form-setp)
                                           (form1 formp)
                                           (form2 formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form2 \/ form2, by the propositional axiom:
         (proof (theoremp-proof-propositional axioms form2))
         ;; form2 \/ ~form2, by commutativity:
         (proof (theoremp-proof-or-comm axioms (form-not form2) form2 proof))
         ;; form1 \/ (form2 \/ ~form2), by expansion:
         (proof (theoremp-proof-expansion
                 axioms form1 (form-or form2 (form-not form2)) proof))
         ;; (form1 \/ form2) \/ ~form2, by associativity:
         (proof (theoremp-proof-associativity
                 axioms form1 form2 (form-not form2) proof)))
      ;; form2 ==> (form1 \/ form2), by commutativity:
      (theoremp-proof-or-comm
       axioms (form-or form1 form2) (form-not form2) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-expansion-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp form2 (form-or form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-expansion-as-thm
    (implies (form-setp axioms)
             (theoremp axioms (form-imp form2 (form-or form1 form2))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-expansion-as-thm
                            axioms form1 form2))
                    (_axioms axioms)
                    (_theorem (form-imp form2 (form-or form1 form2))))))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-expansion-right-as-thm
  :short "Expansion on the right, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from the propositional axiom for the antecedent,
     via @(tsee theoremp-expansion-right)
     and @(tsee theoremp-associativity-right)."))

  (define theoremp-proof-expansion-right-as-thm ((axioms form-setp)
                                                 (form1 formp)
                                                 (form2 formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1 \/ form1, by the propositional axiom:
         (proof (theoremp-proof-propositional axioms form1))
         ;; (~form1 \/ form1) \/ form2, by expansion on the right:
         (proof (theoremp-proof-expansion-right
                 axioms (form-or (form-not form1) form1) form2 proof)))
      ;; form1 ==> (form1 \/ form2), by associativity to the right:
      (theoremp-proof-associativity-right
       axioms (form-not form1) form1 form2 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-expansion-right-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp form1 (form-or form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-expansion-right-as-thm
    (implies (form-setp axioms)
             (theoremp axioms (form-imp form1 (form-or form1 form2))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-expansion-right-as-thm
                            axioms form1 form2))
                    (_axioms axioms)
                    (_theorem (form-imp form1 (form-or form1 form2))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-disjunctive-syllogism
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

  (define theoremp-proof-disjunctive-syllogism ((axioms form-setp)
                                                (form1 formp)
                                                (form2 formp)
                                                (proof1 theoremp-proofp)
                                                (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1 \/ form2, by expansion on the right:
         (proof2 (theoremp-proof-expansion-right
                  axioms (form-not form1) form2 proof2))
         ;; form2 \/ form2, by cut:
         (proof (theoremp-proof-cut axioms form1 form2 form2 proof1 proof2)))
      ;; form2, by contraction:
      (theoremp-proof-contraction axioms form2 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-disjunctive-syllogism
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-or form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-not form1)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-disjunctive-syllogism
    (implies (and (formp form2)
                  (theoremp axioms (form-or form1 form2))
                  (theoremp axioms (form-not form1)))
             (theoremp axioms form2))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not form1)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-disjunctive-syllogism
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-or form1 form2))
                             (theoremp-proof axioms (form-not form1))))
                     (_axioms axioms)
                     (_theorem form2)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-elim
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

  (define theoremp-proof-or-elim ((axioms form-setp)
                                  (form1 formp)
                                  (form2 formp)
                                  (form3 formp)
                                  (proof1 theoremp-proofp)
                                  (proof2 theoremp-proofp)
                                  (proof3 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form2 \/ form3, by cut:
         (proof (theoremp-proof-cut axioms form1 form2 form3 proof1 proof2))
         ;; form3 \/ form3, by cut:
         (proof (theoremp-proof-cut axioms form2 form3 form3 proof proof3)))
      ;; form3, by contraction:
      (theoremp-proof-contraction axioms form3 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-elim
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-or form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form1 form3))
                           (theoremp-proof-validp proof3
                                                  axioms
                                                  (form-imp form2 form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-elim
    (implies (and (formp form3)
                  (theoremp axioms (form-or form1 form2))
                  (theoremp axioms (form-imp form1 form3))
                  (theoremp axioms (form-imp form2 form3)))
             (theoremp axioms form3))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form3)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-elim
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof axioms (form-or form1 form2))
                             (theoremp-proof axioms (form-imp form1 form3))
                             (theoremp-proof axioms (form-imp form2 form3))))
                     (_axioms axioms)
                     (_theorem form3)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-mono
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

  (define theoremp-proof-or-mono ((axioms form-setp)
                                  (form1 formp)
                                  (form2 formp)
                                  (form3 formp)
                                  (form4 formp)
                                  (proof1 theoremp-proofp)
                                  (proof2 theoremp-proofp)
                                  (proof3 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; form2 \/ form3, by cut:
         (proof (theoremp-proof-cut axioms form1 form2 form3 proof1 proof2)))
      ;; form3 \/ form4, by cut:
      (theoremp-proof-cut axioms form2 form3 form4 proof proof3))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-mono
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-or form3 form4))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-or form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form1 form3))
                           (theoremp-proof-validp proof3
                                                  axioms
                                                  (form-imp form2 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-mono
    (implies (and (theoremp axioms (form-or form1 form2))
                  (theoremp axioms (form-imp form1 form3))
                  (theoremp axioms (form-imp form2 form4)))
             (theoremp axioms (form-or form3 form4)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form3)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-mono
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-or form1 form2))
                             (theoremp-proof axioms (form-imp form1 form3))
                             (theoremp-proof axioms (form-imp form2 form4))))
                     (_axioms axioms)
                     (_theorem (form-or form3 form4))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-modus-ponens
  :short "Modus ponens."
  :long
  (xdoc::topstring
   (xdoc::p
    "The antecedent is expanded on the right with the consequent,
     via @(tsee theoremp-expansion-right).
     A cut between that and the implication
     yields the disjunction of the consequent with itself,
     which is contracted."))

  (define theoremp-proof-modus-ponens ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form1 \/ form2, by expansion on the right:
         (proof1 (theoremp-proof-expansion-right axioms form1 form2 proof1))
         ;; form2 \/ form2, by cut:
         (proof (theoremp-proof-cut axioms form1 form2 form2 proof1 proof2)))
      ;; form2, by contraction:
      (theoremp-proof-contraction axioms form2 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-modus-ponens
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-fix form1))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-modus-ponens
    (implies (and (formp form2)
                  (theoremp axioms form1)
                  (theoremp axioms (form-imp form1 form2)))
             (theoremp axioms form2))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form1))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-modus-ponens
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form1)
                             (theoremp-proof axioms (form-imp form1 form2))))
                     (_axioms axioms)
                     (_theorem form2)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-modus-ponens-list
  :short "Modus ponens with a list of antecedents."
  :long
  (xdoc::topstring
   (xdoc::p
    "The derivation is by recursion on the list of antecedents.
     If there are no antecedents, the implication is the consequent.
     Otherwise, @(tsee theoremp-modus-ponens),
     applied to the first antecedent and to the implication,
     yields the implication from the other antecedents to the consequent,
     to which the recursion applies.")
   (xdoc::p
    "Unlike the validity theorems of most derived rules,
     the one of this rule is an implication:
     if the proof trees of the premises are valid for the premises,
     the constructed proof tree is valid for the conclusion of the rule.
     The converse does not hold:
     the proof tree of the list of antecedents
     consists of @('cons') nodes and a final @('nil') node,
     of which the constructed proof tree includes
     only the proof trees of the single antecedents,
     i.e. the first premises of the @('cons') nodes."))

  (define theoremp-proof-modus-ponens-list ((axioms form-setp)
                                            (forms form-listp)
                                            (form formp)
                                            (proof1 theoremsp-proofp)
                                            (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* (((when (endp forms)) (theoremp-proof-fix proof2)))
      (theoremsp-proof-case
       proof1
       :nil (theoremp-proof-fix proof2)
       :cons
       (b* (;; (cdr forms) ==> form, by modus ponens:
            (proof2 (theoremp-proof-modus-ponens
                     axioms
                     (car forms)
                     (form-imp-list (cdr forms) form)
                     proof1.premise1-proof
                     proof2)))
         ;; form, by recursion:
         (theoremp-proof-modus-ponens-list axioms
                                           (cdr forms)
                                           form
                                           proof1.premise2-proof
                                           proof2))))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-modus-ponens-list
      (implies (and (formp form)
                    (theoremsp-proof-validp proof1 axioms forms)
                    (theoremp-proof-validp proof2
                                           axioms
                                           (form-imp-list forms form)))
               (theoremp-proof-validp new-proof axioms form))
      :hints (("Goal"
               :induct t
               :expand (theoremsp-proof-validp proof1 axioms forms)
               :in-theory (enable form-imp-list
                                  theoremsp-nil-validp
                                  theoremsp-cons-validp)))))

  (defruled theoremp-modus-ponens-list
    (implies (and (formp form)
                  (theoremsp axioms forms)
                  (theoremp axioms (form-imp-list forms form)))
             (theoremp axioms form))
    :use ((:instance theoremsp-proof-validp-when-theoremsp
                     (theorems forms))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp-list forms form)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-modus-ponens-list
                             axioms
                             forms
                             form
                             (theoremsp-proof axioms forms)
                             (theoremp-proof axioms
                                             (form-imp-list forms form))))
                     (_axioms axioms)
                     (_theorem form)))))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-detach-axioms
  :short "Detachment of antecedents that are axioms."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication is @(tsee form-imp-set)
     of a subset of the axioms and of the consequent.
     The antecedents are detached one at a time,
     via @(tsee theoremp-modus-ponens)
     and the defining rule @('from-axiom').")
   (xdoc::p
    "The validity theorem of this rule is an implication,
     because the constructed proof tree
     may be valid for a formula other than the consequent:
     if there are no antecedents,
     it is the proof tree of the premise."))

  (define theoremp-proof-detach-axioms ((axioms form-setp)
                                        (forms form-setp)
                                        (form formp)
                                        (proof theoremp-proofp))
    :guard (set::subset forms axioms)
    :returns (new-proof theoremp-proofp)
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
    :guard-hints
    (("Goal" :use (:instance set::subset-transitive
                             (x (set::tail forms))
                             (y forms)
                             (z axioms))))
    ///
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
                            set::subset-transitive)))))

  (defruled theoremp-detach-axioms
    (implies (and (formp form)
                  (set::subset forms axioms)
                  (theoremp axioms (form-imp-set forms form)))
             (theoremp axioms form))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp-set forms form)))
          (:instance theoremp-proof-validp-of-theoremp-proof-detach-axioms
                     (proof (theoremp-proof axioms
                                            (form-imp-set forms form))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-detach-axioms
                             axioms
                             forms
                             form
                             (theoremp-proof axioms
                                             (form-imp-set forms form))))
                     (_axioms axioms)
                     (_theorem form)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-modus-tollens
  :short "Modus tollens."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication, which is a disjunction,
     is commuted via @(tsee theoremp-or-comm).
     Then @(tsee theoremp-disjunctive-syllogism) applies
     to that and to the negated consequent."))

  (define theoremp-proof-modus-tollens ((axioms form-setp)
                                        (form1 formp)
                                        (form2 formp)
                                        (proof1 theoremp-proofp)
                                        (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form2 \/ ~form1, by commutativity:
         (proof1 (theoremp-proof-or-comm
                  axioms (form-not form1) form2 proof1)))
      ;; ~form1, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms form2 (form-not form1) proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-modus-tollens
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not form1))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-not form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-modus-tollens
    (implies (and (theoremp axioms (form-imp form1 form2))
                  (theoremp axioms (form-not form2)))
             (theoremp axioms (form-not form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-modus-tollens
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-imp form1 form2))
                             (theoremp-proof axioms (form-not form2))))
                     (_axioms axioms)
                     (_theorem (form-not form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-imp-refl
  :short "Reflexivity of implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom, expressed as an implication."))

  (define theoremp-proof-imp-refl ((axioms form-setp)
                                   (form formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form)))
      ;; form ==> form, by the propositional axiom:
      (theoremp-proof-propositional axioms form))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-imp-refl
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem (form-imp form form))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-imp-refl
    (implies (form-setp axioms)
             (theoremp axioms (form-imp form form)))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-imp-refl axioms form))
                    (_axioms axioms)
                    (_theorem (form-imp form form)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-imp-trans
  :short "Transitivity of implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implication to the middle formula, which is a disjunction,
     is commuted via @(tsee theoremp-or-comm),
     and then cut with the implication from the middle formula."))

  (define theoremp-proof-imp-trans ((axioms form-setp)
                                    (form1 formp)
                                    (form2 formp)
                                    (form3 formp)
                                    (proof1 theoremp-proofp)
                                    (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form2 \/ ~form1, by commutativity:
         (proof1 (theoremp-proof-or-comm
                  axioms (form-not form1) form2 proof1)))
      ;; form1 ==> form3, by cut:
      (theoremp-proof-cut axioms form2 (form-not form1) form3 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-imp-trans
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-imp form1 form3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form2 form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-imp-trans
    (implies (and (theoremp axioms (form-imp form1 form2))
                  (theoremp axioms (form-imp form2 form3)))
             (theoremp axioms (form-imp form1 form3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-imp-trans
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof axioms (form-imp form1 form2))
                             (theoremp-proof axioms (form-imp form2 form3))))
                     (_axioms axioms)
                     (_theorem (form-imp form1 form3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-contraposition
  :short "Contraposition."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the negated consequent,
     commuted via @(tsee theoremp-or-comm),
     is the implication from the consequent to its double negation.
     That is composed with the premise via @(tsee theoremp-imp-trans),
     and the result is commuted via @(tsee theoremp-or-comm)."))

  (define theoremp-proof-contraposition ((axioms form-setp)
                                         (form1 formp)
                                         (form2 formp)
                                         (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~~form2 \/ ~form2, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms (form-not form2)))
         ;; form2 ==> ~~form2, by commutativity:
         (proof2 (theoremp-proof-or-comm
                  axioms (form-not (form-not form2)) (form-not form2) proof1))
         ;; form1 ==> ~~form2, by transitivity of implication:
         (proof3 (theoremp-proof-imp-trans
                  axioms
                  form1
                  form2
                  (form-not (form-not form2))
                  proof
                  proof2)))
      ;; ~form2 ==> ~form1, by commutativity:
      (theoremp-proof-or-comm
       axioms (form-not form1) (form-not (form-not form2)) proof3))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-contraposition
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp (form-not form2) (form-not form1)))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-imp form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-contraposition
    (implies (theoremp axioms (form-imp form1 form2))
             (theoremp axioms (form-imp (form-not form2) (form-not form1))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-contraposition
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-imp form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-imp (form-not form2) (form-not form1)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-contraposition-converse
  :short "Converse of contraposition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via a cut between
     the propositional axiom for the consequent of the conclusion
     and the premise,
     followed by @(tsee theoremp-or-comm)."))

  (define theoremp-proof-contraposition-converse ((axioms form-setp)
                                                  (form1 formp)
                                                  (form2 formp)
                                                  (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form2 \/ form2, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms form2))
         ;; form2 \/ ~form1, by cut:
         (proof2 (theoremp-proof-cut
                  axioms
                  (form-not form2)
                  form2
                  (form-not form1)
                  proof1
                  proof)))
      ;; form1 ==> form2, by commutativity:
      (theoremp-proof-or-comm axioms form2 (form-not form1) proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-contraposition-converse
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-imp form1 form2))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-imp (form-not form2) (form-not form1))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-contraposition-converse
    (implies (theoremp axioms (form-imp (form-not form2) (form-not form1)))
             (theoremp axioms (form-imp form1 form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp (form-not form2) (form-not form1))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-contraposition-converse
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-imp (form-not form2) (form-not form1)))))
                     (_axioms axioms)
                     (_theorem (form-imp form1 form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-not-intro
  :short "Introduction of double negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the negated formula,
     commuted via @(tsee theoremp-or-comm),
     is the implication from the formula to its double negation,
     to which @(tsee theoremp-modus-ponens) applies."))

  (define theoremp-proof-not-not-intro ((axioms form-setp)
                                        (form formp)
                                        (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; ~~form \/ ~form, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms (form-not form)))
         ;; form ==> ~~form, by commutativity:
         (proof2 (theoremp-proof-or-comm
                  axioms (form-not (form-not form)) (form-not form) proof1)))
      ;; ~~form, by modus ponens:
      (theoremp-proof-modus-ponens
       axioms form (form-not (form-not form)) proof proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-not-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not (form-not form)))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-fix form)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-not-intro
    (implies (theoremp axioms form)
             (theoremp axioms (form-not (form-not form))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-not-intro
                             axioms
                             form
                             (theoremp-proof axioms form)))
                     (_axioms axioms)
                     (_theorem (form-not (form-not form)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-not-intro-as-thm
  :short "Introduction of double negation, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom for the negated formula,
     commuted via @(tsee theoremp-or-comm)."))

  (define theoremp-proof-not-not-intro-as-thm ((axioms form-setp)
                                               (form formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; ~~form \/ ~form, by the propositional axiom:
         (proof (theoremp-proof-propositional axioms (form-not form))))
      ;; form ==> ~~form, by commutativity:
      (theoremp-proof-or-comm
       axioms (form-not (form-not form)) (form-not form) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-not-intro-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp form (form-not (form-not form))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-not-intro-as-thm
    (implies (form-setp axioms)
             (theoremp axioms (form-imp form (form-not (form-not form)))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-not-not-intro-as-thm axioms form))
                    (_axioms axioms)
                    (_theorem (form-imp form (form-not (form-not form)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-not-elim
  :short "Elimination of double negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via @(tsee theoremp-disjunctive-syllogism),
     applied to the propositional axiom for the formula
     and to the double negation."))

  (define theoremp-proof-not-not-elim ((axioms form-setp)
                                       (form formp)
                                       (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; ~form \/ form, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms form)))
      ;; form, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms (form-not form) form proof1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-not-elim
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-not form))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-not-elim
    (implies (and (formp form)
                  (theoremp axioms (form-not (form-not form))))
             (theoremp axioms form))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-not form))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-not-elim
                             axioms
                             form
                             (theoremp-proof
                              axioms
                              (form-not (form-not form)))))
                     (_axioms axioms)
                     (_theorem form)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-not-elim-as-thm
  :short "Elimination of double negation, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-not-not-intro-as-thm),
     for the negated formula,
     via @(tsee theoremp-contraposition-converse)."))

  (define theoremp-proof-not-not-elim-as-thm ((axioms form-setp)
                                              (form formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; ~form ==> ~~~form,
         ;; by introduction of double negation as an implication:
         (proof (theoremp-proof-not-not-intro-as-thm axioms (form-not form))))
      ;; ~~form ==> form, by the converse of contraposition:
      (theoremp-proof-contraposition-converse
       axioms (form-not (form-not form)) form proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-not-elim-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp (form-not (form-not form)) form))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-not-elim-as-thm
    (implies (form-setp axioms)
             (theoremp axioms (form-imp (form-not (form-not form)) form)))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-not-not-elim-as-thm axioms form))
                    (_axioms axioms)
                    (_theorem (form-imp (form-not (form-not form)) form)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-or-intro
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

  (define theoremp-proof-not-or-intro ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~(form1 \/ form2) \/ (form1 \/ form2), by the propositional axiom:
         (proof (theoremp-proof-propositional axioms (form-or form1 form2)))
         ;; (form1 \/ form2) \/ ~(form1 \/ form2), by commutativity:
         (proof (theoremp-proof-or-comm
                 axioms
                 (form-not (form-or form1 form2))
                 (form-or form1 form2)
                 proof))
         ;; form1 \/ (form2 \/ ~(form1 \/ form2)),
         ;; by associativity to the right:
         (proof (theoremp-proof-associativity-right
                 axioms form1 form2 (form-not (form-or form1 form2)) proof))
         ;; form2 \/ ~(form1 \/ form2), by disjunctive syllogism:
         (proof (theoremp-proof-disjunctive-syllogism
                 axioms
                 form1
                 (form-or form2 (form-not (form-or form1 form2)))
                 proof
                 proof1)))
      ;; ~(form1 \/ form2), by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms form2 (form-not (form-or form1 form2)) proof proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-or-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not (form-or form1 form2)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-not form1))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-not form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-or-intro
    (implies (and (theoremp axioms (form-not form1))
                  (theoremp axioms (form-not form2)))
             (theoremp axioms (form-not (form-or form1 form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not form1)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-or-intro
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-not form1))
                             (theoremp-proof axioms (form-not form2))))
                     (_axioms axioms)
                     (_theorem (form-not (form-or form1 form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-or-elim-left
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

  (define theoremp-proof-not-or-elim-left ((axioms form-setp)
                                           (form1 formp)
                                           (form2 formp)
                                           (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1 \/ form1, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms form1))
         ;; (~form1 \/ form1) \/ form2, by expansion on the right:
         (proof2 (theoremp-proof-expansion-right
                  axioms (form-or (form-not form1) form1) form2 proof1))
         ;; ~form1 \/ (form1 \/ form2), by associativity to the right:
         (proof3 (theoremp-proof-associativity-right
                  axioms (form-not form1) form1 form2 proof2))
         ;; (form1 \/ form2) \/ ~form1, by commutativity:
         (proof4 (theoremp-proof-or-comm
                  axioms (form-not form1) (form-or form1 form2) proof3)))
      ;; ~form1, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms (form-or form1 form2) (form-not form1) proof4 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-or-elim-left
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not form1))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-or form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-or-elim-left
    (implies (theoremp axioms (form-not (form-or form1 form2)))
             (theoremp axioms (form-not form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-or form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-or-elim-left
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-not (form-or form1 form2)))))
                     (_axioms axioms)
                     (_theorem (form-not form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-or-elim-right
  :short "Right elimination of negated disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The propositional axiom for the right disjunct yields,
     via @(tsee theoremp-or-comm), expansion, and associativity,
     the disjunction of the non-negated disjunction
     with the negated right disjunct.
     The latter follows via @(tsee theoremp-disjunctive-syllogism)."))

  (define theoremp-proof-not-or-elim-right ((axioms form-setp)
                                            (form1 formp)
                                            (form2 formp)
                                            (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form2 \/ form2, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms form2))
         ;; form2 \/ ~form2, by commutativity:
         (proof2 (theoremp-proof-or-comm axioms (form-not form2) form2 proof1))
         ;; form1 \/ (form2 \/ ~form2), by expansion:
         (proof3 (theoremp-proof-expansion
                  axioms form1 (form-or form2 (form-not form2)) proof2))
         ;; (form1 \/ form2) \/ ~form2, by associativity:
         (proof4 (theoremp-proof-associativity
                  axioms form1 form2 (form-not form2) proof3)))
      ;; ~form2, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms (form-or form1 form2) (form-not form2) proof4 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-or-elim-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not form2))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-or form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-or-elim-right
    (implies (theoremp axioms (form-not (form-or form1 form2)))
             (theoremp axioms (form-not form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-or form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-or-elim-right
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-not (form-or form1 form2)))))
                     (_axioms axioms)
                     (_theorem (form-not form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-imp-intro
  :short "Introduction of negated implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The antecedent is doubly negated via @(tsee theoremp-not-not-intro).
     Then @(tsee theoremp-not-or-intro) applies,
     because an implication is
     the disjunction of the negated antecedent with the consequent."))

  (define theoremp-proof-not-imp-intro ((axioms form-setp)
                                        (form1 formp)
                                        (form2 formp)
                                        (proof1 theoremp-proofp)
                                        (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~~form1, by introduction of double negation:
         (proof1 (theoremp-proof-not-not-intro axioms form1 proof1)))
      ;; ~(form1 ==> form2), by introduction of negated disjunction:
      (theoremp-proof-not-or-intro
       axioms (form-not form1) form2 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-imp-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not (form-imp form1 form2)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-fix form1))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-not form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-imp-intro
    (implies (and (theoremp axioms form1)
                  (theoremp axioms (form-not form2)))
             (theoremp axioms (form-not (form-imp form1 form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form1))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-imp-intro
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form1)
                             (theoremp-proof axioms (form-not form2))))
                     (_axioms axioms)
                     (_theorem (form-not (form-imp form1 form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-imp-elim-left
  :short "Left elimination of negated implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The double negation of the antecedent,
     derived via @(tsee theoremp-not-or-elim-left),
     is eliminated via @(tsee theoremp-not-not-elim)."))

  (define theoremp-proof-not-imp-elim-left ((axioms form-setp)
                                            (form1 formp)
                                            (form2 formp)
                                            (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~~form1, by left elimination of negated disjunction:
         (proof (theoremp-proof-not-or-elim-left
                 axioms (form-not form1) form2 proof)))
      ;; form1, by elimination of double negation:
      (theoremp-proof-not-not-elim axioms form1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-imp-elim-left
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form1))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-imp form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-imp-elim-left
    (implies (and (formp form1)
                  (theoremp axioms (form-not (form-imp form1 form2))))
             (theoremp axioms form1))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-imp form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-imp-elim-left
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-not (form-imp form1 form2)))))
                     (_axioms axioms)
                     (_theorem form1)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-not-imp-elim-right
  :short "Right elimination of negated implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-not-or-elim-right)."))

  (define theoremp-proof-not-imp-elim-right ((axioms form-setp)
                                             (form1 formp)
                                             (form2 formp)
                                             (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; ~form2, by right elimination of negated disjunction:
      (theoremp-proof-not-or-elim-right axioms (form-not form1) form2 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-not-imp-elim-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not form2))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-imp form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-not-imp-elim-right
    (implies (theoremp axioms (form-not (form-imp form1 form2)))
             (theoremp axioms (form-not form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-imp form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-not-imp-elim-right
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-not (form-imp form1 form2)))))
                     (_axioms axioms)
                     (_theorem (form-not form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-intro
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

  (define theoremp-proof-and-intro ((axioms form-setp)
                                    (form1 formp)
                                    (form2 formp)
                                    (proof1 theoremp-proofp)
                                    (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; (form1 /\ form2) \/ (~form1 \/ ~form2), by the propositional axiom:
         (proof (theoremp-proof-propositional
                 axioms (form-or (form-not form1) (form-not form2))))
         ;; ((form1 /\ form2) \/ ~form1) \/ ~form2, by associativity:
         (proof (theoremp-proof-associativity
                 axioms
                 (form-and form1 form2)
                 (form-not form1)
                 (form-not form2)
                 proof))
         ;; form2 ==> ((form1 /\ form2) \/ ~form1), by commutativity:
         (proof (theoremp-proof-or-comm
                 axioms
                 (form-or (form-and form1 form2) (form-not form1))
                 (form-not form2)
                 proof))
         ;; (form1 /\ form2) \/ ~form1, by modus ponens:
         (proof (theoremp-proof-modus-ponens
                 axioms
                 form2
                 (form-or (form-and form1 form2) (form-not form1))
                 proof2
                 proof))
         ;; form1 ==> (form1 /\ form2), by commutativity:
         (proof (theoremp-proof-or-comm
                 axioms (form-and form1 form2) (form-not form1) proof)))
      ;; form1 /\ form2, by modus ponens:
      (theoremp-proof-modus-ponens
       axioms form1 (form-and form1 form2) proof1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-and form1 form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-fix form1))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-fix form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-intro
    (implies (and (theoremp axioms form1)
                  (theoremp axioms form2))
             (theoremp axioms (form-and form1 form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form1))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem form2))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-intro
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form1)
                             (theoremp-proof axioms form2)))
                     (_axioms axioms)
                     (_theorem (form-and form1 form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-intro-as-thm
  :short "Introduction of conjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom for
     the disjunction of the negated conjuncts,
     commuted via @(tsee theoremp-or-comm)
     and associated to the right
     via @(tsee theoremp-associativity-right)."))

  (define theoremp-proof-and-intro-as-thm ((axioms form-setp)
                                           (form1 formp)
                                           (form2 formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; (form1 /\ form2) \/ (~form1 \/ ~form2), by the propositional axiom:
         (proof (theoremp-proof-propositional
                 axioms (form-or (form-not form1) (form-not form2))))
         ;; (~form1 \/ ~form2) \/ (form1 /\ form2), by commutativity:
         (proof (theoremp-proof-or-comm
                 axioms
                 (form-and form1 form2)
                 (form-or (form-not form1) (form-not form2))
                 proof)))
      ;; form1 ==> (form2 ==> (form1 /\ form2)), by associativity to the right:
      (theoremp-proof-associativity-right
       axioms (form-not form1) (form-not form2) (form-and form1 form2) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-intro-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp form1
                                       (form-imp form2
                                                 (form-and form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-intro-as-thm
    (implies (form-setp axioms)
             (theoremp axioms
                       (form-imp form1
                                 (form-imp form2
                                           (form-and form1 form2)))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-and-intro-as-thm
                            axioms form1 form2))
                    (_axioms axioms)
                    (_theorem (form-imp form1
                                        (form-imp form2
                                                  (form-and form1 form2)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-elim-left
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

  (define theoremp-proof-and-elim-left ((axioms form-setp)
                                        (form1 formp)
                                        (form2 formp)
                                        (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1 \/ form1, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms form1))
         ;; form1 \/ ~form1, by commutativity:
         (proof2 (theoremp-proof-or-comm axioms (form-not form1) form1 proof1))
         ;; ~form2 \/ (form1 \/ ~form1), by expansion:
         (proof3 (theoremp-proof-expansion
                  axioms
                  (form-not form2)
                  (form-or form1 (form-not form1))
                  proof2))
         ;; (~form2 \/ form1) \/ ~form1, by associativity:
         (proof4 (theoremp-proof-associativity
                  axioms (form-not form2) form1 (form-not form1) proof3))
         ;; ~form1 \/ (~form2 \/ form1), by commutativity:
         (proof5 (theoremp-proof-or-comm
                  axioms
                  (form-or (form-not form2) form1)
                  (form-not form1)
                  proof4))
         ;; (~form1 \/ ~form2) \/ form1, by associativity:
         (proof6 (theoremp-proof-associativity
                  axioms (form-not form1) (form-not form2) form1 proof5)))
      ;; form1, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms (form-or (form-not form1) (form-not form2)) form1 proof6 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-elim-left
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-and form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-elim-left
    (implies (and (formp form1)
                  (theoremp axioms (form-and form1 form2)))
             (theoremp axioms form1))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-elim-left
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-and form1 form2))))
                     (_axioms axioms)
                     (_theorem form1)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defsection theoremp-and-elim-left-as-thm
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

  (define theoremp-proof-and-elim-left-as-thm ((axioms form-setp)
                                               (form1 formp)
                                               (form2 formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1 ==> (~form1 \/ ~form2),
         ;; by expansion on the right as an implication:
         (proof1 (theoremp-proof-expansion-right-as-thm
                  axioms (form-not form1) (form-not form2)))
         ;; (form1 /\ form2) ==> ~~form1, by contraposition:
         (proof2 (theoremp-proof-contraposition
                  axioms
                  (form-not form1)
                  (form-or (form-not form1) (form-not form2))
                  proof1))
         ;; ~~form1 ==> form1,
         ;; by elimination of double negation as an implication:
         (proof3 (theoremp-proof-not-not-elim-as-thm axioms form1)))
      ;; (form1 /\ form2) ==> form1, by transitivity of implication:
      (theoremp-proof-imp-trans
       axioms
       (form-and form1 form2)
       (form-not (form-not form1))
       form1
       proof2
       proof3))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-elim-left-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem (form-imp (form-and form1 form2) form1))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-elim-left-as-thm
    (implies (form-setp axioms)
             (theoremp axioms (form-imp (form-and form1 form2) form1)))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-and-elim-left-as-thm
                            axioms form1 form2))
                    (_axioms axioms)
                    (_theorem (form-imp (form-and form1 form2) form1)))))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-elim-right
  :short "Right elimination of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-and-elim-left),
     but without the need for @(tsee theoremp-or-comm)."))

  (define theoremp-proof-and-elim-right ((axioms form-setp)
                                         (form1 formp)
                                         (form2 formp)
                                         (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form2 \/ form2, by the propositional axiom:
         (proof1 (theoremp-proof-propositional axioms form2))
         ;; ~form1 \/ (~form2 \/ form2), by expansion:
         (proof2 (theoremp-proof-expansion
                  axioms
                  (form-not form1)
                  (form-or (form-not form2) form2)
                  proof1))
         ;; (~form1 \/ ~form2) \/ form2, by associativity:
         (proof3 (theoremp-proof-associativity
                  axioms (form-not form1) (form-not form2) form2 proof2)))
      ;; form2, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism
       axioms (form-or (form-not form1) (form-not form2)) form2 proof3 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-elim-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form2))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-and form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-elim-right
    (implies (and (formp form2)
                  (theoremp axioms (form-and form1 form2)))
             (theoremp axioms form2))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-elim-right
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-and form1 form2))))
                     (_axioms axioms)
                     (_theorem form2)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defsection theoremp-and-elim-right-as-thm
  :short "Right elimination of conjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-and-elim-left-as-thm),
     but via @(tsee theoremp-expansion-as-thm)
     instead of @(tsee theoremp-expansion-right-as-thm)."))

  (define theoremp-proof-and-elim-right-as-thm ((axioms form-setp)
                                                (form1 formp)
                                                (form2 formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form2 ==> (~form1 \/ ~form2), by expansion as an implication:
         (proof1 (theoremp-proof-expansion-as-thm
                  axioms (form-not form1) (form-not form2)))
         ;; (form1 /\ form2) ==> ~~form2, by contraposition:
         (proof2 (theoremp-proof-contraposition
                  axioms
                  (form-not form2)
                  (form-or (form-not form1) (form-not form2))
                  proof1))
         ;; ~~form2 ==> form2,
         ;; by elimination of double negation as an implication:
         (proof3 (theoremp-proof-not-not-elim-as-thm axioms form2)))
      ;; (form1 /\ form2) ==> form2, by transitivity of implication:
      (theoremp-proof-imp-trans
       axioms
       (form-and form1 form2)
       (form-not (form-not form2))
       form2
       proof2
       proof3))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-elim-right-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem (form-imp (form-and form1 form2) form2))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-elim-right-as-thm
    (implies (form-setp axioms)
             (theoremp axioms (form-imp (form-and form1 form2) form2)))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-and-elim-right-as-thm
                            axioms form1 form2))
                    (_axioms axioms)
                    (_theorem (form-imp (form-and form1 form2) form2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-comm
  :short "Commutativity of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts are derived
     via @(tsee theoremp-and-elim-left) and @(tsee theoremp-and-elim-right),
     and recombined via @(tsee theoremp-and-intro)."))

  (define theoremp-proof-and-comm ((axioms form-setp)
                                   (form1 formp)
                                   (form2 formp)
                                   (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form1, by left elimination of conjunction:
         (proof1 (theoremp-proof-and-elim-left axioms form1 form2 proof))
         ;; form2, by right elimination of conjunction:
         (proof2 (theoremp-proof-and-elim-right axioms form1 form2 proof)))
      ;; form2 /\ form1, by introduction of conjunction:
      (theoremp-proof-and-intro axioms form2 form1 proof2 proof1))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-comm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-and form2 form1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-and form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-comm
    (implies (theoremp axioms (form-and form1 form2))
             (theoremp axioms (form-and form2 form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-comm
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-and form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-and form2 form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-associativity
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

  (define theoremp-proof-and-associativity ((axioms form-setp)
                                            (form1 formp)
                                            (form2 formp)
                                            (form3 formp)
                                            (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form1, by left elimination of conjunction:
         (proof1 (theoremp-proof-and-elim-left
                  axioms form1 (form-and form2 form3) proof))
         ;; form2 /\ form3, by right elimination of conjunction:
         (proof2 (theoremp-proof-and-elim-right
                  axioms form1 (form-and form2 form3) proof))
         ;; form2, by left elimination of conjunction:
         (proof3 (theoremp-proof-and-elim-left axioms form2 form3 proof2))
         ;; form3, by right elimination of conjunction:
         (proof4 (theoremp-proof-and-elim-right axioms form2 form3 proof2))
         ;; form1 /\ form2, by introduction of conjunction:
         (proof5 (theoremp-proof-and-intro axioms form1 form2 proof1 proof3)))
      ;; (form1 /\ form2) /\ form3, by introduction of conjunction:
      (theoremp-proof-and-intro
       axioms (form-and form1 form2) form3 proof5 proof4))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-associativity
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-and (form-and form1 form2) form3))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-and form1 (form-and form2 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-associativity
    (implies (theoremp axioms (form-and form1 (form-and form2 form3)))
             (theoremp axioms (form-and (form-and form1 form2) form3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 (form-and form2 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-associativity
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-and form1 (form-and form2 form3)))))
                     (_axioms axioms)
                     (_theorem (form-and (form-and form1 form2) form3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-associativity-right
  :short "Associativity of conjunction to the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This complements @(tsee theoremp-and-associativity),
     which associates to the left.
     It is derived in the same way."))

  (define theoremp-proof-and-associativity-right ((axioms form-setp)
                                                  (form1 formp)
                                                  (form2 formp)
                                                  (form3 formp)
                                                  (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form1 /\ form2, by left elimination of conjunction:
         (proof1 (theoremp-proof-and-elim-left
                  axioms (form-and form1 form2) form3 proof))
         ;; form3, by right elimination of conjunction:
         (proof2 (theoremp-proof-and-elim-right
                  axioms (form-and form1 form2) form3 proof))
         ;; form1, by left elimination of conjunction:
         (proof3 (theoremp-proof-and-elim-left axioms form1 form2 proof1))
         ;; form2, by right elimination of conjunction:
         (proof4 (theoremp-proof-and-elim-right axioms form1 form2 proof1))
         ;; form2 /\ form3, by introduction of conjunction:
         (proof5 (theoremp-proof-and-intro axioms form2 form3 proof4 proof2)))
      ;; form1 /\ (form2 /\ form3), by introduction of conjunction:
      (theoremp-proof-and-intro
       axioms form1 (form-and form2 form3) proof3 proof5))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-associativity-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-and form1 (form-and form2 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-and (form-and form1 form2) form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-associativity-right
    (implies (theoremp axioms (form-and (form-and form1 form2) form3))
             (theoremp axioms (form-and form1 (form-and form2 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and (form-and form1 form2) form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-associativity-right
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-and (form-and form1 form2) form3))))
                     (_axioms axioms)
                     (_theorem (form-and form1 (form-and form2 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-contraction
  :short "Contraction of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is analogous to the defining rule @('contraction'),
     which is for disjunction.
     It is an instance of @(tsee theoremp-and-elim-left)."))

  (define theoremp-proof-and-contraction ((axioms form-setp)
                                          (form formp)
                                          (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form)))
      ;; form, by left elimination of conjunction:
      (theoremp-proof-and-elim-left axioms form form proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-contraction
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-and form form)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-contraction
    (implies (and (formp form)
                  (theoremp axioms (form-and form form)))
             (theoremp axioms form))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form form)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-contraction
                             axioms
                             form
                             (theoremp-proof axioms (form-and form form))))
                     (_axioms axioms)
                     (_theorem form)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-expansion
  :short "Expansion of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the converse of @(tsee theoremp-and-contraction).
     It is an instance of @(tsee theoremp-and-intro)."))

  (define theoremp-proof-and-expansion ((axioms form-setp)
                                        (form formp)
                                        (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form)))
      ;; form /\ form, by introduction of conjunction:
      (theoremp-proof-and-intro axioms form form proof proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-expansion
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-and form form))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-fix form)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-expansion
    (implies (theoremp axioms form)
             (theoremp axioms (form-and form form)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-expansion
                             axioms
                             form
                             (theoremp-proof axioms form)))
                     (_axioms axioms)
                     (_theorem (form-and form form))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-mono
  :short "Monotonicity of conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts,
     derived via @(tsee theoremp-and-elim-left)
     and @(tsee theoremp-and-elim-right),
     yield the two consequents via @(tsee theoremp-modus-ponens),
     which are combined via @(tsee theoremp-and-intro)."))

  (define theoremp-proof-and-mono ((axioms form-setp)
                                   (form1 formp)
                                   (form2 formp)
                                   (form3 formp)
                                   (form4 formp)
                                   (proof1 theoremp-proofp)
                                   (proof2 theoremp-proofp)
                                   (proof3 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; form1, by left elimination of conjunction:
         (proof4 (theoremp-proof-and-elim-left axioms form1 form2 proof1))
         ;; form2, by right elimination of conjunction:
         (proof5 (theoremp-proof-and-elim-right axioms form1 form2 proof1))
         ;; form3, by modus ponens:
         (proof6 (theoremp-proof-modus-ponens
                  axioms form1 form3 proof4 proof2))
         ;; form4, by modus ponens:
         (proof7 (theoremp-proof-modus-ponens
                  axioms form2 form4 proof5 proof3)))
      ;; form3 /\ form4, by introduction of conjunction:
      (theoremp-proof-and-intro axioms form3 form4 proof6 proof7))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-mono
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-and form3 form4))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-and form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form1 form3))
                           (theoremp-proof-validp proof3
                                                  axioms
                                                  (form-imp form2 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-mono
    (implies (and (theoremp axioms (form-and form1 form2))
                  (theoremp axioms (form-imp form1 form3))
                  (theoremp axioms (form-imp form2 form4)))
             (theoremp axioms (form-and form3 form4)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form3)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-mono
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-and form1 form2))
                             (theoremp-proof axioms (form-imp form1 form3))
                             (theoremp-proof axioms (form-imp form2 form4))))
                     (_axioms axioms)
                     (_theorem (form-and form3 form4))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-distrib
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

  (define theoremp-proof-and-distrib ((axioms form-setp)
                                      (form1 formp)
                                      (form2 formp)
                                      (form3 formp)
                                      (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form1, by left elimination of conjunction:
         (proof1 (theoremp-proof-and-elim-left
                  axioms form1 (form-or form2 form3) proof))
         ;; form2 \/ form3, by right elimination of conjunction:
         (proof2 (theoremp-proof-and-elim-right
                  axioms form1 (form-or form2 form3) proof))
         ;; form1 ==> (form2 ==> (form1 /\ form2)),
         ;; by introduction of conjunction as an implication:
         (proof3 (theoremp-proof-and-intro-as-thm axioms form1 form2))
         ;; form2 ==> (form1 /\ form2), by modus ponens:
         (proof4 (theoremp-proof-modus-ponens
                  axioms
                  form1
                  (form-imp form2 (form-and form1 form2))
                  proof1
                  proof3))
         ;; form1 ==> (form3 ==> (form1 /\ form3)),
         ;; by introduction of conjunction as an implication:
         (proof5 (theoremp-proof-and-intro-as-thm axioms form1 form3))
         ;; form3 ==> (form1 /\ form3), by modus ponens:
         (proof6 (theoremp-proof-modus-ponens
                  axioms
                  form1
                  (form-imp form3 (form-and form1 form3))
                  proof1
                  proof5)))
      ;; (form1 /\ form2) \/ (form1 /\ form3), by monotonicity of disjunction:
      (theoremp-proof-or-mono
       axioms
       form2
       form3
       (form-and form1 form2)
       (form-and form1 form3)
       proof2
       proof4
       proof6))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-distrib
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-or (form-and form1 form2)
                                           (form-and form1 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-and form1 (form-or form2 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-distrib
    (implies (theoremp axioms (form-and form1 (form-or form2 form3)))
             (theoremp axioms (form-or (form-and form1 form2)
                                       (form-and form1 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 (form-or form2 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-distrib
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-and form1 (form-or form2 form3)))))
                     (_axioms axioms)
                     (_theorem (form-or (form-and form1 form2)
                                        (form-and form1 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-distrib-converse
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

  (define theoremp-proof-and-distrib-converse ((axioms form-setp)
                                               (form1 formp)
                                               (form2 formp)
                                               (form3 formp)
                                               (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; (form1 /\ form2) ==> form1,
         ;; by left elimination of conjunction as an implication:
         (proof1 (theoremp-proof-and-elim-left-as-thm axioms form1 form2))
         ;; (form1 /\ form3) ==> form1,
         ;; by left elimination of conjunction as an implication:
         (proof2 (theoremp-proof-and-elim-left-as-thm axioms form1 form3))
         ;; form1, by elimination of disjunction:
         (proof3 (theoremp-proof-or-elim
                  axioms
                  (form-and form1 form2)
                  (form-and form1 form3)
                  form1
                  proof
                  proof1
                  proof2))
         ;; (form1 /\ form2) ==> form2,
         ;; by right elimination of conjunction as an implication:
         (proof4 (theoremp-proof-and-elim-right-as-thm axioms form1 form2))
         ;; (form1 /\ form3) ==> form3,
         ;; by right elimination of conjunction as an implication:
         (proof5 (theoremp-proof-and-elim-right-as-thm axioms form1 form3))
         ;; form2 \/ form3, by monotonicity of disjunction:
         (proof6 (theoremp-proof-or-mono
                  axioms
                  (form-and form1 form2)
                  (form-and form1 form3)
                  form2
                  form3
                  proof
                  proof4
                  proof5)))
      ;; form1 /\ (form2 \/ form3), by introduction of conjunction:
      (theoremp-proof-and-intro
       axioms form1 (form-or form2 form3) proof3 proof6))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-distrib-converse
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-and form1 (form-or form2 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-or (form-and form1 form2)
                                     (form-and form1 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-distrib-converse
    (implies (theoremp axioms (form-or (form-and form1 form2)
                                       (form-and form1 form3)))
             (theoremp axioms (form-and form1 (form-or form2 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or (form-and form1 form2)
                                       (form-and form1 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-distrib-converse
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-or (form-and form1 form2)
                                       (form-and form1 form3)))))
                     (_axioms axioms)
                     (_theorem (form-and form1 (form-or form2 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-distrib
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

  (define theoremp-proof-or-distrib ((axioms form-setp)
                                     (form1 formp)
                                     (form2 formp)
                                     (form3 formp)
                                     (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form1 ==> form1, by reflexivity of implication:
         (proof1 (theoremp-proof-imp-refl axioms form1))
         ;; (form2 /\ form3) ==> form2,
         ;; by left elimination of conjunction as an implication:
         (proof2 (theoremp-proof-and-elim-left-as-thm axioms form2 form3))
         ;; (form2 /\ form3) ==> form3,
         ;; by right elimination of conjunction as an implication:
         (proof3 (theoremp-proof-and-elim-right-as-thm axioms form2 form3))
         ;; form1 \/ form2, by monotonicity of disjunction:
         (proof4 (theoremp-proof-or-mono
                  axioms
                  form1
                  (form-and form2 form3)
                  form1
                  form2
                  proof
                  proof1
                  proof2))
         ;; form1 \/ form3, by monotonicity of disjunction:
         (proof5 (theoremp-proof-or-mono
                  axioms
                  form1
                  (form-and form2 form3)
                  form1
                  form3
                  proof
                  proof1
                  proof3)))
      ;; (form1 \/ form2) /\ (form1 \/ form3), by introduction of conjunction:
      (theoremp-proof-and-intro
       axioms (form-or form1 form2) (form-or form1 form3) proof4 proof5))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-distrib
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-and (form-or form1 form2)
                                            (form-or form1 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-or form1 (form-and form2 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-distrib
    (implies (theoremp axioms (form-or form1 (form-and form2 form3)))
             (theoremp axioms (form-and (form-or form1 form2)
                                        (form-or form1 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or form1 (form-and form2 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-distrib
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-or form1 (form-and form2 form3)))))
                     (_axioms axioms)
                     (_theorem (form-and (form-or form1 form2)
                                         (form-or form1 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-distrib-converse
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

  (define theoremp-proof-or-distrib-converse ((axioms form-setp)
                                              (form1 formp)
                                              (form2 formp)
                                              (form3 formp)
                                              (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form1 \/ form2, by left elimination of conjunction:
         (proof1 (theoremp-proof-and-elim-left
                  axioms (form-or form1 form2) (form-or form1 form3) proof))
         ;; form1 \/ form3, by right elimination of conjunction:
         (proof2 (theoremp-proof-and-elim-right
                  axioms (form-or form1 form2) (form-or form1 form3) proof))
         ;; form2 \/ form1, by commutativity:
         (proof3 (theoremp-proof-or-comm axioms form1 form2 proof1))
         ;; form2 ==> (form3 ==> (form2 /\ form3)),
         ;; by introduction of conjunction as an implication:
         (proof4 (theoremp-proof-and-intro-as-thm axioms form2 form3))
         ;; form1 ==> form1, by reflexivity of implication:
         (proof5 (theoremp-proof-imp-refl axioms form1))
         ;; (form3 ==> (form2 /\ form3)) \/ form1,
         ;; by monotonicity of disjunction:
         (proof6 (theoremp-proof-or-mono
                  axioms
                  form2
                  form1
                  (form-imp form3 (form-and form2 form3))
                  form1
                  proof3
                  proof4
                  proof5))
         ;; form3 ==> ((form2 /\ form3) \/ form1),
         ;; by associativity to the right:
         (proof7 (theoremp-proof-associativity-right
                  axioms (form-not form3) (form-and form2 form3) form1 proof6))
         ;; form1 ==> ((form2 /\ form3) \/ form1),
         ;; by expansion as an implication:
         (proof8 (theoremp-proof-expansion-as-thm
                  axioms (form-and form2 form3) form1))
         ;; (form2 /\ form3) \/ form1, by elimination of disjunction:
         (proof9 (theoremp-proof-or-elim
                  axioms
                  form1
                  form3
                  (form-or (form-and form2 form3) form1)
                  proof2
                  proof8
                  proof7)))
      ;; form1 \/ (form2 /\ form3), by commutativity:
      (theoremp-proof-or-comm axioms (form-and form2 form3) form1 proof9))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-distrib-converse
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-or form1 (form-and form2 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-and (form-or form1 form2)
                                      (form-or form1 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-distrib-converse
    (implies (theoremp axioms (form-and (form-or form1 form2)
                                        (form-or form1 form3)))
             (theoremp axioms (form-or form1 (form-and form2 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and (form-or form1 form2)
                                        (form-or form1 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-distrib-converse
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-and (form-or form1 form2)
                                        (form-or form1 form3)))))
                     (_axioms axioms)
                     (_theorem (form-or form1 (form-and form2 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-absorption
  :short "Absorption for disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via @(tsee theoremp-or-elim),
     with @(tsee theoremp-imp-refl) for the left disjunct
     and @(tsee theoremp-and-elim-left-as-thm) for the right disjunct."))

  (define theoremp-proof-or-absorption ((axioms form-setp)
                                        (form1 formp)
                                        (form2 formp)
                                        (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form1 ==> form1, by reflexivity of implication:
         (proof1 (theoremp-proof-imp-refl axioms form1))
         ;; (form1 /\ form2) ==> form1,
         ;; by left elimination of conjunction as an implication:
         (proof2 (theoremp-proof-and-elim-left-as-thm axioms form1 form2)))
      ;; form1, by elimination of disjunction:
      (theoremp-proof-or-elim
       axioms form1 (form-and form1 form2) form1 proof proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-absorption
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form1))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-or form1 (form-and form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-absorption
    (implies (and (formp form1)
                  (theoremp axioms (form-or form1 (form-and form1 form2))))
             (theoremp axioms form1))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or form1 (form-and form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-absorption
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-or form1 (form-and form1 form2)))))
                     (_axioms axioms)
                     (_theorem form1)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-and-absorption
  :short "Absorption for conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-elim-left)."))

  (define theoremp-proof-and-absorption ((axioms form-setp)
                                         (form1 formp)
                                         (form2 formp)
                                         (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; form1, by left elimination of conjunction:
      (theoremp-proof-and-elim-left axioms form1 (form-or form1 form2) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-and-absorption
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form1))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-and form1 (form-or form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-and-absorption
    (implies (and (formp form1)
                  (theoremp axioms (form-and form1 (form-or form1 form2))))
             (theoremp axioms form1))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and form1 (form-or form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-and-absorption
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-and form1 (form-or form1 form2)))))
                     (_axioms axioms)
                     (_theorem form1)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-exportation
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

  (define theoremp-proof-exportation ((axioms form-setp)
                                      (form1 formp)
                                      (form2 formp)
                                      (form3 formp)
                                      (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; (form1 /\ form2) \/ (~form1 \/ ~form2), by the propositional axiom:
         (proof1 (theoremp-proof-propositional
                  axioms (form-or (form-not form1) (form-not form2))))
         ;; (~form1 \/ ~form2) \/ form3, by cut:
         (proof2 (theoremp-proof-cut
                  axioms
                  (form-and form1 form2)
                  (form-or (form-not form1) (form-not form2))
                  form3
                  proof1
                  proof)))
      ;; form1 ==> (form2 ==> form3), by associativity to the right:
      (theoremp-proof-associativity-right
       axioms (form-not form1) (form-not form2) form3 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-exportation
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp form1 (form-imp form2 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-imp (form-and form1 form2) form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-exportation
    (implies (theoremp axioms (form-imp (form-and form1 form2) form3))
             (theoremp axioms (form-imp form1 (form-imp form2 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp (form-and form1 form2) form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-exportation
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-imp (form-and form1 form2) form3))))
                     (_axioms axioms)
                     (_theorem (form-imp form1 (form-imp form2 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-importation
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

  (define theoremp-proof-importation ((axioms form-setp)
                                      (form1 formp)
                                      (form2 formp)
                                      (form3 formp)
                                      (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; (~form1 \/ ~form2) \/ form3, by associativity:
         (proof1 (theoremp-proof-associativity
                  axioms (form-not form1) (form-not form2) form3 proof))
         ;; (~form1 \/ ~form2) ==> ~(form1 /\ form2),
         ;; by introduction of double negation as an implication:
         (proof2 (theoremp-proof-not-not-intro-as-thm
                  axioms (form-or (form-not form1) (form-not form2))))
         ;; form3 ==> form3, by reflexivity of implication:
         (proof3 (theoremp-proof-imp-refl axioms form3)))
      ;; (form1 /\ form2) ==> form3, by monotonicity of disjunction:
      (theoremp-proof-or-mono
       axioms
       (form-or (form-not form1) (form-not form2))
       form3
       (form-not (form-and form1 form2))
       form3
       proof1
       proof2
       proof3))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-importation
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp (form-and form1 form2) form3))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-imp form1 (form-imp form2 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-importation
    (implies (theoremp axioms (form-imp form1 (form-imp form2 form3)))
             (theoremp axioms (form-imp (form-and form1 form2) form3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 (form-imp form2 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-importation
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-imp form1 (form-imp form2 form3)))))
                     (_axioms axioms)
                     (_theorem (form-imp (form-and form1 form2) form3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-imp-and-intro
  :short "Introduction of implication to a conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two implications, which are disjunctions,
     are combined via @(tsee theoremp-and-intro).
     Then @(tsee theoremp-or-distrib-converse) applies."))

  (define theoremp-proof-imp-and-intro ((axioms form-setp)
                                        (form1 formp)
                                        (form2 formp)
                                        (form3 formp)
                                        (proof1 theoremp-proofp)
                                        (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; (form1 ==> form2) /\ (form1 ==> form3),
         ;; by introduction of conjunction:
         (proof (theoremp-proof-and-intro
                 axioms
                 (form-imp form1 form2)
                 (form-imp form1 form3)
                 proof1
                 proof2)))
      ;; form1 ==> (form2 /\ form3),
      ;; by the converse of distributivity of disjunction over conjunction:
      (theoremp-proof-or-distrib-converse
       axioms (form-not form1) form2 form3 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-imp-and-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp form1 (form-and form2 form3)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form1 form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-imp-and-intro
    (implies (and (theoremp axioms (form-imp form1 form2))
                  (theoremp axioms (form-imp form1 form3)))
             (theoremp axioms (form-imp form1 (form-and form2 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-imp-and-intro
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof axioms (form-imp form1 form2))
                             (theoremp-proof axioms (form-imp form1 form3))))
                     (_axioms axioms)
                     (_theorem (form-imp form1 (form-and form2 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-imp-exchange
  :short "Exchange of the antecedents of an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The premise is turned, via @(tsee theoremp-importation),
     into an implication from the conjunction of the two antecedents.
     The conjunction of the two antecedents in the other order
     implies that conjunction,
     by @(tsee theoremp-imp-and-intro)
     with @(tsee theoremp-and-elim-right-as-thm)
     and @(tsee theoremp-and-elim-left-as-thm).
     The two implications are composed via @(tsee theoremp-imp-trans),
     and the result is turned into the conclusion
     via @(tsee theoremp-exportation)."))

  (define theoremp-proof-imp-exchange ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (form3 formp)
                                       (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; (form1 /\ form2) ==> form3, by importation:
         (proof1 (theoremp-proof-importation axioms form1 form2 form3 proof))
         ;; (form2 /\ form1) ==> form1,
         ;; by right elimination of conjunction as an implication:
         (proof2 (theoremp-proof-and-elim-right-as-thm axioms form2 form1))
         ;; (form2 /\ form1) ==> form2,
         ;; by left elimination of conjunction as an implication:
         (proof3 (theoremp-proof-and-elim-left-as-thm axioms form2 form1))
         ;; (form2 /\ form1) ==> (form1 /\ form2),
         ;; by introduction of implication to a conjunction:
         (proof4 (theoremp-proof-imp-and-intro
                  axioms (form-and form2 form1) form1 form2 proof2 proof3))
         ;; (form2 /\ form1) ==> form3, by transitivity of implication:
         (proof5 (theoremp-proof-imp-trans
                  axioms
                  (form-and form2 form1)
                  (form-and form1 form2)
                  form3
                  proof4
                  proof1)))
      ;; form2 ==> (form1 ==> form3), by exportation:
      (theoremp-proof-exportation axioms form2 form1 form3 proof5))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-imp-exchange
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp form2 (form-imp form1 form3)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-imp form1 (form-imp form2 form3))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-imp-exchange
    (implies (theoremp axioms (form-imp form1 (form-imp form2 form3)))
             (theoremp axioms (form-imp form2 (form-imp form1 form3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 (form-imp form2 form3))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-imp-exchange
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof
                              axioms
                              (form-imp form1 (form-imp form2 form3)))))
                     (_axioms axioms)
                     (_theorem (form-imp form2 (form-imp form1 form3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-imp-intro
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

  (define theoremp-proof-or-imp-intro ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (form3 formp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; ~(form1 \/ form2) \/ (form1 \/ form2), by the propositional axiom:
         (proof3 (theoremp-proof-propositional axioms (form-or form1 form2)))
         ;; (form1 \/ form2) \/ ~(form1 \/ form2), by commutativity:
         (proof4 (theoremp-proof-or-comm
                  axioms
                  (form-not (form-or form1 form2))
                  (form-or form1 form2)
                  proof3))
         ;; form1 \/ (form2 \/ ~(form1 \/ form2)),
         ;; by associativity to the right:
         (proof5 (theoremp-proof-associativity-right
                  axioms form1 form2 (form-not (form-or form1 form2)) proof4))
         ;; (form2 \/ ~(form1 \/ form2)) \/ form3, by cut:
         (proof6 (theoremp-proof-cut
                  axioms
                  form1
                  (form-or form2 (form-not (form-or form1 form2)))
                  form3
                  proof5
                  proof1))
         ;; form2 \/ ((form1 \/ form2) ==> form3),
         ;; by associativity to the right:
         (proof7 (theoremp-proof-associativity-right
                  axioms form2 (form-not (form-or form1 form2)) form3 proof6))
         ;; ((form1 \/ form2) ==> form3) \/ form3, by cut:
         (proof8 (theoremp-proof-cut
                  axioms
                  form2
                  (form-imp (form-or form1 form2) form3)
                  form3
                  proof7
                  proof2))
         ;; ((form1 \/ form2) ==> form3) ==> ((form1 \/ form2) ==> form3),
         ;; by reflexivity of implication:
         (proof9 (theoremp-proof-imp-refl
                  axioms (form-imp (form-or form1 form2) form3)))
         ;; form3 ==> ((form1 \/ form2) ==> form3),
         ;; by expansion as an implication:
         (proof10 (theoremp-proof-expansion-as-thm
                   axioms (form-not (form-or form1 form2)) form3)))
      ;; (form1 \/ form2) ==> form3, by elimination of disjunction:
      (theoremp-proof-or-elim
       axioms
       (form-imp (form-or form1 form2) form3)
       form3
       (form-imp (form-or form1 form2) form3)
       proof8
       proof9
       proof10))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-imp-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp (form-or form1 form2) form3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form3))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form2 form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-imp-intro
    (implies (and (theoremp axioms (form-imp form1 form3))
                  (theoremp axioms (form-imp form2 form3)))
             (theoremp axioms (form-imp (form-or form1 form2) form3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form3)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-imp-intro
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof axioms (form-imp form1 form3))
                             (theoremp-proof axioms (form-imp form2 form3))))
                     (_axioms axioms)
                     (_theorem (form-imp (form-or form1 form2) form3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-mono-as-imp
  :short "Monotonicity of disjunction, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each disjunct of the antecedent implies the consequent,
     by @(tsee theoremp-imp-trans)
     with @(tsee theoremp-expansion-right-as-thm)
     or @(tsee theoremp-expansion-as-thm).
     Then @(tsee theoremp-or-imp-intro) applies."))

  (define theoremp-proof-or-mono-as-imp ((axioms form-setp)
                                         (form1 formp)
                                         (form2 formp)
                                         (form3 formp)
                                         (form4 formp)
                                         (proof1 theoremp-proofp)
                                         (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; form3 ==> (form3 \/ form4),
         ;; by expansion on the right as an implication:
         (proof3 (theoremp-proof-expansion-right-as-thm axioms form3 form4))
         ;; form1 ==> (form3 \/ form4), by transitivity of implication:
         (proof4 (theoremp-proof-imp-trans
                  axioms form1 form3 (form-or form3 form4) proof1 proof3))
         ;; form4 ==> (form3 \/ form4), by expansion as an implication:
         (proof5 (theoremp-proof-expansion-as-thm axioms form3 form4))
         ;; form2 ==> (form3 \/ form4), by transitivity of implication:
         (proof6 (theoremp-proof-imp-trans
                  axioms form2 form4 (form-or form3 form4) proof2 proof5)))
      ;; (form1 \/ form2) ==> (form3 \/ form4),
      ;; by introduction of implication from a disjunction:
      (theoremp-proof-or-imp-intro
       axioms form1 form2 (form-or form3 form4) proof4 proof6))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-or-mono-as-imp
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp (form-or form1 form2)
                                            (form-or form3 form4)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form3))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form2 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-or-mono-as-imp
    (implies (and (theoremp axioms (form-imp form1 form3))
                  (theoremp axioms (form-imp form2 form4)))
             (theoremp axioms (form-imp (form-or form1 form2)
                                        (form-or form3 form4))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form3)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-or-mono-as-imp
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-imp form1 form3))
                             (theoremp-proof axioms (form-imp form2 form4))))
                     (_axioms axioms)
                     (_theorem (form-imp (form-or form1 form2)
                                         (form-or form3 form4)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-list-from-member-as-thm
  :short "Implication from a formula
          to a disjunction of formulas that include it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The disjunction is @(tsee form-or-list) of a list of formulas.")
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

  (define theoremp-proof-or-list-from-member-as-thm ((axioms form-setp)
                                                     (form formp)
                                                     (forms form-listp))
    :guard (member-equal form forms)
    :returns (proof theoremp-proofp)
    (b* (((when (or (not (mbt (consp forms))) (endp (cdr forms))))
          ;; form ==> form, by reflexivity of implication:
          (theoremp-proof-imp-refl axioms form))
         (form1 (car forms))
         (disj (form-or-list (cdr forms)))
         ((when (equal (form-fix form) (form-fix form1)))
          ;; form ==> (form \/ disj),
          ;; by expansion on the right as an implication:
          (theoremp-proof-expansion-right-as-thm axioms form disj))
         ;; form ==> disj, by recursion:
         (proof1 (theoremp-proof-or-list-from-member-as-thm
                  axioms form (cdr forms)))
         ;; disj ==> (form1 \/ disj), by expansion as an implication:
         (proof2 (theoremp-proof-expansion-as-thm axioms form1 disj)))
      ;; form ==> (form1 \/ disj), by transitivity of implication:
      (theoremp-proof-imp-trans
       axioms form disj (form-or form1 disj) proof1 proof2))
    :verify-guards :after-returns
    ///
    (defruledl theoremp-proof-or-list-from-member-as-thm-lemma
      (implies (and (form-setp axioms)
                    (member-equal form forms))
               (theoremp-proof-validp
                (theoremp-proof-or-list-from-member-as-thm axioms form forms)
                axioms
                (form-imp form (form-or-list forms))))
      :induct t
      :enable form-or-list)

    (defret theoremp-proof-validp-of-theoremp-proof-or-list-from-member-as-thm
      (implies (and (form-setp axioms)
                    (member-equal form forms))
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp form (form-or-list forms)))))
      :hints
      (("Goal"
        :expand (form-or-list forms)
        :in-theory (enable theoremp-proof-or-list-from-member-as-thm-lemma)))))

  (defruled theoremp-or-list-from-member-as-thm
    (implies (and (form-setp axioms)
                  (member-equal form forms))
             (theoremp axioms (form-imp form (form-or-list forms))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-or-list-from-member-as-thm
                            axioms form forms))
                    (_axioms axioms)
                    (_theorem (form-imp form (form-or-list forms))))))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-or-list-from-subset-as-thm
  :short "Implication from a disjunction of formulas
          to a disjunction of formulas that include all of them."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two disjunctions are @(tsee form-or-list) of two lists of formulas.")
   (xdoc::p
    "The first formula of the first list implies the second disjunction,
     via @(tsee theoremp-or-list-from-member-as-thm).
     If the first list consists of just that formula, that is the result.
     Otherwise, the disjunction of the rest of the first list
     implies the second disjunction,
     via a proof tree obtained recursively,
     and @(tsee theoremp-or-imp-intro) applies."))

  (define theoremp-proof-or-list-from-subset-as-thm ((axioms form-setp)
                                                     (forms1 form-listp)
                                                     (forms2 form-listp))
    :guard (and (consp forms1) (subsetp-equal forms1 forms2))
    :returns (proof theoremp-proofp)
    (b* ((form (car forms1))
         (disj2 (form-or-list forms2))
         ;; form ==> disj2, by disjunction from a member as an implication:
         (proof1 (theoremp-proof-or-list-from-member-as-thm axioms form forms2))
         ((when (or (not (mbt (consp forms1))) (endp (cdr forms1)))) proof1)
         (disj1 (form-or-list (cdr forms1)))
         ;; disj1 ==> disj2, by recursion:
         (proof2 (theoremp-proof-or-list-from-subset-as-thm
                  axioms (cdr forms1) forms2)))
      ;; (form \/ disj1) ==> disj2,
      ;; by introduction of implication from a disjunction:
      (theoremp-proof-or-imp-intro axioms form disj1 disj2 proof1 proof2))
    :verify-guards :after-returns
    ///
    (defruledl theoremp-proof-or-list-from-subset-as-thm-lemma
      (implies (and (form-setp axioms)
                    (consp forms1)
                    (subsetp-equal forms1 forms2))
               (theoremp-proof-validp
                (theoremp-proof-or-list-from-subset-as-thm axioms forms1 forms2)
                axioms
                (form-imp (form-or-list forms1) (form-or-list forms2))))
      :induct t
      :enable form-or-list)

    (defret theoremp-proof-validp-of-theoremp-proof-or-list-from-subset-as-thm
      (implies (and (form-setp axioms)
                    (consp forms1)
                    (subsetp-equal forms1 forms2))
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp (form-or-list forms1)
                                       (form-or-list forms2)))))
      :hints
      (("Goal"
        :expand (form-or-list forms1)
        :in-theory (enable theoremp-proof-or-list-from-subset-as-thm-lemma)))))

  (defruled theoremp-or-list-from-subset-as-thm
    (implies (and (form-setp axioms)
                  (consp forms1)
                  (subsetp-equal forms1 forms2))
             (theoremp axioms (form-imp (form-or-list forms1)
                                        (form-or-list forms2))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-or-list-from-subset-as-thm
                            axioms forms1 forms2))
                    (_axioms axioms)
                    (_theorem (form-imp (form-or-list forms1)
                                        (form-or-list forms2))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-de-morgan-not-or-intro
  :short "De Morgan's law,
          from conjunction of negations to negated disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts,
     derived via @(tsee theoremp-and-elim-left)
     and @(tsee theoremp-and-elim-right),
     are combined via @(tsee theoremp-not-or-intro)."))

  (define theoremp-proof-de-morgan-not-or-intro ((axioms form-setp)
                                                 (form1 formp)
                                                 (form2 formp)
                                                 (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1, by left elimination of conjunction:
         (proof1 (theoremp-proof-and-elim-left
                  axioms (form-not form1) (form-not form2) proof))
         ;; ~form2, by right elimination of conjunction:
         (proof2 (theoremp-proof-and-elim-right
                  axioms (form-not form1) (form-not form2) proof)))
      ;; ~(form1 \/ form2), by introduction of negated disjunction:
      (theoremp-proof-not-or-intro axioms form1 form2 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-de-morgan-not-or-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not (form-or form1 form2)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-and (form-not form1) (form-not form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-de-morgan-not-or-intro
    (implies (theoremp axioms (form-and (form-not form1) (form-not form2)))
             (theoremp axioms (form-not (form-or form1 form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-and (form-not form1) (form-not form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-de-morgan-not-or-intro
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-and (form-not form1) (form-not form2)))))
                     (_axioms axioms)
                     (_theorem (form-not (form-or form1 form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-de-morgan-not-or-elim
  :short "De Morgan's law,
          from negated disjunction to conjunction of negations."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two conjuncts,
     derived via @(tsee theoremp-not-or-elim-left)
     and @(tsee theoremp-not-or-elim-right),
     are combined via @(tsee theoremp-and-intro)."))

  (define theoremp-proof-de-morgan-not-or-elim ((axioms form-setp)
                                                (form1 formp)
                                                (form2 formp)
                                                (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; ~form1, by left elimination of negated disjunction:
         (proof1 (theoremp-proof-not-or-elim-left axioms form1 form2 proof))
         ;; ~form2, by right elimination of negated disjunction:
         (proof2 (theoremp-proof-not-or-elim-right axioms form1 form2 proof)))
      ;; ~form1 /\ ~form2, by introduction of conjunction:
      (theoremp-proof-and-intro
       axioms (form-not form1) (form-not form2) proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-de-morgan-not-or-elim
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-and (form-not form1) (form-not form2)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-or form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-de-morgan-not-or-elim
    (implies (theoremp axioms (form-not (form-or form1 form2)))
             (theoremp axioms (form-and (form-not form1) (form-not form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-or form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-de-morgan-not-or-elim
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-not (form-or form1 form2)))))
                     (_axioms axioms)
                     (_theorem (form-and (form-not form1) (form-not form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-de-morgan-not-and-intro
  :short "De Morgan's law,
          from disjunction of negations to negated conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-not-not-intro),
     because a conjunction is
     the negation of the disjunction of the negated conjuncts."))

  (define theoremp-proof-de-morgan-not-and-intro ((axioms form-setp)
                                                  (form1 formp)
                                                  (form2 formp)
                                                  (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; ~(form1 /\ form2), by introduction of double negation:
      (theoremp-proof-not-not-intro
       axioms (form-or (form-not form1) (form-not form2)) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-de-morgan-not-and-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not (form-and form1 form2)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-or (form-not form1) (form-not form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-de-morgan-not-and-intro
    (implies (theoremp axioms (form-or (form-not form1) (form-not form2)))
             (theoremp axioms (form-not (form-and form1 form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-or (form-not form1) (form-not form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-de-morgan-not-and-intro
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-or (form-not form1) (form-not form2)))))
                     (_axioms axioms)
                     (_theorem (form-not (form-and form1 form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-de-morgan-not-and-elim
  :short "De Morgan's law,
          from negated conjunction to disjunction of negations."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-not-not-elim)."))

  (define theoremp-proof-de-morgan-not-and-elim ((axioms form-setp)
                                                 (form1 formp)
                                                 (form2 formp)
                                                 (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; ~form1 \/ ~form2, by elimination of double negation:
      (theoremp-proof-not-not-elim
       axioms (form-or (form-not form1) (form-not form2)) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-de-morgan-not-and-elim
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-or (form-not form1) (form-not form2)))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-not (form-and form1 form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-de-morgan-not-and-elim
    (implies (theoremp axioms (form-not (form-and form1 form2)))
             (theoremp axioms (form-or (form-not form1) (form-not form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not (form-and form1 form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-de-morgan-not-and-elim
                             axioms
                             form1
                             form2
                             (theoremp-proof
                              axioms
                              (form-not (form-and form1 form2)))))
                     (_axioms axioms)
                     (_theorem (form-or (form-not form1) (form-not form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-explosion
  :short "Principle of explosion."
  :long
  (xdoc::topstring
   (xdoc::p
    "The formula is expanded on the right with the conclusion,
     via @(tsee theoremp-expansion-right).
     Then @(tsee theoremp-disjunctive-syllogism) applies
     to that and to the negation of the formula."))

  (define theoremp-proof-explosion ((axioms form-setp)
                                    (form1 formp)
                                    (form2 formp)
                                    (proof1 theoremp-proofp)
                                    (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form1 \/ form2, by expansion on the right:
         (proof1 (theoremp-proof-expansion-right axioms form1 form2 proof1)))
      ;; form2, by disjunctive syllogism:
      (theoremp-proof-disjunctive-syllogism axioms form1 form2 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-explosion
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-fix form1))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-not form1)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-explosion
    (implies (and (formp form2)
                  (theoremp axioms form1)
                  (theoremp axioms (form-not form1)))
             (theoremp axioms form2))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form1))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-not form1)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-explosion
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form1)
                             (theoremp-proof axioms (form-not form1))))
                     (_axioms axioms)
                     (_theorem form2)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-excluded-middle
  :short "Excluded middle."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the propositional axiom,
     commuted via @(tsee theoremp-or-comm)."))

  (define theoremp-proof-excluded-middle ((axioms form-setp)
                                          (form formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; ~form \/ form, by the propositional axiom:
         (proof (theoremp-proof-propositional axioms form)))
      ;; form \/ ~form, by commutativity:
      (theoremp-proof-or-comm axioms (form-not form) form proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-excluded-middle
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem (form-or form (form-not form)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-excluded-middle
    (implies (form-setp axioms)
             (theoremp axioms (form-or form (form-not form))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-excluded-middle axioms form))
                    (_axioms axioms)
                    (_theorem (form-or form (form-not form))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-non-contradiction
  :short "Non-contradiction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-excluded-middle),
     for the negation of the formula,
     via @(tsee theoremp-de-morgan-not-and-intro)."))

  (define theoremp-proof-non-contradiction ((axioms form-setp)
                                            (form formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; ~form \/ ~~form, by excluded middle:
         (proof (theoremp-proof-excluded-middle axioms (form-not form))))
      ;; ~(form /\ ~form), by De Morgan's law:
      (theoremp-proof-de-morgan-not-and-intro
       axioms form (form-not form) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-non-contradiction
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-not (form-and form (form-not form))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-non-contradiction
    (implies (form-setp axioms)
             (theoremp axioms (form-not (form-and form (form-not form)))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-non-contradiction axioms form))
                    (_axioms axioms)
                    (_theorem (form-not (form-and form (form-not form)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-cases
  :short "Proof by cases on a formula."
  :long
  (xdoc::topstring
   (xdoc::p
    "A cut between the two implications, which are disjunctions,
     yields the disjunction of the consequent with itself,
     which is contracted."))

  (define theoremp-proof-cases ((axioms form-setp)
                                (form1 formp)
                                (form2 formp)
                                (proof1 theoremp-proofp)
                                (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form2 \/ form2, by cut:
         (proof (theoremp-proof-cut
                 axioms (form-not form1) form2 form2 proof1 proof2)))
      ;; form2, by contraction:
      (theoremp-proof-contraction axioms form2 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-cases
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form2))
                           (theoremp-proof-validp
                            proof2
                            axioms
                            (form-imp (form-not form1) form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-cases
    (implies (and (formp form2)
                  (theoremp axioms (form-imp form1 form2))
                  (theoremp axioms (form-imp (form-not form1) form2)))
             (theoremp axioms form2))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp (form-not form1) form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-cases
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-imp form1 form2))
                             (theoremp-proof
                              axioms
                              (form-imp (form-not form1) form2))))
                     (_axioms axioms)
                     (_theorem form2)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-consequentia-mirabilis
  :short "Consequentia mirabilis."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-cases),
     with @(tsee theoremp-imp-refl) for the non-negated case."))

  (define theoremp-proof-consequentia-mirabilis ((axioms form-setp)
                                                 (form formp)
                                                 (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; form ==> form, by reflexivity of implication:
         (proof1 (theoremp-proof-imp-refl axioms form)))
      ;; form, by cases:
      (theoremp-proof-cases axioms form form proof1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-consequentia-mirabilis
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form))
                           (theoremp-proof-validp
                            proof
                            axioms
                            (form-imp (form-not form) form)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-consequentia-mirabilis
    (implies (and (formp form)
                  (theoremp axioms (form-imp (form-not form) form)))
             (theoremp axioms form))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp (form-not form) form)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-consequentia-mirabilis
                             axioms
                             form
                             (theoremp-proof
                              axioms
                              (form-imp (form-not form) form))))
                     (_axioms axioms)
                     (_theorem form)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-reductio-ad-absurdum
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

  (define theoremp-proof-reductio-ad-absurdum ((axioms form-setp)
                                               (form1 formp)
                                               (form2 formp)
                                               (proof1 theoremp-proofp)
                                               (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form2 ==> ~form1, by commutativity:
         (proof2 (theoremp-proof-or-comm
                  axioms (form-not form1) (form-not form2) proof2))
         ;; form1 ==> ~form1, by transitivity of implication:
         (proof (theoremp-proof-imp-trans
                 axioms form1 form2 (form-not form1) proof1 proof2)))
      ;; ~form1, by contraction:
      (theoremp-proof-contraction axioms (form-not form1) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-reductio-ad-absurdum
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-not form1))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form2))
                           (theoremp-proof-validp
                            proof2
                            axioms
                            (form-imp form1 (form-not form2))))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-reductio-ad-absurdum
    (implies (and (theoremp axioms (form-imp form1 form2))
                  (theoremp axioms (form-imp form1 (form-not form2))))
             (theoremp axioms (form-not form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 (form-not form2))))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-reductio-ad-absurdum
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-imp form1 form2))
                             (theoremp-proof
                              axioms
                              (form-imp form1 (form-not form2)))))
                     (_axioms axioms)
                     (_theorem (form-not form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-intro
  :short "Introduction of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-intro),
     because an equivalence is a conjunction of two implications."))

  (define theoremp-proof-iff-intro ((axioms form-setp)
                                    (form1 formp)
                                    (form2 formp)
                                    (proof1 theoremp-proofp)
                                    (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; form1 <==> form2, by introduction of conjunction:
      (theoremp-proof-and-intro
       axioms (form-imp form1 form2) (form-imp form2 form1) proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-intro
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-iff form1 form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-imp form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-imp form2 form1)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-intro
    (implies (and (theoremp axioms (form-imp form1 form2))
                  (theoremp axioms (form-imp form2 form1)))
             (theoremp axioms (form-iff form1 form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-imp form2 form1)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-intro
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-imp form1 form2))
                             (theoremp-proof axioms (form-imp form2 form1))))
                     (_axioms axioms)
                     (_theorem (form-iff form1 form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-elim-left
  :short "Left elimination of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-elim-left)."))

  (define theoremp-proof-iff-elim-left ((axioms form-setp)
                                        (form1 formp)
                                        (form2 formp)
                                        (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; form1 ==> form2, by left elimination of conjunction:
      (theoremp-proof-and-elim-left
       axioms (form-imp form1 form2) (form-imp form2 form1) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-elim-left
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-imp form1 form2))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-iff form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-elim-left
    (implies (theoremp axioms (form-iff form1 form2))
             (theoremp axioms (form-imp form1 form2)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-elim-left
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-iff form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-imp form1 form2))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-elim-right
  :short "Right elimination of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-elim-right)."))

  (define theoremp-proof-iff-elim-right ((axioms form-setp)
                                         (form1 formp)
                                         (form2 formp)
                                         (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; form2 ==> form1, by right elimination of conjunction:
      (theoremp-proof-and-elim-right
       axioms (form-imp form1 form2) (form-imp form2 form1) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-elim-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-imp form2 form1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-iff form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-elim-right
    (implies (theoremp axioms (form-iff form1 form2))
             (theoremp axioms (form-imp form2 form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-elim-right
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-iff form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-imp form2 form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-refl
  :short "Reflexivity of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-imp-refl)
     via @(tsee theoremp-iff-intro)."))

  (define theoremp-proof-iff-refl ((axioms form-setp)
                                   (form formp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form (form-fix form))
         ;; form ==> form, by reflexivity of implication:
         (proof (theoremp-proof-imp-refl axioms form)))
      ;; form <==> form, by introduction of equivalence:
      (theoremp-proof-iff-intro axioms form form proof proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-refl
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem (form-iff form form))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-refl
    (implies (form-setp axioms)
             (theoremp axioms (form-iff form form)))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-iff-refl axioms form))
                    (_axioms axioms)
                    (_theorem (form-iff form form)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-symm
  :short "Symmetry of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an instance of @(tsee theoremp-and-comm)."))

  (define theoremp-proof-iff-symm ((axioms form-setp)
                                   (form1 formp)
                                   (form2 formp)
                                   (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2)))
      ;; form2 <==> form1, by commutativity of conjunction:
      (theoremp-proof-and-comm
       axioms (form-imp form1 form2) (form-imp form2 form1) proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-symm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-iff form2 form1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-iff form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-symm
    (implies (theoremp axioms (form-iff form1 form2))
             (theoremp axioms (form-iff form2 form1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-symm
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-iff form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-iff form2 form1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-trans
  :short "Transitivity of equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implications in the two equivalences,
     derived via @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-iff-elim-right),
     are composed in each direction via @(tsee theoremp-imp-trans),
     and the results are recombined via @(tsee theoremp-iff-intro)."))

  (define theoremp-proof-iff-trans ((axioms form-setp)
                                    (form1 formp)
                                    (form2 formp)
                                    (form3 formp)
                                    (proof1 theoremp-proofp)
                                    (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         ;; form1 ==> form2, by left elimination of equivalence:
         (proof3 (theoremp-proof-iff-elim-left axioms form1 form2 proof1))
         ;; form2 ==> form1, by right elimination of equivalence:
         (proof4 (theoremp-proof-iff-elim-right axioms form1 form2 proof1))
         ;; form2 ==> form3, by left elimination of equivalence:
         (proof5 (theoremp-proof-iff-elim-left axioms form2 form3 proof2))
         ;; form3 ==> form2, by right elimination of equivalence:
         (proof6 (theoremp-proof-iff-elim-right axioms form2 form3 proof2))
         ;; form1 ==> form3, by transitivity of implication:
         (proof7 (theoremp-proof-imp-trans
                  axioms form1 form2 form3 proof3 proof5))
         ;; form3 ==> form1, by transitivity of implication:
         (proof8 (theoremp-proof-imp-trans
                  axioms form3 form2 form1 proof6 proof4)))
      ;; form1 <==> form3, by introduction of equivalence:
      (theoremp-proof-iff-intro axioms form1 form3 proof7 proof8))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-trans
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-iff form1 form3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-iff form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form2 form3)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-trans
    (implies (and (theoremp axioms (form-iff form1 form2))
                  (theoremp axioms (form-iff form2 form3)))
             (theoremp axioms (form-iff form1 form3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form2 form3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-trans
                             axioms
                             form1
                             form2
                             form3
                             (theoremp-proof axioms (form-iff form1 form2))
                             (theoremp-proof axioms (form-iff form2 form3))))
                     (_axioms axioms)
                     (_theorem (form-iff form1 form3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-modus-ponens-left
  :short "Modus ponens with an equivalence, from left to right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-modus-ponens)."))

  (define theoremp-proof-iff-modus-ponens-left ((axioms form-setp)
                                                (form1 formp)
                                                (form2 formp)
                                                (proof1 theoremp-proofp)
                                                (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form1 ==> form2, by left elimination of equivalence:
         (proof2 (theoremp-proof-iff-elim-left axioms form1 form2 proof2)))
      ;; form2, by modus ponens:
      (theoremp-proof-modus-ponens axioms form1 form2 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-modus-ponens-left
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form2))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-fix form1))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-modus-ponens-left
    (implies (and (formp form2)
                  (theoremp axioms form1)
                  (theoremp axioms (form-iff form1 form2)))
             (theoremp axioms form2))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form1))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-modus-ponens-left
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form1)
                             (theoremp-proof axioms (form-iff form1 form2))))
                     (_axioms axioms)
                     (_theorem form2)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-modus-ponens-right
  :short "Modus ponens with an equivalence, from right to left."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-elim-right)
     and @(tsee theoremp-modus-ponens)."))

  (define theoremp-proof-iff-modus-ponens-right ((axioms form-setp)
                                                 (form1 formp)
                                                 (form2 formp)
                                                 (proof1 theoremp-proofp)
                                                 (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form2 ==> form1, by right elimination of equivalence:
         (proof2 (theoremp-proof-iff-elim-right axioms form1 form2 proof2)))
      ;; form1, by modus ponens:
      (theoremp-proof-modus-ponens axioms form2 form1 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-modus-ponens-right
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-fix form1))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-fix form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-modus-ponens-right
    (implies (and (formp form1)
                  (theoremp axioms form2)
                  (theoremp axioms (form-iff form1 form2)))
             (theoremp axioms form1))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem form2))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-modus-ponens-right
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms form2)
                             (theoremp-proof axioms (form-iff form1 form2))))
                     (_axioms axioms)
                     (_theorem form1)))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-cong-not
  :short "Congruence of equivalence with respect to negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two implications,
     derived via @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-iff-elim-right),
     are contraposed via @(tsee theoremp-contraposition),
     and recombined via @(tsee theoremp-iff-intro)."))

  (define theoremp-proof-iff-cong-not ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         ;; form1 ==> form2, by left elimination of equivalence:
         (proof1 (theoremp-proof-iff-elim-left axioms form1 form2 proof))
         ;; form2 ==> form1, by right elimination of equivalence:
         (proof2 (theoremp-proof-iff-elim-right axioms form1 form2 proof))
         ;; ~form2 ==> ~form1, by contraposition:
         (proof3 (theoremp-proof-contraposition axioms form1 form2 proof1))
         ;; ~form1 ==> ~form2, by contraposition:
         (proof4 (theoremp-proof-contraposition axioms form2 form1 proof2)))
      ;; ~form1 <==> ~form2, by introduction of equivalence:
      (theoremp-proof-iff-intro
       axioms (form-not form1) (form-not form2) proof4 proof3))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-cong-not
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-iff (form-not form1) (form-not form2)))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-iff form1 form2)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-cong-not
    (implies (theoremp axioms (form-iff form1 form2))
             (theoremp axioms (form-iff (form-not form1) (form-not form2))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-cong-not
                             axioms
                             form1
                             form2
                             (theoremp-proof axioms (form-iff form1 form2))))
                     (_axioms axioms)
                     (_theorem (form-iff (form-not form1) (form-not form2)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-cong-or
  :short "Congruence of equivalence with respect to disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "The implications in the two equivalences,
     derived via @(tsee theoremp-iff-elim-left)
     and @(tsee theoremp-iff-elim-right),
     are combined in each direction via @(tsee theoremp-or-mono-as-imp),
     and the results are recombined via @(tsee theoremp-iff-intro)."))

  (define theoremp-proof-iff-cong-or ((axioms form-setp)
                                      (form1 formp)
                                      (form2 formp)
                                      (form3 formp)
                                      (form4 formp)
                                      (proof1 theoremp-proofp)
                                      (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; form1 ==> form2, by left elimination of equivalence:
         (proof3 (theoremp-proof-iff-elim-left axioms form1 form2 proof1))
         ;; form2 ==> form1, by right elimination of equivalence:
         (proof4 (theoremp-proof-iff-elim-right axioms form1 form2 proof1))
         ;; form3 ==> form4, by left elimination of equivalence:
         (proof5 (theoremp-proof-iff-elim-left axioms form3 form4 proof2))
         ;; form4 ==> form3, by right elimination of equivalence:
         (proof6 (theoremp-proof-iff-elim-right axioms form3 form4 proof2))
         ;; (form1 \/ form3) ==> (form2 \/ form4),
         ;; by monotonicity of disjunction as an implication:
         (proof7 (theoremp-proof-or-mono-as-imp
                  axioms form1 form3 form2 form4 proof3 proof5))
         ;; (form2 \/ form4) ==> (form1 \/ form3),
         ;; by monotonicity of disjunction as an implication:
         (proof8 (theoremp-proof-or-mono-as-imp
                  axioms form2 form4 form1 form3 proof4 proof6)))
      ;; (form1 \/ form3) <==> (form2 \/ form4),
      ;; by introduction of equivalence:
      (theoremp-proof-iff-intro
       axioms (form-or form1 form3) (form-or form2 form4) proof7 proof8))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-cong-or
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-iff (form-or form1 form3)
                                            (form-or form2 form4)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-iff form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form3 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-cong-or
    (implies (and (theoremp axioms (form-iff form1 form2))
                  (theoremp axioms (form-iff form3 form4)))
             (theoremp axioms (form-iff (form-or form1 form3)
                                        (form-or form2 form4))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form3 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-cong-or
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-iff form1 form2))
                             (theoremp-proof axioms (form-iff form3 form4))))
                     (_axioms axioms)
                     (_theorem (form-iff (form-or form1 form3)
                                         (form-or form2 form4)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-cong-and
  :short "Congruence of equivalence with respect to conjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-cong-not)
     and @(tsee theoremp-iff-cong-or),
     because a conjunction is
     the negation of the disjunction of the negated conjuncts."))

  (define theoremp-proof-iff-cong-and ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (form3 formp)
                                       (form4 formp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; ~form1 <==> ~form2, by congruence with respect to negation:
         (proof1 (theoremp-proof-iff-cong-not axioms form1 form2 proof1))
         ;; ~form3 <==> ~form4, by congruence with respect to negation:
         (proof2 (theoremp-proof-iff-cong-not axioms form3 form4 proof2))
         ;; (~form1 \/ ~form3) <==> (~form2 \/ ~form4),
         ;; by congruence with respect to disjunction:
         (proof (theoremp-proof-iff-cong-or
                 axioms
                 (form-not form1)
                 (form-not form2)
                 (form-not form3)
                 (form-not form4)
                 proof1
                 proof2)))
      ;; (form1 /\ form3) <==> (form2 /\ form4),
      ;; by congruence with respect to negation:
      (theoremp-proof-iff-cong-not
       axioms
       (form-or (form-not form1) (form-not form3))
       (form-or (form-not form2) (form-not form4))
       proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-cong-and
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-iff (form-and form1 form3)
                                            (form-and form2 form4)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-iff form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form3 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-cong-and
    (implies (and (theoremp axioms (form-iff form1 form2))
                  (theoremp axioms (form-iff form3 form4)))
             (theoremp axioms (form-iff (form-and form1 form3)
                                        (form-and form2 form4))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form3 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-cong-and
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-iff form1 form2))
                             (theoremp-proof axioms (form-iff form3 form4))))
                     (_axioms axioms)
                     (_theorem (form-iff (form-and form1 form3)
                                         (form-and form2 form4)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-cong-imp
  :short "Congruence of equivalence with respect to implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-cong-not)
     and @(tsee theoremp-iff-cong-or),
     because an implication is
     the disjunction of the negated antecedent with the consequent."))

  (define theoremp-proof-iff-cong-imp ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (form3 formp)
                                       (form4 formp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; ~form1 <==> ~form2, by congruence with respect to negation:
         (proof1 (theoremp-proof-iff-cong-not axioms form1 form2 proof1)))
      ;; (form1 ==> form3) <==> (form2 ==> form4),
      ;; by congruence with respect to disjunction:
      (theoremp-proof-iff-cong-or
       axioms (form-not form1) (form-not form2) form3 form4 proof1 proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-cong-imp
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-iff (form-imp form1 form3)
                                            (form-imp form2 form4)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-iff form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form3 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-cong-imp
    (implies (and (theoremp axioms (form-iff form1 form2))
                  (theoremp axioms (form-iff form3 form4)))
             (theoremp axioms (form-iff (form-imp form1 form3)
                                        (form-imp form2 form4))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form3 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-cong-imp
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-iff form1 form2))
                             (theoremp-proof axioms (form-iff form3 form4))))
                     (_axioms axioms)
                     (_theorem (form-iff (form-imp form1 form3)
                                         (form-imp form2 form4)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-cong-iff
  :short "Congruence of equivalence with respect to equivalence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-iff-cong-imp)
     and @(tsee theoremp-iff-cong-and),
     because an equivalence is a conjunction of two implications."))

  (define theoremp-proof-iff-cong-iff ((axioms form-setp)
                                       (form1 formp)
                                       (form2 formp)
                                       (form3 formp)
                                       (form4 formp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (form1 (form-fix form1))
         (form2 (form-fix form2))
         (form3 (form-fix form3))
         (form4 (form-fix form4))
         ;; (form1 ==> form3) <==> (form2 ==> form4),
         ;; by congruence with respect to implication:
         (proof3 (theoremp-proof-iff-cong-imp
                  axioms form1 form2 form3 form4 proof1 proof2))
         ;; (form3 ==> form1) <==> (form4 ==> form2),
         ;; by congruence with respect to implication:
         (proof4 (theoremp-proof-iff-cong-imp
                  axioms form3 form4 form1 form2 proof2 proof1)))
      ;; (form1 <==> form3) <==> (form2 <==> form4),
      ;; by congruence with respect to conjunction:
      (theoremp-proof-iff-cong-and
       axioms
       (form-imp form1 form3)
       (form-imp form2 form4)
       (form-imp form3 form1)
       (form-imp form4 form2)
       proof3
       proof4))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-cong-iff
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-iff (form-iff form1 form3)
                                            (form-iff form2 form4)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-iff form1 form2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-iff form3 form4)))))
      :hints
      (("Goal" :in-theory (enable* propositional-proof-validp-ruleset)))))

  (defruled theoremp-iff-cong-iff
    (implies (and (theoremp axioms (form-iff form1 form2))
                  (theoremp axioms (form-iff form3 form4)))
             (theoremp axioms (form-iff (form-iff form1 form3)
                                        (form-iff form2 form4))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form1 form2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-iff form3 form4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-cong-iff
                             axioms
                             form1
                             form2
                             form3
                             form4
                             (theoremp-proof axioms (form-iff form1 form2))
                             (theoremp-proof axioms (form-iff form3 form4))))
                     (_axioms axioms)
                     (_theorem (form-iff (form-iff form1 form3)
                                         (form-iff form2 form4)))))
    :enable form-setp-and-formp-when-theoremp))
