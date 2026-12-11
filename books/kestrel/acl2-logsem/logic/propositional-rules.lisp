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
     We do that both at the level of formulas and at the level of terms."))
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
     since the negated formula is a theorem."))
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
