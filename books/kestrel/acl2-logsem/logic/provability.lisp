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
     which can be viewed as the (explicit and implicit) axioms in the history.
     We formulate provability as sequents of the form")
   (xdoc::@[]
    "\\Phi \\vdash \\phi")
   (xdoc::p
    "where @($\\Phi$) is the set of formulas and @($\\phi$) is the formula.
     We formalize sequents via a binary predicate,
     inductively defined via inference rules.")
   (xdoc::p
    "Our inference rules capture
     what [PDL:5] and [PDL:11] call `rules of inference',
     as well as what [PDL:5] calls `axiom schemas';
     the latter are inference rules without provability premises
     (with the exception of reflexivity, which we capture as an axiom;
     see @(tsee axiom-reflexivity)).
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
  :short "Equality axiom schema for functions [PDL:5]."
  (b* ((x1...xn (lvar-name-nums-from-to "X" 1 n))
       (y1...yn (lvar-name-nums-from-to "Y" 1 n))
       (antecedents (form-eq-list x1...xn y1...yn))
       (consequent (form-eq (lterm-call f x1...xn) (lterm-call f y1...yn))))
    (form-imp-list antecedents consequent)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(definductive provability-definition

  :short "Definition of provability."

  :long
  (xdoc::topstring
   (xdoc::p
    "We formalize the sequent @($\\Phi \\vdash \\phi$) (see @(see provability))
     as @('(provablep phiset phi)'),
     where @('phiset') is @($\\Phi$)
     and @('phi') is @($\\phi$).")
   (xdoc::p
    "The @('assumption') inference rule is implied by [PDL:2].
     It captures the ``nature'' of the sequent.")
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
    "The @('axiom-formula') and @('axiom-term') inference rules
     say that the built-in axioms are always provable.
     See @(see provability) for a discussion on this."))

  :preds ((provablep phiset phi
                     :guard (and (form-setp phiset) (formp phi))))

  :irules

  ((assumption ((form-setp phiset)
                (formp phi)
                (set::in phi phiset))
               (provablep phiset phi))

   (propositional ((form-setp phiset)
                   (formp phi))
                  (provablep phiset (form-or (form-not phi) phi)))

   (expansion ((form-setp phiset)
               (formp phi1)
               (formp phi2)
               (provablep phiset phi2))
              (provablep phiset (form-or phi1 phi2)))

   (contraction ((form-setp phiset)
                 (formp phi)
                 (provablep phiset (form-or phi phi)))
                (provablep phiset phi))

   (associativity ((form-setp phiset)
                   (formp phi1)
                   (formp phi2)
                   (formp phi3)
                   (provablep phiset (form-or phi1 (form-or phi2 phi3))))
                  (provablep phiset (form-or (form-or phi1 phi2) phi3)))

   (cut ((form-setp phiset)
         (formp phi1)
         (formp phi2)
         (formp phi3)
         (provablep phiset (form-or phi1 phi2))
         (provablep phiset (form-or (form-not phi1) phi3)))
        (provablep phiset (form-or phi2 phi3)))

   (instantiation ((form-setp phiset)
                   (formp phi)
                   (lsubstp subst)
                   (provablep phiset phi))
                  (provablep phiset (form-subst subst phi)))

   (equality-func ((form-setp phiset)
                   (lsymp f)
                   (natp n))
                  (provablep phiset (axiom-schema-equality-for-functions f n)))

   (axiom-formula ((form-setp phiset)
                   (member-equal phi (formula-axioms)))
                  (provablep phiset phi))

   (axiom-term ((form-setp phiset)
                (member-equal term (term-axioms)))
               (provablep phiset (form-neq term (.nil))))

   ;; TODO: induction

  )

  :guard-hints
  (("Goal" :in-theory (enable* provability-definition-validp-defs))))
