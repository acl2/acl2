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

(define induction-base ((p ltermp) (qs lterm-listp))
  :returns (form formp)
  :short "Formula for the base case of
          the induction rule of inference [PDL:11]."
  (form-term (.implies (.and (.not-list qs)) p)))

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
  (form-term (.implies (.and (cons q (lterm-subst-list substs p))) p)))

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
    "Here @('subst') is @($\\sigma_{i,j}$) in [PDL:11].")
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
     as @('(provablep phiset phi)'),
     where @('phiset') is @($\\Phi$)
     and @('phi') is @($\\phi$).")
   (xdoc::p
    "The @('from-axiom') inference rule is implied by [PDL:2].
     It makes every formula in @($\\Phi$) provable.")
   (xdoc::p
    "The @('from-builtin-formula-axiom')
     and @('from-builtin-term-axiom')
     inference rules say that the built-in axioms are always provable.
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
     namely @('provablesp').")
   (xdoc::p
    "The @('nil') and @('cons') inference rules are structural:
     they lift provability to lists of formulas."))

  :preds ((provablep phiset phi
                     :guard (and (form-setp phiset) (formp phi)))
          (provablesp phiset phis
                      :guard (and (form-setp phiset) (form-listp phis))))

  :irules

  ((from-axiom ((form-setp phiset)
                (formp phi)
                (set::in phi phiset))
               (provablep phiset phi))

   (from-builtin-formula-axiom ((form-setp phiset)
                                (member-equal phi (formula-axioms)))
                               (provablep phiset phi))

   (from-builtin-term-axiom ((form-setp phiset)
                             (member-equal term (term-axioms)))
                            (provablep phiset (form-term term)))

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

   (induction ((form-setp phiset)
               (ltermp p)
               (lterm-listp qs)
               (lsubst-list-listp substss)
               (ltermp m)
               (equal (len qs) (len substss))
               (provablep phiset (induction-base p qs))
               (provablesp phiset (induction-steps p qs substss))
               (provablep phiset (induction-ordinal m))
               (provablesp phiset (induction-measures m qs substss)))
              (provablep phiset (form-term p)))

   (nil ((form-setp phiset))
        (provablesp phiset nil))

   (cons ((form-setp phiset)
          (formp phi)
          (form-listp phis)
          (provablep phiset phi)
          (provablesp phiset phis))
         (provablesp phiset (cons phi phis))))

  :guard-hints
  (("Goal" :in-theory (enable* provability-definition-validp-defs)))

  :prepwork ((local (in-theory (enable formp-when-member-of-formula-axioms
                                       ltermp-when-member-of-term-axioms)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-holds-only-on-formulas
  :short "The provability predicates hold only on
          formulas, sets of formulas, and lists of formulas."

  (local (in-theory (enable formp-when-member-of-formula-axioms
                            ltermp-when-member-of-term-axioms)))

  (defthm-provablep-proof-validp-clique-flag
    (defthmd form-setp-and-formp-when-provablep-proof-validp
      (implies (provablep-proof-validp proof _phiset _phi)
               (and (form-setp _phiset)
                    (formp _phi)))
      :flag provablep-proof-validp)
    (defthmd form-setp-and-form-listp-when-provablesp-proof-validp
      (implies (provablesp-proof-validp proof _phiset _phis)
               (and (form-setp _phiset)
                    (form-listp _phis)))
      :flag provablesp-proof-validp)
    :hints
    (("Goal" :in-theory (enable* provability-definition-validp-defs))))

  (defruled form-setp-and-formp-when-provablep
    (implies (provablep phiset phi)
             (and (form-setp phiset)
                  (formp phi)))
    :enable (provablep form-setp-and-formp-when-provablep-proof-validp))

  (defruled form-setp-and-form-listp-when-provablesp
    (implies (provablesp phiset phis)
             (and (form-setp phiset)
                  (form-listp phis)))
    :enable (provablesp
             form-setp-and-form-listp-when-provablesp-proof-validp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection provability-stronger-rules
  :short "Stronger versions of some of the defining rules of provability."
  :long
  (xdoc::topstring
   (xdoc::p
    "These omit hypotheses
     that follow from @(see provability-holds-only-on-formulas)
     or from membership in the set of formulas,
     or that are absorbed by the fixing operated by
     fixtype constructors and other functions.")
   (xdoc::p
    "The @('!') at the end of the name conveys the idea of `stronger'.
     These are not stronger in the logical sense,
     but just more easily applicable because of the fewer hypotheses.")
   (xdoc::p
    "The proof trees for these rules are the same as the weaker variants,
     up to the fixing of the variables in the rules proved via fixing."))

  (defruled provablep-from-axiom!
    (implies (and (form-setp phiset)
                  (set::in phi phiset))
             (provablep phiset phi))
    :use provablep-from-axiom)

  (defruled provablep-propositional!
    (implies (form-setp phiset)
             (provablep phiset (form-or (form-not phi) phi)))
    :use (:instance provablep-propositional (phi (form-fix phi))))

  (defruled provablep-expansion!
    (implies (provablep phiset phi2)
             (provablep phiset (form-or phi1 phi2)))
    :use (:instance provablep-expansion (phi1 (form-fix phi1)))
    :enable form-setp-and-formp-when-provablep)

  (defruled provablep-contraction!
    (implies (and (formp phi)
                  (provablep phiset (form-or phi phi)))
             (provablep phiset phi))
    :use provablep-contraction
    :enable form-setp-and-formp-when-provablep)

  (defruled provablep-associativity!
    (implies (provablep phiset (form-or phi1 (form-or phi2 phi3)))
             (provablep phiset (form-or (form-or phi1 phi2) phi3)))
    :use (:instance provablep-associativity
                    (phi1 (form-fix phi1))
                    (phi2 (form-fix phi2))
                    (phi3 (form-fix phi3)))
    :enable form-setp-and-formp-when-provablep)

  (defruled provablep-cut!
    (implies (and (provablep phiset (form-or phi1 phi2))
                  (provablep phiset (form-or (form-not phi1) phi3)))
             (provablep phiset (form-or phi2 phi3)))
    :use (:instance provablep-cut
                    (phi1 (form-fix phi1))
                    (phi2 (form-fix phi2))
                    (phi3 (form-fix phi3)))
    :enable form-setp-and-formp-when-provablep)

  (defruled provablep-instantiation!
    (implies (provablep phiset phi)
             (provablep phiset (form-subst subst phi)))
    :use (:instance provablep-instantiation (subst (lsubst-fix subst)))
    :enable form-setp-and-formp-when-provablep)

  (defruled provablep-equality-func!
    (implies (form-setp phiset)
             (provablep phiset (axiom-schema-equality-for-functions f n)))
    :use (:instance provablep-equality-func
                    (f (lsym-fix f))
                    (n (nfix n))))

  (defruled provablep-induction!
    (implies (and (equal (len qs) (len substss))
                  (provablep phiset (induction-base p qs))
                  (provablesp phiset (induction-steps p qs substss))
                  (provablep phiset (induction-ordinal m))
                  (provablesp phiset (induction-measures m qs substss)))
             (provablep phiset (form-term p)))
    :use (:instance provablep-induction
                    (p (lterm-fix p))
                    (qs (lterm-list-fix qs))
                    (substss (lsubst-list-list-fix substss))
                    (m (lterm-fix m)))
    :enable form-setp-and-formp-when-provablep)

  (defruled provablesp-cons!
    (implies (and (provablep phiset phi)
                  (provablesp phiset phis))
             (provablesp phiset (cons phi phis)))
    :use provablesp-cons
    :enable (form-setp-and-formp-when-provablep
             form-setp-and-form-listp-when-provablesp)))
