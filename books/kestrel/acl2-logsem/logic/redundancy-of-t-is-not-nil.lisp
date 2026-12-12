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

(defxdoc+ redundancy-of-t-is-not-nil
  :parents (logic)
  :short "Redundancy of the axiom that @('t') and @('nil') are different."
  :long
  (xdoc::topstring
   (xdoc::p
    "The axiom @(tsee axiom-t-is-not-nil) is derivable from
     the following built-in axioms:")
   (xdoc::ul
    (xdoc::li
     "The two defining axioms of @(tsee equal),
      i.e. @(tsee axiom-equal-def-t) and @(tsee axiom-equal-def-nil).")
    (xdoc::li
     "The equality axiom for equality,
      i.e. @(tsee axiom-equality-for-equal).")
    (xdoc::li
     "Reflexivity,
      i.e. @(tsee axiom-reflexivity).")
    (xdoc::li
     "Any axiom that is expressed as a term
      and that is a call of @(tsee equal).
      We use @(tsee axiom-car-cons)."))
   (xdoc::p
    "The derivation only uses
     the propositional rules of inference and the instantiation rule.
     Its idea is the following.
     By cut on the two defining axioms of @(tsee equal),
     @('(equal x y)') is equal to @('t') or to @('nil').
     Let @($E$) be the term of the axiom @(tsee axiom-car-cons),
     i.e. @('(equal (car (cons x y)) x)').
     By instantiation, @($E$) is equal to @('t') or to @('nil');
     since the axiom says that @($E$) is not equal to @('nil'),
     @($E$) is equal to @('t').
     If @('t') were equal to @('nil'),
     then @($E$) would be equal to @('nil'),
     by the equality axiom for equality.
     Thus, @('t') is not equal to @('nil').")
   (xdoc::p
    "Since @(tsee theoremp) makes all the built-in axioms theorems,
     @('(theoremp axioms (axiom-t-is-not-nil))') holds trivially:
     it does not say that the axiom is derivable from other axioms.
     So we state and prove the result on proof trees:")
   (xdoc::ul
    (xdoc::li
     "We define the built-in axioms used in a proof tree.")
    (xdoc::li
     "We build an explicit proof tree
      whose conclusion is @(tsee axiom-t-is-not-nil).
      We do that with the aid of some derived rules of inference,
      which we define as functions on proof trees
      and prove to preserve validity.")
    (xdoc::li
     "We prove that the proof tree is valid,
      and that the built-in axioms that it uses are the ones listed above.
      Since proof trees and their validity are executable,
      these theorems are proved by evaluation."))
   (xdoc::p
    "The proof tree has no assumptions besides the built-in axioms,
     i.e. it is valid for the empty set of axioms.")
   (xdoc::p
    "The redundancy of the axiom is already in [PDL].
     It arises from the axioms that are expressed as terms [PDL:9.1]:
     such an axiom says that its term is not equal to @('nil');
     if the term is a call of @(tsee equal),
     then it is equal to @('t') by the defining axioms of @(tsee equal),
     and thus @('t') cannot be equal to @('nil')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines proof-builtin-axioms
  :short "Built-in axioms used in proof trees."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the formulas introduced by the inference rules
     @('from-builtin-formula-axiom') and @('from-builtin-term-axiom')
     (see @(tsee provability-definition)).
     For the latter rule, the formula is
     the one that the term stands for (see @(tsee form-term)).
     Since the components of proof trees are untyped,
     we ignore the ones that are not formulas or terms,
     which cannot occur in valid proof trees.")
   (xdoc::p
    "We return the built-in axioms as a set of formulas."))

  (define theoremp-proof-builtin-axioms ((proof theoremp-proofp))
    :returns (forms form-setp)
    :parents (redundancy-of-t-is-not-nil proof-builtin-axioms)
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
    :parents (redundancy-of-t-is-not-nil proof-builtin-axioms)
    :short "Built-in axioms used in a proof tree for a list of formulas."
    (theoremsp-proof-case
     proof
     :nil nil
     :cons (set::union (theoremp-proof-builtin-axioms proof.premise1-proof)
                       (theoremsp-proof-builtin-axioms proof.premise2-proof)))
    :measure (theoremsp-proof-count proof))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual proof-builtin-axioms))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define commutativity-proof ((axioms form-setp)
                             (form1 formp)
                             (form2 formp)
                             (proof theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for the commutativity of disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference:
     from @($\\phi_1 \\vee \\phi_2$), derive @($\\phi_2 \\vee \\phi_1$).
     Given a proof tree for the premise,
     we return a proof tree for the conclusion,
     obtained via a cut with
     the instance @($\\neg\\phi_1 \\vee \\phi_1$)
     of the propositional axiom schema."))
  (b* ((axioms (form-set-fix axioms))
       (form1 (form-fix form1))
       (form2 (form-fix form2)))
    (theoremp-proof-cut axioms form1 form2 form1
                        proof
                        (theoremp-proof-propositional axioms form1)))

  ///

  (defret theoremp-proof-validp-of-commutativity-proof
    (implies (theoremp-proof-validp proof axioms (form-or form1 form2))
             (theoremp-proof-validp new-proof axioms (form-or form2 form1)))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs)
      :use (:instance form-setp-and-formp-when-theoremp-proof-validp
                      (_axioms axioms)
                      (_theorem (form-or form1 form2)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define modus-ponens-proof ((axioms form-setp)
                            (form1 formp)
                            (form2 formp)
                            (proof1 theoremp-proofp)
                            (proof2 theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for modus ponens."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference:
     from @($\\phi_1$) and @($\\neg\\phi_1 \\vee \\phi_2$),
     derive @($\\phi_2$).
     Given proof trees for the premises,
     we return a proof tree for the conclusion."))
  (b* ((axioms (form-set-fix axioms))
       (form1 (form-fix form1))
       (form2 (form-fix form2))
       ;; form2 \/ form1, by expansion:
       (proof (theoremp-proof-expansion axioms form2 form1 proof1))
       ;; form1 \/ form2, by commutativity:
       (proof (commutativity-proof axioms form2 form1 proof))
       ;; form2 \/ form2, by cut:
       (proof (theoremp-proof-cut axioms form1 form2 form2 proof proof2)))
    ;; form2, by contraction:
    (theoremp-proof-contraction axioms form2 proof))

  ///

  (defret theoremp-proof-validp-of-modus-ponens-proof
    (implies (and (formp form2)
                  (theoremp-proof-validp proof1 axioms form1)
                  (theoremp-proof-validp proof2
                                         axioms
                                         (form-or (form-not form1) form2)))
             (theoremp-proof-validp new-proof axioms form2))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs)
      :expand ((:free (form)
                (theoremp-proof-validp
                 (theoremp-proof-expansion axioms form2 form1 proof1)
                 axioms
                 form)))
      :use (:instance form-setp-and-formp-when-theoremp-proof-validp
                      (proof proof1)
                      (_axioms axioms)
                      (_theorem form1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define disjunctive-syllogism-proof ((axioms form-setp)
                                     (form1 formp)
                                     (form2 formp)
                                     (proof1 theoremp-proofp)
                                     (proof2 theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for disjunctive syllogism."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference:
     from @($\\phi_1 \\vee \\phi_2$) and @($\\neg\\phi_2$),
     derive @($\\phi_1$).
     Given proof trees for the premises,
     we return a proof tree for the conclusion."))
  (b* ((axioms (form-set-fix axioms))
       (form1 (form-fix form1))
       (form2 (form-fix form2))
       ;; form2 \/ form1, by commutativity:
       (proof1 (commutativity-proof axioms form1 form2 proof1))
       ;; form1 \/ ~form2, by expansion:
       (proof2 (theoremp-proof-expansion axioms form1 (form-not form2) proof2))
       ;; ~form2 \/ form1, by commutativity:
       (proof2 (commutativity-proof axioms form1 (form-not form2) proof2))
       ;; form1 \/ form1, by cut:
       (proof (theoremp-proof-cut axioms form2 form1 form1 proof1 proof2)))
    ;; form1, by contraction:
    (theoremp-proof-contraction axioms form1 proof))

  ///

  (defret theoremp-proof-validp-of-disjunctive-syllogism-proof
    (implies (and (formp form1)
                  (theoremp-proof-validp proof1 axioms (form-or form1 form2))
                  (theoremp-proof-validp proof2 axioms (form-not form2)))
             (theoremp-proof-validp new-proof axioms form1))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs)
      :use (:instance form-setp-and-formp-when-theoremp-proof-validp
                      (proof proof1)
                      (_axioms axioms)
                      (_theorem (form-or form1 form2)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define t-is-not-nil-proof ()
  :returns (proof theoremp-proofp)
  :short "Proof tree for the non-equality of @('t') and @('nil'),
          from other axioms."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see redundancy-of-t-is-not-nil) for the idea of the derivation.
     Here @('e') is the term that is called @($E$) there.")
   (xdoc::p
    "The proof tree is for the empty set of axioms,
     i.e. it only uses built-in axioms."))
  (b* ((axioms nil)
       ;; The term E of the axiom CAR-CONS:
       (e (axiom-car-cons))
       ;; Some equalities:
       (x-eq-y (form-eq (?x) (?y)))
       (equal-eq-t (form-eq (.equal (?x) (?y)) (.t)))
       (equal-eq-nil (form-eq (.equal (?x) (?y)) (.nil)))
       (e-eq-e (form-eq e e))
       (e-eq-t (form-eq e (.t)))
       (e-eq-nil (form-eq e (.nil)))
       (t-eq-nil (form-eq (.t) (.nil)))
       ;; (EQUAL X Y) = T \/ (EQUAL X Y) = NIL,
       ;; by cut on the two defining axioms of EQUAL:
       (equal-proof
        (theoremp-proof-cut
         axioms
         (form-not x-eq-y)
         equal-eq-t
         equal-eq-nil
         (theoremp-proof-from-builtin-formula-axiom axioms
                                                    (axiom-equal-def-t))
         (theoremp-proof-from-builtin-formula-axiom axioms
                                                    (axiom-equal-def-nil))))
       ;; E = T \/ E = NIL, by instantiation:
       (e-proof
        (theoremp-proof-instantiation
         axioms
         (form-or equal-eq-t equal-eq-nil)
         (omap::from-alist
          (list (cons (acl2-lsym "X") (.car (.cons (?x) (?y))))
                (cons (acl2-lsym "Y") (?x))))
         equal-proof))
       ;; E /= NIL, which is the axiom CAR-CONS:
       (e-neq-nil-proof (theoremp-proof-from-builtin-term-axiom axioms e))
       ;; E = T, by disjunctive syllogism:
       (e-eq-t-proof
        (disjunctive-syllogism-proof
         axioms e-eq-t e-eq-nil e-proof e-neq-nil-proof))
       ;; E = E, by instantiation of reflexivity:
       (e-eq-e-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-reflexivity)
         (omap::from-alist (list (cons (acl2-lsym "X") e)))
         (theoremp-proof-from-builtin-formula-axiom axioms
                                                    (axiom-reflexivity))))
       ;; E = E ==> T = NIL ==> E = T ==> E = NIL,
       ;; by instantiation of the equality axiom for equality:
       (equality-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-equality-for-equal)
         (omap::from-alist (list (cons (acl2-lsym "X1") e)
                                 (cons (acl2-lsym "Y1") e)
                                 (cons (acl2-lsym "X2") (.t))
                                 (cons (acl2-lsym "Y2") (.nil))))
         (theoremp-proof-from-builtin-formula-axiom
          axioms (axiom-equality-for-equal))))
       ;; T /= NIL \/ (E /= T \/ E = NIL), by modus ponens:
       (proof
        (modus-ponens-proof
         axioms
         e-eq-e
         (form-or (form-not t-eq-nil) (form-or (form-not e-eq-t) e-eq-nil))
         e-eq-e-proof
         equality-proof))
       ;; (T /= NIL \/ E /= T) \/ E = NIL, by associativity:
       (proof
        (theoremp-proof-associativity
         axioms (form-not t-eq-nil) (form-not e-eq-t) e-eq-nil proof))
       ;; T /= NIL \/ E /= T, by disjunctive syllogism:
       (proof
        (disjunctive-syllogism-proof
         axioms
         (form-or (form-not t-eq-nil) (form-not e-eq-t))
         e-eq-nil
         proof
         e-neq-nil-proof))
       ;; E /= T \/ T /= NIL, by commutativity:
       (proof
        (commutativity-proof
         axioms (form-not t-eq-nil) (form-not e-eq-t) proof)))
    ;; T /= NIL, by modus ponens:
    (modus-ponens-proof
     axioms e-eq-t (form-not t-eq-nil) e-eq-t-proof proof)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection t-is-not-nil-proof-theorems
  :short "Theorems about the proof tree
          for the non-equality of @('t') and @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The proof tree is valid,
     for the empty set of axioms
     and for the formula @(tsee axiom-t-is-not-nil).")
   (xdoc::p
    "The built-in axioms used in the proof tree
     are the ones listed in @(see redundancy-of-t-is-not-nil).
     In particular,
     @(tsee axiom-t-is-not-nil) is not one of them.")
   (xdoc::p
    "These theorems are proved by evaluation:
     the proof tree and the formulas are ground terms,
     and all the functions involved are executable.")
   (xdoc::p
    "It follows that @(tsee axiom-t-is-not-nil)
     is a theorem for every set of axioms,
     by monotonicity.
     That is also a direct consequence of
     the inference rule @('from-builtin-formula-axiom'),
     but the proof given here does not depend on
     @(tsee axiom-t-is-not-nil) being one of the built-in axioms."))

  (defruled theoremp-proof-validp-of-t-is-not-nil-proof
    (theoremp-proof-validp (t-is-not-nil-proof) nil (axiom-t-is-not-nil)))

  (defruled theoremp-proof-builtin-axioms-of-t-is-not-nil-proof
    (equal (theoremp-proof-builtin-axioms (t-is-not-nil-proof))
           (set::mergesort (list (axiom-equality-for-equal)
                                 (axiom-reflexivity)
                                 (axiom-equal-def-t)
                                 (axiom-equal-def-nil)
                                 (form-term (axiom-car-cons))))))

  (defruled axiom-t-is-not-nil-not-used-in-t-is-not-nil-proof
    (not (set::in (axiom-t-is-not-nil)
                  (theoremp-proof-builtin-axioms (t-is-not-nil-proof)))))

  (defruled theoremp-of-axiom-t-is-not-nil
    (implies (form-setp axioms)
             (theoremp axioms (axiom-t-is-not-nil)))
    :use ((:instance theoremp-when-proof-validp
                     (proof (t-is-not-nil-proof))
                     (_axioms nil)
                     (_theorem (axiom-t-is-not-nil)))
          (:instance theoremp-mono
                     (axioms1 nil)
                     (axioms2 axioms)
                     (form (axiom-t-is-not-nil))))
    :enable theoremp-proof-validp-of-t-is-not-nil-proof))
