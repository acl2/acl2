; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "redundancy-of-t-is-not-nil")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ redundancy-of-booleanp-equal
  :parents (logic)
  :short "Redundancy of the axiom that @(tsee equal) is boolean-valued."
  :long
  (xdoc::topstring
   (xdoc::p
    "The axiom @(tsee axiom-booleanp-equal) is derivable from
     the following built-in axioms:")
   (xdoc::ul
    (xdoc::li
     "The two defining axioms of @(tsee equal),
      i.e. @(tsee axiom-equal-def-t) and @(tsee axiom-equal-def-nil).")
    (xdoc::li
     "The two defining axioms of @(tsee if),
      i.e. @(tsee axiom-if-def-nil) and @(tsee axiom-if-def-not-nil).")
    (xdoc::li
     "The defining axiom of @(tsee booleanp),
      i.e. @(tsee axiom-booleanp-def).")
    (xdoc::li
     "The non-equality of @('t') and @('nil'),
      i.e. @(tsee axiom-t-is-not-nil).")
    (xdoc::li
     "The equality axiom for equality,
      i.e. @(tsee axiom-equality-for-equal).")
    (xdoc::li
     "Reflexivity,
      i.e. @(tsee axiom-reflexivity)."))
   (xdoc::p
    "The derivation only uses
     the propositional rules of inference and the instantiation rule.
     Its idea is the following.
     Let @($E$) be the term @('(equal x y)').
     By cut on the two defining axioms of @(tsee equal),
     @($E$) is equal to @('t') or to @('nil').
     By the defining axiom of @(tsee booleanp),
     the term @('(booleanp (equal x y))') of the axiom is equal to
     @('(if (equal (equal x y) t) t (equal (equal x y) nil))').
     Let @($I$) be the latter term,
     let @($E_1$) be its first argument @('(equal (equal x y) t)'),
     and let @($E_2$) be its third argument @('(equal (equal x y) nil)').
     If @($E$) is equal to @('t'),
     then @($E_1$) is equal to @('t'),
     by the first defining axiom of @(tsee equal);
     thus @($E_1$) is not equal to @('nil'), because @('t') is not,
     and @($I$) is equal to @('t'),
     by the second defining axiom of @(tsee if).
     If @($E$) is equal to @('nil'),
     then @($E_2$) is equal to @('t'),
     by the first defining axiom of @(tsee equal);
     since @($I$) is equal to @($E_2$) or to @('t'),
     by cut on the two defining axioms of @(tsee if),
     @($I$) is equal to @('t') also in this case.
     Thus, @($I$) is equal to @('t'), and therefore not equal to @('nil');
     so the term of the axiom, which is equal to @($I$),
     is not equal to @('nil') either.")
   (xdoc::p
    "As in @(see redundancy-of-t-is-not-nil), and for the same reason,
     we state and prove the result on proof trees:
     we build an explicit proof tree
     whose conclusion is the formula that
     @(tsee axiom-booleanp-equal) stands for (see @(tsee form-term)),
     and we prove by evaluation that the proof tree is valid
     and that it does not use that axiom.
     Besides the derived rules of inference introduced there,
     we use some additional ones, introduced here,
     for disjunction and for equality.")
   (xdoc::p
    "The axiom @(tsee axiom-t-is-not-nil), used in the derivation,
     is itself redundant.
     So the proof tree does not use that axiom,
     but its derivation from other axioms,
     i.e. @(tsee t-is-not-nil-proof):
     this adds @(tsee axiom-car-cons) to the built-in axioms used,
     but shows that the two axioms are redundant together,
     and not just individually.")
   (xdoc::p
    "The redundancy of the axiom is already in [PDL],
     where it is the fourth conjunct of axiom 10 [PDL:9.2]:
     the axioms listed above are
     the equality axiom for equality and reflexivity in [PDL:5],
     and axioms 1, 2, 3, 4, 5, and 9 in [PDL:9.1] and [PDL:9.2]."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-or-rotation ((axioms form-setp)
                                    (form1 formp)
                                    (form2 formp)
                                    (form3 formp)
                                    (proof theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for the rotation of a disjunction."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference:
     from @($\\phi_1 \\vee (\\phi_2 \\vee \\phi_3)$),
     derive @($\\phi_2 \\vee (\\phi_3 \\vee \\phi_1)$).
     Given a proof tree for the premise,
     we return a proof tree for the conclusion,
     obtained via two applications of associativity,
     each followed by commutativity."))
  (b* ((axioms (form-set-fix axioms))
       (form1 (form-fix form1))
       (form2 (form-fix form2))
       (form3 (form-fix form3))
       ;; (form1 \/ form2) \/ form3, by associativity:
       (proof (theoremp-proof-associativity axioms form1 form2 form3 proof))
       ;; form3 \/ (form1 \/ form2), by commutativity:
       (proof
        (theoremp-proof-or-comm axioms (form-or form1 form2) form3 proof))
       ;; (form3 \/ form1) \/ form2, by associativity:
       (proof (theoremp-proof-associativity axioms form3 form1 form2 proof)))
    ;; form2 \/ (form3 \/ form1), by commutativity:
    (theoremp-proof-or-comm axioms (form-or form3 form1) form2 proof))

  ///

  (defret theoremp-proof-validp-of-theoremp-proof-or-rotation
    (implies (theoremp-proof-validp proof
                                    axioms
                                    (form-or form1 (form-or form2 form3)))
             (theoremp-proof-validp new-proof
                                    axioms
                                    (form-or form2 (form-or form3 form1))))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs)
      :use (:instance form-setp-and-formp-when-theoremp-proof-validp
                      (_axioms axioms)
                      (_theorem (form-or form1 (form-or form2 form3))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-or-expansion-right ((axioms form-setp)
                                           (form1 formp)
                                           (form2 formp)
                                           (form3 formp)
                                           (proof theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for the expansion of a disjunction on the right."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference:
     from @($\\phi_1 \\vee \\phi_2$),
     derive @($\\phi_1 \\vee (\\phi_2 \\vee \\phi_3)$).
     Given a proof tree for the premise,
     we return a proof tree for the conclusion,
     obtained via expansion,
     which adds the new disjunct on the left,
     followed by rotation,
     which moves the new disjunct to the right."))
  (b* ((axioms (form-set-fix axioms))
       (form1 (form-fix form1))
       (form2 (form-fix form2))
       (form3 (form-fix form3))
       ;; form3 \/ (form1 \/ form2), by expansion:
       (proof (theoremp-proof-expansion axioms
                                        form3
                                        (form-or form1 form2)
                                        proof)))
    ;; form1 \/ (form2 \/ form3), by rotation:
    (theoremp-proof-or-rotation axioms form3 form1 form2 proof))

  ///

  (defret theoremp-proof-validp-of-theoremp-proof-or-expansion-right
    (implies (theoremp-proof-validp proof axioms (form-or form1 form2))
             (theoremp-proof-validp new-proof
                                    axioms
                                    (form-or form1 (form-or form2 form3))))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs)
      :use (:instance form-setp-and-formp-when-theoremp-proof-validp
                      (_axioms axioms)
                      (_theorem (form-or form1 form2)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-eq-refl ((axioms form-setp) (term ltermp))
  :returns (proof theoremp-proofp)
  :short "Proof tree for the reflexivity of equality on a term."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference without premises:
     derive @($t = t$).
     We return a proof tree for the conclusion,
     obtained via instantiation of @(tsee axiom-reflexivity)."))
  (b* ((axioms (form-set-fix axioms))
       (term (lterm-fix term)))
    (theoremp-proof-instantiation
     axioms
     (axiom-reflexivity)
     (omap::from-alist (list (cons (acl2-lsym "X") term)))
     (theoremp-proof-from-builtin-formula-axiom axioms (axiom-reflexivity))))
  :guard-hints (("Goal" :in-theory (enable alistp)))

  ///

  (defret theoremp-proof-validp-of-theoremp-proof-eq-refl
    (implies (form-setp axioms)
             (theoremp-proof-validp proof axioms (form-eq term term)))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs
                          omap::from-alist
                          form-subst
                          lterm-subst
                          (:e formula-axioms))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-eq-trans-imp ((axioms form-setp)
                                     (term1 ltermp)
                                     (term2 ltermp)
                                     (term3 ltermp))
  :returns (proof theoremp-proofp)
  :short "Proof tree for the transitivity of equality on three terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference without premises:
     derive @($t_2 = t_3 \\rightarrow t_1 = t_2 \\rightarrow t_1 = t_3$).
     We return a proof tree for the conclusion,
     obtained via instantiation of @(tsee axiom-equality-for-equal),
     whose antecedents become
     @($t_1 = t_1$), @($t_2 = t_3$), and @($t_1 = t_2$),
     and whose consequent becomes @($t_1 = t_3$).
     The first antecedent is removed
     via modus ponens with reflexivity.
     The order of the two antecedents in the conclusion
     is the one in that axiom."))
  (b* ((axioms (form-set-fix axioms))
       (term1 (lterm-fix term1))
       (term2 (lterm-fix term2))
       (term3 (lterm-fix term3))
       (eq11 (form-eq term1 term1))
       (eq12 (form-eq term1 term2))
       (eq13 (form-eq term1 term3))
       (eq23 (form-eq term2 term3))
       ;; term1 = term1 ==> term2 = term3 ==> term1 = term2 ==> term1 = term3,
       ;; by instantiation of the equality axiom for equality:
       (proof
        (theoremp-proof-instantiation
         axioms
         (axiom-equality-for-equal)
         (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                 (cons (acl2-lsym "Y1") term1)
                                 (cons (acl2-lsym "X2") term2)
                                 (cons (acl2-lsym "Y2") term3)))
         (theoremp-proof-from-builtin-formula-axiom
          axioms (axiom-equality-for-equal)))))
    ;; term2 = term3 ==> term1 = term2 ==> term1 = term3, by modus ponens:
    (theoremp-proof-modus-ponens axioms
                                 eq11
                                 (form-imp eq23 (form-imp eq12 eq13))
                                 (theoremp-proof-eq-refl axioms term1)
                                 proof))
  :guard-hints (("Goal" :in-theory (enable alistp)))

  ///

  (defret theoremp-proof-validp-of-theoremp-proof-eq-trans-imp
    (implies (form-setp axioms)
             (theoremp-proof-validp
              proof
              axioms
              (form-imp (form-eq term2 term3)
                        (form-imp (form-eq term1 term2)
                                  (form-eq term1 term3)))))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs
                          omap::from-alist
                          form-subst
                          lterm-subst
                          form-imp
                          (:e formula-axioms))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define theoremp-proof-eq-neq-trans-imp ((axioms form-setp)
                                         (term1 ltermp)
                                         (term2 ltermp)
                                         (term3 ltermp)
                                         (proof theoremp-proofp))
  :returns (new-proof theoremp-proofp)
  :short "Proof tree for non-equality from equality and non-equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a derived rule of inference:
     from @($t_2 \\neq t_3$),
     derive @($t_1 = t_2 \\rightarrow t_1 \\neq t_3$),
     i.e. @($t_1 \\neq t_2 \\vee t_1 \\neq t_3$).
     Given a proof tree for the premise,
     we return a proof tree for the conclusion,
     obtained via instantiation of @(tsee axiom-equality-for-equal),
     whose antecedents become
     @($t_1 = t_2$), @($t_1 = t_3$), and @($t_1 = t_1$),
     and whose consequent becomes @($t_2 = t_3$).
     The consequent is removed
     via disjunctive syllogism with the premise,
     and the third antecedent is removed
     via modus ponens with reflexivity;
     associativity and commutativity
     put the formula in the forms needed for that."))
  (b* ((axioms (form-set-fix axioms))
       (term1 (lterm-fix term1))
       (term2 (lterm-fix term2))
       (term3 (lterm-fix term3))
       (eq11 (form-eq term1 term1))
       (eq23 (form-eq term2 term3))
       (neq11 (form-neq term1 term1))
       (neq12 (form-neq term1 term2))
       (neq13 (form-neq term1 term3))
       ;; term1 = term2 ==> term1 = term3 ==> term1 = term1 ==> term2 = term3,
       ;; by instantiation of the equality axiom for equality:
       (eq-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-equality-for-equal)
         (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                 (cons (acl2-lsym "Y1") term2)
                                 (cons (acl2-lsym "X2") term1)
                                 (cons (acl2-lsym "Y2") term3)))
         (theoremp-proof-from-builtin-formula-axiom
          axioms (axiom-equality-for-equal))))
       ;; (term1 /= term2 \/ term1 /= term3) \/
       ;; (term1 /= term1 \/ term2 = term3),
       ;; by associativity:
       (eq-proof
        (theoremp-proof-associativity
         axioms neq12 neq13 (form-or neq11 eq23) eq-proof))
       ;; ((term1 /= term2 \/ term1 /= term3) \/ term1 /= term1) \/
       ;; term2 = term3,
       ;; by associativity:
       (eq-proof
        (theoremp-proof-associativity
         axioms (form-or neq12 neq13) neq11 eq23 eq-proof))
       ;; term2 = term3 \/
       ;; ((term1 /= term2 \/ term1 /= term3) \/ term1 /= term1),
       ;; by commutativity:
       (eq-proof
        (theoremp-proof-or-comm
         axioms (form-or (form-or neq12 neq13) neq11) eq23 eq-proof))
       ;; (term1 /= term2 \/ term1 /= term3) \/ term1 /= term1,
       ;; by disjunctive syllogism:
       (eq-proof
        (theoremp-proof-disjunctive-syllogism
         axioms eq23 (form-or (form-or neq12 neq13) neq11) eq-proof proof))
       ;; term1 /= term1 \/ (term1 /= term2 \/ term1 /= term3),
       ;; by commutativity:
       (eq-proof
        (theoremp-proof-or-comm axioms (form-or neq12 neq13) neq11 eq-proof)))
    ;; term1 /= term2 \/ term1 /= term3, by modus ponens:
    (theoremp-proof-modus-ponens axioms
                                 eq11
                                 (form-or neq12 neq13)
                                 (theoremp-proof-eq-refl axioms term1)
                                 eq-proof))
  :guard-hints (("Goal" :in-theory (enable alistp)))

  ///

  (defret theoremp-proof-validp-of-theoremp-proof-eq-neq-trans-imp
    (implies (theoremp-proof-validp proof axioms (form-neq term2 term3))
             (theoremp-proof-validp
              new-proof
              axioms
              (form-imp (form-eq term1 term2) (form-neq term1 term3))))
    :hints
    (("Goal"
      :in-theory (enable* provability-definition-validp-defs
                          omap::from-alist
                          form-subst
                          lterm-subst
                          form-imp
                          form-neq
                          (:e formula-axioms))
      :use (:instance form-setp-and-formp-when-theoremp-proof-validp
                      (_axioms axioms)
                      (_theorem (form-neq term2 term3)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define booleanp-equal-proof ()
  :returns (proof theoremp-proofp)
  :short "Proof tree for the boolean-valuedness of @(tsee equal),
          from other axioms."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see redundancy-of-booleanp-equal) for the idea of the derivation.
     Here @('e'), @('e1'), @('e2'), and @('i') are the terms
     that are called @($E$), @($E_1$), @($E_2$), and @($I$) there,
     and @('b') is the term of the axiom.")
   (xdoc::p
    "The proof tree is for the empty set of axioms,
     i.e. it only uses built-in axioms."))
  (b* ((axioms nil)
       ;; The terms E, E1, E2, I, and B:
       (e (.equal (?x) (?y)))
       (e1 (.equal e (.t)))
       (e2 (.equal e (.nil)))
       (i (.if e1 (.t) e2))
       (b (.booleanp e))
       ;; Some equalities:
       (x-eq-y (form-eq (?x) (?y)))
       (e-eq-t (form-eq e (.t)))
       (e-eq-nil (form-eq e (.nil)))
       (e1-eq-t (form-eq e1 (.t)))
       (e1-eq-nil (form-eq e1 (.nil)))
       (e2-eq-t (form-eq e2 (.t)))
       (i-eq-e2 (form-eq i e2))
       (i-eq-t (form-eq i (.t)))
       (i-eq-nil (form-eq i (.nil)))
       (b-eq-i (form-eq b i))
       (b-eq-nil (form-eq b (.nil)))
       ;; The built-in axioms that are used directly:
       (equal-def-t-proof
        (theoremp-proof-from-builtin-formula-axiom axioms
                                                   (axiom-equal-def-t)))
       (equal-def-nil-proof
        (theoremp-proof-from-builtin-formula-axiom axioms
                                                   (axiom-equal-def-nil)))
       (if-def-nil-proof
        (theoremp-proof-from-builtin-formula-axiom axioms
                                                   (axiom-if-def-nil)))
       (if-def-not-nil-proof
        (theoremp-proof-from-builtin-formula-axiom axioms
                                                   (axiom-if-def-not-nil)))
       (booleanp-def-proof
        (theoremp-proof-from-builtin-formula-axiom axioms
                                                   (axiom-booleanp-def)))
       ;; T /= NIL, derived from other built-in axioms:
       (t-neq-nil-proof (t-is-not-nil-proof))
       ;; E = T \/ E = NIL,
       ;; by cut on the two defining axioms of EQUAL:
       (e-proof
        (theoremp-proof-cut axioms
                            (form-not x-eq-y)
                            e-eq-t
                            e-eq-nil
                            equal-def-t-proof
                            equal-def-nil-proof))
       ;; E = T ==> E1 = T,
       ;; by instantiation of the first defining axiom of EQUAL:
       (e1-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-equal-def-t)
         (omap::from-alist (list (cons (acl2-lsym "X") e)
                                 (cons (acl2-lsym "Y") (.t))))
         equal-def-t-proof))
       ;; E = NIL ==> E2 = T,
       ;; by instantiation of the first defining axiom of EQUAL:
       (e2-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-equal-def-t)
         (omap::from-alist (list (cons (acl2-lsym "X") e)
                                 (cons (acl2-lsym "Y") (.nil))))
         equal-def-t-proof))
       ;; E = NIL \/ E1 = T, by cut:
       (e1-e2-proof
        (theoremp-proof-cut axioms e-eq-t e-eq-nil e1-eq-t e-proof e1-proof))
       ;; E1 = T \/ E2 = T, by cut:
       (e1-e2-proof
        (theoremp-proof-cut
         axioms e-eq-nil e1-eq-t e2-eq-t e1-e2-proof e2-proof))
       ;; E1 = NIL ==> I = E2,
       ;; by instantiation of the first defining axiom of IF:
       (if-nil-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-if-def-nil)
         (omap::from-alist (list (cons (acl2-lsym "X") e1)
                                 (cons (acl2-lsym "Y") (.t))
                                 (cons (acl2-lsym "Z") e2)))
         if-def-nil-proof))
       ;; E1 /= NIL ==> I = T,
       ;; by instantiation of the second defining axiom of IF:
       (if-not-nil-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-if-def-not-nil)
         (omap::from-alist (list (cons (acl2-lsym "X") e1)
                                 (cons (acl2-lsym "Y") (.t))
                                 (cons (acl2-lsym "Z") e2)))
         if-def-not-nil-proof))
       ;; E1 = T ==> E1 /= NIL, by non-equality (from T /= NIL):
       (i-when-e1-proof
        (theoremp-proof-eq-neq-trans-imp
         axioms e1 (.t) (.nil) t-neq-nil-proof))
       ;; E1 /= NIL \/ E1 /= T, by commutativity:
       (i-when-e1-proof
        (theoremp-proof-or-comm
         axioms (form-not e1-eq-t) (form-not e1-eq-nil) i-when-e1-proof))
       ;; E1 = T ==> I = T, by cut:
       (i-when-e1-proof
        (theoremp-proof-cut axioms
                            (form-not e1-eq-nil)
                            (form-not e1-eq-t)
                            i-eq-t
                            i-when-e1-proof
                            if-not-nil-proof))
       ;; I = E2 \/ I = T, by cut:
       (i-proof
        (theoremp-proof-cut axioms
                            (form-not e1-eq-nil)
                            i-eq-e2
                            i-eq-t
                            if-nil-proof
                            if-not-nil-proof))
       ;; I = E2 \/ (I = T \/ E2 /= T), by right expansion:
       (i-proof
        (theoremp-proof-or-expansion-right
         axioms i-eq-e2 i-eq-t (form-not e2-eq-t) i-proof))
       ;; E2 = T ==> I = E2 ==> I = T, by transitivity:
       (i-when-e2-proof (theoremp-proof-eq-trans-imp axioms i e2 (.t)))
       ;; I /= E2 \/ (I = T \/ E2 /= T), by rotation:
       (i-when-e2-proof
        (theoremp-proof-or-rotation
         axioms (form-not e2-eq-t) (form-not i-eq-e2) i-eq-t i-when-e2-proof))
       ;; (I = T \/ E2 /= T) \/ (I = T \/ E2 /= T), by cut:
       (i-when-e2-proof
        (theoremp-proof-cut axioms
                            i-eq-e2
                            (form-or i-eq-t (form-not e2-eq-t))
                            (form-or i-eq-t (form-not e2-eq-t))
                            i-proof
                            i-when-e2-proof))
       ;; I = T \/ E2 /= T, by contraction:
       (i-when-e2-proof
        (theoremp-proof-contraction
         axioms (form-or i-eq-t (form-not e2-eq-t)) i-when-e2-proof))
       ;; E2 = T ==> I = T, by commutativity:
       (i-when-e2-proof
        (theoremp-proof-or-comm
         axioms i-eq-t (form-not e2-eq-t) i-when-e2-proof))
       ;; E2 = T \/ I = T, by cut:
       (i-eq-t-proof
        (theoremp-proof-cut
         axioms e1-eq-t e2-eq-t i-eq-t e1-e2-proof i-when-e1-proof))
       ;; I = T \/ I = T, by cut:
       (i-eq-t-proof
        (theoremp-proof-cut
         axioms e2-eq-t i-eq-t i-eq-t i-eq-t-proof i-when-e2-proof))
       ;; I = T, by contraction:
       (i-eq-t-proof (theoremp-proof-contraction axioms i-eq-t i-eq-t-proof))
       ;; I = T ==> I /= NIL, by non-equality (from T /= NIL):
       (i-neq-nil-proof
        (theoremp-proof-eq-neq-trans-imp axioms i (.t) (.nil) t-neq-nil-proof))
       ;; I /= NIL, by modus ponens:
       (i-neq-nil-proof
        (theoremp-proof-modus-ponens
         axioms i-eq-t (form-not i-eq-nil) i-eq-t-proof i-neq-nil-proof))
       ;; B = I, by instantiation of the defining axiom of BOOLEANP:
       (b-eq-i-proof
        (theoremp-proof-instantiation
         axioms
         (axiom-booleanp-def)
         (omap::from-alist (list (cons (acl2-lsym "X") e)))
         booleanp-def-proof))
       ;; B = I ==> B /= NIL, by non-equality (from I /= NIL):
       (b-neq-nil-proof
        (theoremp-proof-eq-neq-trans-imp axioms b i (.nil) i-neq-nil-proof)))
    ;; B /= NIL, by modus ponens:
    (theoremp-proof-modus-ponens
     axioms b-eq-i (form-not b-eq-nil) b-eq-i-proof b-neq-nil-proof)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection booleanp-equal-proof-theorems
  :short "Theorems about the proof tree
          for the boolean-valuedness of @(tsee equal)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The proof tree is valid,
     for the empty set of axioms
     and for the formula that @(tsee axiom-booleanp-equal) stands for.")
   (xdoc::p
    "The built-in axioms used in the proof tree
     are the ones listed in @(see redundancy-of-booleanp-equal),
     except that @(tsee axiom-car-cons)
     replaces @(tsee axiom-t-is-not-nil),
     as explained there.
     In particular,
     neither @(tsee axiom-booleanp-equal) nor @(tsee axiom-t-is-not-nil)
     is one of them.")
   (xdoc::p
    "These theorems are proved by evaluation:
     the proof tree and the formulas are ground terms,
     and all the functions involved are executable.")
   (xdoc::p
    "It follows that the formula that @(tsee axiom-booleanp-equal) stands for
     is a theorem for every set of axioms,
     by monotonicity.
     That is also a direct consequence of
     the inference rule @('from-builtin-term-axiom'),
     but the proof given here does not depend on
     @(tsee axiom-booleanp-equal) being one of the built-in axioms."))

  (defruled theoremp-proof-validp-of-booleanp-equal-proof
    (theoremp-proof-validp (booleanp-equal-proof)
                           nil
                           (form-term (axiom-booleanp-equal))))

  (defruled theoremp-proof-builtin-axioms-of-booleanp-equal-proof
    (equal (theoremp-proof-builtin-axioms (booleanp-equal-proof))
           (set::mergesort (list (axiom-equality-for-equal)
                                 (axiom-reflexivity)
                                 (axiom-equal-def-t)
                                 (axiom-equal-def-nil)
                                 (axiom-if-def-nil)
                                 (axiom-if-def-not-nil)
                                 (axiom-booleanp-def)
                                 (form-term (axiom-car-cons))))))

  (defruled axiom-booleanp-equal-not-used-in-booleanp-equal-proof
    (not (set::in (form-term (axiom-booleanp-equal))
                  (theoremp-proof-builtin-axioms (booleanp-equal-proof)))))

  (defruled axiom-t-is-not-nil-not-used-in-booleanp-equal-proof
    (not (set::in (axiom-t-is-not-nil)
                  (theoremp-proof-builtin-axioms (booleanp-equal-proof)))))

  (defruled theoremp-of-axiom-booleanp-equal
    (implies (form-setp axioms)
             (theoremp axioms (form-term (axiom-booleanp-equal))))
    :use ((:instance theoremp-when-proof-validp
                     (proof (booleanp-equal-proof))
                     (_axioms nil)
                     (_theorem (form-term (axiom-booleanp-equal))))
          (:instance theoremp-mono
                     (axioms1 nil)
                     (axioms2 axioms)
                     (form (form-term (axiom-booleanp-equal)))))
    :enable theoremp-proof-validp-of-booleanp-equal-proof))
