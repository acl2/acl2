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

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ equality-formula-derived-rules
  :parents (provability-derived-rules)
  :short "Derived inference rules for equality reasoning on formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "We prove some derived inference rules about equality formulas:
     reflexivity, symmetry, and transitivity;
     some rules that involve non-equalities;
     and the congruences
     of equivalence with respect to equality
     and of equality with respect to function calls.
     They are derived from the built-in axioms
     @(tsee axiom-reflexivity) and @(tsee axiom-equality-for-equal)
     and from the equality axioms for functions
     (the conclusions of the defining rule @('equality-func')),
     instantiated via the defining rule @('instantiation'),
     and from the derived rules in
     @(see propositional-formula-derived-rules).")
   (xdoc::p
    "As in @(see propositional-formula-derived-rules),
     each derived rule has a proof tree constructor,
     with a validity theorem from which the rule is proved;
     here the validity theorems are proved via the rule set in
     @(see equality-proof-validp-ruleset).
     Like the validity theorem of @(tsee theoremp-modus-ponens-list),
     the one of @(tsee theoremp-eq-cong-call) is an implication.
     Also as there, some rules have an implication form,
     named by adding @('-as-thm') to the name of the rule.
     The documentation of each rule sketches its derivation."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection equality-proof-validp-ruleset
  :short "Rule set for the validity theorems
          of the proof tree constructors of the derived rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "It consists of the rule set in
     @(see propositional-proof-validp-ruleset),
     of the definition of the formula abbreviation for non-equality,
     of the definitions of the functions that build and apply
     the substitutions with which the built-in axioms are instantiated,
     and of the executable counterpart of @(tsee formula-axioms),
     which is disabled by default.")
   (xdoc::p
    "The validity theorem of each proof tree constructor
     is proved via this rule set,
     with additional lemmas
     for the one of @(tsee theoremp-eq-cong-call)."))

  (acl2::def-ruleset equality-proof-validp-ruleset
    '(propositional-proof-validp-ruleset
      form-neq
      omap::from-alist
      form-subst
      lterm-subst
      (:e formula-axioms))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-refl
  :short "Reflexivity of equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived via instantiation of
     the built-in axiom @(tsee axiom-reflexivity)."))

  (define theoremp-proof-eq-refl ((axioms form-setp)
                                  (term ltermp))
    :returns (proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term (lterm-fix term))
         ;; X = X, by the reflexivity axiom:
         (proof (theoremp-proof-from-builtin-formula-axiom
                 axioms (axiom-reflexivity))))
      ;; term = term, by instantiation:
      (theoremp-proof-instantiation
       axioms
       (axiom-reflexivity)
       (omap::from-alist (list (cons (acl2-lsym "X") term)))
       proof))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-refl
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem (form-eq term term))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-refl
    (implies (form-setp axioms)
             (theoremp axioms (form-eq term term)))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-eq-refl axioms term))
                    (_axioms axioms)
                    (_theorem (form-eq term term)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-symm
  :short "Symmetry of equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "The built-in axiom @(tsee axiom-equality-for-equal) is instantiated
     so that its antecedents are the premise
     and, twice, the equality of the left side of the premise with itself,
     and its consequent is the conclusion.
     The antecedents are discharged via @(tsee theoremp-modus-ponens),
     the last two with @(tsee theoremp-eq-refl)."))

  (define theoremp-proof-eq-symm ((axioms form-setp)
                                  (term1 ltermp)
                                  (term2 ltermp)
                                  (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (eq11 (form-eq term1 term1))
         (eq12 (form-eq term1 term2))
         (eq21 (form-eq term2 term1))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof1 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term2 ==> term1 = term1 ==>
         ;; term1 = term1 ==> term2 = term1,
         ;; by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term2)
                                          (cons (acl2-lsym "X2") term1)
                                          (cons (acl2-lsym "Y2") term1)))
                  proof1))
         ;; term1 = term1 ==> term1 = term1 ==> term2 = term1,
         ;; by modus ponens:
         (proof3 (theoremp-proof-modus-ponens
                  axioms
                  eq12
                  (form-imp eq11 (form-imp eq11 eq21))
                  proof
                  proof2))
         ;; term1 = term1, by reflexivity:
         (proof4 (theoremp-proof-eq-refl axioms term1))
         ;; term1 = term1 ==> term2 = term1, by modus ponens:
         (proof5 (theoremp-proof-modus-ponens
                  axioms eq11 (form-imp eq11 eq21) proof4 proof3)))
      ;; term2 = term1, by modus ponens:
      (theoremp-proof-modus-ponens axioms eq11 eq21 proof4 proof5))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-symm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-eq term2 term1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-eq term1 term2)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-symm
    (implies (theoremp axioms (form-eq term1 term2))
             (theoremp axioms (form-eq term2 term1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term1 term2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-eq-symm
                             axioms
                             term1
                             term2
                             (theoremp-proof axioms (form-eq term1 term2))))
                     (_axioms axioms)
                     (_theorem (form-eq term2 term1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-symm-as-thm
  :short "Symmetry of equality, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-eq-symm),
     but the first antecedent of the instantiated axiom is not discharged.
     Each of the other two antecedents is discharged
     via @(tsee theoremp-modus-ponens) with @(tsee theoremp-eq-refl),
     after being exchanged with the first one
     via @(tsee theoremp-imp-exchange)."))

  (define theoremp-proof-eq-symm-as-thm ((axioms form-setp)
                                         (term1 ltermp)
                                         (term2 ltermp))
    :returns (proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (eq11 (form-eq term1 term1))
         (eq12 (form-eq term1 term2))
         (eq21 (form-eq term2 term1))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof1 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term2 ==> term1 = term1 ==>
         ;; term1 = term1 ==> term2 = term1,
         ;; by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term2)
                                          (cons (acl2-lsym "X2") term1)
                                          (cons (acl2-lsym "Y2") term1)))
                  proof1))
         ;; term1 = term1 ==> term1 = term2 ==>
         ;; term1 = term1 ==> term2 = term1,
         ;; by exchange of antecedents:
         (proof3 (theoremp-proof-imp-exchange
                  axioms eq12 eq11 (form-imp eq11 eq21) proof2))
         ;; term1 = term1, by reflexivity:
         (proof4 (theoremp-proof-eq-refl axioms term1))
         ;; term1 = term2 ==> term1 = term1 ==> term2 = term1,
         ;; by modus ponens:
         (proof5 (theoremp-proof-modus-ponens
                  axioms
                  eq11
                  (form-imp eq12 (form-imp eq11 eq21))
                  proof4
                  proof3))
         ;; term1 = term1 ==> term1 = term2 ==> term2 = term1,
         ;; by exchange of antecedents:
         (proof6 (theoremp-proof-imp-exchange axioms eq12 eq11 eq21 proof5)))
      ;; term1 = term2 ==> term2 = term1, by modus ponens:
      (theoremp-proof-modus-ponens
       axioms eq11 (form-imp eq12 eq21) proof4 proof6))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-symm-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp (form-eq term1 term2)
                                       (form-eq term2 term1)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-symm-as-thm
    (implies (form-setp axioms)
             (theoremp axioms
                       (form-imp (form-eq term1 term2)
                                 (form-eq term2 term1))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-eq-symm-as-thm axioms term1 term2))
                    (_axioms axioms)
                    (_theorem (form-imp (form-eq term1 term2)
                                        (form-eq term2 term1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-trans
  :short "Transitivity of equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "The built-in axiom @(tsee axiom-equality-for-equal) is instantiated
     so that its antecedents are
     the equality of the left side of the first premise with itself,
     the second premise, and the first premise,
     and its consequent is the conclusion.
     The antecedents are discharged via @(tsee theoremp-modus-ponens),
     the first one with @(tsee theoremp-eq-refl)."))

  (define theoremp-proof-eq-trans ((axioms form-setp)
                                   (term1 ltermp)
                                   (term2 ltermp)
                                   (term3 ltermp)
                                   (proof1 theoremp-proofp)
                                   (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (eq11 (form-eq term1 term1))
         (eq12 (form-eq term1 term2))
         (eq13 (form-eq term1 term3))
         (eq23 (form-eq term2 term3))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof3 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term1 ==> term2 = term3 ==>
         ;; term1 = term2 ==> term1 = term3,
         ;; by instantiation:
         (proof4 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term1)
                                          (cons (acl2-lsym "X2") term2)
                                          (cons (acl2-lsym "Y2") term3)))
                  proof3))
         ;; term1 = term1, by reflexivity:
         (proof5 (theoremp-proof-eq-refl axioms term1))
         ;; term2 = term3 ==> term1 = term2 ==> term1 = term3,
         ;; by modus ponens:
         (proof6 (theoremp-proof-modus-ponens
                  axioms
                  eq11
                  (form-imp eq23 (form-imp eq12 eq13))
                  proof5
                  proof4))
         ;; term1 = term2 ==> term1 = term3, by modus ponens:
         (proof7 (theoremp-proof-modus-ponens
                  axioms eq23 (form-imp eq12 eq13) proof2 proof6)))
      ;; term1 = term3, by modus ponens:
      (theoremp-proof-modus-ponens axioms eq12 eq13 proof1 proof7))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-trans
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-eq term1 term3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-eq term1 term2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-eq term2 term3)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-trans
    (implies (and (theoremp axioms (form-eq term1 term2))
                  (theoremp axioms (form-eq term2 term3)))
             (theoremp axioms (form-eq term1 term3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term1 term2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term2 term3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-eq-trans
                             axioms
                             term1
                             term2
                             term3
                             (theoremp-proof axioms (form-eq term1 term2))
                             (theoremp-proof axioms (form-eq term2 term3))))
                     (_axioms axioms)
                     (_theorem (form-eq term1 term3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defsection theoremp-eq-trans-as-thm
  :short "Transitivity of equality, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-eq-trans),
     but only the first antecedent of the instantiated axiom is discharged.
     The other two antecedents, which are in the order in the axiom,
     are exchanged via @(tsee theoremp-imp-exchange),
     so that they are in the order of the premises."))

  (define theoremp-proof-eq-trans-as-thm ((axioms form-setp)
                                          (term1 ltermp)
                                          (term2 ltermp)
                                          (term3 ltermp))
    :returns (proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (eq11 (form-eq term1 term1))
         (eq12 (form-eq term1 term2))
         (eq13 (form-eq term1 term3))
         (eq23 (form-eq term2 term3))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof1 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term1 ==> term2 = term3 ==>
         ;; term1 = term2 ==> term1 = term3,
         ;; by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term1)
                                          (cons (acl2-lsym "X2") term2)
                                          (cons (acl2-lsym "Y2") term3)))
                  proof1))
         ;; term1 = term1, by reflexivity:
         (proof3 (theoremp-proof-eq-refl axioms term1))
         ;; term2 = term3 ==> term1 = term2 ==> term1 = term3,
         ;; by modus ponens:
         (proof4 (theoremp-proof-modus-ponens
                  axioms
                  eq11
                  (form-imp eq23 (form-imp eq12 eq13))
                  proof3
                  proof2)))
      ;; term1 = term2 ==> term2 = term3 ==> term1 = term3,
      ;; by exchange of antecedents:
      (theoremp-proof-imp-exchange axioms eq23 eq12 eq13 proof4))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-trans-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp (form-eq term1 term2)
                                       (form-imp (form-eq term2 term3)
                                                 (form-eq term1 term3))))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-trans-as-thm
    (implies (form-setp axioms)
             (theoremp axioms
                       (form-imp (form-eq term1 term2)
                                 (form-imp (form-eq term2 term3)
                                           (form-eq term1 term3)))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-eq-trans-as-thm
                            axioms term1 term2 term3))
                    (_axioms axioms)
                    (_theorem (form-imp (form-eq term1 term2)
                                        (form-imp (form-eq term2 term3)
                                                  (form-eq term1 term3)))))))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-trans-swapped
  :short "Transitivity of equality with the premises swapped."
  :long
  (xdoc::topstring
   (xdoc::p
    "The proof tree constructor just swaps the proof trees of the premises
     in the proof tree constructor of @(tsee theoremp-eq-trans)."))

  (define theoremp-proof-eq-trans-swapped ((axioms form-setp)
                                           (term1 ltermp)
                                           (term2 ltermp)
                                           (term3 ltermp)
                                           (proof1 theoremp-proofp)
                                           (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3)))
      ;; term1 = term3, by transitivity:
      (theoremp-proof-eq-trans axioms term1 term2 term3 proof2 proof1))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-trans-swapped
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-eq term1 term3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-eq term2 term3))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-eq term1 term2)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-trans-swapped
    (implies (and (theoremp axioms (form-eq term2 term3))
                  (theoremp axioms (form-eq term1 term2)))
             (theoremp axioms (form-eq term1 term3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term2 term3)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term1 term2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-eq-trans-swapped
                             axioms
                             term1
                             term2
                             term3
                             (theoremp-proof axioms (form-eq term2 term3))
                             (theoremp-proof axioms (form-eq term1 term2))))
                     (_axioms axioms)
                     (_theorem (form-eq term1 term3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defsection theoremp-eq-trans-swapped-as-thm
  :short "Transitivity of equality with the premises swapped,
          as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is derived like @(tsee theoremp-eq-trans-as-thm),
     but without exchanging the two antecedents,
     which are in the order in the axiom,
     i.e. in the order of
     the premises of @(tsee theoremp-eq-trans-swapped)."))

  (define theoremp-proof-eq-trans-swapped-as-thm ((axioms form-setp)
                                                  (term1 ltermp)
                                                  (term2 ltermp)
                                                  (term3 ltermp))
    :returns (proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (eq11 (form-eq term1 term1))
         (eq12 (form-eq term1 term2))
         (eq13 (form-eq term1 term3))
         (eq23 (form-eq term2 term3))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof1 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term1 ==> term2 = term3 ==>
         ;; term1 = term2 ==> term1 = term3,
         ;; by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term1)
                                          (cons (acl2-lsym "X2") term2)
                                          (cons (acl2-lsym "Y2") term3)))
                  proof1))
         ;; term1 = term1, by reflexivity:
         (proof3 (theoremp-proof-eq-refl axioms term1)))
      ;; term2 = term3 ==> term1 = term2 ==> term1 = term3, by modus ponens:
      (theoremp-proof-modus-ponens
       axioms eq11 (form-imp eq23 (form-imp eq12 eq13)) proof3 proof2))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-trans-swapped-as-thm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-imp (form-eq term2 term3)
                                       (form-imp (form-eq term1 term2)
                                                 (form-eq term1 term3))))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-trans-swapped-as-thm
    (implies (form-setp axioms)
             (theoremp axioms
                       (form-imp (form-eq term2 term3)
                                 (form-imp (form-eq term1 term2)
                                           (form-eq term1 term3)))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-eq-trans-swapped-as-thm
                            axioms term1 term2 term3))
                    (_axioms axioms)
                    (_theorem (form-imp (form-eq term2 term3)
                                        (form-imp (form-eq term1 term2)
                                                  (form-eq term1 term3)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-neq-symm
  :short "Symmetry of non-equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows from @(tsee theoremp-eq-symm-as-thm),
     with the two terms swapped,
     via @(tsee theoremp-modus-tollens)."))

  (define theoremp-proof-neq-symm ((axioms form-setp)
                                   (term1 ltermp)
                                   (term2 ltermp)
                                   (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (eq12 (form-eq term1 term2))
         (eq21 (form-eq term2 term1))
         ;; term2 = term1 ==> term1 = term2, by symmetry as an implication:
         (proof1 (theoremp-proof-eq-symm-as-thm axioms term2 term1)))
      ;; term2 /= term1, by modus tollens:
      (theoremp-proof-modus-tollens axioms eq21 eq12 proof1 proof))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-neq-symm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-neq term2 term1))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-neq term1 term2)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-neq-symm
    (implies (theoremp axioms (form-neq term1 term2))
             (theoremp axioms (form-neq term2 term1)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-neq term1 term2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-neq-symm
                             axioms
                             term1
                             term2
                             (theoremp-proof axioms (form-neq term1 term2))))
                     (_axioms axioms)
                     (_theorem (form-neq term2 term1))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-neq-trans
  :short "Non-equality from equality and non-equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first premise, turned around via @(tsee theoremp-eq-symm),
     discharges the first antecedent of @(tsee theoremp-eq-trans-as-thm),
     via @(tsee theoremp-modus-ponens):
     this yields the implication
     from the equality negated in the conclusion
     to the equality negated in the second premise.
     The conclusion follows via @(tsee theoremp-modus-tollens)."))

  (define theoremp-proof-eq-neq-trans ((axioms form-setp)
                                       (term1 ltermp)
                                       (term2 ltermp)
                                       (term3 ltermp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (eq13 (form-eq term1 term3))
         (eq21 (form-eq term2 term1))
         (eq23 (form-eq term2 term3))
         ;; term2 = term1, by symmetry:
         (proof1 (theoremp-proof-eq-symm axioms term1 term2 proof1))
         ;; term2 = term1 ==> term1 = term3 ==> term2 = term3,
         ;; by transitivity as an implication:
         (proof (theoremp-proof-eq-trans-as-thm axioms term2 term1 term3))
         ;; term1 = term3 ==> term2 = term3, by modus ponens:
         (proof (theoremp-proof-modus-ponens
                 axioms eq21 (form-imp eq13 eq23) proof1 proof)))
      ;; term1 /= term3, by modus tollens:
      (theoremp-proof-modus-tollens axioms eq13 eq23 proof proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-neq-trans
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-neq term1 term3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-eq term1 term2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-neq term2 term3)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-neq-trans
    (implies (and (theoremp axioms (form-eq term1 term2))
                  (theoremp axioms (form-neq term2 term3)))
             (theoremp axioms (form-neq term1 term3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term1 term2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-neq term2 term3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-eq-neq-trans
                             axioms
                             term1
                             term2
                             term3
                             (theoremp-proof axioms (form-eq term1 term2))
                             (theoremp-proof axioms (form-neq term2 term3))))
                     (_axioms axioms)
                     (_theorem (form-neq term1 term3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;

(defsection theoremp-eq-neq-trans-as-imp
  :short "Non-equality from equality and non-equality, as an implication."
  :long
  (xdoc::topstring
   (xdoc::p
    "The built-in axiom @(tsee axiom-equality-for-equal) is instantiated
     so that its antecedents are
     the antecedent of the conclusion,
     the equality negated in the consequent of the conclusion,
     and the equality of the first term with itself,
     and its consequent is the equality negated in the premise.
     The consequent is removed
     via @(tsee theoremp-disjunctive-syllogism) with the premise,
     and the third antecedent is discharged
     via @(tsee theoremp-modus-ponens) with @(tsee theoremp-eq-refl);
     associativity and @(tsee theoremp-or-comm)
     put the formula in the forms needed for that."))

  (define theoremp-proof-eq-neq-trans-as-imp ((axioms form-setp)
                                              (term1 ltermp)
                                              (term2 ltermp)
                                              (term3 ltermp)
                                              (proof theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (eq11 (form-eq term1 term1))
         (eq23 (form-eq term2 term3))
         (neq11 (form-neq term1 term1))
         (neq12 (form-neq term1 term2))
         (neq13 (form-neq term1 term3))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof1 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term2 ==> term1 = term3 ==>
         ;; term1 = term1 ==> term2 = term3,
         ;; by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term2)
                                          (cons (acl2-lsym "X2") term1)
                                          (cons (acl2-lsym "Y2") term3)))
                  proof1))
         ;; (term1 /= term2 \/ term1 /= term3) \/
         ;; (term1 /= term1 \/ term2 = term3),
         ;; by associativity:
         (proof3 (theoremp-proof-associativity
                  axioms neq12 neq13 (form-or neq11 eq23) proof2))
         ;; ((term1 /= term2 \/ term1 /= term3) \/ term1 /= term1) \/
         ;; term2 = term3,
         ;; by associativity:
         (proof4 (theoremp-proof-associativity
                  axioms (form-or neq12 neq13) neq11 eq23 proof3))
         ;; term2 = term3 \/
         ;; ((term1 /= term2 \/ term1 /= term3) \/ term1 /= term1),
         ;; by commutativity:
         (proof5 (theoremp-proof-or-comm
                  axioms (form-or (form-or neq12 neq13) neq11) eq23 proof4))
         ;; (term1 /= term2 \/ term1 /= term3) \/ term1 /= term1,
         ;; by disjunctive syllogism:
         (proof6 (theoremp-proof-disjunctive-syllogism
                  axioms
                  eq23
                  (form-or (form-or neq12 neq13) neq11)
                  proof5
                  proof))
         ;; term1 /= term1 \/ (term1 /= term2 \/ term1 /= term3),
         ;; by commutativity:
         (proof7 (theoremp-proof-or-comm
                  axioms (form-or neq12 neq13) neq11 proof6))
         ;; term1 = term1, by reflexivity:
         (proof8 (theoremp-proof-eq-refl axioms term1)))
      ;; term1 = term2 ==> term1 /= term3, by modus ponens:
      (theoremp-proof-modus-ponens
       axioms eq11 (form-or neq12 neq13) proof8 proof7))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-neq-trans-as-imp
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-imp (form-eq term1 term2)
                                            (form-neq term1 term3)))
                           (theoremp-proof-validp proof
                                                  axioms
                                                  (form-neq term2 term3)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-eq-neq-trans-as-imp
    (implies (theoremp axioms (form-neq term2 term3))
             (theoremp axioms
                       (form-imp (form-eq term1 term2)
                                 (form-neq term1 term3))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-neq term2 term3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-eq-neq-trans-as-imp
                             axioms
                             term1
                             term2
                             term3
                             (theoremp-proof axioms (form-neq term2 term3))))
                     (_axioms axioms)
                     (_theorem (form-imp (form-eq term1 term2)
                                         (form-neq term1 term3)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-neq-eq-trans
  :short "Non-equality from non-equality and equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second premise, turned around via @(tsee theoremp-eq-symm),
     discharges the first antecedent
     of @(tsee theoremp-eq-trans-swapped-as-thm),
     via @(tsee theoremp-modus-ponens):
     this yields the implication
     from the equality negated in the conclusion
     to the equality negated in the first premise.
     The conclusion follows via @(tsee theoremp-modus-tollens)."))

  (define theoremp-proof-neq-eq-trans ((axioms form-setp)
                                       (term1 ltermp)
                                       (term2 ltermp)
                                       (term3 ltermp)
                                       (proof1 theoremp-proofp)
                                       (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (eq12 (form-eq term1 term2))
         (eq13 (form-eq term1 term3))
         (eq32 (form-eq term3 term2))
         ;; term3 = term2, by symmetry:
         (proof2 (theoremp-proof-eq-symm axioms term2 term3 proof2))
         ;; term3 = term2 ==> term1 = term3 ==> term1 = term2,
         ;; by transitivity with the premises swapped as an implication:
         (proof (theoremp-proof-eq-trans-swapped-as-thm
                 axioms term1 term3 term2))
         ;; term1 = term3 ==> term1 = term2, by modus ponens:
         (proof (theoremp-proof-modus-ponens
                 axioms eq32 (form-imp eq13 eq12) proof2 proof)))
      ;; term1 /= term3, by modus tollens:
      (theoremp-proof-modus-tollens axioms eq13 eq12 proof proof1))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-neq-eq-trans
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem (form-neq term1 term3))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-neq term1 term2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-eq term2 term3)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-neq-eq-trans
    (implies (and (theoremp axioms (form-neq term1 term2))
                  (theoremp axioms (form-eq term2 term3)))
             (theoremp axioms (form-neq term1 term3)))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-neq term1 term2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term2 term3)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-neq-eq-trans
                             axioms
                             term1
                             term2
                             term3
                             (theoremp-proof axioms (form-neq term1 term2))
                             (theoremp-proof axioms (form-eq term2 term3))))
                     (_axioms axioms)
                     (_theorem (form-neq term1 term3))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-iff-cong-eq
  :short "Congruence of equivalence with respect to equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "This adds equality to the congruences of equivalence
     with respect to the propositional connectives,
     such as @(tsee theoremp-iff-cong-or).")
   (xdoc::p
    "The built-in axiom @(tsee axiom-equality-for-equal) is instantiated
     so that its first two antecedents are the premises,
     and its third antecedent and its consequent are
     the left side and the right side of the equivalence in the conclusion.
     Two applications of @(tsee theoremp-modus-ponens)
     yield the implication from the left side to the right side.
     The converse implication is derived in the same way,
     with the two premises turned around via @(tsee theoremp-eq-symm).
     The two implications are combined via @(tsee theoremp-iff-intro)."))

  (define theoremp-proof-iff-cong-eq ((axioms form-setp)
                                      (term1 ltermp)
                                      (term2 ltermp)
                                      (term3 ltermp)
                                      (term4 ltermp)
                                      (proof1 theoremp-proofp)
                                      (proof2 theoremp-proofp))
    :returns (new-proof theoremp-proofp)
    :parents nil
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (term3 (lterm-fix term3))
         (term4 (lterm-fix term4))
         (eq12 (form-eq term1 term2))
         (eq13 (form-eq term1 term3))
         (eq21 (form-eq term2 term1))
         (eq24 (form-eq term2 term4))
         (eq34 (form-eq term3 term4))
         (eq43 (form-eq term4 term3))
         ;; X1 = Y1 ==> X2 = Y2 ==> X1 = X2 ==> Y1 = Y2,
         ;; by the equality axiom for equality:
         (proof3 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equality-for-equal)))
         ;; term1 = term2 ==> term3 = term4 ==>
         ;; term1 = term3 ==> term2 = term4,
         ;; by instantiation:
         (proof4 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term1)
                                          (cons (acl2-lsym "Y1") term2)
                                          (cons (acl2-lsym "X2") term3)
                                          (cons (acl2-lsym "Y2") term4)))
                  proof3))
         ;; term3 = term4 ==> term1 = term3 ==> term2 = term4,
         ;; by modus ponens:
         (proof5 (theoremp-proof-modus-ponens
                  axioms
                  eq12
                  (form-imp eq34 (form-imp eq13 eq24))
                  proof1
                  proof4))
         ;; term1 = term3 ==> term2 = term4, by modus ponens:
         (proof6 (theoremp-proof-modus-ponens
                  axioms eq34 (form-imp eq13 eq24) proof2 proof5))
         ;; term2 = term1, by symmetry:
         (proof7 (theoremp-proof-eq-symm axioms term1 term2 proof1))
         ;; term4 = term3, by symmetry:
         (proof8 (theoremp-proof-eq-symm axioms term3 term4 proof2))
         ;; term2 = term1 ==> term4 = term3 ==>
         ;; term2 = term4 ==> term1 = term3,
         ;; by instantiation:
         (proof9 (theoremp-proof-instantiation
                  axioms
                  (axiom-equality-for-equal)
                  (omap::from-alist (list (cons (acl2-lsym "X1") term2)
                                          (cons (acl2-lsym "Y1") term1)
                                          (cons (acl2-lsym "X2") term4)
                                          (cons (acl2-lsym "Y2") term3)))
                  proof3))
         ;; term4 = term3 ==> term2 = term4 ==> term1 = term3,
         ;; by modus ponens:
         (proof10 (theoremp-proof-modus-ponens
                   axioms
                   eq21
                   (form-imp eq43 (form-imp eq24 eq13))
                   proof7
                   proof9))
         ;; term2 = term4 ==> term1 = term3, by modus ponens:
         (proof11 (theoremp-proof-modus-ponens
                   axioms eq43 (form-imp eq24 eq13) proof8 proof10)))
      ;; term1 = term3 <==> term2 = term4, by introduction of equivalence:
      (theoremp-proof-iff-intro axioms eq13 eq24 proof6 proof11))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-iff-cong-eq
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp new-proof axioms theorem)
                      (and (equal theorem
                                  (form-iff (form-eq term1 term3)
                                            (form-eq term2 term4)))
                           (theoremp-proof-validp proof1
                                                  axioms
                                                  (form-eq term1 term2))
                           (theoremp-proof-validp proof2
                                                  axioms
                                                  (form-eq term3 term4)))))
      :hints
      (("Goal" :in-theory (enable* equality-proof-validp-ruleset)))))

  (defruled theoremp-iff-cong-eq
    (implies (and (theoremp axioms (form-eq term1 term2))
                  (theoremp axioms (form-eq term3 term4)))
             (theoremp axioms (form-iff (form-eq term1 term3)
                                        (form-eq term2 term4))))
    :use ((:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term1 term2)))
          (:instance theoremp-proof-validp-when-theoremp
                     (theorem (form-eq term3 term4)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-iff-cong-eq
                             axioms
                             term1
                             term2
                             term3
                             term4
                             (theoremp-proof axioms (form-eq term1 term2))
                             (theoremp-proof axioms (form-eq term3 term4))))
                     (_axioms axioms)
                     (_theorem (form-iff (form-eq term1 term3)
                                         (form-eq term2 term4)))))
    :enable form-setp-and-formp-when-theoremp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-eq-cong-call
  :short "Congruence of equality with respect to function calls."
  :long
  (xdoc::topstring
   (xdoc::p
    "This rule corresponds to the equality axioms for functions
     (see @(tsee axiom-schema-equality-for-functions)),
     with premises in place of antecedents:
     the premises are the equalities between
     the corresponding arguments of two calls of a function,
     and the conclusion is the equality between the two calls.
     The arguments are any terms,
     while the axioms have variables as arguments.")
   (xdoc::p
    "The axiom for the function,
     with the number of arguments as the arity,
     is the conclusion of the defining rule @('equality-func').
     The axiom is instantiated so that
     its antecedents are the premises
     and its consequent is the conclusion.
     The antecedents are discharged via @(tsee theoremp-modus-ponens-list).")
   (xdoc::p
    "The substitution replaces
     the variables @('X1'), ..., @('Xn') with
     the arguments of the call on the left side of the conclusion,
     and the variables @('Y1'), ..., @('Yn') with
     the arguments of the call on the right side.
     It is built via @('lsubst-name-nums-from'),
     which extends a substitution to replace
     the variables with a given name
     followed by consecutive numbers starting from a given one
     with the terms in a given list.
     Local lemmas show that the substitution turns the axiom into
     the implication from the premises to the conclusion.")
   (xdoc::p
    "Like the validity theorem of @(tsee theoremp-modus-ponens-list),
     the one of this rule is an implication."))

  (define lsubst-name-nums-from ((name stringp)
                                 (first natp)
                                 (terms lterm-listp)
                                 (subst lsubstp))
    :returns (new-subst lsubstp)
    (cond ((endp terms) (lsubst-fix subst))
          (t (omap::update
              (acl2-lsym
               (str::cat name (str::nat-to-dec-string (nfix first))))
              (lterm-fix (car terms))
              (lsubst-name-nums-from name
                                     (1+ (nfix first))
                                     (cdr terms)
                                     subst))))
    :verify-guards :after-returns)

  (defruledl lterm-list-subst-of-update-of-lower-num
    (implies (and (lsubstp subst)
                  (ltermp term)
                  (natp num)
                  (natp first)
                  (< num first))
             (equal (lterm-list-subst
                     (omap::update
                      (acl2-lsym
                       (string-append name (str::nat-to-dec-string num)))
                      term
                      subst)
                     (lvar-name-nums-from-to name first last))
                    (lterm-list-subst
                     subst (lvar-name-nums-from-to name first last))))
    :induct t
    :enable (lvar-name-nums-from-to
             lvar-name-num
             lterm-list-subst
             lterm-subst
             acl2-lsym
             string-append
             nfix))

  (defruledl lterm-list-subst-of-update-of-other-name
    (implies (and (lsubstp subst)
                  (ltermp term))
             (equal (lterm-list-subst
                     (omap::update
                      (acl2-lsym (string-append "X" str)) term subst)
                     (lvar-name-nums-from-to "Y" first last))
                    (lterm-list-subst
                     subst (lvar-name-nums-from-to "Y" first last))))
    :induct t
    :enable (lvar-name-nums-from-to
             lvar-name-num
             lterm-list-subst
             lterm-subst
             acl2-lsym
             string-append
             character-listp))

  (defruledl lterm-list-subst-of-lsubst-name-nums-from
    (implies (and (natp first)
                  (natp last)
                  (equal (+ first (len terms)) (1+ last)))
             (equal (lterm-list-subst
                     (lsubst-name-nums-from name first terms subst)
                     (lvar-name-nums-from-to name first last))
                    (lterm-list-fix terms)))
    :induct t
    :expand (lvar-name-nums-from-to name first last)
    :enable (lsubst-name-nums-from
             lvar-name-num
             lterm-list-subst
             lterm-subst
             lterm-list-subst-of-update-of-lower-num
             len
             nfix
             fix))

  (defruledl lterm-list-subst-of-lsubst-name-nums-from-of-other-name
    (equal (lterm-list-subst
            (lsubst-name-nums-from "X" first1 terms subst)
            (lvar-name-nums-from-to "Y" first2 last))
           (lterm-list-subst subst (lvar-name-nums-from-to "Y" first2 last)))
    :induct t
    :enable (lsubst-name-nums-from
             lterm-list-subst-of-update-of-other-name))

  (defruledl form-subst-of-form-imp-list-of-form-eq-list
    (equal (form-subst subst
                       (form-imp-list (form-eq-list terms1 terms2) form))
           (form-imp-list (form-eq-list (lterm-list-subst subst terms1)
                                        (lterm-list-subst subst terms2))
                          (form-subst subst form)))
    :induct (form-eq-list terms1 terms2)
    :enable (form-eq-list
             form-imp-list
             form-imp
             form-subst
             lterm-list-subst))

  (defruledl form-subst-of-axiom-schema-equality-for-functions
    (implies (equal (len terms1) (len terms2))
             (equal (form-subst
                     (lsubst-name-nums-from "X"
                                            1
                                            terms1
                                            (lsubst-name-nums-from "Y"
                                                                   1
                                                                   terms2
                                                                   nil))
                     (axiom-schema-equality-for-functions f (len terms1)))
                    (form-imp-list (form-eq-list terms1 terms2)
                                   (form-eq (lterm-call f terms1)
                                            (lterm-call f terms2)))))
    :enable (axiom-schema-equality-for-functions
             form-subst-of-form-imp-list-of-form-eq-list
             form-subst
             lterm-subst
             lterm-list-subst-of-lsubst-name-nums-from
             lterm-list-subst-of-lsubst-name-nums-from-of-other-name))

  (define theoremp-proof-eq-cong-call ((axioms form-setp)
                                       (f lsymp)
                                       (terms1 lterm-listp)
                                       (terms2 lterm-listp)
                                       (proof theoremsp-proofp))
    :guard (equal (len terms1) (len terms2))
    :returns (new-proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (f (lsym-fix f))
         (terms1 (lterm-list-fix terms1))
         (terms2 (lterm-list-fix terms2))
         (n (len terms1))
         ;; X1 = Y1 ==> ... ==> Xn = Yn ==> f(X1,...,Xn) = f(Y1,...,Yn),
         ;; by the equality axiom for f:
         (proof1 (theoremp-proof-equality-func axioms f n))
         ;; terms1 = terms2 ==> f(terms1) = f(terms2), by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (axiom-schema-equality-for-functions f n)
                  (lsubst-name-nums-from
                   "X" 1 terms1 (lsubst-name-nums-from "Y" 1 terms2 nil))
                  proof1)))
      ;; f(terms1) = f(terms2), by modus ponens with a list of antecedents:
      (theoremp-proof-modus-ponens-list
       axioms
       (form-eq-list terms1 terms2)
       (form-eq (lterm-call f terms1) (lterm-call f terms2))
       proof
       proof2))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-eq-cong-call
      (implies (and (equal (len terms1) (len terms2))
                    (theoremsp-proof-validp proof
                                            axioms
                                            (form-eq-list terms1 terms2)))
               (theoremp-proof-validp new-proof
                                      axioms
                                      (form-eq (lterm-call f terms1)
                                               (lterm-call f terms2))))
      :hints
      (("Goal"
        :in-theory
        (enable* equality-proof-validp-ruleset
                 form-subst-of-axiom-schema-equality-for-functions
                 form-setp-and-form-listp-when-theoremsp-proof-validp)))))

  (defruled theoremp-eq-cong-call
    (implies (and (equal (len terms1) (len terms2))
                  (theoremsp axioms (form-eq-list terms1 terms2)))
             (theoremp axioms (form-eq (lterm-call f terms1)
                                       (lterm-call f terms2))))
    :use ((:instance theoremsp-proof-validp-when-theoremsp
                     (theorems (form-eq-list terms1 terms2)))
          (:instance theoremp-when-proof-validp
                     (proof (theoremp-proof-eq-cong-call
                             axioms
                             f
                             terms1
                             terms2
                             (theoremsp-proof axioms
                                              (form-eq-list terms1 terms2))))
                     (_axioms axioms)
                     (_theorem (form-eq (lterm-call f terms1)
                                        (lterm-call f terms2)))))))
