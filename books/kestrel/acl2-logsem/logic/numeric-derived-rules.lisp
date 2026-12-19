; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "equality-formula-derived-rules")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ numeric-derived-rules
  :parents (provability-derived-rules)
  :short "Derived inference rules for numeric reasoning."
  :long
  (xdoc::topstring
   (xdoc::p
    "We prove some derived inference rules about numbers,
     from the built-in axioms about numbers (see @(see axioms)).
     Currently there is just one rule.")
   (xdoc::p
    "The validity theorems of the proof tree constructors of these rules
     (see @(see provability-derived-rules))
     are proved via the rule set in
     @(see numeric-proof-validp-ruleset)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection numeric-proof-validp-ruleset
  :short "Rule set for the validity theorems
          of the proof tree constructors of the derived rules."
  :long
  (xdoc::topstring
   (xdoc::p
    "It consists of the rule set in
     @(see equality-proof-validp-ruleset),
     of the definition of @(tsee lterm-list-subst),
     which applies substitutions to the arguments of calls,
     of the definitions of the term abbreviations
     for the calls that the rules involve,
     and of the executable counterpart of @(tsee term-axioms),
     which is disabled by default.")
   (xdoc::p
    "The validity theorem of each proof tree constructor
     is proved via this rule set."))

  (acl2::def-ruleset numeric-proof-validp-ruleset
    '(equality-proof-validp-ruleset
      lterm-list-subst
      .equal
      .binary-+
      (:e term-axioms))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection theoremp-add-comm
  :short "Commutativity of addition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This rule corresponds to
     the built-in axiom @(tsee axiom-commutativity-of-+),
     with an equality formula in place of the call of @(tsee equal),
     and with any terms in place of the variables.")
   (xdoc::p
    "The axiom is instantiated so that it says that
     the call of @(tsee equal) on the two sums is not @('nil').
     The built-in axiom @(tsee axiom-equal-def-nil)
     is instantiated so that it says that,
     if the two sums are different,
     the call of @(tsee equal) on them is @('nil').
     Thus the two sums are not different,
     by @(tsee theoremp-modus-tollens),
     and so they are equal,
     by @(tsee theoremp-not-not-elim)."))

  (define theoremp-proof-add-comm ((axioms form-setp)
                                   (term1 ltermp)
                                   (term2 ltermp))
    :returns (proof theoremp-proofp)
    (b* ((axioms (form-set-fix axioms))
         (term1 (lterm-fix term1))
         (term2 (lterm-fix term2))
         (sum12 (.binary-+ term1 term2))
         (sum21 (.binary-+ term2 term1))
         ;; (EQUAL (+ X Y) (+ Y X)) /= NIL,
         ;; by the axiom of commutativity of addition:
         (proof1 (theoremp-proof-from-builtin-term-axiom
                  axioms (axiom-commutativity-of-+)))
         ;; (EQUAL (+ term1 term2) (+ term2 term1)) /= NIL,
         ;; by instantiation:
         (proof2 (theoremp-proof-instantiation
                  axioms
                  (form-term (axiom-commutativity-of-+))
                  (omap::from-alist (list (cons (acl2-lsym "X") term1)
                                          (cons (acl2-lsym "Y") term2)))
                  proof1))
         ;; X /= Y ==> (EQUAL X Y) = NIL,
         ;; by the second defining axiom of EQUAL:
         (proof3 (theoremp-proof-from-builtin-formula-axiom
                  axioms (axiom-equal-def-nil)))
         ;; (+ term1 term2) /= (+ term2 term1) ==>
         ;; (EQUAL (+ term1 term2) (+ term2 term1)) = NIL,
         ;; by instantiation:
         (proof4 (theoremp-proof-instantiation
                  axioms
                  (axiom-equal-def-nil)
                  (omap::from-alist (list (cons (acl2-lsym "X") sum12)
                                          (cons (acl2-lsym "Y") sum21)))
                  proof3))
         ;; ~((+ term1 term2) /= (+ term2 term1)), by modus tollens:
         (proof5 (theoremp-proof-modus-tollens
                  axioms
                  (form-neq sum12 sum21)
                  (form-eq (.equal sum12 sum21) (.nil))
                  proof4
                  proof2)))
      ;; (+ term1 term2) = (+ term2 term1),
      ;; by elimination of double negation:
      (theoremp-proof-not-not-elim axioms (form-eq sum12 sum21) proof5))
    :guard-hints (("Goal" :in-theory (enable alistp)))
    ///
    (defret theoremp-proof-validp-of-theoremp-proof-add-comm
      (implies (form-setp axioms)
               (equal (theoremp-proof-validp proof axioms theorem)
                      (equal theorem
                             (form-eq (.binary-+ term1 term2)
                                      (.binary-+ term2 term1)))))
      :hints
      (("Goal" :in-theory (enable* numeric-proof-validp-ruleset)))))

  (defruled theoremp-add-comm
    (implies (form-setp axioms)
             (theoremp axioms (form-eq (.binary-+ term1 term2)
                                       (.binary-+ term2 term1))))
    :use (:instance theoremp-when-proof-validp
                    (proof (theoremp-proof-add-comm axioms term1 term2))
                    (_axioms axioms)
                    (_theorem (form-eq (.binary-+ term1 term2)
                                       (.binary-+ term2 term1))))))
