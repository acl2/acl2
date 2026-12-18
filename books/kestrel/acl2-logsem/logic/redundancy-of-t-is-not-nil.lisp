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
     "We consider the built-in axioms used in a proof tree
      (see @(see theoremp/theoremsp-proof-builtin-axioms)).")
    (xdoc::li
     "We build an explicit proof tree
      whose conclusion is @(tsee axiom-t-is-not-nil).
      We do that with the aid of
      the proof tree constructors of some derived rules of inference
      (see @(see propositional-formula-derived-rules)).")
    (xdoc::li
     "We prove that the proof tree is valid,
      and that the built-in axioms that it uses are the ones listed above.
      Since proof trees and their validity are executable,
      these theorems are proved by evaluation."))
   (xdoc::p
    "The proof tree has no assumptions besides the built-in axioms,
     i.e. it is valid for the empty set of axioms.")
   (xdoc::p
    "The axiom is already redundant in [PDL].
     The redundancy arises from
     the axioms that are expressed as terms [PDL:9.1]:
     such an axiom says that its term is not equal to @('nil');
     if the term is a call of @(tsee equal),
     then it is equal to @('t') by the defining axioms of @(tsee equal),
     and thus @('t') cannot be equal to @('nil')."))
  :order-subtopics t
  :default-parent t)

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
       ;; E = NIL \/ E = T, by commutativity:
       (e-proof (theoremp-proof-or-comm axioms e-eq-t e-eq-nil e-proof))
       ;; E /= NIL, which is the axiom CAR-CONS:
       (e-neq-nil-proof (theoremp-proof-from-builtin-term-axiom axioms e))
       ;; E = T, by disjunctive syllogism:
       (e-eq-t-proof
        (theoremp-proof-disjunctive-syllogism
         axioms e-eq-nil e-eq-t e-proof e-neq-nil-proof))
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
        (theoremp-proof-modus-ponens
         axioms
         e-eq-e
         (form-or (form-not t-eq-nil) (form-or (form-not e-eq-t) e-eq-nil))
         e-eq-e-proof
         equality-proof))
       ;; (T /= NIL \/ E /= T) \/ E = NIL, by associativity:
       (proof
        (theoremp-proof-associativity
         axioms (form-not t-eq-nil) (form-not e-eq-t) e-eq-nil proof))
       ;; E = NIL \/ (T /= NIL \/ E /= T), by commutativity:
       (proof
        (theoremp-proof-or-comm
         axioms
         (form-or (form-not t-eq-nil) (form-not e-eq-t))
         e-eq-nil
         proof))
       ;; T /= NIL \/ E /= T, by disjunctive syllogism:
       (proof
        (theoremp-proof-disjunctive-syllogism
         axioms
         e-eq-nil
         (form-or (form-not t-eq-nil) (form-not e-eq-t))
         proof
         e-neq-nil-proof))
       ;; E /= T \/ T /= NIL, by commutativity:
       (proof
        (theoremp-proof-or-comm
         axioms (form-not t-eq-nil) (form-not e-eq-t) proof)))
    ;; T /= NIL, by modus ponens:
    (theoremp-proof-modus-ponens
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
     and all the functions involved are executable."))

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
                  (theoremp-proof-builtin-axioms (t-is-not-nil-proof))))))
