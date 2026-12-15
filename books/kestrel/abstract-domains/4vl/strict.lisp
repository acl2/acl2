; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "value-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "xor-defs")
(include-book "implies-defs")
(include-book "iff-defs")
(include-book "refines-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))
(local (include-book "xor"))
(local (include-book "implies"))
(local (include-book "iff"))
(local (include-book "refines"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local
 (defruled equal-of-contradiction-becomes-may-and-must
   (equal (equal x :contradiction)
          (acl2::and (acl2::not (may x))
                     (must x)))
   :enable (may
            must
            fix
            p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc strict-operators
  :parents (4vl)
  :short "Variants of the logical operators
          in which @(':contradiction') is absorbing."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each of @('strict-and'), @('strict-or'), @('strict-xor'),
     @(tsee strict-implies), and @('strict-iff')
     returns @(':contradiction') if any argument is @(':contradiction'),
     and otherwise agrees with the corresponding operator.
     These are the operators of the set-based reading
     described in @(see 4vl):
     each returns exactly the set of results
     of its boolean counterpart
     applied to the possible values of its arguments.
     Each refines the corresponding operator,
     and is monotonic under @(tsee refines).")
   (xdoc::p
    "``Strict'' is meant in the sense of denotational semantics:
     these operators preserve the least element of the refinement order.
     It does not refer to evaluation.
     In particular, these are not eager counterparts of
     the lazy @(tsee and$) and @(tsee or$);
     the plain @(tsee and) and @(tsee or) already evaluate every argument.")
   (xdoc::p
    "Negation needs no strict variant,
     since @(tsee not) already maps @(':contradiction') to itself.")
   (xdoc::p
    "@('strict-and'), @('strict-or'), @('strict-xor'), and @('strict-iff')
     are macros taking any number of arguments,
     nested to the right like their counterparts,
     with the same results for zero and one arguments.")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binary-strict-and$inline
  ((x p)
   (y p))
  :returns (conjunction p)
  :parents (strict-operators)
  :short "Conjunction of two @(see 4vl) values, absorbing @(':contradiction')."
  (let ((x (fix x))
        (y (fix y)))
    (if (acl2::or (eq x :contradiction)
                  (eq y :contradiction))
        :contradiction
      (and x y))))

(defmacro strict-and (&rest args)
  (if (endp args)
      t
    (if (rest args)
        (xxxjoin 'binary-strict-and$inline args)
      (list 'fix (first args)))))

(add-macro-fn strict-and binary-strict-and$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule strict-and-type-prescription
  (p (strict-and x y))
  :rule-classes ((:type-prescription :typed-term (strict-and x y))))

(defrule strict-and-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (strict-and x0 y)
                        (strict-and x1 y)))
  :rule-classes :congruence
  :enable strict-and)

(defrule strict-and-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (strict-and x y0)
                        (strict-and x y1)))
  :rule-classes :congruence
  :enable strict-and)

(defrule may-of-strict-and
  (equal (may (strict-and x y))
         (acl2::and (may x) (may y)))
  :enable (strict-and
           equal-of-contradiction-becomes-may-and-must))

(defrule must-of-strict-and
  (equal (must (strict-and x y))
         (acl2::or (acl2::and (must x) (acl2::not (may x)))
                   (acl2::and (must y) (acl2::not (may y)))
                   (acl2::and (must x) (must y))))
  :enable (strict-and
           equal-of-contradiction-becomes-may-and-must))

(defrule associativity-of-strict-and
  (equal (strict-and (strict-and x y) z)
         (strict-and x y z))
  :enable extensionality)

(defrule commutativity-of-strict-and
  (equal (strict-and y x)
         (strict-and x y))
  :enable extensionality)

(defrule commutativity-2-of-strict-and
  (equal (strict-and y x z)
         (strict-and x y z))
  :enable extensionality)

(defrule idempotence-of-strict-and
  (equal (strict-and x x)
         (fix x))
  :enable extensionality)

(defrule strict-and-contraction
  (equal (strict-and x x y)
         (strict-and x y))
  :enable extensionality)

(defrule strict-and-of-t
  (equal (strict-and t y)
         (fix y))
  :enable extensionality)

(defrule strict-and-of-arg1-and-t
  (equal (strict-and x t)
         (fix x))
  :enable extensionality)

(defrule strict-and-of-contradiction
  (equal (strict-and :contradiction y)
         :contradiction)
  :enable strict-and)

(defrule strict-and-of-arg1-and-contradiction
  (equal (strict-and x :contradiction)
         :contradiction)
  :enable strict-and)

(defruled strict-and-when-not-contradiction
  (acl2::implies (acl2::and (acl2::not (equal x :contradiction))
                            (acl2::not (equal y :contradiction)))
                 (equal (strict-and x y)
                        (and x y)))
  :enable strict-and)

(defruled strict-and-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-and x y)
                        (acl2::and (double-rewrite x) y)))
  :enable (strict-and-when-not-contradiction
           and-when-booleanp))

(defrule strict-and-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-and x y)
                        (acl2::and (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by strict-and-when-booleanp)

(defrule monotonicity-of-strict-and
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (strict-and x0 y0) (strict-and x1 y1)))
  :enable refines)

(defrule refines-of-strict-and-and-and
  (refines (strict-and x y) (and x y))
  :enable refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binary-strict-or$inline
  ((x p)
   (y p))
  :returns (disjunction p)
  :parents (strict-operators)
  :short "Disjunction of two @(see 4vl) values, absorbing @(':contradiction')."
  (let ((x (fix x))
        (y (fix y)))
    (if (acl2::or (eq x :contradiction)
                  (eq y :contradiction))
        :contradiction
      (or x y))))

(defmacro strict-or (&rest args)
  (if (endp args)
      nil
    (if (rest args)
        (xxxjoin 'binary-strict-or$inline args)
      (list 'fix (first args)))))

(add-macro-fn strict-or binary-strict-or$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule strict-or-type-prescription
  (p (strict-or x y))
  :rule-classes ((:type-prescription :typed-term (strict-or x y))))

(defrule strict-or-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (strict-or x0 y)
                        (strict-or x1 y)))
  :rule-classes :congruence
  :enable strict-or)

(defrule strict-or-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (strict-or x y0)
                        (strict-or x y1)))
  :rule-classes :congruence
  :enable strict-or)

(defrule may-of-strict-or
  (equal (may (strict-or x y))
         (acl2::and (acl2::or (may x) (acl2::not (must x)))
                    (acl2::or (may y) (acl2::not (must y)))
                    (acl2::or (may x) (may y))))
  :enable (strict-or
           equal-of-contradiction-becomes-may-and-must))

(defrule must-of-strict-or
  (equal (must (strict-or x y))
         (acl2::or (must x) (must y)))
  :enable (strict-or
           equal-of-contradiction-becomes-may-and-must))

(defrule associativity-of-strict-or
  (equal (strict-or (strict-or x y) z)
         (strict-or x y z))
  :enable extensionality)

(defrule commutativity-of-strict-or
  (equal (strict-or y x)
         (strict-or x y))
  :enable extensionality)

(defrule commutativity-2-of-strict-or
  (equal (strict-or y x z)
         (strict-or x y z))
  :enable extensionality)

(defrule idempotence-of-strict-or
  (equal (strict-or x x)
         (fix x))
  :enable extensionality)

(defrule strict-or-contraction
  (equal (strict-or x x y)
         (strict-or x y))
  :enable extensionality)

(defrule strict-or-of-nil
  (equal (strict-or nil y)
         (fix y))
  :enable extensionality)

(defrule strict-or-of-arg1-and-nil
  (equal (strict-or x nil)
         (fix x))
  :enable extensionality)

(defrule strict-or-of-contradiction
  (equal (strict-or :contradiction y)
         :contradiction)
  :enable strict-or)

(defrule strict-or-of-arg1-and-contradiction
  (equal (strict-or x :contradiction)
         :contradiction)
  :enable strict-or)

(defruled strict-or-when-not-contradiction
  (acl2::implies (acl2::and (acl2::not (equal x :contradiction))
                            (acl2::not (equal y :contradiction)))
                 (equal (strict-or x y)
                        (or x y)))
  :enable strict-or)

(defruled strict-or-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-or x y)
                        (acl2::or (double-rewrite x) y)))
  :enable (strict-or-when-not-contradiction
           or-when-booleanp))

(defrule strict-or-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-or x y)
                        (acl2::or (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by strict-or-when-booleanp)

(defrule monotonicity-of-strict-or
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (strict-or x0 y0) (strict-or x1 y1)))
  :enable refines)

(defrule refines-of-strict-or-and-or
  (refines (strict-or x y) (or x y))
  :enable refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binary-strict-xor$inline
  ((x p)
   (y p))
  :returns (exclusive-disjunction p)
  :parents (strict-operators)
  :short "Exclusive disjunction of two @(see 4vl) values,
          absorbing @(':contradiction')."
  (let ((x (fix x))
        (y (fix y)))
    (if (acl2::or (eq x :contradiction)
                  (eq y :contradiction))
        :contradiction
      (xor x y))))

(defmacro strict-xor (&rest args)
  (if (endp args)
      nil
    (if (rest args)
        (xxxjoin 'binary-strict-xor$inline args)
      (list 'fix (first args)))))

(add-macro-fn strict-xor binary-strict-xor$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule strict-xor-type-prescription
  (p (strict-xor x y))
  :rule-classes ((:type-prescription :typed-term (strict-xor x y))))

(defrule strict-xor-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (strict-xor x0 y)
                        (strict-xor x1 y)))
  :rule-classes :congruence
  :enable strict-xor)

(defrule strict-xor-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (strict-xor x y0)
                        (strict-xor x y1)))
  :rule-classes :congruence
  :enable strict-xor)

(defrule may-of-strict-xor
  (equal (may (strict-xor x y))
         (acl2::and (acl2::or (may x) (acl2::not (must x)))
                    (acl2::or (may y) (acl2::not (must y)))
                    (may (xor x y))))
  :enable (strict-xor
           equal-of-contradiction-becomes-may-and-must))

(defrule must-of-strict-xor
  (equal (must (strict-xor x y))
         (acl2::or (acl2::and (must x) (acl2::not (may x)))
                   (acl2::and (must y) (acl2::not (may y)))
                   (must (xor x y))))
  :enable (strict-xor
           equal-of-contradiction-becomes-may-and-must))

(defrule associativity-of-strict-xor
  (equal (strict-xor (strict-xor x y) z)
         (strict-xor x y z))
  :enable extensionality)

(defrule commutativity-of-strict-xor
  (equal (strict-xor y x)
         (strict-xor x y))
  :enable extensionality)

(defrule commutativity-2-of-strict-xor
  (equal (strict-xor y x z)
         (strict-xor x y z))
  :enable extensionality)

(defrule strict-xor-of-nil
  (equal (strict-xor nil y)
         (fix y))
  :enable extensionality)

(defrule strict-xor-of-arg1-and-nil
  (equal (strict-xor x nil)
         (fix x))
  :enable extensionality)

(defrule strict-xor-of-contradiction
  (equal (strict-xor :contradiction y)
         :contradiction)
  :enable strict-xor)

(defrule strict-xor-of-arg1-and-contradiction
  (equal (strict-xor x :contradiction)
         :contradiction)
  :enable strict-xor)

(defruled strict-xor-when-not-contradiction
  (acl2::implies (acl2::and (acl2::not (equal x :contradiction))
                            (acl2::not (equal y :contradiction)))
                 (equal (strict-xor x y)
                        (xor x y)))
  :enable strict-xor)

(defruled strict-xor-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-xor x y)
                        (acl2::xor (double-rewrite x) y)))
  :enable (strict-xor-when-not-contradiction
           xor-when-booleanp))

(defrule strict-xor-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-xor x y)
                        (acl2::xor (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by strict-xor-when-booleanp)

(defrule monotonicity-of-strict-xor
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (strict-xor x0 y0) (strict-xor x1 y1)))
  :enable refines)

(defrule refines-of-strict-xor-and-xor
  (refines (strict-xor x y) (xor x y))
  :enable refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binary-strict-iff$inline
  ((x p)
   (y p))
  :returns (biconditional p)
  :parents (strict-operators)
  :short "Equivalence of two @(see 4vl) values as propositions,
          absorbing @(':contradiction')."
  (let ((x (fix x))
        (y (fix y)))
    (if (acl2::or (eq x :contradiction)
                  (eq y :contradiction))
        :contradiction
      (iff x y))))

(defmacro strict-iff (&rest args)
  (if (endp args)
      t
    (if (rest args)
        (xxxjoin 'binary-strict-iff$inline args)
      (list 'fix (first args)))))

(add-macro-fn strict-iff binary-strict-iff$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule strict-iff-type-prescription
  (p (strict-iff x y))
  :rule-classes ((:type-prescription :typed-term (strict-iff x y))))

(defrule strict-iff-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (strict-iff x0 y)
                        (strict-iff x1 y)))
  :rule-classes :congruence
  :enable strict-iff)

(defrule strict-iff-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (strict-iff x y0)
                        (strict-iff x y1)))
  :rule-classes :congruence
  :enable strict-iff)

(defrule may-of-strict-iff
  (equal (may (strict-iff x y))
         (acl2::and (acl2::or (may x) (acl2::not (must x)))
                    (acl2::or (may y) (acl2::not (must y)))
                    (may (iff x y))))
  :enable (strict-iff
           equal-of-contradiction-becomes-may-and-must))

(defrule must-of-strict-iff
  (equal (must (strict-iff x y))
         (acl2::or (acl2::and (must x) (acl2::not (may x)))
                   (acl2::and (must y) (acl2::not (may y)))
                   (must (iff x y))))
  :enable (strict-iff
           equal-of-contradiction-becomes-may-and-must))

(defrule associativity-of-strict-iff
  (equal (strict-iff (strict-iff x y) z)
         (strict-iff x y z))
  :enable extensionality)

(defrule commutativity-of-strict-iff
  (equal (strict-iff y x)
         (strict-iff x y))
  :enable extensionality)

(defrule commutativity-2-of-strict-iff
  (equal (strict-iff y x z)
         (strict-iff x y z))
  :enable extensionality)

(defrule strict-iff-of-t
  (equal (strict-iff t y)
         (fix y))
  :enable extensionality)

(defrule strict-iff-of-arg1-and-t
  (equal (strict-iff x t)
         (fix x))
  :enable extensionality)

(defrule strict-iff-of-contradiction
  (equal (strict-iff :contradiction y)
         :contradiction)
  :enable strict-iff)

(defrule strict-iff-of-arg1-and-contradiction
  (equal (strict-iff x :contradiction)
         :contradiction)
  :enable strict-iff)

(defruled strict-iff-when-not-contradiction
  (acl2::implies (acl2::and (acl2::not (equal x :contradiction))
                            (acl2::not (equal y :contradiction)))
                 (equal (strict-iff x y)
                        (iff x y)))
  :enable strict-iff)

(defruled strict-iff-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-iff x y)
                        (acl2::iff (double-rewrite x)
                                   (double-rewrite y))))
  :enable (strict-iff-when-not-contradiction
           iff-when-booleanp))

(defrule strict-iff-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-iff x y)
                        (acl2::iff (double-rewrite x)
                                   (double-rewrite y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by strict-iff-when-booleanp)

(defrule monotonicity-of-strict-iff
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (strict-iff x0 y0) (strict-iff x1 y1)))
  :enable refines)

(defrule refines-of-strict-iff-and-iff
  (refines (strict-iff x y) (iff x y))
  :enable refines)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define strict-implies
  ((x p)
   (y p))
  :returns (conditional p)
  :parents (strict-operators)
  :short "Implication of @(see 4vl) values, absorbing @(':contradiction')."
  (let ((x (fix x))
        (y (fix y)))
    (if (acl2::or (eq x :contradiction)
                  (eq y :contradiction))
        :contradiction
      (implies x y)))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule strict-implies-type-prescription
  (p (strict-implies x y))
  :rule-classes ((:type-prescription :typed-term (strict-implies x y))))

(defrule strict-implies-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (strict-implies x0 y)
                        (strict-implies x1 y)))
  :rule-classes :congruence
  :enable strict-implies)

(defrule strict-implies-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (strict-implies x y0)
                        (strict-implies x y1)))
  :rule-classes :congruence
  :enable strict-implies)

(defrule may-of-strict-implies
  (equal (may (strict-implies x y))
         (acl2::and (acl2::or (may x) (acl2::not (must x)))
                    (acl2::or (may y) (acl2::not (must y)))
                    (may (implies x y))))
  :enable (strict-implies
           equal-of-contradiction-becomes-may-and-must))

(defrule must-of-strict-implies
  (equal (must (strict-implies x y))
         (must (implies x y)))
  :enable (strict-implies
           equal-of-contradiction-becomes-may-and-must))

(defrule strict-implies-of-t
  (equal (strict-implies t y)
         (fix y))
  :enable extensionality)

(defrule strict-implies-of-contradiction
  (equal (strict-implies :contradiction y)
         :contradiction)
  :enable strict-implies)

(defrule strict-implies-of-arg1-and-contradiction
  (equal (strict-implies x :contradiction)
         :contradiction)
  :enable strict-implies)

(defruled strict-implies-when-not-contradiction
  (acl2::implies (acl2::and (acl2::not (equal x :contradiction))
                            (acl2::not (equal y :contradiction)))
                 (equal (strict-implies x y)
                        (implies x y)))
  :enable strict-implies)

(defruled strict-implies-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-implies x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :enable strict-implies-when-not-contradiction)

(defrule strict-implies-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (strict-implies x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by strict-implies-when-booleanp)

(defrule monotonicity-of-strict-implies
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (strict-implies x0 y0) (strict-implies x1 y1)))
  :enable refines)

(defrule refines-of-strict-implies-and-implies
  (refines (strict-implies x y) (implies x y))
  :enable refines)

(defrule strict-implies-becomes-strict-or-definition
  (equal (strict-implies x y)
         (strict-or (not x) y))
  :rule-classes :definition
  :enable extensionality)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule not-of-strict-and
  (equal (not (strict-and x y))
         (strict-or (not x) (not y)))
  :enable extensionality)

(defrule not-of-strict-or
  (equal (not (strict-or x y))
         (strict-and (not x) (not y)))
  :enable extensionality)

(defrule strict-xor-of-not
  (equal (strict-xor (not x) y)
         (not (strict-xor x y)))
  :enable extensionality)

(defrule strict-xor-of-arg1-and-not
  (equal (strict-xor x (not y))
         (not (strict-xor x y)))
  :enable extensionality)

(defrule strict-iff-of-not
  (equal (strict-iff (not x) y)
         (not (strict-iff x y)))
  :enable extensionality)

(defrule strict-iff-of-arg1-and-not
  (equal (strict-iff x (not y))
         (not (strict-iff x y)))
  :enable extensionality)

(defruled strict-iff-becomes-not-of-strict-xor-definition
  (equal (strict-iff x y)
         (not (strict-xor x y)))
  :enable extensionality)
