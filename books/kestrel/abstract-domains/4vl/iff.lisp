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
(include-book "xor-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "xor"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc iff
  :parents (4vl)
  :short "Equivalence of @(see 4vl) values as propositions."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the negation of @(tsee xor).
     There is evidence that @('(iff x y)') is true
     when there is evidence that both arguments are true
     or that both are false,
     and evidence that it is false
     when there is evidence that one argument is true
     and the other is false.
     So if either argument is @(':unknown'), so is the result.")
   (xdoc::p
    "Unlike in @(see acl2::3vl),
     @('(iff x y)') is not
     @('(and (implies x y) (implies y x))'):
     the two differ when one argument is @(':unknown')
     and the other @(':contradiction').")
   (xdoc::p
    "@('iff') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-iff$inline).
     With no arguments, it returns @('t');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-iff$inline
  ((x p)
   (y p))
  :returns (biconditional p)
  :parents (iff)
  :short "Equivalence of two @(see 4vl) values as propositions."
  (mbe :logic (4vl (acl2::and (acl2::or (acl2::not (must x)) (may y))
                              (acl2::or (acl2::not (must y)) (may x)))
                   (acl2::or (acl2::and (acl2::not (may x))
                                        (acl2::not (may y)))
                             (acl2::and (must x) (must y))))
       :exec (cond ((eq x t) y)
                   ((eq y t) x)
                   ((eq x nil) (not y))
                   ((eq y nil) (not x))
                   ((acl2::or (eq x :unknown)
                              (eq y :unknown))
                    :unknown)
                   (t :contradiction)))
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           not
                                           p))))

(defmacro iff (&rest args)
  (if (endp args)
      t
    (if (rest args)
        (xxxjoin 'binary-iff$inline args)
      (list 'fix (first args)))))

(add-macro-fn iff binary-iff$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule iff-type-prescription
  (p (iff x y))
  :rule-classes ((:type-prescription :typed-term (iff x y))))

(defrule iff-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (iff x0 y)
                        (iff x1 y)))
  :rule-classes :congruence
  :enable iff)

(defrule iff-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (iff x y0)
                        (iff x y1)))
  :rule-classes :congruence
  :enable iff)

(defrule may-of-iff
  (equal (may (iff x y))
         (acl2::and (acl2::or (acl2::not (must x)) (may y))
                    (acl2::or (acl2::not (must y)) (may x))))
  :enable iff)

(defrule must-of-iff
  (equal (must (iff x y))
         (acl2::or (acl2::and (acl2::not (may x))
                              (acl2::not (may y)))
                   (acl2::and (must x) (must y))))
  :enable iff)

(defrule associativity-of-iff
  (equal (iff (iff x y) z)
         (iff x y z))
  :enable extensionality)

(defrule commutativity-of-iff
  (equal (iff y x)
         (iff x y))
  :enable extensionality)

(defrule commutativity-2-of-iff
  (equal (iff y x z)
         (iff x y z))
  :enable extensionality)

(defrule iff-of-nil
  (equal (iff nil y)
         (not y))
  :enable extensionality)

(defrule iff-of-arg1-and-nil
  (equal (iff x nil)
         (not x))
  :enable extensionality)

(defrule iff-of-t
  (equal (iff t y)
         (fix y))
  :enable extensionality)

(defrule iff-of-arg1-and-t
  (equal (iff x t)
         (fix x))
  :enable extensionality)

(defrule iff-of-unknown
  (equal (iff :unknown y)
         :unknown)
  :enable extensionality)

(defrule iff-of-arg1-and-unknown
  (equal (iff x :unknown)
         :unknown)
  :enable extensionality)

(defrule iff-of-not
  (equal (iff (not x) y)
         (not (iff x y)))
  :enable extensionality)

(defrule iff-of-arg1-and-not
  (equal (iff x (not y))
         (not (iff x y)))
  :enable extensionality)

(defruled iff-becomes-not-of-xor-definition
  (equal (iff x y)
         (not (xor x y)))
  :rule-classes :definition
  :enable extensionality)

(defruled iff-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (iff x y)
                        (acl2::iff (double-rewrite x)
                                   (double-rewrite y))))
  :enable iff)

(defrule iff-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (iff x y)
                        (acl2::iff (double-rewrite x)
                                   (double-rewrite y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by iff-when-booleanp)
