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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc xor
  :parents (4vl)
  :short "Exclusive disjunction of @(see 4vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is evidence that @('(xor x y)') is true
     when there is evidence that one argument is true
     and the other is false,
     and evidence that it is false
     when there is evidence that both are true or that both are false.
     So if either argument is @(':unknown'), so is the result:
     without evidence about one argument,
     there is no evidence either way about the result.")
   (xdoc::p
    "Belnap-Dunn logic has no standard exclusive disjunction.
     The two usual boolean definitions,
     @('(or (and x (not y)) (and (not x) y))')
     and @('(and (or x y) (not (and x y)))'),
     disagree with each other
     when one argument is @(':unknown') and the other @(':contradiction'),
     and @('xor') agrees with neither there.")
   (xdoc::p
    "@('xor') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-xor$inline).
     With no arguments, it returns @('nil');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-xor$inline
  ((x p)
   (y p))
  :returns (exclusive-disjunction p)
  :parents (xor)
  :short "Exclusive disjunction of two @(see 4vl) values."
  (mbe :logic (4vl (acl2::and (acl2::or (may x) (may y))
                              (acl2::not (acl2::and (must x) (must y))))
                   (acl2::or (acl2::and (must x) (acl2::not (may y)))
                             (acl2::and (must y) (acl2::not (may x)))))
       :exec (cond ((eq x nil) y)
                   ((eq y nil) x)
                   ((eq x t) (not y))
                   ((eq y t) (not x))
                   ((acl2::or (eq x :unknown)
                              (eq y :unknown))
                    :unknown)
                   (t :contradiction)))
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           not
                                           p))))

(defmacro xor (&rest args)
  (if (endp args)
      nil
    (if (rest args)
        (xxxjoin 'binary-xor$inline args)
      (list 'fix (first args)))))

(add-macro-fn xor binary-xor$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule xor-type-prescription
  (p (xor x y))
  :rule-classes ((:type-prescription :typed-term (xor x y))))

(defrule xor-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (xor x0 y)
                        (xor x1 y)))
  :rule-classes :congruence
  :enable xor)

(defrule xor-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (xor x y0)
                        (xor x y1)))
  :rule-classes :congruence
  :enable xor)

(defrule may-of-xor
  (equal (may (xor x y))
         (acl2::and (acl2::or (may x) (may y))
                    (acl2::not (acl2::and (must x) (must y)))))
  :enable xor)

(defrule must-of-xor
  (equal (must (xor x y))
         (acl2::or (acl2::and (must x) (acl2::not (may y)))
                   (acl2::and (must y) (acl2::not (may x)))))
  :enable xor)

(defrule associativity-of-xor
  (equal (xor (xor x y) z)
         (xor x y z))
  :enable extensionality)

(defrule commutativity-of-xor
  (equal (xor y x)
         (xor x y))
  :enable extensionality)

(defrule commutativity-2-of-xor
  (equal (xor y x z)
         (xor x y z))
  :enable extensionality)

(defrule xor-of-nil
  (equal (xor nil y)
         (fix y))
  :enable extensionality)

(defrule xor-of-arg1-and-nil
  (equal (xor x nil)
         (fix x))
  :enable extensionality)

(defrule xor-of-t
  (equal (xor t y)
         (not y))
  :enable extensionality)

(defrule xor-of-arg1-and-t
  (equal (xor x t)
         (not x))
  :enable extensionality)

(defrule xor-of-unknown
  (equal (xor :unknown y)
         :unknown)
  :enable extensionality)

(defrule xor-of-arg1-and-unknown
  (equal (xor x :unknown)
         :unknown)
  :enable extensionality)

(defrule xor-of-not
  (equal (xor (not x) y)
         (not (xor x y)))
  :enable extensionality)

(defrule xor-of-arg1-and-not
  (equal (xor x (not y))
         (not (xor x y)))
  :enable extensionality)

(defruled xor-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (xor x y)
                        (acl2::xor (double-rewrite x) y)))
  :enable (xor
           acl2::xor))

(defrule xor-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (xor x y)
                        (acl2::xor (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by xor-when-booleanp)
