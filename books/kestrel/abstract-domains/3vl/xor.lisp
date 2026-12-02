; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "3VL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/abstract-domains/4vl/xor-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "kestrel/abstract-domains/4vl/xor" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc xor
  :parents (3vl)
  :short "Exclusive disjunction of @(see 3vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::xor) on the @(tsee fix)ed arguments:
     @(':unknown') if some argument is @(':unknown'),
     and the boolean exclusive disjunction otherwise.")
   (xdoc::p
    "@('xor') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-xor$inline).
     With no arguments, it returns @('nil');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-xor$inline
  ((x p)
   (y p))
  :returns (exclusive-disjunction p
                        :hints (("Goal" :in-theory (enable fix p))))
  :parents (xor)
  :short "Exclusive disjunction of two @(see 3vl) values."
  (4vl::xor (fix x) (fix y)))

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

(defrule booleanp-of-xor
  (equal (booleanp (xor x y))
         (acl2::and (booleanp x)
                    (booleanp y)))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule associativity-of-xor
  (equal (xor (xor x y) z)
         (xor x y z))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule commutativity-of-xor
  (equal (xor y x)
         (xor x y))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule commutativity-2-of-xor
  (equal (xor y x z)
         (xor x y z))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-nil
  (equal (xor nil y)
         (fix y))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-arg1-and-nil
  (equal (xor x nil)
         (fix x))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-t
  (equal (xor t y)
         (not y))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-arg1-and-t
  (equal (xor x t)
         (not x))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-unknown
  (equal (xor :unknown y)
         :unknown)
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-arg1-and-unknown
  (equal (xor x :unknown)
         :unknown)
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-not
  (equal (xor (not x) y)
         (not (xor x y)))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule xor-of-arg1-and-not
  (equal (xor x (not y))
         (not (xor x y)))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled xor-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (xor x y)
                        (acl2::xor x y)))
  :enable (xor
           to-4vl
           fix
           p
           acl2::xor)
  :disable (from-4vl))

(defrule xor-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (xor x y)
                        (acl2::xor x y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by xor-when-booleanp)

(defrule may-of-xor
  (equal (may (xor x y))
         (acl2::or (acl2::and (may x) (acl2::not (must y)))
                   (acl2::and (may y) (acl2::not (must x)))))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-of-xor
  (equal (must (xor x y))
         (acl2::or (acl2::and (must x) (acl2::not (may y)))
                   (acl2::and (must y) (acl2::not (may x)))))
  :enable (xor
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-xor-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::xor x y)
                        (xor (double-rewrite x)
                             (double-rewrite y))))
  :enable xor)

(theory-invariant (incompatible! (:definition binary-xor$inline)
                                 (:rewrite 4vl-xor-when-p)))

(add-to-ruleset to-4vl '((:definition binary-xor$inline)))

(add-to-ruleset from-4vl '(4vl-xor-when-p))
