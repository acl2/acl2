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

(include-book "kestrel/abstract-domains/4vl/iff-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "xor-defs")
(include-book "implies-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))
(local (include-book "xor"))
(local (include-book "implies"))
(local (include-book "kestrel/abstract-domains/4vl/iff" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/not" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/and" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/or" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/xor" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/implies" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc iff
  :parents (3vl)
  :short "Equivalence of @(see 3vl) values as propositions."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::iff) on the @(tsee fix)ed arguments:
     @(':unknown') if some argument is @(':unknown'),
     and the boolean equivalence otherwise.
     Unlike in @(see acl2::4vl),
     @('(iff x y)') is @('(and (implies x y) (implies y x))'),
     and this library rewrites it that way.")
   (xdoc::p
    "@('iff') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-iff$inline).
     With no arguments, it returns @('t');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-iff$inline
  ((x p)
   (y p))
  :returns (biconditional p
                        :hints (("Goal" :in-theory (enable fix p))))
  :parents (iff)
  :short "Equivalence of two @(see 3vl) values as propositions."
  (4vl::iff (fix x) (fix y)))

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

(defrule booleanp-of-iff
  (equal (booleanp (iff x y))
         (acl2::and (booleanp x)
                    (booleanp y)))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule associativity-of-iff
  (equal (iff (iff x y) z)
         (iff x y z))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule commutativity-of-iff
  (equal (iff y x)
         (iff x y))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule commutativity-2-of-iff
  (equal (iff y x z)
         (iff x y z))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled iff-when-not-booleanp-of-arg1
  (acl2::implies (acl2::not (booleanp x))
                 (equal (iff x y)
                        :unknown))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule iff-when-not-booleanp-of-arg1-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (equal (iff x y)
                        :unknown))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by iff-when-not-booleanp-of-arg1)

(defruled iff-when-not-booleanp-of-arg2
  (acl2::implies (acl2::not (booleanp y))
                 (equal (iff x y)
                        :unknown))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule iff-when-not-booleanp-of-arg2-cheap
  (acl2::implies (acl2::not (booleanp y))
                 (equal (iff x y)
                        :unknown))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by iff-when-not-booleanp-of-arg2)

(defrule iff-of-nil
  (equal (iff nil y)
         (not y))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule iff-of-arg1-and-nil
  (equal (iff x nil)
         (not x))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule iff-of-t
  (equal (iff t y)
         (fix y))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule iff-of-arg1-and-t
  (equal (iff x t)
         (fix x))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled iff-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (iff x y)
                        (acl2::iff (double-rewrite x)
                                   (double-rewrite y))))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule iff-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (iff x y)
                        (acl2::iff (double-rewrite x)
                                   (double-rewrite y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by iff-when-booleanp)

(defrule may-of-iff
  (equal (may (iff x y))
         (acl2::or (acl2::and (may x) (may y))
                   (acl2::and (acl2::not (must x)) (acl2::not (must y)))))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-of-iff
  (equal (must (iff x y))
         (acl2::or (acl2::and (must x) (must y))
                   (acl2::and (acl2::not (may x)) (acl2::not (may y)))))
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled iff-becomes-not-of-xor-definition
  (equal (iff x y)
         (not (xor x y)))
  :rule-classes :definition
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-iff-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::iff x y)
                        (iff (double-rewrite x)
                             (double-rewrite y))))
  :enable iff)

(theory-invariant (incompatible! (:definition binary-iff$inline)
                                 (:rewrite 4vl-iff-when-p)))

(add-to-ruleset to-4vl '((:definition binary-iff$inline)))

(add-to-ruleset from-4vl '(4vl-iff-when-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule iff-becomes-implies-definition
  (equal (iff x y)
         (and (implies x y)
              (implies y x)))
  :rule-classes :definition
  :enable (iff
           to-4vl
           fix
           p)
  :disable (from-4vl))
