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

(include-book "kestrel/abstract-domains/4vl/implies-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "or-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "or"))
(local (include-book "kestrel/abstract-domains/4vl/implies" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/not" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/or" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define implies
  ((x p)
   (y p))
  :returns (conditional p
                        :hints (("Goal" :in-theory (enable fix p))))
  :parents (3vl)
  :short "Implication of @(see 3vl) values."
  :long
  (xdoc::topstring-p
   "This is @(tsee 4vl::implies) on the @(tsee fix)ed arguments,
    which is @('(or (not x) y)').")
  (4vl::implies (fix x) (fix y))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule implies-type-prescription
  (p (implies x y))
  :rule-classes ((:type-prescription :typed-term (implies x y))))

(defrule implies-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (implies x0 y)
                        (implies x1 y)))
  :rule-classes :congruence
  :enable implies)

(defrule implies-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (implies x y0)
                        (implies x y1)))
  :rule-classes :congruence
  :enable implies)

(defrule booleanp-of-implies
  (equal (booleanp (implies x y))
         (acl2::or (acl2::not (double-rewrite x))
                   (equal y t)
                   (acl2::and (equal x t)
                              (acl2::not (double-rewrite y)))))
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule implies-of-nil
  (equal (implies nil y)
         t)
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule implies-of-arg1-and-nil
  (equal (implies x nil)
         (not x))
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule implies-of-t
  (equal (implies t y)
         (fix y))
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule implies-of-arg1-and-t
  (equal (implies x t)
         t)
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled implies-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (implies x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule implies-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (implies x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by implies-when-booleanp)

(defrule may-of-implies
  (equal (may (implies x y))
         (acl2::implies (must x)
                        (may y)))
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-of-implies
  (equal (must (implies x y))
         (acl2::implies (may x)
                        (must y)))
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-implies-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::implies x y)
                        (implies (double-rewrite x)
                                 (double-rewrite y))))
  :enable implies)

(theory-invariant (incompatible! (:definition implies$inline)
                                 (:rewrite 4vl-implies-when-p)))

(add-to-ruleset to-4vl '((:definition implies$inline)))

(add-to-ruleset from-4vl '(4vl-implies-when-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule implies-becomes-or-definition
  (equal (implies x y)
         (or (not x) y))
  :rule-classes :definition
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))
