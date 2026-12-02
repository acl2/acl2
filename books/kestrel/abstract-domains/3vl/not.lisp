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

(include-book "kestrel/abstract-domains/4vl/not-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "kestrel/abstract-domains/4vl/not" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define not ((x p))
  :returns (negation p
                     :hints (("Goal" :in-theory (enable fix p))))
  :parents (3vl)
  :short "Negation of @(see 3vl) values."
  :long
  (xdoc::topstring-p
   "This is @(tsee 4vl::not) on the @(tsee fix)ed argument:
    it swaps @('nil') and @('t') and leaves @(':unknown') unchanged.")
  (4vl::not (fix x))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule not-type-prescription
  (p (not x))
  :rule-classes ((:type-prescription :typed-term (not x))))

(defrule not-when-equiv-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (not x0)
                        (not x1)))
  :rule-classes :congruence
  :enable not)

(defrule booleanp-of-not
  (equal (booleanp (not x))
         (booleanp x))
  :enable (not
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule not-involution
  (equal (not (not x))
         (fix x))
  :enable (not
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled not-when-booleanp
  (acl2::implies (booleanp x)
                 (equal (not x)
                        (acl2::not (double-rewrite x))))
  :enable (not
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule not-when-booleanp-cheap
  (acl2::implies (booleanp x)
                 (equal (not x)
                        (acl2::not (double-rewrite x))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by not-when-booleanp)

(defrule may-of-not
  (equal (may (not x))
         (acl2::not (must x)))
  :enable (not
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-of-not
  (equal (must (not x))
         (acl2::not (may x)))
  :enable (not
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-not-when-p
  (acl2::implies (p x)
                 (equal (4vl::not x)
                        (not (double-rewrite x))))
  :enable not)

(theory-invariant (incompatible! (:definition not$inline)
                                 (:rewrite 4vl-not-when-p)))

(add-to-ruleset to-4vl '((:definition not$inline)))

(add-to-ruleset from-4vl '(4vl-not-when-p))
