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

(include-book "kestrel/abstract-domains/4vl/join-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "truth-order-defs")
(include-book "refines-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "truth-order"))
(local (include-book "refines"))
(local (include-book "kestrel/abstract-domains/4vl/join" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/may-must" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/truth-order" :dir :system))
(local (include-book "kestrel/abstract-domains/4vl/refines" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc join
  :parents (3vl)
  :short "The join of @(see 3vl) values under @(tsee refines)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::join) on the @(tsee fix)ed arguments:
     the common value if all arguments agree,
     and @(':unknown') otherwise.")
   (xdoc::p
    "@('join') is a macro taking one or more arguments,
     which it nests to the right using @(tsee binary-join$inline).
     With one argument, it returns the @(tsee fix) of that argument.")))

(define binary-join$inline
  ((x p)
   (y p))
  :returns (join p
                 :hints (("Goal" :in-theory (enable fix p))))
  :parents (join)
  :short "The join of two @(see 3vl) values under @(tsee refines)."
  (4vl::join (fix x) (fix y)))

(defmacro join (x &rest rest)
  (if (endp rest)
      (list 'fix x)
    (xxxjoin 'binary-join$inline (cons x rest))))

(add-macro-fn join binary-join$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule join-type-prescription
  (p (join x y))
  :rule-classes ((:type-prescription :typed-term (join x y))))

(defrule join-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (join x0 y)
                        (join x1 y)))
  :rule-classes :congruence
  :enable join)

(defrule join-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (join x y0)
                        (join x y1)))
  :rule-classes :congruence
  :enable join)

(defrule associativity-of-join
  (equal (join (join x y) z)
         (join x y z))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule commutativity-of-join
  (equal (join y x)
         (join x y))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule commutativity-2-of-join
  (equal (join y x z)
         (join x y z))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule idempotence-of-join
  (equal (join x x)
         (fix x))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule join-contraction
  (equal (join x x y)
         (join x y))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defruled join-when-not-booleanp-of-arg1
  (acl2::implies (acl2::not (booleanp x))
                 (equal (join x y)
                        :unknown))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule join-when-not-booleanp-of-arg1-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (equal (join x y)
                        :unknown))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by join-when-not-booleanp-of-arg1)

(defruled join-when-not-booleanp-of-arg2
  (acl2::implies (acl2::not (booleanp y))
                 (equal (join x y)
                        :unknown))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule join-when-not-booleanp-of-arg2-cheap
  (acl2::implies (acl2::not (booleanp y))
                 (equal (join x y)
                        :unknown))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by join-when-not-booleanp-of-arg2)

(defruled monotonicity-of-join-left
  (acl2::implies (refines x0 x1)
                 (refines (join x0 y)
                          (join x1 y)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defruled monotonicity-of-join-right
  (acl2::implies (refines y0 y1)
                 (refines (join x y0)
                          (join x y1)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule monotonicity-of-join
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (join x0 y0)
                          (join x1 y1)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule join-under-iff
  (acl2::iff (join x y)
             (acl2::or (double-rewrite x)
                       (double-rewrite y)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule may-of-join
  (equal (may (join x y))
         (acl2::or (may x)
                   (may y)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule must-of-join
  (equal (must (join x y))
         (acl2::and (must x)
                    (must y)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

(defrule truth-monotonicity-of-join
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (join x0 y0)
                          (join x1 y1)))
  :enable (join
           to-4vl
           fix
           p
           booleanp)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-join-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::join x y)
                        (join (double-rewrite x)
                             (double-rewrite y))))
  :enable join)

(theory-invariant (incompatible! (:definition binary-join$inline)
                                 (:rewrite 4vl-join-when-p)))

(add-to-ruleset to-4vl '((:definition binary-join$inline)))

(add-to-ruleset from-4vl '(4vl-join-when-p))
