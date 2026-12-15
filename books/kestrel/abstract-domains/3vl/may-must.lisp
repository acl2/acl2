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

(include-book "kestrel/abstract-domains/4vl/may-must-defs" :dir :system)

(include-book "value-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "kestrel/abstract-domains/4vl/may-must" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define may ((x p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name may-type-prescription)
  :parents (3vl)
  :short "Whether a proposition with the given @(see 3vl) value may hold."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::may) on the @(tsee fix)ed argument.
     It holds of @('t') and @(':unknown'), but not of @('nil').")
   (xdoc::p
    "This is one of the two boolean projections of a @(see 3vl) value,
     the other being @(tsee must).
     The two are dual under @(tsee not)."))
  (4vl::may (fix x))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule may-when-equiv-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (may x0)
                        (may x1)))
  :rule-classes :congruence
  :enable may)

(defrule may-when-iff-congruence
  (acl2::implies (acl2::iff x0 x1)
                 (equal (may x0)
                        (may x1)))
  :rule-classes :congruence
  :enable (may
           fix
           p))

(defruled may-when-booleanp
  (acl2::implies (booleanp x)
                 (equal (may x)
                        x))
  :enable (may
           fix
           p))

(defrule may-when-booleanp-cheap
  (acl2::implies (booleanp x)
                 (equal (may x)
                        x))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by may-when-booleanp)

(defruled may-when-not-booleanp
  (acl2::implies (acl2::not (booleanp x))
                 (may x))
  :enable (may
           fix
           p))

(defrule may-when-not-booleanp-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (may x))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by may-when-not-booleanp)

(defruled fix-when-not-may
  (acl2::implies (acl2::not (may x))
                 (equal (fix x)
                        nil))
  :enable (may
           fix
           p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define must ((x p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name must-type-prescription)
  :parents (3vl)
  :short "Whether a proposition with the given @(see 3vl) value must hold."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::must) on the @(tsee fix)ed argument.
     It holds of @('t') only.")
   (xdoc::p
    "This is one of the two boolean projections of a @(see 3vl) value,
     the other being @(tsee may).
     The two are dual under @(tsee not)."))
  (4vl::must (fix x))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule must-when-equiv-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (must x0)
                        (must x1)))
  :rule-classes :congruence
  :enable must)

(defruled must-when-booleanp
  (acl2::implies (booleanp x)
                 (equal (must x)
                        x))
  :enable (must
           fix
           p))

(defrule must-when-booleanp-cheap
  (acl2::implies (booleanp x)
                 (equal (must x)
                        x))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by must-when-booleanp)

(defruled must-when-not-booleanp
  (acl2::implies (acl2::not (booleanp x))
                 (acl2::not (must x)))
  :enable (must
           fix
           p))

(defrule must-when-not-booleanp-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (acl2::not (must x)))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by must-when-not-booleanp)

(defruled fix-when-must
  (acl2::implies (must x)
                 (equal (fix x)
                        t))
  :enable (must
           fix
           p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled may-when-must
  (acl2::implies (must x)
                 (may x))
  :enable (may
           must
           fix
           p))

(defrule may-when-must-forward-chaining
  (acl2::implies (must x)
                 (may x))
  :rule-classes :forward-chaining
  :by may-when-must)

(defruled fix-when-may-and-not-must
  (acl2::implies (acl2::and (may x)
                            (acl2::not (must x)))
                 (equal (fix x)
                        :unknown))
  :enable (may
           must
           fix
           p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defruled 4vl-may-when-p
  (acl2::implies (p x)
                 (equal (4vl::may x)
                        (may (double-rewrite x))))
  :enable may)

(defruled 4vl-must-when-p
  (acl2::implies (p x)
                 (equal (4vl::must x)
                        (must (double-rewrite x))))
  :enable must)

(theory-invariant (incompatible! (:definition may$inline)
                                 (:rewrite 4vl-may-when-p)))

(theory-invariant (incompatible! (:definition must$inline)
                                 (:rewrite 4vl-must-when-p)))

(add-to-ruleset to-4vl '((:definition may$inline)
                         (:definition must$inline)))

(add-to-ruleset from-4vl '(4vl-may-when-p
                           4vl-must-when-p))
