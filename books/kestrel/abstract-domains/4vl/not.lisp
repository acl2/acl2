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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define not ((x p))
  :returns (negation p)
  :parents (4vl)
  :short "Negation of @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "This swaps @('nil') and @('t'),
    and leaves @(':unknown') and @(':contradiction') unchanged:
    there is evidence that the negation is true
    exactly when there is evidence that the argument is false,
    and vice versa.")
  (mbe :logic (4vl (acl2::not (must x))
                   (acl2::not (may x)))
       :exec (if (booleanp x)
                 (acl2::not x)
               x))
  :inline t
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           p))))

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

(defrule may-of-not
  (equal (may (not x))
         (acl2::not (must x)))
  :enable not)

(defrule must-of-not
  (equal (must (not x))
         (acl2::not (may x)))
  :enable not)

(defrule booleanp-of-not
  (equal (booleanp (not x))
         (booleanp x))
  :enable (not
           may
           must
           4vl
           fix
           p))

(defrule not-involution
  (equal (not (not x))
         (fix x))
  :enable extensionality)

(defrule equal-of-not-and-not
  (equal (equal (not x) (not y))
         (equiv x y))
  :enable (extensionality
           equiv-extensionality))

(defruled not-when-booleanp
  (acl2::implies (booleanp x)
                 (equal (not x)
                        (acl2::not (double-rewrite x))))
  :enable not)

(defrule not-when-booleanp-cheap
  (acl2::implies (booleanp x)
                 (equal (not x)
                        (acl2::not (double-rewrite x))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by not-when-booleanp)
