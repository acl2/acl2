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
(include-book "or-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "or"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define implies
  ((x p)
   (y p))
  :returns (conditional p)
  :parents (4vl)
  :short "Implication of @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "This is @('(or (not x) y)').
    There is evidence that the implication is true
    when there is evidence that @('x') is false or that @('y') is true,
    and evidence that it is false
    when there is evidence that @('x') is true and that @('y') is false.")
  (mbe :logic (4vl (acl2::or (acl2::not (must x)) (may y))
                   (acl2::or (acl2::not (may x)) (must y)))
       :exec (cond ((eq x nil) t)
                   ((eq x t) y)
                   ((eq y nil) x)
                   ((eq y t) t)
                   ((eq x y) x)
                   (t t)))
  :inline t
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           p))))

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

(defrule may-of-implies
  (equal (may (implies x y))
         (acl2::or (acl2::not (must x)) (may y)))
  :enable implies)

(defrule must-of-implies
  (equal (must (implies x y))
         (acl2::or (acl2::not (may x)) (must y)))
  :enable implies)

(defrule implies-of-nil
  (equal (implies nil y)
         t)
  :enable extensionality)

(defrule implies-of-arg1-and-nil
  (equal (implies x nil)
         (not x))
  :enable extensionality)

(defrule implies-of-t
  (equal (implies t y)
         (fix y))
  :enable extensionality)

(defrule implies-of-arg1-and-t
  (equal (implies x t)
         t)
  :enable extensionality)

(defruled implies-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (implies x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :enable implies)

(defrule implies-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (implies x y)
                        (acl2::implies (double-rewrite x)
                                       (double-rewrite y))))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by implies-when-booleanp)

(defrule implies-becomes-or-definition
  (equal (implies x y)
         (or (not x) y))
  :rule-classes :definition
  :enable extensionality)
