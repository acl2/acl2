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

(defxdoc and
  :parents (4vl)
  :short "Conjunction of @(see 4vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is evidence that a conjunction is true
     when there is evidence that every conjunct is true,
     and evidence that it is false
     when there is evidence that some conjunct is false.
     So @('nil') absorbs conjunction,
     even when another conjunct is @(':contradiction').")
   (xdoc::p
    "@('and') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-and$inline).
     With no arguments, it returns @('t');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-and$inline
  ((x p)
   (y p))
  :returns (conjunction p)
  :parents (and)
  :short "Conjunction of two @(see 4vl) values."
  (mbe :logic (4vl (acl2::and (may x) (may y))
                   (acl2::and (must x) (must y)))
       :exec (cond ((eq x t) y)
                   ((eq y t) x)
                   ((eq x y) x)
                   (t nil)))
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           p))))

(defmacro and (&rest args)
  (if (endp args)
      t
    (if (rest args)
        (xxxjoin 'binary-and$inline args)
      (list 'fix (first args)))))

(add-macro-fn and binary-and$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule and-type-prescription
  (p (and x y))
  :rule-classes ((:type-prescription :typed-term (and x y))))

(defrule and-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (and x0 y)
                        (and x1 y)))
  :rule-classes :congruence
  :enable and)

(defrule and-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (and x y0)
                        (and x y1)))
  :rule-classes :congruence
  :enable and)

(defrule may-of-and
  (equal (may (and x y))
         (acl2::and (may x) (may y)))
  :enable and)

(defrule must-of-and
  (equal (must (and x y))
         (acl2::and (must x) (must y)))
  :enable and)

(defrule associativity-of-and
  (equal (and (and x y) z)
         (and x y z))
  :enable extensionality)

(defrule commutativity-of-and
  (equal (and y x)
         (and x y))
  :enable extensionality)

(defrule commutativity-2-of-and
  (equal (and y x z)
         (and x y z))
  :enable extensionality)

(defrule and-of-nil
  (equal (and nil y)
         nil)
  :enable and)

(defrule and-of-arg1-and-nil
  (equal (and x nil)
         nil)
  :enable and)

(defrule and-of-t
  (equal (and t y)
         (fix y))
  :enable extensionality)

(defrule and-of-arg1-and-t
  (equal (and x t)
         (fix x))
  :enable extensionality)

(defrule idempotence-of-and
  (equal (and x x)
         (fix x))
  :enable extensionality)

(defrule and-contraction
  (equal (and x x y)
         (and x y))
  :enable extensionality)

(defruled and-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (and x y)
                        (acl2::and (double-rewrite x) y)))
  :enable and)

(defrule and-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (and x y)
                        (acl2::and (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by and-when-booleanp)
