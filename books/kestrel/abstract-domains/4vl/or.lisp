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
(include-book "and-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc or
  :parents (4vl)
  :short "Disjunction of @(see 4vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is evidence that a disjunction is true
     when there is evidence that some disjunct is true,
     and evidence that it is false
     when there is evidence that every disjunct is false.
     So @('t') absorbs disjunction,
     even when another disjunct is @(':contradiction').")
   (xdoc::p
    "@('or') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-or$inline).
     With no arguments, it returns @('nil');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-or$inline
  ((x p)
   (y p))
  :returns (disjunction p)
  :parents (or)
  :short "Disjunction of two @(see 4vl) values."
  (mbe :logic (4vl (acl2::or (may x) (may y))
                   (acl2::or (must x) (must y)))
       :exec (cond ((eq x nil) y)
                   ((eq y nil) x)
                   ((eq x y) x)
                   (t t)))
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           p))))

(defmacro or (&rest args)
  (if (endp args)
      nil
    (if (rest args)
        (xxxjoin 'binary-or$inline args)
      (list 'fix (first args)))))

(add-macro-fn or binary-or$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule or-type-prescription
  (p (or x y))
  :rule-classes ((:type-prescription :typed-term (or x y))))

(defrule or-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (or x0 y)
                        (or x1 y)))
  :rule-classes :congruence
  :enable or)

(defrule or-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (or x y0)
                        (or x y1)))
  :rule-classes :congruence
  :enable or)

(defrule may-of-or
  (equal (may (or x y))
         (acl2::or (may x) (may y)))
  :enable or)

(defrule must-of-or
  (equal (must (or x y))
         (acl2::or (must x) (must y)))
  :enable or)

(defrule associativity-of-or
  (equal (or (or x y) z)
         (or x y z))
  :enable extensionality)

(defrule commutativity-of-or
  (equal (or y x)
         (or x y))
  :enable extensionality)

(defrule commutativity-2-of-or
  (equal (or y x z)
         (or x y z))
  :enable extensionality)

(defrule or-of-nil
  (equal (or nil y)
         (fix y))
  :enable extensionality)

(defrule or-of-arg1-and-nil
  (equal (or x nil)
         (fix x))
  :enable extensionality)

(defrule or-of-t
  (equal (or t y)
         t)
  :enable extensionality)

(defrule or-of-arg1-and-t
  (equal (or x t)
         t)
  :enable extensionality)

(defrule idempotence-of-or
  (equal (or x x)
         (fix x))
  :enable extensionality)

(defrule or-contraction
  (equal (or x x y)
         (or x y))
  :enable extensionality)

(defruled or-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (or x y)
                        (acl2::or (double-rewrite x) y)))
  :enable or)

(defrule or-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (or x y)
                        (acl2::or (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by or-when-booleanp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule not-of-and
  (equal (not (and x y))
         (or (not x) (not y)))
  :enable extensionality)

(defrule not-of-or
  (equal (not (or x y))
         (and (not x) (not y)))
  :enable extensionality)

(defrule absorption-of-and
  (equal (and x (or x y))
         (fix x))
  :enable extensionality)

(defrule absorption-of-or
  (equal (or x (and x y))
         (fix x))
  :enable extensionality)

(defruled distributivity-of-and-over-or
  (equal (and x (or y z))
         (or (and x y) (and x z)))
  :enable extensionality)

(defruled distributivity-of-or-over-and
  (equal (or x (and y z))
         (and (or x y) (or x z)))
  :enable extensionality)
