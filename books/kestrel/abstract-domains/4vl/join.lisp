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
(include-book "truth-order-defs")
(include-book "refines-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "truth-order"))
(local (include-book "refines"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc join
  :parents (4vl)
  :short "The join of @(see 4vl) values under @(tsee refines)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the most specific value that every argument refines:
     a proposition may hold if some argument says it may,
     and must hold if every argument says it must.
     In terms of evidence,
     the join keeps the evidence that the arguments share.
     For instance, @('(join t nil)') is @(':unknown').")
   (xdoc::p
    "@('join') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-join$inline).
     With no arguments, it returns @(':contradiction');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-join$inline
  ((x p)
   (y p))
  :returns (join p)
  :parents (join)
  :short "The join of two @(see 4vl) values under @(tsee refines)."
  (mbe :logic (4vl (acl2::or (may x) (may y))
                   (acl2::and (must x) (must y)))
       :exec (cond ((eq x y) x)
                   ((eq x :contradiction) y)
                   ((eq y :contradiction) x)
                   (t :unknown)))
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           p))))

(defmacro join (&rest args)
  (if (endp args)
      :contradiction
    (if (rest args)
        (xxxjoin 'binary-join$inline args)
      (list 'fix (first args)))))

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

(defrule may-of-join
  (equal (may (join x y))
         (acl2::or (may x) (may y)))
  :enable join)

(defrule must-of-join
  (equal (must (join x y))
         (acl2::and (must x) (must y)))
  :enable join)

(defrule associativity-of-join
  (equal (join (join x y) z)
         (join x y z))
  :enable extensionality)

(defrule commutativity-of-join
  (equal (join y x)
         (join x y))
  :enable extensionality)

(defrule commutativity-2-of-join
  (equal (join y x z)
         (join x y z))
  :enable extensionality)

(defrule idempotence-of-join
  (equal (join x x)
         (fix x))
  :enable extensionality)

(defrule join-contraction
  (equal (join x x y)
         (join x y))
  :enable extensionality)

(defrule join-of-unknown
  (equal (join :unknown y)
         :unknown)
  :enable extensionality)

(defrule join-of-arg1-and-unknown
  (equal (join x :unknown)
         :unknown)
  :enable extensionality)

(defrule join-of-contradiction
  (equal (join :contradiction y)
         (fix y))
  :enable extensionality)

(defrule join-of-arg1-and-contradiction
  (equal (join x :contradiction)
         (fix x))
  :enable extensionality)

(defrule not-of-join
  (equal (not (join x y))
         (join (not x) (not y)))
  :enable extensionality)

(defrule refines-of-join
  (equal (refines (join x y) z)
         (acl2::and (refines x z)
                    (refines y z)))
  :enable refines)

(defrule refines-of-arg1-and-join-when-refines-of-left
  (acl2::implies (refines z x)
                 (refines z (join x y)))
  :enable refines)

(defrule refines-of-arg1-and-join-when-refines-of-right
  (acl2::implies (refines z y)
                 (refines z (join x y)))
  :enable refines)

(defruled monotonicity-of-join-left
  (acl2::implies (refines x0 x1)
                 (refines (join x0 y)
                          (join x1 y)))
  :enable refines)

(defruled monotonicity-of-join-right
  (acl2::implies (refines y0 y1)
                 (refines (join x y0)
                          (join x y1)))
  :enable refines)

(defrule monotonicity-of-join
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (join x0 y0)
                          (join x1 y1)))
  :enable refines)

(defrule truth-monotonicity-of-join
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (join x0 y0)
                          (join x1 y1)))
  :enable truth<=)
