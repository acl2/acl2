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
(include-book "join-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "value"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "truth-order"))
(local (include-book "refines"))
(local (include-book "join"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc meet
  :parents (4vl)
  :short "The meet of @(see 4vl) values under @(tsee refines)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the least specific value that refines every argument:
     a proposition may hold if every argument says it may,
     and must hold if some argument says it must.
     In terms of evidence,
     the meet pools the evidence of the arguments.
     For instance, @('(meet t nil)') is @(':contradiction').")
   (xdoc::p
    "@('meet') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-meet$inline).
     With no arguments, it returns @(':unknown');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-meet$inline
  ((x p)
   (y p))
  :returns (meet p)
  :parents (meet)
  :short "The meet of two @(see 4vl) values under @(tsee refines)."
  (mbe :logic (4vl (acl2::and (may x) (may y))
                   (acl2::or (must x) (must y)))
       :exec (cond ((eq x y) x)
                   ((eq x :unknown) y)
                   ((eq y :unknown) x)
                   (t :contradiction)))
  :guard-hints (("Goal" :in-theory (enable may
                                           must
                                           4vl
                                           p))))

(defmacro meet (&rest args)
  (if (endp args)
      :unknown
    (if (rest args)
        (xxxjoin 'binary-meet$inline args)
      (list 'fix (first args)))))

(add-macro-fn meet binary-meet$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule meet-type-prescription
  (p (meet x y))
  :rule-classes ((:type-prescription :typed-term (meet x y))))

(defrule meet-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (meet x0 y)
                        (meet x1 y)))
  :rule-classes :congruence
  :enable meet)

(defrule meet-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (meet x y0)
                        (meet x y1)))
  :rule-classes :congruence
  :enable meet)

(defrule may-of-meet
  (equal (may (meet x y))
         (acl2::and (may x) (may y)))
  :enable meet)

(defrule must-of-meet
  (equal (must (meet x y))
         (acl2::or (must x) (must y)))
  :enable meet)

(defrule associativity-of-meet
  (equal (meet (meet x y) z)
         (meet x y z))
  :enable extensionality)

(defrule commutativity-of-meet
  (equal (meet y x)
         (meet x y))
  :enable extensionality)

(defrule commutativity-2-of-meet
  (equal (meet y x z)
         (meet x y z))
  :enable extensionality)

(defrule idempotence-of-meet
  (equal (meet x x)
         (fix x))
  :enable extensionality)

(defrule meet-contraction
  (equal (meet x x y)
         (meet x y))
  :enable extensionality)

(defrule meet-of-contradiction
  (equal (meet :contradiction y)
         :contradiction)
  :enable extensionality)

(defrule meet-of-arg1-and-contradiction
  (equal (meet x :contradiction)
         :contradiction)
  :enable extensionality)

(defrule meet-of-unknown
  (equal (meet :unknown y)
         (fix y))
  :enable extensionality)

(defrule meet-of-arg1-and-unknown
  (equal (meet x :unknown)
         (fix x))
  :enable extensionality)

(defrule not-of-meet
  (equal (not (meet x y))
         (meet (not x) (not y)))
  :enable extensionality)

(defrule refines-of-arg1-and-meet
  (equal (refines z (meet x y))
         (acl2::and (refines z x)
                    (refines z y)))
  :enable refines)

(defrule refines-of-meet-when-refines-of-left
  (acl2::implies (refines x z)
                 (refines (meet x y) z))
  :enable refines)

(defrule refines-of-meet-when-refines-of-right
  (acl2::implies (refines y z)
                 (refines (meet x y) z))
  :enable refines)

(defruled monotonicity-of-meet-left
  (acl2::implies (refines x0 x1)
                 (refines (meet x0 y)
                          (meet x1 y)))
  :enable refines)

(defruled monotonicity-of-meet-right
  (acl2::implies (refines y0 y1)
                 (refines (meet x y0)
                          (meet x y1)))
  :enable refines)

(defrule monotonicity-of-meet
  (acl2::implies (acl2::and (refines x0 x1)
                            (refines y0 y1))
                 (refines (meet x0 y0)
                          (meet x1 y1)))
  :enable refines)

(defrule truth-monotonicity-of-meet
  (acl2::implies (acl2::and (truth<= x0 x1)
                            (truth<= y0 y1))
                 (truth<= (meet x0 y0)
                          (meet x1 y1)))
  :enable truth<=)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The lattice laws relating join and meet.

(defrule absorption-of-join
  (equal (join x (meet x y))
         (fix x))
  :enable extensionality)

(defrule absorption-of-meet
  (equal (meet x (join x y))
         (fix x))
  :enable extensionality)

(defruled distributivity-of-join-over-meet
  (equal (join x (meet y z))
         (meet (join x y) (join x z)))
  :enable extensionality)

(defruled distributivity-of-meet-over-join
  (equal (meet x (join y z))
         (join (meet x y) (meet x z)))
  :enable extensionality)
