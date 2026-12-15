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

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define p (x)
  :parents (4vl)
  :short "Recognizer for @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "The values are @('nil'), @('t'), @(':unknown'), and @(':contradiction').")
  (acl2::or (eq x t)
            (eq x nil)
            (eq x :unknown)
            (eq x :contradiction)))

;;;;;;;;;;;;;;;;;;;;

(defrule p-type-prescription
  (booleanp (p x))
  :rule-classes ((:type-prescription :typed-term (p x)))
  :enable p)

(defrule p-compound-recognizer
  (if (p x)
      (symbolp x)
    (acl2::and (acl2::not (equal x t))
               (acl2::not (equal x nil))))
  :rule-classes :compound-recognizer
  :enable p)

(defruled p-when-booleanp
  (acl2::implies (booleanp x)
                 (p x))
  :enable p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define fix ((x p))
  :returns (x$ p)
  :parents (4vl)
  :short "Fixing function for @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "If the argument is not a @(see p), we default to @(':unknown').")
  (mbe :logic (if (p x)
                  x
                :unknown)
       :exec x)
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule fix-type-prescription
  (p (fix x))
  :rule-classes ((:type-prescription :typed-term (fix x))))

(defrule fix-when-p
  (acl2::implies (p x)
                 (equal (fix x)
                        x))
  :enable fix)

(defruled fix-when-not-p
  (acl2::implies (acl2::not (p x))
                 (equal (fix x)
                        :unknown))
  :enable fix)

(defrule fix-when-not-p-cheap
  (acl2::implies (acl2::not (p x))
                 (equal (fix x)
                        :unknown))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by fix-when-not-p)

(defrule booleanp-of-fix
  (equal (booleanp (fix x))
         (booleanp x))
  :enable fix)

(defrule equal-of-fix-and-t
  (equal (equal (fix x) t)
         (equal x t))
  :enable fix)

(defrule equal-of-fix-and-contradiction
  (equal (equal (fix x) :contradiction)
         (equal x :contradiction))
  :enable fix)

(defrule fix-under-iff
  (acl2::iff (fix x)
             (double-rewrite x))
  :enable fix)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define equiv
  ((x p)
   (y p))
  :returns (yes/no booleanp
                   :rule-classes :type-prescription
                   :name equiv-type-prescription)
  :parents (4vl)
  :short "Equivalence of @(see 4vl) values."
  :long
  (xdoc::topstring-p
   "This is a typical equality of fixers.
    Note that this is not the same as @(tsee iff).")
  (eq (fix x)
      (fix y))
  :inline t)

;;;;;;;;;;;;;;;;;;;;

(defequiv equiv
  :hints (("Goal" :in-theory (enable equiv))))

(defrule fix-when-equiv-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (fix x0)
                        (fix x1)))
  :rule-classes :congruence
  :enable equiv)

(defrule fix-under-equiv
  (equiv (fix x)
         x)
  :enable equiv)

(defrule iff-when-equiv
  (acl2::implies (equiv x y)
                 (acl2::iff x y))
  :rule-classes :refinement
  :enable equiv)
