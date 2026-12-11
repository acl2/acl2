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

(include-book "kestrel/abstract-domains/4vl/value-defs" :dir :system)

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/abstract-domains/4vl/value" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define p (x)
  :parents (3vl)
  :short "Recognizer for @(see 3vl) values."
  :long
  (xdoc::topstring-p
   "The values are @('nil'), @('t'), and @(':unknown').")
  (acl2::or (eq x t)
            (eq x nil)
            (eq x :unknown)))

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

(defruled booleanp-when-p
  (acl2::implies (p x)
                 (equal (booleanp x)
                        (acl2::not (equal x :unknown))))
  :enable p)

(defrule booleanp-when-p-cheap
  (acl2::implies (p x)
                 (equal (booleanp x)
                        (acl2::not (equal x :unknown))))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by booleanp-when-p)

(defrule 4vl-p-when-p
  (acl2::implies (p x)
                 (4vl::p x))
  :enable (p
           4vl::p))

(defrule 4vl-p-when-p-forward-chaining
  (acl2::implies (p x)
                 (4vl::p x))
  :rule-classes :forward-chaining
  :by 4vl-p-when-p)

(defruled p-when-4vl-p
  (acl2::implies (4vl::p x)
                 (equal (p x)
                        (acl2::not (equal x :contradiction))))
  :enable (p
           4vl::p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define fix ((x p))
  :returns (x$ p)
  :parents (3vl)
  :short "Fixing function for @(see 3vl) values."
  :long
  (xdoc::topstring-p
   "If the argument is not a @(see p), we default to @(':unknown').
    In particular, @(':contradiction') becomes @(':unknown').")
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

(defruled fix-when-not-booleanp
  (acl2::implies (acl2::not (booleanp x))
                 (equal (fix x)
                        :unknown))
  :enable (fix
           p))

(defrule fix-when-not-booleanp-cheap
  (acl2::implies (acl2::not (booleanp x))
                 (equal (fix x)
                        :unknown))
  :rule-classes ((:rewrite :backchain-limit-lst (0)))
  :by fix-when-not-booleanp)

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
  :parents (3vl)
  :short "Equivalence of @(see 3vl) values."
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

(defrule equiv-when-4vl-equiv
  (acl2::implies (4vl::equiv x y)
                 (equiv x y))
  :rule-classes :refinement
  :enable (equiv
           fix
           p
           4vl::equiv
           4vl::fix
           4vl::p))
