; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/define-sk" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/utilities/polarity" :dir :system)

(include-book "type-defs")
(include-book "inp-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "inp"))
(local (include-book "subintervalp"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk ext-equal (x y)
  :parents (extensionality)
  :short "Check that two intervals contain the same rationals."
  :long
  (xdoc::topstring-p
   "This is equal to @(tsee equiv),
    stated with a quantifier over the rationals.
    It supports the @(tsee extensionality) rule.")
  (forall (r)
    (non-exec
      (equal (inp r x)
             (inp r y)))))

;;;;;;;;;;;;;;;;;;;;

(defrule ext-equal-when-equiv-of-arg1-congruence
  (implies (equiv x0 x1)
           (equal (ext-equal x0 y)
                  (ext-equal x1 y)))
  :rule-classes :congruence
  :use (lemma
        (:instance lemma
                   (x0 x1)
                   (x1 x0)))
  :prep-lemmas
  ((defrule lemma
     (implies (and (equiv x0 x1)
                   (ext-equal x0 y))
              (ext-equal x1 y))
     :rule-classes nil
     :expand (ext-equal x1 y)
     :enable ext-equal-necc)))

(defrule ext-equal-when-equiv-of-arg2-congruence
  (implies (equiv y0 y1)
           (equal (ext-equal x y0)
                  (ext-equal x y1)))
  :rule-classes :congruence
  :use (lemma
        (:instance lemma
                   (y0 y1)
                   (y1 y0)))
  :prep-lemmas
  ((defrule lemma
     (implies (and (equiv y0 y1)
                   (ext-equal x y0))
              (ext-equal x y1))
     :rule-classes nil
     :expand (ext-equal x y1)
     :enable ext-equal-necc)))

(defrule reflexivity-of-ext-equal
  (ext-equal x x)
  :enable ext-equal)

(defruled symmetry-of-ext-equal-weak
  (implies (ext-equal x y)
           (ext-equal y x))
  :expand (ext-equal y x)
  :enable ext-equal-necc)

(defrule symmetry-of-ext-equal
  (equal (ext-equal y x)
         (ext-equal x y))
  :use (symmetry-of-ext-equal-weak
        (:instance symmetry-of-ext-equal-weak
                   (x y)
                   (y x))))

(defruledl subintervalp-when-ext-equal
  (implies (ext-equal x y)
           (subintervalp x y))
  :enable (subintervalp-becomes-subintervalp-sk
           subintervalp-sk
           ext-equal-necc))

(defruled ext-equal-becomes-equiv
  (equal (ext-equal x y)
         (equiv x y))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (ext-equal x y)
              (equiv x y))
     :rule-classes nil
     :enable (antisymmetry-of-subintervalp-weak
              subintervalp-when-ext-equal))))

(defruled equiv-becomes-ext-equal
  (equal (equiv x y)
         (ext-equal x y))
  :by ext-equal-becomes-equiv)

(theory-invariant
  (incompatible! (:rewrite ext-equal-becomes-equiv)
                 (:rewrite equiv-becomes-ext-equal)))

(defrule transitivity-of-ext-equal
  (implies (and (ext-equal x y)
                (ext-equal y z))
           (ext-equal x z))
  :enable ext-equal-becomes-equiv)

(defequiv ext-equal)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruled extensionality-no-backchain-limit
  (implies (and (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (let ((arbitrary-r (ext-equal-witness x y)))
                    (equal (inp arbitrary-r x$)
                           (inp arbitrary-r y$)))))
  :use lemma
  :prep-lemmas
  ((defrule lemma
     (implies (and (intervalp x)
                   (intervalp y))
              (equal (equal x y)
                     (let ((arbitrary-r (ext-equal-witness x y)))
                       (equal (inp arbitrary-r x)
                              (inp arbitrary-r y)))))
     :rule-classes nil
     :enable (ext-equal
              equiv)
     :use ext-equal-becomes-equiv)))

(defruled extensionality-no-backchain-limit-polar
  (implies (and (syntaxp (acl2::want-to-weaken (equal x y)))
                (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (let ((arbitrary-r (ext-equal-witness x y)))
                    (equal (inp arbitrary-r x$)
                           (inp arbitrary-r y$)))))
  :by extensionality-no-backchain-limit)

(defruled extensionality
  (implies (and (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (let ((arbitrary-r (ext-equal-witness x y)))
                    (equal (inp arbitrary-r x$)
                           (inp arbitrary-r y$)))))
  :parents (intervals)
  :short "Extensional equality of @(see intervals)."
  :long
  (xdoc::topstring-p
   "Two intervals are equal exactly when they contain the same rationals.
    Enable this rule to prove an equality that way.
    The rule @('extensionality-polar') does so
    only for an equality that is a conclusion of the goal.
    For an operation that is described by its bounds,
    enable @('equal-of-intervals') instead, which compares the bounds.")
  :rule-classes ((:rewrite :backchain-limit-lst (1 1 nil nil)))
  :by extensionality-no-backchain-limit)

(defruled extensionality-polar
  (implies (and (syntaxp (acl2::want-to-weaken (equal x y)))
                (intervalp x)
                (intervalp y)
                (equiv x$ (double-rewrite x))
                (equiv y$ (double-rewrite y)))
           (equal (equal x y)
                  (let ((arbitrary-r (ext-equal-witness x y)))
                    (equal (inp arbitrary-r x$)
                           (inp arbitrary-r y$)))))
  :rule-classes ((:rewrite :backchain-limit-lst (nil 1 1 nil nil)))
  :by extensionality-no-backchain-limit)
