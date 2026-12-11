; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/define-sk" :dir :system)
(include-book "std/util/defrule" :dir :system)

(include-book "kestrel/utilities/polarity" :dir :system)

(include-book "../interval-defs")
(include-book "../in-defs")
(include-book "../subinterval-defs")
(include-book "integral-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../interval"))
(local (include-book "../in"))
(local (include-book "../subinterval"))
(local (include-book "integral"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk isubinterval-sk (x y)
  :parents (integral-intervals)
  :short "Check that every integer in one interval is in another."
  :long
  (xdoc::topstring-p
   "This is equal to @('(subinterval (tighten x) y)').
    The theory @('integral-pick-a-point') rewrites such a term,
    and @('(subinterval x y)') for an integral @('x'),
    to this function,
    and opens it to an implication about an arbitrary integer.
    The theory @('integral-pick-a-point-polar') does so
    only for a term that is a conclusion of the goal.")
  (forall (i)
    (non-exec
      (implies (and (integerp i)
                    (in i x))
               (in i y)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel subinterval-of-tighten-becomes-isubinterval-sk-lemma
  (equal (subinterval (tighten x) y)
         (isubinterval-sk x y))
  :rule-classes nil
  :use (lemma0
        lemma1)
  :prep-lemmas
  ((defrule lemma0
     (implies (subinterval (tighten x) y)
              (isubinterval-sk x y))
     :rule-classes nil
     :enable isubinterval-sk)

   (defrule lemma1
     (implies (isubinterval-sk x y)
              (subinterval (tighten x) y))
     :rule-classes nil
     :enable (pick-a-point
              in-when-in-and-in-and-<=)
     :disable (in-of-floor-when-integralp
               in-of-ceiling-when-integralp)
     :use ((:instance in-of-floor-when-integralp
                      (r (rfix (subinterval-sk-witness (tighten x) y)))
                      (interval (tighten x)))
           (:instance in-of-ceiling-when-integralp
                      (r (rfix (subinterval-sk-witness (tighten x) y)))
                      (interval (tighten x)))
           (:instance isubinterval-sk-necc
                      (i (acl2::floor
                           (rfix (subinterval-sk-witness (tighten x) y))
                           1)))
           (:instance isubinterval-sk-necc
                      (i (acl2::ceiling
                           (rfix (subinterval-sk-witness (tighten x) y))
                           1)))))))

(defrule isubinterval-sk-when-integral-equiv-of-arg1-congruence
  (implies (integral-equiv x0 x1)
           (equal (isubinterval-sk x0 y)
                  (isubinterval-sk x1 y)))
  :rule-classes :congruence
  :use ((:instance subinterval-of-tighten-becomes-isubinterval-sk-lemma
                   (x x0))
        (:instance subinterval-of-tighten-becomes-isubinterval-sk-lemma
                   (x x1))))

(defrule isubinterval-sk-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv y0 y1)
           (equal (isubinterval-sk x y0)
                  (isubinterval-sk x y1)))
  :rule-classes :congruence
  :disable subinterval-of-arg1-and-tighten-when-integralp
  :use ((:instance subinterval-of-tighten-becomes-isubinterval-sk-lemma
                   (y y0))
        (:instance subinterval-of-tighten-becomes-isubinterval-sk-lemma
                   (y y1))
        (:instance subinterval-of-arg1-and-tighten-when-integralp
                   (x (tighten x))
                   (y y0))
        (:instance subinterval-of-arg1-and-tighten-when-integralp
                   (x (tighten x))
                   (y y1))))

(defruled subinterval-of-tighten-becomes-isubinterval-sk
  (equal (subinterval (tighten x) y)
         (isubinterval-sk x (double-rewrite y)))
  :use subinterval-of-tighten-becomes-isubinterval-sk-lemma)

(defruled subinterval-becomes-isubinterval-sk-when-integralp
  (implies (integralp x)
           (equal (subinterval x y)
                  (isubinterval-sk (double-rewrite x)
                                   (double-rewrite y))))
  :use subinterval-of-tighten-becomes-isubinterval-sk-lemma)

(defruled isubinterval-sk-becomes-subinterval-of-tighten
  (equal (isubinterval-sk x y)
         (subinterval (tighten x) y))
  :by subinterval-of-tighten-becomes-isubinterval-sk-lemma)

(theory-invariant
  (incompatible! (:rewrite subinterval-of-tighten-becomes-isubinterval-sk)
                 (:rewrite isubinterval-sk-becomes-subinterval-of-tighten)))

(theory-invariant
  (incompatible!
    (:rewrite subinterval-becomes-isubinterval-sk-when-integralp)
    (:rewrite isubinterval-sk-becomes-subinterval-of-tighten)))

(defthy integral-pick-a-point
  '(subinterval-of-tighten-becomes-isubinterval-sk
    subinterval-becomes-isubinterval-sk-when-integralp
    isubinterval-sk))

(defruled subinterval-of-tighten-becomes-isubinterval-sk-polar
  (implies (syntaxp (acl2::want-to-weaken (subinterval (tighten x) y)))
           (equal (subinterval (tighten x) y)
                  (isubinterval-sk x (double-rewrite y))))
  :by subinterval-of-tighten-becomes-isubinterval-sk)

(defruled subinterval-becomes-isubinterval-sk-when-integralp-polar
  (implies (and (syntaxp (acl2::want-to-weaken (subinterval x y)))
                (integralp x))
           (equal (subinterval x y)
                  (isubinterval-sk (double-rewrite x)
                                   (double-rewrite y))))
  :by subinterval-becomes-isubinterval-sk-when-integralp)

(defthy integral-pick-a-point-polar
  '(subinterval-of-tighten-becomes-isubinterval-sk-polar
    subinterval-becomes-isubinterval-sk-when-integralp-polar
    isubinterval-sk))

;;;;;;;;;;;;;;;;;;;;

(defruled antisymmetry-of-subinterval-of-tighten
  (equal (integral-equiv x y)
         (and (subinterval (tighten x) y)
              (subinterval (tighten y) x)))
  :enable (integral-equiv
           antisymmetry-of-subinterval))
