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
(include-book "../inp-defs")
(include-book "../subintervalp-defs")
(include-book "integral-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/ceiling" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "../interval"))
(local (include-book "../inp"))
(local (include-book "../subintervalp"))
(local (include-book "integral"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define-sk isubintervalp-sk (x y)
  :parents (integral-intervals)
  :short "Check that every integer in one interval is in another."
  :long
  (xdoc::topstring-p
   "This is equal to @('(subintervalp (tighten x) y)').
    The theory @('integral-pick-a-point') rewrites such a term,
    and @('(subintervalp x y)') for an integral @('x'),
    to this function,
    and opens it to an implication about an arbitrary integer.
    The theory @('integral-pick-a-point-polar') does so
    only for a term that is a conclusion of the goal.")
  (forall (i)
    (non-exec
      (implies (and (integerp i)
                    (inp i x))
               (inp i y)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel subintervalp-of-tighten-becomes-isubintervalp-sk-lemma
  (equal (subintervalp (tighten x) y)
         (isubintervalp-sk x y))
  :rule-classes nil
  :use (lemma0
        lemma1)
  :prep-lemmas
  ((defrule lemma0
     (implies (subintervalp (tighten x) y)
              (isubintervalp-sk x y))
     :rule-classes nil
     :enable isubintervalp-sk)

   (defrule lemma1
     (implies (isubintervalp-sk x y)
              (subintervalp (tighten x) y))
     :rule-classes nil
     :enable (pick-a-point
              inp-when-inp-and-inp-and-<=)
     :disable (inp-of-floor-when-integralp
               inp-of-ceiling-when-integralp)
     :use ((:instance inp-of-floor-when-integralp
                      (r (rfix (subintervalp-sk-witness (tighten x) y)))
                      (interval (tighten x)))
           (:instance inp-of-ceiling-when-integralp
                      (r (rfix (subintervalp-sk-witness (tighten x) y)))
                      (interval (tighten x)))
           (:instance isubintervalp-sk-necc
                      (i (acl2::floor
                           (rfix (subintervalp-sk-witness (tighten x) y))
                           1)))
           (:instance isubintervalp-sk-necc
                      (i (acl2::ceiling
                           (rfix (subintervalp-sk-witness (tighten x) y))
                           1)))))))

(defrule isubintervalp-sk-when-integral-equiv-of-arg1-congruence
  (implies (integral-equiv x0 x1)
           (equal (isubintervalp-sk x0 y)
                  (isubintervalp-sk x1 y)))
  :rule-classes :congruence
  :use ((:instance subintervalp-of-tighten-becomes-isubintervalp-sk-lemma
                   (x x0))
        (:instance subintervalp-of-tighten-becomes-isubintervalp-sk-lemma
                   (x x1))))

(defrule isubintervalp-sk-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv y0 y1)
           (equal (isubintervalp-sk x y0)
                  (isubintervalp-sk x y1)))
  :rule-classes :congruence
  :disable subintervalp-of-arg1-and-tighten-when-integralp
  :use ((:instance subintervalp-of-tighten-becomes-isubintervalp-sk-lemma
                   (y y0))
        (:instance subintervalp-of-tighten-becomes-isubintervalp-sk-lemma
                   (y y1))
        (:instance subintervalp-of-arg1-and-tighten-when-integralp
                   (x (tighten x))
                   (y y0))
        (:instance subintervalp-of-arg1-and-tighten-when-integralp
                   (x (tighten x))
                   (y y1))))

(defruled subintervalp-of-tighten-becomes-isubintervalp-sk
  (equal (subintervalp (tighten x) y)
         (isubintervalp-sk x (double-rewrite y)))
  :use subintervalp-of-tighten-becomes-isubintervalp-sk-lemma)

(defruled subintervalp-becomes-isubintervalp-sk-when-integralp
  (implies (integralp x)
           (equal (subintervalp x y)
                  (isubintervalp-sk (double-rewrite x)
                                    (double-rewrite y))))
  :use subintervalp-of-tighten-becomes-isubintervalp-sk-lemma)

(defruled isubintervalp-sk-becomes-subintervalp-of-tighten
  (equal (isubintervalp-sk x y)
         (subintervalp (tighten x) y))
  :by subintervalp-of-tighten-becomes-isubintervalp-sk-lemma)

(theory-invariant
  (incompatible! (:rewrite subintervalp-of-tighten-becomes-isubintervalp-sk)
                 (:rewrite isubintervalp-sk-becomes-subintervalp-of-tighten)))

(theory-invariant
  (incompatible!
    (:rewrite subintervalp-becomes-isubintervalp-sk-when-integralp)
    (:rewrite isubintervalp-sk-becomes-subintervalp-of-tighten)))

(defthy integral-pick-a-point
  '(subintervalp-of-tighten-becomes-isubintervalp-sk
    subintervalp-becomes-isubintervalp-sk-when-integralp
    isubintervalp-sk))

(defruled subintervalp-of-tighten-becomes-isubintervalp-sk-polar
  (implies (syntaxp (acl2::want-to-weaken (subintervalp (tighten x) y)))
           (equal (subintervalp (tighten x) y)
                  (isubintervalp-sk x (double-rewrite y))))
  :by subintervalp-of-tighten-becomes-isubintervalp-sk)

(defruled subintervalp-becomes-isubintervalp-sk-when-integralp-polar
  (implies (and (syntaxp (acl2::want-to-weaken (subintervalp x y)))
                (integralp x))
           (equal (subintervalp x y)
                  (isubintervalp-sk (double-rewrite x)
                                    (double-rewrite y))))
  :by subintervalp-becomes-isubintervalp-sk-when-integralp)

(defthy integral-pick-a-point-polar
  '(subintervalp-of-tighten-becomes-isubintervalp-sk-polar
    subintervalp-becomes-isubintervalp-sk-when-integralp-polar
    isubintervalp-sk))

;;;;;;;;;;;;;;;;;;;;

(defruled antisymmetry-of-subintervalp-of-tighten
  (equal (integral-equiv x y)
         (and (subintervalp (tighten x) y)
              (subintervalp (tighten y) x)))
  :enable (integral-equiv
           antisymmetry-of-subintervalp))
