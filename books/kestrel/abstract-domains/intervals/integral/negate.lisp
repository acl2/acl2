; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/defrule" :dir :system)

(include-book "../type-defs")
(include-book "../negate-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/negate"))
(local (include-book "../bounds/integral"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../subintervalp"))
(local (include-book "../negate"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule integralp-of--
  (equal (integralp (- x))
         (integralp x))
  :enable integralp)

(defrule --of-tighten
  (equal (- (tighten x))
         (tighten (- x)))
  :enable antisymmetry-of-subintervalp
  :disable subintervalp-of---and--
  :use (lemma
        (:instance lemma
                   (x (- x)))
        (:instance subintervalp-of---and--
                   (x (- (tighten (- x))))
                   (y (tighten x))))
  :prep-lemmas
  ((defrule lemma
     (subintervalp (- (tighten x))
                   (tighten (- x)))
     :rule-classes nil)))

(defrule --when-integral-equiv-congruence
  (implies (integral-equiv x0 x1)
           (integral-equiv (- x0)
                           (- x1)))
  :rule-classes :congruence
  :enable integral-equiv
  :disable --of-tighten
  :use ((:instance --of-tighten
                   (x x0))
        (:instance --of-tighten
                   (x x1))))
