; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/defrule" :dir :system)

(include-book "../type-defs")
(include-book "../intersect-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/min-max"))
(local (include-book "../bounds/integral"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../subintervalp"))
(local (include-book "../intersect"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule integralp-of-intersect
  (implies (and (integralp x)
                (integralp y))
           (integralp (intersect x y)))
  :enable integralp)

(defrulel tighten-of-intersect-lemma
  (equal (tighten (intersect x y))
         (intersect (tighten x)
                    (tighten y)))
  :rule-classes nil
  :enable antisymmetry-of-subintervalp)

(defrule intersect-when-integral-equiv-of-arg1-congruence
  (implies (integral-equiv x0 x1)
           (integral-equiv (intersect x0 y)
                           (intersect x1 y)))
  :rule-classes :congruence
  :enable integral-equiv
  :use ((:instance tighten-of-intersect-lemma
                   (x x0))
        (:instance tighten-of-intersect-lemma
                   (x x1))))

(defrule intersect-when-integral-equiv-of-arg2-congruence
  (implies (integral-equiv y0 y1)
           (integral-equiv (intersect x y0)
                           (intersect x y1)))
  :rule-classes :congruence
  :enable integral-equiv
  :use ((:instance tighten-of-intersect-lemma
                   (y y0))
        (:instance tighten-of-intersect-lemma
                   (y y1))))

(defrule tighten-of-intersect
  (equal (tighten (intersect x y))
         (intersect (tighten x)
                    (tighten y)))
  :by tighten-of-intersect-lemma)
