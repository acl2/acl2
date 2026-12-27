; Theorems about boolean operations
;
; Copyright (C) 2008-2011 Eric Smith and Stanford University
; Copyright (C) 2013-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

;; STATUS: In-progress

(include-book "../utilities/myif-def")
(include-book "bool-fix")
(include-book "boolor")
(include-book "boolxor")
(include-book "booland")
(include-book "boolif")
(include-book "iff")
(include-book "not")
(local (include-book "../utilities/myif"))

;;These rules and boolif-when-quotep-arg1 should prevent boolif from ever having a constant in any argument position:

(defthmd boolif-when-quotep-arg2
  (implies (syntaxp (quotep x))
           (equal (boolif test x y)
                  (if x
                      (boolor test y)
                    (booland (not test) y))))
  :hints (("Goal" :in-theory (enable boolor boolif))))

(defthmd boolif-when-quotep-arg3
  (implies (syntaxp (quotep y))
           (equal (boolif test x y)
                  (if y
                      (boolor (not test) x)
                    (booland test x))))
  :hints (("Goal" :in-theory (enable booland boolif))))

(defthmd boolif-x-x-y-becomes-boolor
  (equal (boolif x x y)
         (boolor x y))
  :hints (("Goal" :in-theory (enable boolor boolif))))

(defthmd boolif-x-y-x-becomes-booland
  (equal (boolif x y x)
         (booland x y))
  :hints (("Goal" :in-theory (enable booland boolif))))

(defthm boolif-boolif-lift-same
  (equal (boolif test1 (boolif test2 x y) y)
         (boolif (booland test1 test2) x y))
  :hints (("Goal" :in-theory (enable boolif booland))))

(defthm equal-of-t-when-booleanp-arg1
  (implies (booleanp x)
           (equal (equal t x)
                  x)))

;if we are commuting equalities the other way
(defthm equal-of-t-when-booleanp-arg2
  (implies (booleanp x)
           (equal (equal x t)
                  x)))

;Disabled by default.
(defthmd not-of-booland
  (equal (not (booland x y))
         (boolor (not x) (not y)))
  :hints (("Goal" :in-theory (enable booland))))

(defthm not-of-booland-of-not-and-not
  (equal (not (booland (not x) (not y)))
         (boolor x y))
  :hints (("Goal" :in-theory (enable booland))))

;Disabled by default.
(defthmd not-of-boolor
  (equal (not (boolor x y))
         (booland (not x) (not y)))
  :hints (("Goal" :in-theory (enable boolor))))

(defthm not-of-boolor-of-not-and-not
  (equal (not (boolor (not x) (not y)))
         (booland x y))
  :hints (("Goal" :in-theory (enable booland))))

;do we prefer (equal nil x) or (not x) - maybe it depends on whether x is boolean
;(equal nil x) allows substitution
;do we have a rule for (equal nil (equal nil x)) ?
(defthm equal-nil-of-not
  (equal (equal 'nil (not x))
         (bool-fix x)))

;drop the bool-fix and add a hyp?
;disabling:
;in acl2 proofs, this seems to match a hyp of the form (equal nil x) and make it into (not x)
(defthmd not-equal-nil
  (equal (not (equal nil x))
         (bool-fix x)))

;only for axe.  todo: move there
(defthmd equal-of-nil-when-booleanp
  (implies (booleanp x) ; hyp is not logically necessary
           (equal (equal nil x)
                  (not x))))

;TODO: more like this!
(defthm boolor-of-booland-same
  (equal (boolor x (booland x y))
         (bool-fix x))
  :hints (("Goal" :in-theory (enable boolor))))

(defthm boolor-of-booland-same-alt
  (equal (boolor x (booland y x))
         (bool-fix x))
  :hints (("Goal" :in-theory (enable boolor))))

(defthm boolor-of-booland-not-boolor
  (equal (boolor (booland (not x) y) (boolor x z))
         (boolor y (boolor x z)))
  :hints (("Goal" :in-theory (enable boolor))))

(defthm boolif-of-not-of-boolor-same
  (equal (boolif test x (not (boolor test y)))
         (boolif test x (not y)))
  :hints (("Goal" :in-theory (enable boolif))))

;rename to mention boolor
;maybe remove (use the -alt rule first)
(defthmd boolif-of-not-same-arg3
  (equal (boolif x y (not x))
         (boolor y (not x)))
  :hints (("Goal" :in-theory (enable boolif))))

;rename to mention booland
;maybe remove (use the -alt rule first)
(defthmd boolif-of-not-same-arg2
  (equal (boolif x (not x) y)
         (booland y (not x)))
  :hints (("Goal" :in-theory (enable boolif))))

;more like this?!
;need a booland-when and boolor-when?
(defthm boolif-of-booland-of-boolor
  (equal (boolif x (booland (boolor x y) w) z)
         (boolif x w z))
  :hints (("Goal" :in-theory (enable booland boolif boolor))))

(defthm boolif-of-boolor-of-boolor
  (equal (boolif x y (boolor (boolor x w) z))
         (boolif x y (boolor w z)))
  :hints (("Goal" :in-theory (enable booland boolif boolor))))

(defthm boolif-of-boolor-same
  (equal (boolif x y (boolor x z))
         (boolif x y z))
  :hints (("Goal" :in-theory (enable boolor boolif))))

(defthm boolif-of-booland-same
  (equal (boolif x (booland x z) y)
         (boolif x z y))
  :hints (("Goal" :in-theory (enable boolor boolif booland))))



;seems better than just using the definition of implies:
(defthmd implies-opener
  (equal (implies p q)
         (boolor (not p) q)))

(defthmd myif-becomes-boolif
  (implies (and (booleanp b)
                (booleanp c))
           (equal (myif a b c)
                  (boolif a b c)))
  :hints (("Goal" :in-theory (enable myif boolif))))

;or rewrite the not of boolor
(defthm boolor-of-not-of-boolor-of-not-same
  (equal (boolor x (not (boolor y (not x))))
         (bool-fix x)))

;; where should this go?
(defthm myif-of-bool-fix-arg1
  (equal (myif (bool-fix test) x y)
         (myif test x y))
  :hints (("Goal" :in-theory (enable myif))))

(defthm bool-fix-of-myif
  (equal (bool-fix (myif test tp ep))
         (myif test (bool-fix tp) (bool-fix ep)))
  :hints (("Goal" :in-theory (enable myif))))

(defthm boolif-of-myif-arg1
  (equal (boolif (myif test a1 a2) b c)
         (boolif (boolif test a1 a2) b c))
  :hints (("Goal" :in-theory (enable boolif))))

(defthm boolif-of-myif-arg2
  (equal (boolif test (myif test2 a b) c)
         (boolif test (boolif test2 a b) c))
  :hints (("Goal" :in-theory (enable boolif))))

(defthm boolif-of-myif-arg3
  (equal (boolif test c (myif test2 a b))
         (boolif test c (boolif test2 a b)))
  :hints (("Goal" :in-theory (enable boolif))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; since we can get better context info from boolif than from boolor?
(defthmd boolor-becomes-boolif
  (equal (boolor x y)
         (boolif x t y))
  :hints (("Goal" :in-theory (enable boolif))))

(theory-invariant (incompatible (:rewrite boolif-when-quotep-arg2) (:rewrite boolor-becomes-boolif)))
(theory-invariant (incompatible (:rewrite boolif-when-quotep-arg3) (:rewrite boolor-becomes-boolif)))
(theory-invariant (incompatible (:rewrite boolif-x-x-y-becomes-boolor) (:rewrite boolor-becomes-boolif)))

;; since we can get better context info from boolif than from booland?
(defthmd booland-becomes-boolif
  (equal (booland x y)
         (boolif x y nil))
  :hints (("Goal" :in-theory (enable boolif))))

(theory-invariant (incompatible (:rewrite boolif-when-quotep-arg2) (:rewrite booland-becomes-boolif)))
(theory-invariant (incompatible (:rewrite boolif-when-quotep-arg3) (:rewrite booland-becomes-boolif)))
(theory-invariant (incompatible (:rewrite boolif-x-y-x-becomes-booland) (:rewrite booland-becomes-boolif)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;gen to non-nil?
(defthmd myif-of-t-becomes-boolor
  (implies (booleanp c)
           (equal (myif a t c)
                  (boolor a c)))
  :hints (("Goal" :in-theory (enable boolor))))

;simplify rhs?
(defthmd myif-becomes-boolif-t-arg2
  (implies (booleanp c)
           (equal (myif a c t)
                  (boolif a c t)))
  :hints (("Goal" :in-theory (enable myif))))

;simplify rhs?
(defthmd myif-becomes-boolif-nil-arg1
  (implies (booleanp c)
           (equal (myif a nil c)
                  (boolif a nil c)))
  :hints (("Goal" :in-theory (enable myif))))

(defthmd myif-of-nil-becomes-booland
  (implies (booleanp c)
           (equal (myif a c nil)
                  (booland a c)))
  :hints (("Goal" :in-theory (enable booland))))

;more like this? sort of need a bool-trim rule?
(defthm booland-of-myif-arg1
  (equal (booland (myif test a b) c)
         (booland (boolif test a b) c))
  :hints (("Goal" :in-theory (enable booland boolif))))
