; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "bounds/type-defs")
(include-book "bounds/order-defs")
(include-book "bounds/multiply-defs")
(include-book "bounds/reciprocal-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "exact-defs")
(include-book "inp-defs")
(include-book "multiply-defs")
(include-book "reciprocal-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "kestrel/arithmetic-light/divide" :dir :system))
(local (include-book "kestrel/arithmetic-light/times" :dir :system))
(local (include-book "kestrel/utilities/arith-fix-and-equiv" :dir :system))

(local (include-book "bounds/type"))
(local (include-book "bounds/order"))
(local (include-book "bounds/min-max"))
(local (include-book "bounds/negate"))
(local (include-book "bounds/multiply"))
(local (include-book "bounds/reciprocal"))
(local (include-book "type"))
(local (include-book "interval"))
(local (include-book "exact"))
(local (include-book "inp"))
(local (include-book "extensionality"))
(local (include-book "negate"))
(local (include-book "multiply"))
(local (include-book "reciprocal"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define binary-/
  ((x intervalp)
   (y intervalp))
  :returns (quotient intervalp)
  :parents (/)
  :short "Divide one interval by another."
  :long
  (xdoc::topstring-p
   "Logically, this is @('(* x (/ y))'),
    and it is enabled by default.
    It exists to compute the quotient directly.
    Theorems are stated in terms of @(tsee *) and the reciprocal.")
  (mbe :logic (* x (/ y))
       :exec
       (if (or (emptyp x)
               (emptyp y))
           (empty)
         (let* ((lx (lower x))
                (ux (upper x))
                (ly (lower y))
                (uy (upper y))
                (nonnegativep (lower<= (closed 0) ly))
                (nonpositivep (upper<= uy (closed 0))))
           (cond ((and nonnegativep nonpositivep)
                  (empty))
                 (nonnegativep
                  (let ((lr (bound-/ uy))
                        (ur (bound-/ ly)))
                    (cond ((lower<= (closed 0) lx)
                           (interval (bound-* lx lr) (bound-* ux ur)))
                          ((upper<= ux (closed 0))
                           (interval (bound-* lx ur) (bound-* ux lr)))
                          (t (interval (bound-* lx ur) (bound-* ux ur))))))
                 (nonpositivep
                  (let ((lr (bound-/ uy))
                        (ur (bound-/ ly)))
                    (cond ((lower<= (closed 0) lx)
                           (interval (bound-* ux lr) (bound-* lx ur)))
                          ((upper<= ux (closed 0))
                           (interval (bound-* ux ur) (bound-* lx lr)))
                          (t (interval (bound-* ux lr) (bound-* lx lr))))))
                 ((and (lower<= (closed 0) lx)
                       (upper<= ux (closed 0)))
                  (exact 0))
                 (t (full))))))
  :enabled t
  ;; Verified below
  :verify-guards nil)

(verify-guards binary-/
  :hints (("Goal" :in-theory (enable equal-of-exact-0-when-lower<=-and-upper<=
                                     /-when-lower<=
                                     /-when-upper<=
                                     /-when-not-lower<=-and-not-upper<=
                                     *-of-arg1-and-interval-nil-nil)
                  :use (:instance *-becomes-sign-cases
                                  (y (/ y))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The sign of a product of bounds, one of which is on the far side of 0.

(defrulel lower<=-of-closed-0-and-bound-*-when-not-lower<=-and-not-upper<=
  (implies (and (not (lower<= (closed 0) x))
                (not (upper<= y (closed 0))))
           (and (not (lower<= (closed 0) (bound-* x y)))
                (not (lower<= (closed 0) (bound-* y x)))))
  :enable (lower<=
           upper<=
           bound-*))

(defrulel upper<=-of-bound-*-and-closed-0-when-not-upper<=-and-not-upper<=
  (implies (and (not (upper<= x (closed 0)))
                (not (upper<= y (closed 0))))
           (not (upper<= (bound-* x y) (closed 0))))
  :enable (upper<=
           bound-*))

(defrulel upper<=-of-bound-*-and-closed-0-when-not-lower<=-and-not-lower<=
  (implies (and (not (lower<= (closed 0) x))
                (not (lower<= (closed 0) y)))
           (not (upper<= (bound-* x y) (closed 0))))
  :enable (lower<=
           upper<=
           bound-*))

;; The side of 0 that a product is on.

(defruledl lower<=-of-closed-0-and-lower-of-*
  (implies (and (lower<= (closed 0) (lower x))
                (lower<= (closed 0) (lower y))
                (not (equal x (empty)))
                (not (equal y (empty))))
           (lower<= (closed 0) (lower (* x y))))
  :enable *-becomes-sign-cases)

(defrulel *-on-one-side-of-0
  (implies (and (or (lower<= (closed 0) (lower x))
                    (upper<= (upper x) (closed 0)))
                (or (lower<= (closed 0) (lower y))
                    (upper<= (upper y) (closed 0)))
                (not (equal x (empty)))
                (not (equal y (empty))))
           (or (lower<= (closed 0) (lower (* x y)))
               (upper<= (upper (* x y)) (closed 0))))
  :rule-classes nil
  :use (lower<=-of-closed-0-and-lower-of-*
        (:instance lower<=-of-closed-0-and-lower-of-*
                   (x (- x)))
        (:instance lower<=-of-closed-0-and-lower-of-*
                   (y (- y)))
        (:instance lower<=-of-closed-0-and-lower-of-*
                   (x (- x))
                   (y (- y)))))

(defrulel upper<=-of-upper-and-closed-0-when-lower<=
  (implies (and (lower<= (closed 0) (lower x))
                (not (equal x (exact 0))))
           (not (upper<= (upper x) (closed 0))))
  :enable equal-of-exact-0-when-lower<=-and-upper<=)

(defrulel lower<=-of-closed-0-and-lower-when-upper<=
  (implies (and (upper<= (upper x) (closed 0))
                (not (equal x (exact 0))))
           (not (lower<= (closed 0) (lower x))))
  :enable equal-of-exact-0-when-lower<=-and-upper<=)

(defrulel *-on-both-sides-of-0
  (implies (and (not (equal x (empty)))
                (not (lower<= (closed 0) (lower x)))
                (not (upper<= (upper x) (closed 0)))
                (not (equal y (empty)))
                (not (equal y (exact 0))))
           (and (not (lower<= (closed 0) (lower (* x y))))
                (not (upper<= (upper (* x y)) (closed 0)))))
  :rule-classes nil
  :enable (*-becomes-sign-cases
           lower-of-interval
           upper-of-interval))

;;;;;;;;;;;;;;;;;;;;

(defrulel *-of-/-of-*-witness-left-and-/-of-*-witness-right
  (implies (inp product (* x y))
           (equal (acl2::* (acl2::/ (*-witness-left product x y))
                           (acl2::/ (*-witness-right product x y)))
                  (acl2::/ (rfix product))))
  :disable acl2::/-of-*
  :use (:instance acl2::/-of-*
                  (acl2::x (*-witness-left product x y))
                  (acl2::y (*-witness-right product x y))))

(defrulel not-equal-of-/-and-exact-0
  (not (equal (/ x) (exact 0)))
  :enable (/-when-not-lower<=-and-not-upper<=
           equal-of-intervals)
  :disable inp-of-0-and-/
  :use inp-of-0-and-/)

(defrule /-of-*
  (equal (/ (* x y))
         (* (/ x) (/ y)))
  :cases ((or (equal x (empty))
              (equal x (exact 0))
              (equal y (empty))
              (equal y (exact 0)))
          (and (not (lower<= (closed 0) (lower x)))
               (not (upper<= (upper x) (closed 0))))
          (and (not (lower<= (closed 0) (lower y)))
               (not (upper<= (upper y) (closed 0)))))
  :enable (*-of-exact-0
           *-of-interval-nil-nil
           /-when-not-lower<=-and-not-upper<=)
  :use (*-on-both-sides-of-0
        (:instance *-on-both-sides-of-0
                   (x y)
                   (y x))
        lemma)
  :prep-lemmas
  ((defruled arithmetic-lemma
     (implies (and (rationalp a)
                   (rationalp b)
                   (not (equal (acl2::* a b) 0)))
              (and (not (equal a 0))
                   (not (equal b 0)))))
   (defrule forward-lemma
     (implies (and (rationalp r)
                   (not (equal r 0))
                   (inp (acl2::/ r) (* x y)))
              (inp r (* (/ x) (/ y))))
     :rule-classes nil
     :disable inp-of-*-and-*
     :use ((:instance arithmetic-lemma
                      (a (*-witness-left (acl2::/ r) x y))
                      (b (*-witness-right (acl2::/ r) x y)))
           (:instance inp-of-*-and-*
                      (a (acl2::/ (*-witness-left (acl2::/ r) x y)))
                      (b (acl2::/ (*-witness-right (acl2::/ r) x y)))
                      (x (/ x))
                      (y (/ y)))))
   (defrule backward-lemma
     (implies (and (rationalp r)
                   (or (lower<= (closed 0) (lower x))
                       (upper<= (upper x) (closed 0)))
                   (or (lower<= (closed 0) (lower y))
                       (upper<= (upper y) (closed 0)))
                   (inp r (* (/ x) (/ y))))
              (and (not (equal r 0))
                   (inp (acl2::/ r) (* x y))))
     :rule-classes nil
     :enable inp-of-arg1-and-/
     :disable (inp-of-*-and-*
               inp-of-*-witness-left
               inp-of-*-witness-right)
     :use ((:instance arithmetic-lemma
                      (a (*-witness-left r (/ x) (/ y)))
                      (b (*-witness-right r (/ x) (/ y))))
           (:instance inp-of-*-witness-left
                      (product r)
                      (x (/ x))
                      (y (/ y)))
           (:instance inp-of-*-witness-right
                      (product r)
                      (x (/ x))
                      (y (/ y)))
           (:instance inp-of-*-and-*
                      (a (acl2::/ (*-witness-left r (/ x) (/ y))))
                      (b (acl2::/ (*-witness-right r (/ x) (/ y)))))))
   (defrule pointwise-lemma
     (implies (and (rationalp r)
                   (or (lower<= (closed 0) (lower x))
                       (upper<= (upper x) (closed 0)))
                   (or (lower<= (closed 0) (lower y))
                       (upper<= (upper y) (closed 0)))
                   (not (equal x (empty)))
                   (not (equal y (empty))))
              (equal (inp r (/ (* x y)))
                     (inp r (* (/ x) (/ y)))))
     :rule-classes nil
     :enable inp-of-arg1-and-/
     :use (*-on-one-side-of-0
           forward-lemma
           backward-lemma))
   (defrule lemma
     (implies (and (or (lower<= (closed 0) (lower x))
                       (upper<= (upper x) (closed 0)))
                   (or (lower<= (closed 0) (lower y))
                       (upper<= (upper y) (closed 0)))
                   (not (equal x (empty)))
                   (not (equal y (empty))))
              (equal (/ (* x y))
                     (* (/ x) (/ y))))
     :rule-classes nil
     :enable extensionality
     :use (:instance pointwise-lemma
                     (r (rfix (ext-equal-witness (/ (* x y))
                                                 (* (/ x) (/ y)))))))))

(defrule inp-of-1-and-*-of-/
  (equal (inp 1 (* x (/ x)))
         (and (not (equal x (empty)))
              (not (equal x (exact 0)))))
  :cases ((or (equal x (empty))
              (equal x (exact 0)))
          (and (not (lower<= (closed 0) (lower x)))
               (not (upper<= (upper x) (closed 0)))))
  :enable (*-of-arg1-and-interval-nil-nil
           /-when-not-lower<=-and-not-upper<=)
  :disable inp-of-*-and-*
  :use ((:instance inp-of-arg1-and-/
                   (r (arbitrary (/ x))))
        (:instance inp-of-*-and-*
                   (a (acl2::/ (arbitrary (/ x))))
                   (b (arbitrary (/ x)))
                   (y (/ x)))))

;;;;;;;;;;;;;;;;;;;;

(defrule inp-of-/-of-*-witness-right-of-arg1-and-/
  (implies (and (inp product (* x (/ y)))
                (or (lower<= (closed 0) (lower y))
                    (upper<= (upper y) (closed 0))))
           (inp (acl2::/ (*-witness-right product x (/ y)))
                y))
  :enable inp-of-arg1-and-/
  :disable inp-of-*-witness-right
  :use (:instance inp-of-*-witness-right
                  (y (/ y))))
