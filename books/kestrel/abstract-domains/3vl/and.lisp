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

(include-book "kestrel/abstract-domains/4vl/and-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "kestrel/abstract-domains/4vl/and" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc and
  :parents (3vl)
  :short "Conjunction of @(see 3vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::and) on the @(tsee fix)ed arguments:
     @('nil') if some conjunct is @('nil'),
     @('t') if every conjunct is @('t'),
     and @(':unknown') otherwise.")
   (xdoc::p
    "@('and') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-and$inline).
     With no arguments, it returns @('t');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-and$inline
  ((x p)
   (y p))
  :returns (conjunction p
                        :hints (("Goal" :in-theory (enable fix p))))
  :parents (and)
  :short "Conjunction of two @(see 3vl) values."
  (4vl::and (fix x) (fix y)))

(defmacro and (&rest args)
  (if (endp args)
      t
    (if (rest args)
        (xxxjoin 'binary-and$inline args)
      (list 'fix (first args)))))

(add-macro-fn and binary-and$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule and-type-prescription
  (p (and x y))
  :rule-classes ((:type-prescription :typed-term (and x y))))

(defrule and-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (and x0 y)
                        (and x1 y)))
  :rule-classes :congruence
  :enable and)

(defrule and-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (and x y0)
                        (and x y1)))
  :rule-classes :congruence
  :enable and)

(defrule booleanp-of-and
  (equal (booleanp (and x y))
         (acl2::or (acl2::not (double-rewrite x))
                   (acl2::not (double-rewrite y))
                   (acl2::and (equal x t)
                              (equal y t))))
  :enable (and
           fix
           p))

(defrule associativity-of-and
  (equal (and (and x y) z)
         (and x y z))
  :enable (and
           fix
           p))

(defrule commutativity-of-and
  (equal (and y x)
         (and x y))
  :enable (and
           fix
           p))

(defrule commutativity-2-of-and
  (equal (and y x z)
         (and x y z))
  :enable (and
           fix
           p))

(defrule and-of-nil
  (equal (and nil y)
         nil)
  :enable (and
           fix
           p))

(defrule and-of-arg1-and-nil
  (equal (and x nil)
         nil)
  :enable (and
           fix
           p))

(defrule and-of-t
  (equal (and t y)
         (fix y))
  :enable (and
           fix
           p))

(defrule and-of-arg1-and-t
  (equal (and x t)
         (fix x))
  :enable (and
           fix
           p))

(defrule idempotence-of-and
  (equal (and x x)
         (fix x))
  :enable (and
           fix
           p))

(defrule and-contraction
  (equal (and x x y)
         (and x y))
  :enable (and
           fix
           p))

(defruled and-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (and x y)
                        (acl2::and (double-rewrite x) y)))
  :enable (and
           fix
           p))

(defrule and-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (and x y)
                        (acl2::and (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by and-when-booleanp)

(defrule and-under-iff
  (acl2::iff (and x y)
             (acl2::and (double-rewrite x)
                        (double-rewrite y)))
  :enable (and
           fix
           p))

(defrule may-of-and
  (equal (may (and x y))
         (acl2::and (may x)
                    (may y)))
  :enable (and
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-of-and
  (equal (must (and x y))
         (acl2::and (must x)
                    (must y)))
  :enable (and
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-and-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::and x y)
                        (and (double-rewrite x)
                             (double-rewrite y))))
  :enable and)

(theory-invariant (incompatible! (:definition binary-and$inline)
                                 (:rewrite 4vl-and-when-p)))

(add-to-ruleset to-4vl '((:definition binary-and$inline)))

(add-to-ruleset from-4vl '(4vl-and-when-p))
