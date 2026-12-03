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

(include-book "kestrel/abstract-domains/4vl/or-defs" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "kestrel/abstract-domains/4vl/or" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc or
  :parents (3vl)
  :short "Disjunction of @(see 3vl) values."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee 4vl::or) on the @(tsee fix)ed arguments:
     @('t') if some disjunct is @('t'),
     @('nil') if every disjunct is @('nil'),
     and @(':unknown') otherwise.")
   (xdoc::p
    "@('or') is a macro taking any number of arguments,
     which it nests to the right using @(tsee binary-or$inline).
     With no arguments, it returns @('nil');
     with one, it returns the @(tsee fix) of that argument.")))

(define binary-or$inline
  ((x p)
   (y p))
  :returns (disjunction p
                        :hints (("Goal" :in-theory (enable fix p))))
  :parents (or)
  :short "Disjunction of two @(see 3vl) values."
  (4vl::or (fix x) (fix y)))

(defmacro or (&rest args)
  (if (endp args)
      nil
    (if (rest args)
        (xxxjoin 'binary-or$inline args)
      (list 'fix (first args)))))

(add-macro-fn or binary-or$inline t)

;;;;;;;;;;;;;;;;;;;;

(defrule or-type-prescription
  (p (or x y))
  :rule-classes ((:type-prescription :typed-term (or x y))))

(defrule or-when-equiv-of-arg1-congruence
  (acl2::implies (equiv x0 x1)
                 (equal (or x0 y)
                        (or x1 y)))
  :rule-classes :congruence
  :enable or)

(defrule or-when-equiv-of-arg2-congruence
  (acl2::implies (equiv y0 y1)
                 (equal (or x y0)
                        (or x y1)))
  :rule-classes :congruence
  :enable or)

(defrule booleanp-of-or
  (equal (booleanp (or x y))
         (acl2::or (equal x t)
                   (equal y t)
                   (acl2::and (equal x nil)
                              (equal y nil))))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule associativity-of-or
  (equal (or (or x y) z)
         (or x y z))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule commutativity-of-or
  (equal (or y x)
         (or x y))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule commutativity-2-of-or
  (equal (or y x z)
         (or x y z))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule or-of-nil
  (equal (or nil y)
         (fix y))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule or-of-arg1-and-nil
  (equal (or x nil)
         (fix x))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule or-of-t
  (equal (or t y)
         t)
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule or-of-arg1-and-t
  (equal (or x t)
         t)
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule idempotence-of-or
  (equal (or x x)
         (fix x))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule or-contraction
  (equal (or x x y)
         (or x y))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled or-when-booleanp
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (or x y)
                        (acl2::or (double-rewrite x) y)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule or-when-booleanp-cheap
  (acl2::implies (acl2::and (booleanp x)
                            (booleanp y))
                 (equal (or x y)
                        (acl2::or (double-rewrite x) y)))
  :rule-classes ((:rewrite :backchain-limit-lst (0 0)))
  :by or-when-booleanp)

(defrule or-under-iff
  (acl2::iff (or x y)
             (acl2::or (double-rewrite x)
                       (double-rewrite y)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule may-of-or
  (equal (may (or x y))
         (acl2::or (may x)
                   (may y)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule must-of-or
  (equal (must (or x y))
         (acl2::or (must x)
                   (must y)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule not-of-and
  (equal (not (and x y))
         (or (not x) (not y)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule not-of-or
  (equal (not (or x y))
         (and (not x) (not y)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule absorption-of-and
  (equal (and x (or x y))
         (fix x))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule absorption-of-or
  (equal (or x (and x y))
         (fix x))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled distributivity-of-and-over-or
  (equal (and x (or y z))
         (or (and x y) (and x z)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defruled distributivity-of-or-over-and
  (equal (or x (and y z))
         (and (or x y) (or x z)))
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The connection to 4vl.

(defrule 4vl-or-when-p
  (acl2::implies (acl2::and (p x)
                            (p y))
                 (equal (4vl::or x y)
                        (or (double-rewrite x)
                             (double-rewrite y))))
  :enable or)

(theory-invariant (incompatible! (:definition binary-or$inline)
                                 (:rewrite 4vl-or-when-p)))

(add-to-ruleset to-4vl '((:definition binary-or$inline)))

(add-to-ruleset from-4vl '(4vl-or-when-p))
