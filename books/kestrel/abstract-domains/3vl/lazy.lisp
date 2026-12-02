; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "3VL")

(include-book "std/util/defrule" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "type-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "implies-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "type"))
(local (include-book "may-must"))
(local (include-book "not"))
(local (include-book "and"))
(local (include-book "or"))
(local (include-book "implies"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The guard obligations of the macros below are discharged by these rules,
;; so a book using the macros needs them in its world.

(defrule and-of-nil
  (equal (and nil y)
         nil)
  :enable (and
           fix
           p))

(defrule or-of-t
  (equal (or t y)
         t)
  :enable (or
           to-4vl
           fix
           p)
  :disable (from-4vl))

(defrule implies-of-nil
  (equal (implies nil y)
         t)
  :enable (implies
           to-4vl
           fix
           p)
  :disable (from-4vl))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc and$
  :parents (and)
  :short "A lazy variant of @(tsee and)."
  :long
  (xdoc::topstring
   (xdoc::p
    "Logically, @('and$') is @(tsee and),
     but in execution an argument is evaluated
     only if no earlier argument is @('nil').
     Theorems should be stated in terms of @(tsee and).")
   (xdoc::p
    "The macro expands to an @(tsee mbe)
     whose proof obligation is discharged by @('and-of-nil')
     during guard verification.")))

(defmacro binary-and$ (x y)
  `(mbe :logic (and ,x ,y)
        :exec (let ((__3vl_and$_temp ,x))
                (if __3vl_and$_temp
                    (and __3vl_and$_temp ,y)
                  (mbe :logic (and __3vl_and$_temp ,y)
                       :exec nil)))))

(defmacro and$ (&rest rest)
  (cond ((endp rest) t)
        ((endp (cdr rest)) `(fix ,(car rest)))
        ((endp (cddr rest)) `(binary-and$ ,(car rest) ,(cadr rest)))
        (t `(binary-and$ ,(car rest) (and$ ,@(cdr rest))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc or$
  :parents (or)
  :short "A lazy variant of @(tsee or)."
  :long
  (xdoc::topstring
   (xdoc::p
    "Logically, @('or$') is @(tsee or),
     but in execution an argument is evaluated
     only if no earlier argument is @('t').
     Theorems should be stated in terms of @(tsee or).")
   (xdoc::p
    "The macro expands to an @(tsee mbe)
     whose proof obligation is discharged by @('or-of-t')
     during guard verification.")))

(defmacro binary-or$ (x y)
  `(mbe :logic (or ,x ,y)
        :exec (let ((__3vl_or$_temp ,x))
                (if (eq __3vl_or$_temp t)
                    (mbe :logic (or __3vl_or$_temp ,y)
                         :exec t)
                  (or __3vl_or$_temp ,y)))))

(defmacro or$ (&rest rest)
  (cond ((endp rest) nil)
        ((endp (cdr rest)) `(fix ,(car rest)))
        ((endp (cddr rest)) `(binary-or$ ,(car rest) ,(cadr rest)))
        (t `(binary-or$ ,(car rest) (or$ ,@(cdr rest))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc implies$
  :parents (implies)
  :short "A lazy variant of @(tsee implies)."
  :long
  (xdoc::topstring
   (xdoc::p
    "Logically, @('implies$') is @(tsee implies),
     but in execution the second argument is evaluated
     only if the first is not @('nil').
     Theorems should be stated in terms of @(tsee implies).")
   (xdoc::p
    "The macro expands to an @(tsee mbe)
     whose proof obligation is discharged by @('implies-of-nil')
     during guard verification.")))

(defmacro implies$ (x y)
  `(mbe :logic (implies ,x ,y)
        :exec (let ((__3vl_implies$_temp ,x))
                (if __3vl_implies$_temp
                    (implies __3vl_implies$_temp ,y)
                  (mbe :logic (implies __3vl_implies$_temp ,y)
                       :exec t)))))
