; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "xdoc/constructors" :dir :system)

(include-book "value-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "implies-defs")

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
     during guard verification.
     That rule is in
     @('[books]/kestrel/abstract-domains/4vl/and.lisp'),
     which a book using the macro should include,
     typically locally.")))

(defmacro binary-and$ (x y)
  `(mbe :logic (and ,x ,y)
        :exec (let ((__4vl_and$_temp ,x))
                (if __4vl_and$_temp
                    (and __4vl_and$_temp ,y)
                  (mbe :logic (and __4vl_and$_temp ,y)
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
     during guard verification.
     That rule is in
     @('[books]/kestrel/abstract-domains/4vl/or.lisp'),
     which a book using the macro should include,
     typically locally.")))

(defmacro binary-or$ (x y)
  `(mbe :logic (or ,x ,y)
        :exec (let ((__4vl_or$_temp ,x))
                (if (eq __4vl_or$_temp t)
                    (mbe :logic (or __4vl_or$_temp ,y)
                         :exec t)
                  (or __4vl_or$_temp ,y)))))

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
     during guard verification.
     That rule is in
     @('[books]/kestrel/abstract-domains/4vl/implies.lisp'),
     which a book using the macro should include,
     typically locally.")))

(defmacro implies$ (x y)
  `(mbe :logic (implies ,x ,y)
        :exec (let ((__4vl_implies$_temp ,x))
                (if __4vl_implies$_temp
                    (implies __4vl_implies$_temp ,y)
                  (mbe :logic (implies __4vl_implies$_temp ,y)
                       :exec t)))))
