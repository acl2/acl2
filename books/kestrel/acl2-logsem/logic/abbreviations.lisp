; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "syntax")

(include-book "std/util/defprojection" :dir :system)

(local (include-book "std/typed-lists/character-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ logic-abbreviations
  :parents (logic)
  :short "Abbreviations of the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "We capture
     the abbreviations for terms in [PDL:Sections 6 and 7] and
     the abbreviations for formulas in [PDL:Section 5]
     via functions at the meta level
     that expand to values of the term and formula fixtypes.
     [PDL] defines term abbreviations as a binary relation between terms,
     but our approach is more obviously seen to be normalizing;
     the functions have to be defined in the appropriate order.")
   (xdoc::p
    "Although some of the abbreviations correspond to
     the abbreviations for quoted constants in [PDL:Section 7],
     in the logic proper we do not define quoted constants explicitly;
     we will do so when we define the mapping
     from translated terms to the core logic syntax."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-listof ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee list) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "We add @('of') to the name to avoid
     an XDOC conflict with the @(tsee lterm-list) fixtype."))
  (cond ((endp args) (lterm-nil))
        (t (lterm-cons (car args) (lterm-listof (cdr args)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-listof$ (&rest args)
  :short "The variadic @(tsee list) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee lterm-listof)."))
  `(lterm-listof (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-add ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee +) abbreviation."
  (cond ((endp args) (lterm-zero))
        ((endp (cdr args)) (lterm-binary-+ (lterm-zero) (car args)))
        ((endp (cddr args)) (lterm-binary-+ (car args) (cadr args)))
        (t (lterm-binary-+ (car args) (lterm-add (cdr args)))))
  :verify-guards :after-returns
  :hooks
  ((:fix :hints (("Goal" :induct t :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-add$ (&rest args)
  :short "The variadic @(tsee +) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee lterm-add)."))
  `(lterm-add (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-mul ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee *) abbreviation."
  (cond ((endp args) (lterm-one))
        ((endp (cdr args)) (lterm-binary-* (lterm-one) (car args)))
        ((endp (cddr args)) (lterm-binary-* (car args) (cadr args)))
        (t (lterm-binary-* (car args) (lterm-mul (cdr args)))))
  :verify-guards :after-returns
  :hooks
  ((:fix :hints (("Goal" :induct t :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-mul$ (&rest args)
  :short "The variadic @(tsee *) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee lterm-mul)."))
  `(lterm-mul (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-neg ((arg ltermp))
  :returns (term ltermp)
  :short "The unary @(tsee -) abbreviation."
  (lterm-unary-- arg))

;;;;;;;;;;;;;;;;;;;;

(define lterm-sub ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "The binary @(tsee -) abbreviation."
  (lterm-binary-+ arg1 (lterm-neg arg2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-inv ((arg ltermp))
  :returns (term ltermp)
  :short "The unary @(tsee /) abbreviation."
  (lterm-unary-/ arg))

;;;;;;;;;;;;;;;;;;;;

(define lterm-div ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "The binary @(tsee /) abbreviation."
  (lterm-binary-* arg1 (lterm-inv arg2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-of-nat ((n natp))
  :returns (term ltermp)
  :short "The natural number abbreviation."
  (cond ((zp n) (lterm-zero))
        ((= n 1) (lterm-one))
        (t (lterm-add$ (lterm-one) (lterm-of-nat (1- n)))))
  :verify-guards :after-returns
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

;;;;;;;;;;;;;;;;;;;;

(define lterm-of-int ((i integerp))
  :returns (term ltermp)
  :short "The integer number abbreviation."
  (b* ((i (ifix i)))
    (if (>= i 0)
        (lterm-of-nat i)
      (lterm-neg (lterm-of-nat (- i))))))

;;;;;;;;;;;;;;;;;;;;

(define lterm-of-rat ((r rationalp))
  :returns (term ltermp)
  :short "The rational number abbreviation."
  (b* ((r (rfix r)))
    (if (= (denominator r) 1)
        (lterm-of-int (numerator r))
      (lterm-div (lterm-of-int (numerator r))
                 (lterm-of-nat (denominator r))))))

;;;;;;;;;;;;;;;;;;;;

(define lterm-of-complex ((re rationalp) (im rationalp))
  :returns (term ltermp)
  :short "The complex number abbreviation."
  (if (= (rfix im) 0)
      (lterm-of-rat re)
    (lterm-complex (lterm-of-rat re) (lterm-of-rat im))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-of-char ((chr characterp))
  :returns (term ltermp)
  :short "The character abbreviation."
  (lterm-code-char (lterm-of-nat (char-code chr))))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection lterm-list-of-char ((x character-listp))
  :returns (terms lterm-listp)
  :short "Lift @(tsee lterm-of-char) to lists."
  (lterm-of-char x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-of-string ((str stringp))
  :returns (term ltermp)
  :short "The string abbreviation."
  (lterm-coerce (lterm-listof (lterm-list-of-char (str::explode str)))
                (lterm-string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-of-symbol ((sym lsymp))
  :returns (term ltermp)
  :short "The symbol abbreviation."
  (lterm-intern-in-package-of-symbol
   (lterm-of-string (lsym->name sym))
   (lterm-pkg-witness (lterm-of-string (lsym->pack sym)))))

;;;;;;;;;;;;;;;;;;;;

(define lterm-t ()
  :returns (term ltermp)
  :short "The symbol @('t')."
  (lterm-of-symbol (lisp-lsym "T")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-and ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee and) abbreviation."
  (cond ((endp args) (lterm-t))
        ((endp (cdr args)) (lterm-fix (car args)))
        (t (lterm-if (car args) (lterm-and (cdr args)) (lterm-nil))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-and$ (&rest args)
  :short "The variadic @(tsee and) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee lterm-and)."))
  `(lterm-and (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-or ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee or) abbreviation."
  (cond ((endp args) (lterm-nil))
        ((endp (cdr args)) (lterm-fix (car args)))
        (t (lterm-if (car args) (car args) (lterm-or (cdr args)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-or$ (&rest args)
  :short "The variadic @(tsee or) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee lterm-or)."))
  `(lterm-or (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-neq ((lhs ltermp) (rhs ltermp))
  :returns (form formp)
  :short "The non-equality abbreviation for formulas."
  (form-not (form-eq lhs rhs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-and ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "The conjunction abbreviation for formulas."
  (form-not (form-or (form-not form1) (form-not form2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-imp ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "The implication abbreviation for formulas."
  (form-or (form-not form1) form2))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-iff ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "The equivalence abbreviation for formulas."
  (form-and (form-imp form1 form2) (form-imp form2 form1)))
