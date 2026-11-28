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

(define lterm-listof ((terms lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee list) abbreviation."
  (cond ((endp terms) (lterm-nil))
        (t (lcall-cons (car terms) (lterm-listof (cdr terms)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-listof$ (&rest args)
  :short "The variadic @(tsee list) abbreviation."
  `(lterm-listof (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-add ((terms lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee +) abbreviation."
  (cond ((endp terms) (lterm-zero))
        ((endp (cdr terms)) (lcall-binary-+ (lterm-zero) (car terms)))
        ((endp (cddr terms)) (lcall-binary-+ (car terms) (cadr terms)))
        (t (lcall-binary-+ (car terms) (lterm-add (cdr terms)))))
  :verify-guards :after-returns
  :hooks ((:fix :hints (("Goal"
                         :induct t
                         :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-add$ (&rest args)
  :short "The variadic @(tsee +) abbreviation."
  `(lterm-add (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-mul ((terms lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee *) abbreviation."
  (cond ((endp terms) (lterm-one))
        ((endp (cdr terms)) (lcall-binary-* (lterm-one) (car terms)))
        ((endp (cddr terms)) (lcall-binary-* (car terms) (cadr terms)))
        (t (lcall-binary-* (car terms) (lterm-mul (cdr terms)))))
  :verify-guards :after-returns
  :hooks ((:fix :hints (("Goal"
                         :induct t
                         :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ lterm-mul$ (&rest args)
  :short "The variadic @(tsee *) abbreviation."
  `(lterm-mul (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-neg ((term ltermp))
  :returns (call ltermp)
  :short "The unary @(tsee -) abbreviation."
  (lcall-unary-- term))

;;;;;;;;;;;;;;;;;;;;

(define lterm-sub ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The binary @(tsee -) abbreviation."
  (lcall-binary-+ term1 (lterm-neg term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-inv ((term ltermp))
  :returns (call ltermp)
  :short "The unary @(tsee /) abbreviation."
  (lcall-unary-/ term))

;;;;;;;;;;;;;;;;;;;;

(define lterm-div ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The binary @(tsee /) abbreviation."
  (lcall-binary-* term1 (lterm-inv term2)))
