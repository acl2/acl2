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

(include-book "std/strings/decimal" :dir :system)
(include-book "std/util/defprojection" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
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
     the abbreviations for terms in [PDL:6] and [PDL:7],
     the abbreviations for formulas in [PDL:5], and
     some additional abbreviations for conciseness and readability,
     via functions at the meta level
     that expand to values of the syntax fixtypes.
     [PDL] defines term abbreviations as a binary relation between terms,
     but our approach is more obviously seen to be normalizing;
     the functions have to be defined in the appropriate order.")
   (xdoc::p
    "Although some of the abbreviations correspond to
     the abbreviations for quoted constants in [PDL:7],
     in the logic proper we do not define quoted constants explicitly;
     we will do so when we define the mapping
     from translated terms to the core logic syntax."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lisp-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logical symbol in the @('COMMON-LISP') package."
  (make-lsym :pack "COMMON-LISP" :name name))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define acl2-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logical symbol in the @('ACL2') package."
  (make-lsym :pack "ACL2" :name name))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-zero ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('0')."
  (lterm-const (lconst-zero)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-one ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('1')."
  (lterm-const (lconst-one)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-nil ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('nil')."
  (lterm-const (lconst-nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-string ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('string')."
  (lterm-const (lconst-string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lvar-name ((name stringp))
  :returns (term ltermp)
  :short "The logical term that is
          the variable with the given name,
          in the @('ACL2') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name of this function does not mention the @('ACL2') package,
     but we only need to build variables in that package,
     for the purpose of formalizing the logic of ACL2;
     so we keep the name of this function shorter."))
  (lterm-var (acl2-lsym name)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lvar-name-num ((name stringp) (num natp))
  :returns (term ltermp)
  :short "The logical term that is
          the variable with the given name followed by the given natural number,
          in the @('ACL2') package."
  (lterm-var (acl2-lsym (str::cat name (str::nat-to-dec-string (nfix num))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lvar-name-nums-from-to ((name stringp) (first natp) (last natp))
  :returns (terms lterm-listp)
  :short "The list of logical terms that are
          the variables with the given name
          followed by the natural numbers in a given range,
          in the @('ACL2') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "The range is between @('first') and @('last'), both inclusive.
     The terms are generated in order, from @('first') to @('last').
     If @('first') exceeds @('last'), we return the empty list."))
  (cond ((> (nfix first) (nfix last)) nil)
        (t (cons (lvar-name-num name first)
                 (lvar-name-nums-from-to name (1+ (nfix first)) last))))
  :measure (nfix (- (1+ (nfix last)) (nfix first)))
  :hints (("Goal" :in-theory (enable nfix fix))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lvar-p ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('P'),
          in the @('ACL2') package."
  (lvar-name "P"))

;;;;;;;;;;;;;;;;;;;;

(define lvar-q ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Q'),
          in the @('ACL2') package."
  (lvar-name "Q"))

;;;;;;;;;;;;;;;;;;;;

(define lvar-x ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('X'),
          in the @('ACL2') package."
  (lvar-name "X"))

;;;;;;;;;;;;;;;;;;;;

(define lvar-y ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Y'),
          in the @('ACL2') package."
  (lvar-name "Y"))

;;;;;;;;;;;;;;;;;;;;

(define lvar-z ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Z'),
          in the @('ACL2') package."
  (lvar-name "Z"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-acl2-numberp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee acl2-numberp) on a given term."
  (make-lterm-call :func (acl2-lsym "ACL2-NUMBERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-binary-+ ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee binary-+) on two given terms."
  (make-lterm-call :func (acl2-lsym "BINARY-+") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-binary-* ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee binary-*) on two given terms."
  (make-lterm-call :func (acl2-lsym "BINARY-*") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-booleanp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee booleanp) on a given term."
  (make-lterm-call :func (acl2-lsym "BOOLEANP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-characterp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee characterp) on a given term."
  (make-lterm-call :func (lisp-lsym "CHARACTERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-code-char ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee code-char) on a given term."
  (make-lterm-call :func (acl2-lsym "CODE-CHAR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-coerce ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee coerce) on two given terms."
  (make-lterm-call :func (acl2-lsym "COERCE") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-complex ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee complex) on two given terms."
  (make-lterm-call :func (lisp-lsym "COMPLEX") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-complex-rationalp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee complex-rationalp) on a given term."
  (make-lterm-call :func (acl2-lsym "COMPLEX-RATIONALP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-cons ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee cons) on two given terms."
  (make-lterm-call :func (lisp-lsym "CONS") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-consp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee consp) on a given term."
  (make-lterm-call :func (lisp-lsym "CONSP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-equal ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee equal) on two given terms."
  (make-lterm-call :func (lisp-lsym "EQUAL") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-fixof ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee fix) on a given term."
  :long
  (xdoc::topstring
   (xdoc::p
    "We add @('of') to the name to avoid
     a conflict with the @(tsee lterm-fix) fixer."))
  (make-lterm-call :func (acl2-lsym "FIX") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-if ((term1 ltermp) (term2 ltermp) (term3 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee if) on three given terms."
  (make-lterm-call :func (lisp-lsym "IF") :args (list term1 term2 term3)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-iff ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee iff) on two given terms."
  (make-lterm-call :func (acl2-lsym "IFF") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-implies ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee implies) on two given terms."
  (make-lterm-call :func (acl2-lsym "IMPLIES") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-integerp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee integerp) on a given term."
  (make-lterm-call :func (lisp-lsym "INTEGERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-intern-in-package-of-symbol ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee intern-in-package-of-symbol) on two given terms."
  (make-lterm-call :func (acl2-lsym "INTERN-IN-PACKAGE-OF-SYMBOL")
                   :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-< ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee <) on two given terms."
  (make-lterm-call :func (lisp-lsym "<") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-not ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee not) on a given term."
  (make-lterm-call :func (lisp-lsym "NOT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-pkg-witness ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee pkg-witness) on a given term."
  (make-lterm-call :func (acl2-lsym "PKG-WITNESS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-o< ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o<) on two given terms."
  (make-lterm-call :func (acl2-lsym "O<") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-o-p ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o-p) on a given term."
  (make-lterm-call :func (acl2-lsym "O-P") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-rationalp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee rationalp) on a given term."
  (make-lterm-call :func (lisp-lsym "RATIONALP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-stringp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee stringp) on a given term."
  (make-lterm-call :func (lisp-lsym "STRINGP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-symbolp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee symbolp) on a given term."
  (make-lterm-call :func (lisp-lsym "SYMBOLP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-unary-- ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee unary--) on a given term."
  (make-lterm-call :func (acl2-lsym "UNARY--") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-unary-/ ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee unary-/) on a given term."
  (make-lterm-call :func (acl2-lsym "UNARY-/") :args (list term)))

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
