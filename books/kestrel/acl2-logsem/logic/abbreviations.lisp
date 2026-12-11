; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "substitutions")

(include-book "std/strings/decimal" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/typed-lists/character-listp" :dir :system))
(local (include-book "std/typed-lists/string-listp" :dir :system))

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
     the abbreviations for formulas in [PDL:5] and [PDL:9.1], and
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

;;;;;;;;;;;;;;;;;;;;

(std::defprojection lisp-lsym-list ((x string-listp))
  :returns (syms lsym-listp)
  :short "Lift @(tsee lisp-lsym) to lists."
  (lisp-lsym x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define acl2-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logical symbol in the @('ACL2') package."
  (make-lsym :pack "ACL2" :name name))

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
  :hints (("Goal" :in-theory (enable nfix fix)))

  ///

  (defret len-of-lvar-name-nums-from-to
    (equal (len terms)
           (nfix (- (1+ (nfix last)) (nfix first))))
    :hints (("Goal" :induct t :in-theory (enable nfix fix)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define ?c ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('C'),
          in the @('ACL2') package."
  (lvar-name "C"))

;;;;;;;;;;;;;;;;;;;;

(define ?l ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('L'),
          in the @('ACL2') package."
  (lvar-name "L"))

;;;;;;;;;;;;;;;;;;;;

(define ?n ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('N'),
          in the @('ACL2') package."
  (lvar-name "N"))

;;;;;;;;;;;;;;;;;;;;

(define ?p ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('P'),
          in the @('ACL2') package."
  (lvar-name "P"))

;;;;;;;;;;;;;;;;;;;;

(define ?q ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Q'),
          in the @('ACL2') package."
  (lvar-name "Q"))

;;;;;;;;;;;;;;;;;;;;

(define ?r ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('R'),
          in the @('ACL2') package."
  (lvar-name "R"))

;;;;;;;;;;;;;;;;;;;;

(define ?x ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('X'),
          in the @('ACL2') package."
  (lvar-name "X"))

;;;;;;;;;;;;;;;;;;;;

(define ?y ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Y'),
          in the @('ACL2') package."
  (lvar-name "Y"))

;;;;;;;;;;;;;;;;;;;;

(define ?z ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Z'),
          in the @('ACL2') package."
  (lvar-name "Z"))

;;;;;;;;;;;;;;;;;;;;

(define ?x1 ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('X1'),
          in the @('ACL2') package."
  (lvar-name "X1"))

;;;;;;;;;;;;;;;;;;;;

(define ?x2 ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('X2'),
          in the @('ACL2') package."
  (lvar-name "X2"))

;;;;;;;;;;;;;;;;;;;;

(define ?y1 ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Y1'),
          in the @('ACL2') package."
  (lvar-name "Y1"))

;;;;;;;;;;;;;;;;;;;;

(define ?y2 ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Y2'),
          in the @('ACL2') package."
  (lvar-name "Y2"))

;;;;;;;;;;;;;;;;;;;;

(define ?lst ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('LST'),
          in the @('ACL2') package."
  (lvar-name "LST"))

;;;;;;;;;;;;;;;;;;;;

(define ?pkg ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('PKG'),
          in the @('ACL2') package."
  (lvar-name "PKG"))

;;;;;;;;;;;;;;;;;;;;

(define ?pkg-name ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('PKG-NAME'),
          in the @('ACL2') package."
  (lvar-name "PKG-NAME"))

;;;;;;;;;;;;;;;;;;;;

(define ?str ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('STR'),
          in the @('ACL2') package."
  (lvar-name "STR"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .zero ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('0')."
  (lterm-const (lconst-zero)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .one ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('1')."
  (lterm-const (lconst-one)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .nil ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('nil')."
  (lterm-const (lconst-nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .string ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('string')."
  (lterm-const (lconst-string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .acl2-count ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee acl2-count) on a given term."
  (make-lterm-call :func (acl2-lsym "ACL2-COUNT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .acl2-numberp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee acl2-numberp) on a given term."
  (make-lterm-call :func (acl2-lsym "ACL2-NUMBERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .atom ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee atom) on a given term."
  (make-lterm-call :func (lisp-lsym "ATOM") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .bad-atom ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @('bad-atom') on a given term."
  (make-lterm-call :func (acl2-lsym "BAD-ATOM") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .bad-atom<= ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @('bad-atom<=') on two given terms."
  (make-lterm-call :func (acl2-lsym "BAD-ATOM<=") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .binary-+ ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee binary-+) on two given terms."
  (make-lterm-call :func (acl2-lsym "BINARY-+") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .binary-* ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee binary-*) on two given terms."
  (make-lterm-call :func (acl2-lsym "BINARY-*") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .booleanp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee booleanp) on a given term."
  (make-lterm-call :func (acl2-lsym "BOOLEANP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .car ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee car) on a given term."
  (make-lterm-call :func (lisp-lsym "CAR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .cdr ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee cdr) on a given term."
  (make-lterm-call :func (lisp-lsym "CDR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .character-listp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee character-listp) on a given term."
  (make-lterm-call :func (acl2-lsym "CHARACTER-LISTP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .characterp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee characterp) on a given term."
  (make-lterm-call :func (lisp-lsym "CHARACTERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .char-code ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee char-code) on a given term."
  (make-lterm-call :func (lisp-lsym "CHAR-CODE") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .code-char ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee code-char) on a given term."
  (make-lterm-call :func (acl2-lsym "CODE-CHAR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .coerce ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee coerce) on two given terms."
  (make-lterm-call :func (acl2-lsym "COERCE") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .complex ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee complex) on two given terms."
  (make-lterm-call :func (lisp-lsym "COMPLEX") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .complex-rationalp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee complex-rationalp) on a given term."
  (make-lterm-call :func (acl2-lsym "COMPLEX-RATIONALP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .cons ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee cons) on two given terms."
  (make-lterm-call :func (lisp-lsym "CONS") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .consp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee consp) on a given term."
  (make-lterm-call :func (lisp-lsym "CONSP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .denominator ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee denominator) on a given term."
  (make-lterm-call :func (lisp-lsym "DENOMINATOR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .equal ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee equal) on two given terms."
  (make-lterm-call :func (lisp-lsym "EQUAL") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .fix ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee fix) on a given term."
  (make-lterm-call :func (acl2-lsym "FIX") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .if ((term1 ltermp) (term2 ltermp) (term3 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee if) on three given terms."
  (make-lterm-call :func (lisp-lsym "IF") :args (list term1 term2 term3)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .iff ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee iff) on two given terms."
  (make-lterm-call :func (acl2-lsym "IFF") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .imagpart ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee imagpart) on a given term."
  (make-lterm-call :func (lisp-lsym "IMAGPART") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .implies ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee implies) on two given terms."
  (make-lterm-call :func (acl2-lsym "IMPLIES") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .integer-abs ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @('integer-abs') on a given term."
  (make-lterm-call :func (acl2-lsym "INTEGER-ABS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .integerp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee integerp) on a given term."
  (make-lterm-call :func (lisp-lsym "INTEGERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .intern-in-package-of-symbol ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee intern-in-package-of-symbol) on two given terms."
  (make-lterm-call :func (acl2-lsym "INTERN-IN-PACKAGE-OF-SYMBOL")
                   :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .len ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee len) on a given term."
  (make-lterm-call :func (acl2-lsym "LEN") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .length ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee length) on a given term."
  (make-lterm-call :func (lisp-lsym "LENGTH") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .< ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee <) on two given terms."
  (make-lterm-call :func (lisp-lsym "<") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .make-character-list ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee make-character-list) on a given term."
  (make-lterm-call :func (acl2-lsym "MAKE-CHARACTER-LIST") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .member-equal ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee member-equal) on two given terms."
  (make-lterm-call :func (acl2-lsym "MEMBER-EQUAL") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .member-symbol-name ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @('member-symbol-name') on two given terms."
  (make-lterm-call :func (acl2-lsym "MEMBER-SYMBOL-NAME")
                   :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .natp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee natp) on a given term."
  (make-lterm-call :func (acl2-lsym "NATP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .no-duplicatesp-equal ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee no-duplicatesp-equal) on a given term."
  (make-lterm-call :func (acl2-lsym "NO-DUPLICATESP-EQUAL") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .not ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee not) on a given term."
  (make-lterm-call :func (lisp-lsym "NOT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection .not-list ((x lterm-listp))
  :returns (calls lterm-listp)
  :short "Lift @(tsee .not) to lists."
  (.not x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .numerator ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee numerator) on a given term."
  (make-lterm-call :func (lisp-lsym "NUMERATOR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-finp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o-finp) on a given term."
  (make-lterm-call :func (acl2-lsym "O-FINP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-first-coeff ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o-first-coeff) on a given term."
  (make-lterm-call :func (acl2-lsym "O-FIRST-COEFF") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-first-expt ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o-first-expt) on a given term."
  (make-lterm-call :func (acl2-lsym "O-FIRST-EXPT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o< ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o<) on two given terms."
  (make-lterm-call :func (acl2-lsym "O<") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-p ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o-p) on a given term."
  (make-lterm-call :func (acl2-lsym "O-P") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-rst ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee o-rst) on a given term."
  (make-lterm-call :func (acl2-lsym "O-RST") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .pkg-imports ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee pkg-imports) on a given term."
  (make-lterm-call :func (acl2-lsym "PKG-IMPORTS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .pkg-witness ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee pkg-witness) on a given term."
  (make-lterm-call :func (acl2-lsym "PKG-WITNESS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .posp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee posp) on a given term."
  (make-lterm-call :func (acl2-lsym "POSP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .rationalp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee rationalp) on a given term."
  (make-lterm-call :func (lisp-lsym "RATIONALP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .realpart ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee realpart) on a given term."
  (make-lterm-call :func (lisp-lsym "REALPART") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .stringp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee stringp) on a given term."
  (make-lterm-call :func (lisp-lsym "STRINGP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbol-listp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee symbol-listp) on a given term."
  (make-lterm-call :func (acl2-lsym "SYMBOL-LISTP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbol-name ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee symbol-name) on a given term."
  (make-lterm-call :func (lisp-lsym "SYMBOL-NAME") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbolp ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee symbolp) on a given term."
  (make-lterm-call :func (lisp-lsym "SYMBOLP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbol-package-name ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee symbol-package-name) on a given term."
  (make-lterm-call :func (acl2-lsym "SYMBOL-PACKAGE-NAME") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .unary-- ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee unary--) on a given term."
  (make-lterm-call :func (acl2-lsym "UNARY--") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .unary-/ ((term ltermp))
  :returns (call ltermp)
  :short "The logical term that is
          a call of @(tsee unary-/) on a given term."
  (make-lterm-call :func (acl2-lsym "UNARY-/") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .list ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee list) abbreviation."
  (cond ((endp args) (.nil))
        (t (.cons (car args) (.list (cdr args)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .list$ (&rest args)
  :short "The variadic @(tsee list) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .list)."))
  `(.list (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .add ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee +) abbreviation."
  (cond ((endp args) (.zero))
        ((endp (cdr args)) (.binary-+ (.zero) (car args)))
        ((endp (cddr args)) (.binary-+ (car args) (cadr args)))
        (t (.binary-+ (car args) (.add (cdr args)))))
  :verify-guards :after-returns
  :hooks
  ((:fix :hints (("Goal" :induct t :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .add$ (&rest args)
  :short "The variadic @(tsee +) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .add)."))
  `(.add (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .mul ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee *) abbreviation."
  (cond ((endp args) (.one))
        ((endp (cdr args)) (.binary-* (.one) (car args)))
        ((endp (cddr args)) (.binary-* (car args) (cadr args)))
        (t (.binary-* (car args) (.mul (cdr args)))))
  :verify-guards :after-returns
  :hooks
  ((:fix :hints (("Goal" :induct t :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .mul$ (&rest args)
  :short "The variadic @(tsee *) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .mul)."))
  `(.mul (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .neg ((arg ltermp))
  :returns (term ltermp)
  :short "The unary @(tsee -) abbreviation."
  (.unary-- arg))

;;;;;;;;;;;;;;;;;;;;

(define .sub ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "The binary @(tsee -) abbreviation."
  (.binary-+ arg1 (.neg arg2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .inv ((arg ltermp))
  :returns (term ltermp)
  :short "The unary @(tsee /) abbreviation."
  (.unary-/ arg))

;;;;;;;;;;;;;;;;;;;;

(define .div ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "The binary @(tsee /) abbreviation."
  (.binary-* arg1 (.inv arg2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-nat ((n natp))
  :returns (term ltermp)
  :short "The quoted natural number abbreviation."
  (cond ((zp n) (.zero))
        ((= n 1) (.one))
        (t (.add$ (.one) (quote-nat (1- n)))))
  :verify-guards :after-returns
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

;;;;;;;;;;;;;;;;;;;;

(define quote-int ((i integerp))
  :returns (term ltermp)
  :short "The quoted integer number abbreviation."
  (b* ((i (ifix i)))
    (if (>= i 0)
        (quote-nat i)
      (.neg (quote-nat (- i))))))

;;;;;;;;;;;;;;;;;;;;

(define quote-rat ((r rationalp))
  :returns (term ltermp)
  :short "The quoted rational number abbreviation."
  (b* ((r (rfix r)))
    (if (= (denominator r) 1)
        (quote-int (numerator r))
      (.div (quote-int (numerator r))
            (quote-nat (denominator r))))))

;;;;;;;;;;;;;;;;;;;;

(define quote-complex ((re rationalp) (im rationalp))
  :returns (term ltermp)
  :short "The quoted complex number abbreviation."
  (if (= (rfix im) 0)
      (quote-rat re)
    (.complex (quote-rat re) (quote-rat im))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-char ((chr characterp))
  :returns (term ltermp)
  :short "The quoted character abbreviation."
  (.code-char (quote-nat (char-code chr))))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection quote-char-list ((x character-listp))
  :returns (terms lterm-listp)
  :short "Lift @(tsee quote-char) to lists."
  (quote-char x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-string ((str stringp))
  :returns (term ltermp)
  :short "The quoted string abbreviation."
  (.coerce (.list (quote-char-list (str::explode str)))
           (.string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-symbol ((sym lsymp))
  :returns (term ltermp)
  :short "The quoted symbol abbreviation."
  (.intern-in-package-of-symbol
   (quote-string (lsym->name sym))
   (.pkg-witness (quote-string (lsym->pack sym)))))

;;;;;;;;;;

(std::defprojection quote-symbol-list ((x lsym-listp))
  :returns (terms lterm-listp)
  :short "Lift @(tsee quote-symbol) to lists."
  (quote-symbol x))

;;;;;;;;;;;;;;;;;;;;

(define qsym-nil ()
  :returns (term ltermp)
  :short "The symbol @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is syntactically different from the logical constant @(tsee .nil),
     but semantically equal to it, via @(tsee axiom-nil-symbol)."))
  (quote-symbol (lisp-lsym "NIL")))

;;;;;;;;;;;;;;;;;;;;

(define qsym-string ()
  :returns (term ltermp)
  :short "The symbol @('string')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is syntactically different from the logical constant @(tsee .string),
     but semantically equal to it, via @(tsee axiom-string-symbol)."))
  (quote-symbol (lisp-lsym "STRING")))

;;;;;;;;;;;;;;;;;;;;

(define qsym-list ()
  :returns (term ltermp)
  :short "The symbol @('list')."
  (quote-symbol (lisp-lsym "LIST")))

;;;;;;;;;;;;;;;;;;;;

(define .t ()
  :returns (term ltermp)
  :short "The symbol @('t')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is similar to
     @(tsee qsym-nil), @(tsee qsym-string), and @(tsee qsym-list).
     Thus, a uniform name for this function would be @('qsym-t').
     However, given the pervasiveness of @('t'),
     we prefer the shorter name @('.t'), which mirrors @(tsee .nil),
     even though, unlike the latter, this is not a logical constant.
     The shorter name also matches [PDL:7],
     where @('t') abbreviates @('\'t'),
     just as @('nil') abbreviates @('\'nil')."))
  (quote-symbol (lisp-lsym "T")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .and ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee and) abbreviation."
  (cond ((endp args) (.t))
        ((endp (cdr args)) (lterm-fix (car args)))
        (t (.if (car args) (.and (cdr args)) (.nil))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .and$ (&rest args)
  :short "The variadic @(tsee and) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .and)."))
  `(.and (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .or ((args lterm-listp))
  :returns (term ltermp)
  :short "The @(tsee or) abbreviation."
  (cond ((endp args) (.nil))
        ((endp (cdr args)) (lterm-fix (car args)))
        (t (.if (car args) (car args) (.or (cdr args)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .or$ (&rest args)
  :short "The variadic @(tsee or) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .or)."))
  `(.or (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .<= ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "The @(tsee <=) abbreviation."
  (.not (.< arg2 arg1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .>= ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "The @(tsee >=) abbreviation."
  (.not (.< arg1 arg2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .caar ((arg ltermp))
  :returns (term ltermp)
  :short "The @(tsee caar) abbreviation."
  (.car (.car arg)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .cdar ((arg ltermp))
  :returns (term ltermp)
  :short "The @(tsee cdar) abbreviation."
  (.cdr (.car arg)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .let ((binds lsubstp) (body ltermp))
  :returns (term ltermp)
  :short "The @(tsee let) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bindings are given as a substitution,
     which is applied to the body [PDL:6]."))
  (lterm-subst binds body))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-neq ((lhs ltermp) (rhs ltermp))
  :returns (form formp)
  :short "The non-equality abbreviation for formulas."
  (form-not (form-eq lhs rhs)))

;;;;;;;;;;;;;;;;;;;;

(define form-and ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "The conjunction abbreviation for formulas."
  (form-not (form-or (form-not form1) (form-not form2))))

;;;;;;;;;;;;;;;;;;;;

(define form-imp ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "The implication abbreviation for formulas."
  (form-or (form-not form1) form2))

;;;;;;;;;;

(define form-imp-list ((antecedents form-listp) (consequent formp))
  :returns (form formp)
  :short "The chained implication abbreviation for formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a right-associated nest of implications
     from the antecedents to the consequent.
     If there are no antecedents, it is just the consequent."))
  (cond ((endp antecedents) (form-fix consequent))
        (t (form-imp (car antecedents)
                     (form-imp-list (cdr antecedents) consequent))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(define form-iff ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "The equivalence abbreviation for formulas."
  (form-and (form-imp form1 form2) (form-imp form2 form1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-term ((term ltermp))
  :returns (form formp)
  :short "Lift a term to a formula."
  :long
  (xdoc::topstring
   (xdoc::p
    "This captures the abbreviation that a term @($t$)
     stands for the formula @($t \\neq \\mathtt{NIL}$)
     [PDL:9.1]."))
  (form-neq term (.nil)))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection form-term-list ((x lterm-listp))
  :returns (forms form-listp)
  :short "Lift @(tsee form-term) to lists."
  (form-term x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-eq-list ((lhsides lterm-listp) (rhsides lterm-listp))
  :guard (equal (len lhsides) (len rhsides))
  :returns (forms form-listp)
  :short "List of equality formulas from two lists of terms of the same length."
  (cond ((endp lhsides) nil)
        ((endp rhsides) (impossible))
        (t (cons (form-eq (car lhsides) (car rhsides))
                 (form-eq-list (cdr lhsides) (cdr rhsides))))))
