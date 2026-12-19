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
     via functions and macros at the meta level
     that expand to values of the syntax fixtypes.
     [PDL] defines term abbreviations as a binary relation between terms,
     but our approach is more obviously seen to be normalizing;
     the functions and macros have to be defined in the appropriate order.")
   (xdoc::p
    "Although some of the abbreviations correspond to
     the abbreviations for quoted constants in [PDL:7],
     in the logic proper we do not define quoted constants explicitly;
     we will do so when we define the mapping
     from translated terms to the logic syntax.")
   (xdoc::p
    "To increase readability, we use certain naming schemes for abbreviations.
     We name the meta functions and macros
     that abbreviate (calls of) ACL2 functions and macros
     like the corresponding ACL2 function and macro names with a preceding dot,
     e.g. @(tsee .binary-+) for @(tsee binary-+) and @(tsee .+) for @(tsee +).
     We use this dot notation also
     for the four terms that are constants (e.g. @(tsee .nil)),
     as well as for the pervasive symbol @('t') (i.e. @(tsee .t)).
     For variables, we use names that start with a question mark,
     e.g. @(tsee ?x) for the variable @('x');
     variables and functions/macros are in separate name spaces.
     The abbreviations for constants, variables and @('t')
     are nullary meta functions, to be enclosed in parentheses,
     e.g. @('(.nil)') and @('(?x)'),
     which in ACL2 are just written as @('nil') and @('x').
     For some abbreviations we have
     a variadic meta macro and a unary meta function,
     the latter taking a list of terms;
     the meta function has the same name as the meta macro
     with an ending @('$'), e.g. @(tsee .or$) and @(tsee .or).
     For quoted constant abbreviations,
     we use meta functions @('quote-...'),
     and nullary meta functions @('qsym-...') for certain quoted symbols."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lisp-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logic symbol in the @('COMMON-LISP') package."
  (make-lsym :pack "COMMON-LISP" :name name))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection lisp-lsym-list ((x string-listp))
  :returns (syms lsym-listp)
  :short "Lift @(tsee lisp-lsym) to lists."
  (lisp-lsym x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define acl2-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logic symbol in the @('ACL2') package."
  (make-lsym :pack "ACL2" :name name))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lvar-name ((name stringp))
  :returns (term ltermp)
  :short "The variable in the @('ACL2') package with the given name."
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
  :short "The variable in the @('ACL2') package with
          the given name followed by the given number."
  (lterm-var (acl2-lsym (str::cat name (str::nat-to-dec-string (nfix num))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lvar-name-nums-from-to ((name stringp) (first natp) (last natp))
  :returns (terms lterm-listp)
  :short "The variables in the @('ACL2') package with
          the given name followed by the numbers in a given range."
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
  :short "The variable @('C') in the @('ACL2') package."
  (lvar-name "C"))

;;;;;;;;;;;;;;;;;;;;

(define ?l ()
  :returns (term ltermp)
  :short "The variable @('L') in the @('ACL2') package."
  (lvar-name "L"))

;;;;;;;;;;;;;;;;;;;;

(define ?n ()
  :returns (term ltermp)
  :short "The variable @('N') in the @('ACL2') package."
  (lvar-name "N"))

;;;;;;;;;;;;;;;;;;;;

(define ?p ()
  :returns (term ltermp)
  :short "The variable @('P') in the @('ACL2') package."
  (lvar-name "P"))

;;;;;;;;;;;;;;;;;;;;

(define ?q ()
  :returns (term ltermp)
  :short "The variable @('Q') in the @('ACL2') package."
  (lvar-name "Q"))

;;;;;;;;;;;;;;;;;;;;

(define ?r ()
  :returns (term ltermp)
  :short "The variable @('R') in the @('ACL2') package."
  (lvar-name "R"))

;;;;;;;;;;;;;;;;;;;;

(define ?x ()
  :returns (term ltermp)
  :short "The variable @('X') in the @('ACL2') package."
  (lvar-name "X"))

;;;;;;;;;;;;;;;;;;;;

(define ?y ()
  :returns (term ltermp)
  :short "The variable @('Y') in the @('ACL2') package."
  (lvar-name "Y"))

;;;;;;;;;;;;;;;;;;;;

(define ?z ()
  :returns (term ltermp)
  :short "The variable @('Z') in the @('ACL2') package."
  (lvar-name "Z"))

;;;;;;;;;;;;;;;;;;;;

(define ?x1 ()
  :returns (term ltermp)
  :short "The variable @('X1') in the @('ACL2') package."
  (lvar-name "X1"))

;;;;;;;;;;;;;;;;;;;;

(define ?x2 ()
  :returns (term ltermp)
  :short "The variable @('X2') in the @('ACL2') package."
  (lvar-name "X2"))

;;;;;;;;;;;;;;;;;;;;

(define ?y1 ()
  :returns (term ltermp)
  :short "The variable @('Y1') in the @('ACL2') package."
  (lvar-name "Y1"))

;;;;;;;;;;;;;;;;;;;;

(define ?y2 ()
  :returns (term ltermp)
  :short "The variable @('Y2') in the @('ACL2') package."
  (lvar-name "Y2"))

;;;;;;;;;;;;;;;;;;;;

(define ?lst ()
  :returns (term ltermp)
  :short "The variable @('LST') in the @('ACL2') package."
  (lvar-name "LST"))

;;;;;;;;;;;;;;;;;;;;

(define ?pkg ()
  :returns (term ltermp)
  :short "The variable @('PKG') in the @('ACL2') package."
  (lvar-name "PKG"))

;;;;;;;;;;;;;;;;;;;;

(define ?pkg-name ()
  :returns (term ltermp)
  :short "The variable @('PKG-NAME') in the @('ACL2') package."
  (lvar-name "PKG-NAME"))

;;;;;;;;;;;;;;;;;;;;

(define ?str ()
  :returns (term ltermp)
  :short "The variable @('STR') in the @('ACL2') package."
  (lvar-name "STR"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .zero ()
  :returns (term ltermp)
  :short "The constant @('0')."
  (lterm-const (lconst-zero)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .one ()
  :returns (term ltermp)
  :short "The constant @('1')."
  (lterm-const (lconst-one)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .nil ()
  :returns (term ltermp)
  :short "The constant @('nil')."
  (lterm-const (lconst-nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .string ()
  :returns (term ltermp)
  :short "The constant @('string')."
  (lterm-const (lconst-string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .acl2-count ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee acl2-count) on a term."
  (make-lterm-call :func (acl2-lsym "ACL2-COUNT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .acl2-numberp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee acl2-numberp) on a term."
  (make-lterm-call :func (acl2-lsym "ACL2-NUMBERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .atom ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee atom) on a term."
  (make-lterm-call :func (lisp-lsym "ATOM") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .bad-atom ((term ltermp))
  :returns (call ltermp)
  :short "A call of @('bad-atom') on a term."
  (make-lterm-call :func (acl2-lsym "BAD-ATOM") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .bad-atom<= ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @('bad-atom<=') on two terms."
  (make-lterm-call :func (acl2-lsym "BAD-ATOM<=") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .binary-+ ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee binary-+) on two terms."
  (make-lterm-call :func (acl2-lsym "BINARY-+") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .binary-* ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee binary-*) on two terms."
  (make-lterm-call :func (acl2-lsym "BINARY-*") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .booleanp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee booleanp) on a term."
  (make-lterm-call :func (acl2-lsym "BOOLEANP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .car ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee car) on a term."
  (make-lterm-call :func (lisp-lsym "CAR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .cdr ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee cdr) on a term."
  (make-lterm-call :func (lisp-lsym "CDR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .character-listp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee character-listp) on a term."
  (make-lterm-call :func (acl2-lsym "CHARACTER-LISTP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .characterp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee characterp) on a term."
  (make-lterm-call :func (lisp-lsym "CHARACTERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .char-code ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee char-code) on a term."
  (make-lterm-call :func (lisp-lsym "CHAR-CODE") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .code-char ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee code-char) on a term."
  (make-lterm-call :func (acl2-lsym "CODE-CHAR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .coerce ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee coerce) on two terms."
  (make-lterm-call :func (acl2-lsym "COERCE") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .complex ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee complex) on two terms."
  (make-lterm-call :func (lisp-lsym "COMPLEX") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .complex-rationalp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee complex-rationalp) on a term."
  (make-lterm-call :func (acl2-lsym "COMPLEX-RATIONALP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .cons ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee cons) on two terms."
  (make-lterm-call :func (lisp-lsym "CONS") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .consp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee consp) on a term."
  (make-lterm-call :func (lisp-lsym "CONSP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .denominator ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee denominator) on a term."
  (make-lterm-call :func (lisp-lsym "DENOMINATOR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .equal ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee equal) on two terms."
  (make-lterm-call :func (lisp-lsym "EQUAL") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .fix ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee fix) on a term."
  (make-lterm-call :func (acl2-lsym "FIX") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .if ((term1 ltermp) (term2 ltermp) (term3 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee if) on three terms."
  (make-lterm-call :func (lisp-lsym "IF") :args (list term1 term2 term3)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .iff ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee iff) on two terms."
  (make-lterm-call :func (acl2-lsym "IFF") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .imagpart ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee imagpart) on a term."
  (make-lterm-call :func (lisp-lsym "IMAGPART") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .implies ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee implies) on two terms."
  (make-lterm-call :func (acl2-lsym "IMPLIES") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .integer-abs ((term ltermp))
  :returns (call ltermp)
  :short "A call of @('integer-abs') on a term."
  (make-lterm-call :func (acl2-lsym "INTEGER-ABS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .integerp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee integerp) on a term."
  (make-lterm-call :func (lisp-lsym "INTEGERP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .intern-in-package-of-symbol ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee intern-in-package-of-symbol) on two terms."
  (make-lterm-call :func (acl2-lsym "INTERN-IN-PACKAGE-OF-SYMBOL")
                   :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .len ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee len) on a term."
  (make-lterm-call :func (acl2-lsym "LEN") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .length ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee length) on a term."
  (make-lterm-call :func (lisp-lsym "LENGTH") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .< ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee <) on two terms."
  (make-lterm-call :func (lisp-lsym "<") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .make-character-list ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee make-character-list) on a term."
  (make-lterm-call :func (acl2-lsym "MAKE-CHARACTER-LIST") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .member-equal ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee member-equal) on two terms."
  (make-lterm-call :func (acl2-lsym "MEMBER-EQUAL") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .member-symbol-name ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @('member-symbol-name') on two terms."
  (make-lterm-call :func (acl2-lsym "MEMBER-SYMBOL-NAME")
                   :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .natp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee natp) on a term."
  (make-lterm-call :func (acl2-lsym "NATP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .no-duplicatesp-equal ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee no-duplicatesp-equal) on a term."
  (make-lterm-call :func (acl2-lsym "NO-DUPLICATESP-EQUAL") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .not ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee not) on a term."
  (make-lterm-call :func (lisp-lsym "NOT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection .not-list ((x lterm-listp))
  :returns (calls lterm-listp)
  :short "Lift @(tsee .not) to lists."
  (.not x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .numerator ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee numerator) on a term."
  (make-lterm-call :func (lisp-lsym "NUMERATOR") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-finp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee o-finp) on a term."
  (make-lterm-call :func (acl2-lsym "O-FINP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-first-coeff ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee o-first-coeff) on a term."
  (make-lterm-call :func (acl2-lsym "O-FIRST-COEFF") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-first-expt ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee o-first-expt) on a term."
  (make-lterm-call :func (acl2-lsym "O-FIRST-EXPT") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o< ((term1 ltermp) (term2 ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee o<) on two terms."
  (make-lterm-call :func (acl2-lsym "O<") :args (list term1 term2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-p ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee o-p) on a term."
  (make-lterm-call :func (acl2-lsym "O-P") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .o-rst ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee o-rst) on a term."
  (make-lterm-call :func (acl2-lsym "O-RST") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .pkg-imports ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee pkg-imports) on a term."
  (make-lterm-call :func (acl2-lsym "PKG-IMPORTS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .pkg-witness ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee pkg-witness) on a term."
  (make-lterm-call :func (acl2-lsym "PKG-WITNESS") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .posp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee posp) on a term."
  (make-lterm-call :func (acl2-lsym "POSP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .rationalp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee rationalp) on a term."
  (make-lterm-call :func (lisp-lsym "RATIONALP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .realpart ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee realpart) on a term."
  (make-lterm-call :func (lisp-lsym "REALPART") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .stringp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee stringp) on a term."
  (make-lterm-call :func (lisp-lsym "STRINGP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbol-listp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee symbol-listp) on a term."
  (make-lterm-call :func (acl2-lsym "SYMBOL-LISTP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbol-name ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee symbol-name) on a term."
  (make-lterm-call :func (lisp-lsym "SYMBOL-NAME") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbolp ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee symbolp) on a term."
  (make-lterm-call :func (lisp-lsym "SYMBOLP") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .symbol-package-name ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee symbol-package-name) on a term."
  (make-lterm-call :func (acl2-lsym "SYMBOL-PACKAGE-NAME") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .unary-- ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee unary--) on a term."
  (make-lterm-call :func (acl2-lsym "UNARY--") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .unary-/ ((term ltermp))
  :returns (call ltermp)
  :short "A call of @(tsee unary-/) on a term."
  (make-lterm-call :func (acl2-lsym "UNARY-/") :args (list term)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .list$ ((args lterm-listp))
  :returns (term ltermp)
  :short "A call of the @(tsee list) macro on a list of terms."
  (cond ((endp args) (.nil))
        (t (.cons (car args) (.list$ (cdr args)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .list (&rest args)
  :short "The variadic @(tsee list) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .list$)."))
  `(.list$ (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .+$ ((args lterm-listp))
  :returns (term ltermp)
  :short "A call of the @(tsee +) macro on a list of terms."
  (cond ((endp args) (.zero))
        ((endp (cdr args)) (.binary-+ (.zero) (car args)))
        ((endp (cddr args)) (.binary-+ (car args) (cadr args)))
        (t (.binary-+ (car args) (.+$ (cdr args)))))
  :verify-guards :after-returns
  :hooks
  ((:fix :hints (("Goal" :induct t :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .+ (&rest args)
  :short "The variadic @(tsee +) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .+$)."))
  `(.+$ (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .*$ ((args lterm-listp))
  :returns (term ltermp)
  :short "A call of the @(tsee *) macro on a list of terms."
  (cond ((endp args) (.one))
        ((endp (cdr args)) (.binary-* (.one) (car args)))
        ((endp (cddr args)) (.binary-* (car args) (cadr args)))
        (t (.binary-* (car args) (.*$ (cdr args)))))
  :verify-guards :after-returns
  :hooks
  ((:fix :hints (("Goal" :induct t :in-theory (enable lterm-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .* (&rest args)
  :short "The variadic @(tsee *) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .*$)."))
  `(.*$ (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro+ .- (arg1 &optional (arg2 'nil binary-casep))
  :short "A call of the @(tsee -) macro on one or two terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This expands to @('(.unary-- arg1)') if there is one argument,
     and to @('(.binary-+ arg1 (.unary-- arg2))') if there are two."))
  (if binary-casep
      `(.binary-+ ,arg1 (.unary-- ,arg2))
    `(.unary-- ,arg1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro+ ./ (arg1 &optional (arg2 'nil binary-casep))
  :short "A call of the @(tsee /) macro on one or two terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This expands to @('(.unary-/ arg1)') if there is one argument,
     and to @('(.binary-* arg1 (.unary-/ arg2))') if there are two."))
  (if binary-casep
      `(.binary-* ,arg1 (.unary-/ ,arg2))
    `(.unary-/ ,arg1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-nat ((n natp))
  :returns (term ltermp)
  :short "A quoted natural number."
  (cond ((zp n) (.zero))
        ((= n 1) (.one))
        (t (.+ (.one) (quote-nat (1- n)))))
  :verify-guards :after-returns
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

;;;;;;;;;;;;;;;;;;;;

(define quote-int ((i integerp))
  :returns (term ltermp)
  :short "A quoted integer."
  (b* ((i (ifix i)))
    (if (>= i 0)
        (quote-nat i)
      (.- (quote-nat (- i))))))

;;;;;;;;;;;;;;;;;;;;

(define quote-rat ((r rationalp))
  :returns (term ltermp)
  :short "A quoted rational number."
  (b* ((r (rfix r)))
    (if (= (denominator r) 1)
        (quote-int (numerator r))
      (./ (quote-int (numerator r))
          (quote-nat (denominator r))))))

;;;;;;;;;;;;;;;;;;;;

(define quote-complex ((re rationalp) (im rationalp))
  :returns (term ltermp)
  :short "A quoted complex number."
  (if (= (rfix im) 0)
      (quote-rat re)
    (.complex (quote-rat re) (quote-rat im))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-char ((chr characterp))
  :returns (term ltermp)
  :short "A quoted character."
  (.code-char (quote-nat (char-code chr)))

  ///

  (memoize 'quote-char))

;;;;;;;;;;;;;;;;;;;;

(std::defprojection quote-char-list ((x character-listp))
  :returns (terms lterm-listp)
  :short "Lift @(tsee quote-char) to lists."
  (quote-char x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-string ((str stringp))
  :returns (term ltermp)
  :short "A quoted string."
  (.coerce (.list$ (quote-char-list (str::explode str)))
           (.string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quote-symbol ((sym lsymp))
  :returns (term ltermp)
  :short "A quoted symbol."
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
    "This is syntactically different from the logic constant @(tsee .nil),
     but semantically equal to it, via @(tsee axiom-nil-symbol)."))
  (quote-symbol (lisp-lsym "NIL")))

;;;;;;;;;;;;;;;;;;;;

(define qsym-string ()
  :returns (term ltermp)
  :short "The symbol @('string')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is syntactically different from the logic constant @(tsee .string),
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
     even though, unlike the latter, this is not a logic constant.
     The shorter name also matches [PDL:7],
     where @('t') abbreviates @('\'t'),
     just as @('nil') abbreviates @('\'nil')."))
  (quote-symbol (lisp-lsym "T")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .and$ ((args lterm-listp))
  :returns (term ltermp)
  :short "A call of the @(tsee and) macro on a list of terms."
  (cond ((endp args) (.t))
        ((endp (cdr args)) (lterm-fix (car args)))
        (t (.if (car args) (.and$ (cdr args)) (.nil))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .and (&rest args)
  :short "The variadic @(tsee and) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .and$)."))
  `(.and$ (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .or$ ((args lterm-listp))
  :returns (term ltermp)
  :short "A call of the @(tsee or) macro on a list of terms."
  (cond ((endp args) (.nil))
        ((endp (cdr args)) (lterm-fix (car args)))
        (t (.if (car args) (car args) (.or$ (cdr args)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defmacro+ .or (&rest args)
  :short "The variadic @(tsee or) abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a macro wrapper of @(tsee .or$)."))
  `(.or$ (list ,@args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .<= ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "A call of the @(tsee <=) macro on two terms."
  (.not (.< arg2 arg1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .>= ((arg1 ltermp) (arg2 ltermp))
  :returns (term ltermp)
  :short "A call of the @(tsee >=) macro on two terms."
  (.not (.< arg1 arg2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .caar ((arg ltermp))
  :returns (term ltermp)
  :short "A call of the @(tsee caar) macro on a term."
  (.car (.car arg)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .cdar ((arg ltermp))
  :returns (term ltermp)
  :short "A call of the @(tsee cdar) macro on a term."
  (.cdr (.car arg)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define .let ((binds lsubstp) (body ltermp))
  :returns (term ltermp)
  :short "A call of @(tsee let) on bindings and a body term."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bindings are given as a substitution,
     which is applied to the body [PDL:6]."))
  (lterm-subst binds body))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-or-list ((forms form-listp))
  :guard (consp forms)
  :returns (form formp)
  :short "Disjunction of a non-empty list of formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a right-associated nest of disjunctions
     of the formulas in the list.
     If the list consists of one formula, it is just that formula."))
  (cond ((endp forms) (form-fix (impossible)))
        ((endp (cdr forms)) (form-fix (car forms)))
        (t (form-or (car forms)
                    (form-or-list (cdr forms)))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(define form-neq ((lhs ltermp) (rhs ltermp))
  :returns (form formp)
  :short "Non-equality of two terms."
  (form-not (form-eq lhs rhs)))

;;;;;;;;;;;;;;;;;;;;

(define form-and ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "Conjunction of two formulas."
  (form-not (form-or (form-not form1) (form-not form2))))

;;;;;;;;;;;;;;;;;;;;

(define form-imp ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "Implication between two formulas."
  (form-or (form-not form1) form2))

;;;;;;;;;;

(define form-imp-list ((antecedents form-listp) (consequent formp))
  :returns (form formp)
  :short "Implication from a list of formulas to a formula."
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

;;;;;;;;;;

(define form-imp-set ((antecedents form-setp) (consequent formp))
  :returns (form formp)
  :short "Implication from a set of formulas to a formula."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a right-associated nest of implications
     from the antecedents, in the order of the set, to the consequent.
     If there are no antecedents, it is just the consequent."))
  (cond ((set::emptyp (form-set-fix antecedents)) (form-fix consequent))
        (t (form-imp (set::head antecedents)
                     (form-imp-set (set::tail antecedents) consequent))))
  :prepwork ((local (in-theory (enable emptyp-of-form-set-fix))))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(define form-iff ((form1 formp) (form2 formp))
  :returns (form formp)
  :short "Equivalence between two formulas."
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
