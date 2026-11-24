; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "centaur/fty/top" :dir :system)
(include-book "std/strings/decimal" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(include-book "std/basic/controlled-configuration" :dir :system)
(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ logic-syntax
  :parents (logic)
  :short "Syntax of the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define an (abstract) syntax of the ACL2 logic.
     This corresponds to
     the formal terms in [PDL:Section 4]
     and the formulas in [PDL:Section 5],
     with the following modifications:")
   (xdoc::ul
    (xdoc::li
     "We only consider the first four primitive formal constants
      in [PDL:Table 2],
      because [impl] now has a @(tsee pkg-witness) function
      that plays the role of those witness constants.")
    (xdoc::li
     "Those four constants are represented directly,
      without preceding @(tsee quote)s.
      The mapping from quoted constants to these logic terms
      will be defined elsewhere, as part of the ACL2 logical semantics,
      but not as part of the logic itself.
      As far as the definition of the logic is concerned,
      the @(tsee quote)s are unnecessary.")
    (xdoc::li
     "We put no syntactic restrictions on function and variable symbols,
      because they are not needed to define the logic,
      and belong to the concrete syntax,
      which we plan to formalize as part of the ACL2 logical semantics,
      to connect the surface syntax to the logic."))
   (xdoc::p
    "We also define some functions to express some terms
     more concisely and readably than using the full fixtype constructors."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod lsym
  :short "Fixtype of logical symbols."
  :long
  (xdoc::topstring
   (xdoc::p
    "We do not use ACL2 symbols directly
     because we are at the meta level:
     we define the space of all possible symbols
     that can be used for functions and variables,
     which are more than the symbols available in this meta theory.
     We define a symbol as a pair of a package (name) and a (symbol) name,
     each of which is an ACL2 string.")
   (xdoc::p
    "These are used to represent function and variable symbols.
     The @('pack') component is the @(tsee symbol-package-name);
     the @('name') component is the @(tsee symbol-name)."))
  ((pack string)
   (name string))
  :pred lsymp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist lsym-list
  :short "Fixtype of lists of logical symbols."
  :elt-type lsym
  :true-listp t
  :elementp-of-nil nil
  :pred lsym-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lisp-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logical symbol in the @('COMMON-LISP') package."
  (make-lsym :pack "COMMON-LISP" :name name))

;;;;;;;;;;;;;;;;;;;;

(define acl2-lsym ((name stringp))
  :returns (sym lsymp)
  :short "Build a logical symbol in the @('ACL2') package."
  (make-lsym :pack "ACL2" :name name))

;;;;;;;;;;;;;;;;;;;;

(define acl2-lsym-num ((name stringp) (num natp))
  :returns (sym lsymp)
  :short "Build a logical symbol in the @('ACL2') package
          that ends with a given natural number."
  (acl2-lsym (str::cat name (str::nat-to-dec-string (nfix num)))))

;;;;;;;;;;;;;;;;;;;;

(define acl2-lsym-nums-from-to ((name stringp) (first natp) (last natp))
  :returns (syms lsym-listp)
  :short "Build a list of symbols in the @('ACL2') package
          that end with a range of natural numbers."
  (cond ((> (nfix first) (nfix last)) nil)
        (t (cons (acl2-lsym-num name first)
                 (acl2-lsym-nums-from-to name (1+ (nfix first)) last))))
  :measure (nfix (- (1+ (nfix last)) (nfix first)))
  :hints (("Goal" :in-theory (enable nfix fix))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum lconst
  :short "Fixtype of logical constants."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the first four constants in [PDL:Table 2].
     See @(see logic-syntax) for the rationale."))
  (:zero ())
  (:one ())
  (:nil ())
  (:string ())
  :pred lconstp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes lterms
  :short "Fixtypes of logical terms and lists of terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "These correspond to the formal terms in [PDL:Section 4].
     Note that these are
     neither the untranslated terms
     nor the translated terms
     in [impl];
     we call the ones defined here `logical terms',
     to distinguish them from the others."))

  (fty::deftagsum lterm
    :parents (syntax lterms)
    :short "Fixtype of logical terms."
    (:var ((name lsym)))
    (:const ((const lconst)))
    (:call ((func lsym) (args lterm-list)))
    :pred ltermp)

  (fty::deflist lterm-list
    :parents (syntax lterms)
    :short "Fixtype of lists of logical terms."
    :elt-type lterm
    :true-listp t
    :pred lterm-listp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lterm-zero ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('0')."
  (lterm-const (lconst-zero)))

;;;;;;;;;;;;;;;;;;;;

(define lterm-one ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('1')."
  (lterm-const (lconst-one)))

;;;;;;;;;;;;;;;;;;;;

(define lterm-nil ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('nil')."
  (lterm-const (lconst-nil)))

;;;;;;;;;;;;;;;;;;;;

(define lterm-string ()
  :returns (term ltermp)
  :short "The logical term that is the constant @('string')."
  (lterm-const (lconst-string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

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

;;;;;;;;;;;;;;;;;;;;

(define lvar-name-num ((name stringp) (num natp))
  :returns (term ltermp)
  :short "The logical term that is
          the variable with the given name followed by the given natural number,
          in the @('ACL2') package."
  (lterm-var (acl2-lsym (str::cat name (str::nat-to-dec-string (nfix num))))))

;;;;;;;;;;;;;;;;;;;;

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

;;;;;;;;;;;;;;;;;;;;

(define lvar-p ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('P'),
          in the @('ACL2') package."
  (lvar-name "P"))

;;;;;;;;;;

(define lvar-q ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Q'),
          in the @('ACL2') package."
  (lvar-name "Q"))

;;;;;;;;;;

(define lvar-x ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('X'),
          in the @('ACL2') package."
  (lvar-name "X"))

;;;;;;;;;;

(define lvar-y ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Y'),
          in the @('ACL2') package."
  (lvar-name "Y"))

;;;;;;;;;;

(define lvar-z ()
  :returns (term ltermp)
  :short "The logical term that is the variable @('Z'),
          in the @('ACL2') package."
  (lvar-name "Z"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum form
  :short "Fixtype of formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "These follow [PDL:Section 5]."))
  (:eq ((lhs lterm) (rhs lterm)))
  (:not ((arg form)))
  (:or ((arg1 form) (arg2 form)))
  :pred formp
  :prepwork ((set-induction-depth-limit 1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defset form-set
  :short "Fixtype of sets of formulas."
  :elt-type form
  :pred form-setp)
