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
(include-book "std/util/defprojection" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more std::deflist thms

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
     the formal terms in [PDL:4]
     and the formulas in [PDL:5],
     with the following modifications:")
   (xdoc::ul
    (xdoc::li
     "We only consider the first four primitive formal constants in [PDL:T2],
      because [impl] now has a @(tsee pkg-witness) function
      that plays the role of the other constants in [PDL:T2].")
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
      to connect the surface syntax to the logic.")
    (xdoc::li
     "We define the syntax without reference to a history
      and thus to the arities of functions.
      In effect, as far as the definition of the ACL2 logic itself is concerned,
      all function symbols are overloaded,
      i.e. two functions with the same symbol but different arities
      are independent functions.
      Since the logic is first-order,
      functions are always applied,
      and so the arity is always explicit.")))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod lsym
  :short "Fixtype of logic symbols."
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
  :short "Fixtype of lists of logic symbols."
  :elt-type lsym
  :true-listp t
  :elementp-of-nil nil
  :pred lsym-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum lconst
  :short "Fixtype of logic constants."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the first four constants in [PDL:T2].
     See @(see logic-syntax) for the rationale."))
  (:zero ())
  (:one ())
  (:nil ())
  (:string ())
  :pred lconstp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftypes lterms
  :short "Fixtypes of logic terms and lists of terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "These correspond to the formal terms in [PDL:4].
     Note that these are
     neither the untranslated terms
     nor the translated terms
     in [impl];
     we call the ones defined here `logic terms',
     to distinguish them from the others."))

  (fty::deftagsum lterm
    :parents (logic-syntax lterms)
    :short "Fixtype of logic terms."
    (:var ((name lsym)))
    (:const ((const lconst)))
    (:call ((func lsym) (args lterm-list)))
    :pred ltermp)

  (fty::deflist lterm-list
    :parents (logic-syntax lterms)
    :short "Fixtype of lists of logic terms."
    :elt-type lterm
    :true-listp t
    :elementp-of-nil nil
    :pred lterm-listp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defprojection lterm-var-list ((x lsym-listp))
  :returns (terms lterm-listp)
  :short "Lift @(tsee lterm-var) to lists."
  (lterm-var x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum form
  :short "Fixtype of formulas."
  :long
  (xdoc::topstring
   (xdoc::p
    "These follow [PDL:5]."))
  (:eq ((lhs lterm) (rhs lterm)))
  (:not ((arg form)))
  (:or ((arg1 form) (arg2 form)))
  :pred formp
  :prepwork ((set-induction-depth-limit 1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist form-list
  :short "Fixtype of lists of formulas."
  :elt-type form
  :true-listp t
  :elementp-of-nil nil
  :pred form-listp)

;;;;;;;;;;;;;;;;;;;;

(define form-list-count ((forms form-listp))
  :returns (count natp)
  :short "Sum of the @(tsee form-count)s of the formulas in a list."
  (cond ((endp forms) 0)
        (t (+ (form-count (car forms))
              (form-list-count (cdr forms))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defset form-set
  :short "Fixtype of sets of formulas."
  :elt-type form
  :pred form-setp

  ///

  (defruled form-setp-of-mergesort
    (implies (form-listp forms)
             (form-setp (set::mergesort forms)))
    :induct t
    :enable set::mergesort))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define form-literalp ((form formp))
  :returns (yes/no booleanp)
  :short "Check if a formula is a literal,
          i.e. an atomic formula or the negation of an atomic formula."
  (form-case form
             :eq t
             :not (form-case form.arg :eq)
             :or nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist form-list-literalp (x)
  :guard (form-listp x)
  :short "Check if all the formulas in a list are literals."
  (form-literalp x))
