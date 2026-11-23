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
      to connect the surface syntax to the logic.")))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod sym
  :short "Fixtype of symbols."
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
  :pred symp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum const
  :short "Fixtype of constants."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the first four constants in [PDL:Table 2].
     See @(see logic-syntax) for the rationale."))
  (:zero ())
  (:one ())
  (:nil ())
  (:string ())
  :pred constp)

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
    (:var ((name sym)))
    (:const ((const const)))
    (:call ((func sym) (args lterm-list)))
    :pred ltermp)

  (fty::deflist lterm-list
    :parents (syntax lterms)
    :short "Fixtype of lists of logical terms."
    :elt-type lterm
    :true-listp t
    :pred lterm-listp))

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
