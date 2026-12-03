; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "3VL")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

(include-book "top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book is used only for the manual. It is not intended to be included by
;; ordinary books.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ 3vl
  :parents (acl2::many-valued-logics)
  :short "Kleene's strong three-valued logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "This logic extends the booleans with a third value, @(':unknown').
     As the name suggests,
     this value indicates that something may hold or not,
     but it is not known which.
     You might also read it as ``maybe''.
     On booleans, the operators agree with their boolean counterparts.")
   (xdoc::p
    "This logic is the restriction of the four-valued logic @(see acl2::4vl)
     to its consistent values, those other than @(':contradiction').
     Each operator here is the corresponding @(see acl2::4vl) operator
     applied to the @(tsee fix)ed arguments.
     Some laws hold here but not in @(see acl2::4vl),
     because they rely on consistency:
     a proposition that @(tsee must) hold also @(tsee may) hold,
     the truth order is total,
     and @('(iff x y)') is @('(and (implies x y) (implies y x))').")
   (xdoc::p
    "Two partial orders are defined on the values.
     The truth order @(tsee truth<=) relates falser values to truer ones:
     @('nil') is below @(':unknown'), which is below @('t').
     Under this order, @(tsee and) is the meet and @(tsee or) is the join.")
   (xdoc::p
    "The refinement order @(tsee refines)
     relates more specific values to less specific ones:
     @('nil') and @('t') each refine @(':unknown').
     Under this order, the values form a join-semilattice,
     where @(tsee join) is the join.
     There is no meet,
     since @('nil') and @('t') have no common refinement;
     in @(see acl2::4vl), it is @(':contradiction').")
   (xdoc::section
    "Relation to @(see acl2::4vl)"
    (xdoc::p
     "The rules in the ruleset @('3vl::from-4vl'), disabled by default,
      rewrite @(see acl2::4vl) operators applied to 3vl values
      into the 3vl operators.
      For instance, @('(4vl::and x y)') becomes @('(and x y)')
      when @('x') and @('y') are both @(tsee p).
      To use them, enable the theory @('(enable* 3vl::from-4vl)').")
    (xdoc::p
     "The ruleset @('3vl::to-4vl') holds the definitions of the 3vl operators,
      which rewrite them into @(see acl2::4vl) operators.
      The two rulesets undo each other, so enable at most one of them.
      To reason about a 3vl term in @(see acl2::4vl) terms,
      enable the theory @('(enable* 3vl::to-4vl)').")))
  :order-subtopics t)
