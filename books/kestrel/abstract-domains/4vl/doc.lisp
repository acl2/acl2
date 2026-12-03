; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;; Defines the SV package, which the link to sv::4vec below needs.
(include-book "centaur/sv/portcullis" :dir :system)

(include-book "top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book is used only for the manual. It is not intended to be included by
;; ordinary books.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ 4vl
  :parents (acl2::many-valued-logics)
  :short "The four-valued logic of Belnap and Dunn."
  :long
  (xdoc::topstring
   (xdoc::p
    "This logic extends the booleans with two more values,
     @(':unknown') and @(':contradiction').
     A value says what is known about whether something holds:
     @('t') and @('nil') mean that it is known to hold or not to hold,
     @(':unknown') means that there is no evidence either way,
     and @(':contradiction') means that there is evidence both ways.")
   (xdoc::p
    "This library is unrelated to the four-valued logics
     used to model hardware,
     @(see acl2::4v) and @(see sv::4vec).
     Their fourth value, Z, stands for an undriven wire,
     not for a contradiction,
     and their logical operators treat it like X, their unknown value.")
   (xdoc::p
    "Each value can be viewed as a pair of booleans:
     whether the proposition @(tsee may) hold (i.e. it possibly holds),
     and whether it @(tsee must) hold (i.e. it definitely holds).
     The value @('nil') is the pair (@('nil'), @('nil')),
     @('t') is (@('t'), @('t')),
     @(':unknown') is (@('t'), @('nil')),
     and @(':contradiction') is (@('nil'), @('t'))
     (definitely true, yet not possibly true).
     The function @('(4vl may must)') builds the value from a pair.
     The operators act on the two components:
     for instance, @(tsee and) conjoins them separately,
     and @(tsee not) swaps them and negates each.")
   (xdoc::p
    "A value is consistent if @(tsee must) implies @(tsee may):
     anything definitely true is possibly true.
     Every value except @(':contradiction') is consistent,
     and the consistent values form the three-valued logic @(see acl2::3vl).
     On consistent values,
     the operators here agree with those of @(see acl2::3vl).
     On booleans, they agree with their boolean counterparts.")
   (xdoc::p
    "Two partial orders are defined on the values.
     The truth order @(tsee truth<=) relates falser values to truer ones:
     @('nil') is the least value and @('t') the greatest,
     while @(':unknown') and @(':contradiction') lie between them
     and are incomparable.
     Under this order, @(tsee and) is the meet and @(tsee or) is the join.")
   (xdoc::p
    "The refinement order @(tsee refines)
     relates more specific values to less specific ones:
     @(':contradiction') refines every value,
     every value refines @(':unknown'),
     and @('nil') and @('t') are incomparable.
     Under this order, @(tsee join) is the join and @(tsee meet) is the meet.
     Every operator is monotonic under refinement:
     refining the arguments refines the result.")
   (xdoc::section
    "Interpretation"
    (xdoc::p
     "A value is best read as a record of evidence about a proposition:
      whether there is evidence that it is true,
      and whether there is evidence that it is false.
      The value @('t') means that there is evidence that it is true
      and none that it is false,
      @('nil') means the reverse,
      @(':unknown') means that there is evidence neither way,
      and @(':contradiction') means that there is evidence both ways.
      In terms of the pair view,
      a proposition @(tsee must) hold
      when there is evidence that it is true,
      and @(tsee may) hold
      when there is no evidence that it is false.")
    (xdoc::p
     "The operators compute the evidence about their result
      from the evidence about their arguments.
      For instance,
      there is evidence that @('(and x y)') is true
      when there is evidence that both @('x') and @('y') are true,
      and evidence that it is false
      when there is evidence that either is false.
      So @('(and :contradiction nil)') is @('nil'):
      the evidence that the second argument is false
      is evidence that the conjunction is false,
      but there is no evidence that the conjunction is true,
      since there is none that the second argument is true.
      A contradiction in an argument affects the result
      only as far as its evidence bears on it.")
    (xdoc::p
     "Refinement compares evidence:
      one value refines another if it has all of the other's evidence,
      and perhaps more.
      So @(':unknown'), with no evidence, is refined by every value,
      and @(':contradiction'), with all of it, refines every value.
      Since the operators are monotonic under refinement,
      more evidence about the arguments
      never yields less evidence about the result.")
    (xdoc::p
     "There is an alternative
      and likewise natural reading of the four values
      that, if adopted, would yield a "
     (xdoc::i "different")
     " logic.
      In order to avoid confusing the two interpretations,
      we describe this alternative
      and how it relates to the actual, evidence-based reading.")
    (xdoc::p
     "This alternative naturally arises when the four values are viewed
      as representing sets of possible booleans.
      Thus, @(':contradiction') would denote the empty set,
      @('nil') and @('t') the singleton sets,
      and @(':unknown') the set of both booleans.
      From here, it would be natural to ``lift'' the boolean operations
      to sets in the standard way.
      For instance, conjunction would be defined so that
      @('(and X Y)') is the set
      @($\\{x \\land y \\mid x \\in X,\\ y \\in Y\\}$).
      Thus, @('(and :contradiction nil)') would yield @(':contradiction'),
      not @('nil').")
    (xdoc::p
     "Note that the two readings actually agree on consistent values;
      they differ only in the treatment of @(':contradiction').
      The intuition is essentially that the evidence-based reading
      interprets @(':contradiction') as the claim
      ``we don't know whether the proposition is @('nil') or @('t')
      because we have contradictory evidence,''
      while the alternative, set-based interpretation views it to mean
      ``the proposition can be neither @('nil') nor @('t')
      because we have reached a contradiction.''")
    (xdoc::p
     "Both logics have their uses.
      In particular, the set-based logic may be well-suited
      to contexts such as abstract interpretation
      where one has the explicit goal of tracking ranges of possibility.
      However, the @(':contradiction') value becomes ``infectious''
      (absorbing under each logical connective),
      making it impossible to conclude any non-contradictory result
      from a contradiction.
      The evidence-based reading is also better-behaved algebraically.
      With @(tsee and), @(tsee or) and @(tsee not),
      its values form a De Morgan algebra
      (a distributive lattice
      with a negation satisfying De Morgan's laws).
      In particular,
      @(tsee and) and @(tsee or) are the meet and join of the truth order,
      so they satisfy the absorption laws
      and are monotonic under that order.
      The set-based logic keeps De Morgan's laws and distributivity,
      but the rest fails on @(':contradiction'):
      for instance, @('(and nil :contradiction)') is @(':contradiction') there.
      The evidence-based logic is also
      a sound over-approximation of the set-based one.
      Finally, the absorbing behavior of @(':contradiction')
      can easily be recovered by performing explicit checks,
      and we provide such wrappers for the logical connectives
      to facilitate such reasoning
      (see @(see strict-operators))."))
   (xdoc::section
    "Background"
    (xdoc::p
     "The evidence-based four-valued logic we implement
      is known as Belnap-Dunn logic.
      However, our formulation differs slightly from tradition.
      In the literature,
      the @(':unknown') value is typically referred to as ``none'' (or ``N'')
      and @(':contradiction') is ``both'' (or ``B''),
      after the evidence reading above,
      which Belnap motivated by a computer
      collecting reports from several sources that may disagree.
      Likewise, a value is usually given as the pair
      (told true, told false),
      which is (@(tsee must), not @(tsee may)) in our terms.
      What we call ``refinement'' is more traditionally called
      the knowledge order,
      and its direction is reversed.
      Fitting calls our @(tsee join) and @(tsee meet)
      consensus and gullibility,
      written @($\\otimes$) and @($\\oplus$).
      The entire logic is represented as a bilattice,
      specifically the simplest bilattice, called @($\\mathcal{FOUR}$)."))
   (xdoc::section
    "References"
    (xdoc::ul
     (xdoc::li
      "Nuel D. Belnap.
       A Useful Four-Valued Logic.
       In "
      (xdoc::i "Modern Uses of Multiple-Valued Logic")
      ", Reidel, 1977.")
     (xdoc::li
      "J. Michael Dunn.
       Intuitive Semantics for First-Degree Entailment and ``Coupled Trees''. "
      (xdoc::i "Philosophical Studies")
      " 29, 1976.")
     (xdoc::li
      "Melvin Fitting.
       Bilattices Are Nice Things.
       In "
      (xdoc::i "Self-Reference")
      ", CSLI Publications, 2006."))))
  :order-subtopics t)
