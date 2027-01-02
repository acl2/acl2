; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "places")
(include-book "../types/typing")

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ loans
  :parents (borrow-checking)
  :short "Loans, and what is known about the references of a function
          at a point of it."
  :long
  (xdoc::topstring
   (xdoc::p
    "A borrow makes a loan of a place (see @(tsee loan)).
     Each reference in the type of a variable has an origin,
     the loans that it may come from (see @(tsee origin)).
     A state says, for a point of the function,
     which loans these are, which origins flow into which others,
     which variables are lost, and which places were moved
     (see @(tsee borrow-state)).")
   (xdoc::p
    "Here is how the state changes in an example:")
   (xdoc::codeblock
    "let mut a = 1u8;"
    "let b = 2u8;"
    "let mut p = &a;      // p: a loan of a"
    "let q = p;           // q: what p has; in Polonius, p flows into q"
    "let r = &mut p;      // r: a loan of p; *r and p flow into each other"
    "*r = &b;             // *r, p, and in Polonius q: also a loan of b"
    "a = 3;               // p, q, and r are lost"
    "p = &b;              // p: a loan of b; p is not lost any more"
    "let x = *p;          // allowed"
    "let y = *q;          // an error, since q is lost")
   (xdoc::p
    "An access to a place conflicts with the loans of places that overlap it,
     unless both only read (see @(tsee loan-conflicts-p)).
     Then the variables whose references may come from these loans are lost.
     Using a lost variable is an error,
     but losing one is not.
     rustc reports the access instead, if the variable is used after it.
     This is the same, and it needs no knowledge of what comes after.")
   (xdoc::p
    "There are two sets of rules (see @(tsee borrow-rules)).
     One is that of Polonius,
     the successor of the borrow checker of rustc ["
    (xdoc::ahref "https://github.com/rust-lang/polonius" "Polonius")
    "].
     In the example, @('q') is lost since it may come from @('a').
     In Polonius it also counts as coming from @('b'),
     although its value was copied from @('p') before @('b') was borrowed.
     Under a @('&mut') the flow is in both directions,
     since @('p') can be changed through @('r'), and @('r') sees
     the changes of @('p')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftagsum loan-kind
  :short "Fixtype of the kinds of loans."
  :long
  (xdoc::topstring
   (xdoc::p
    "A loan is shared or mutable, as its borrow is.
     There are two more kinds:")
   (xdoc::ul
    (xdoc::li
     "A mutable borrow that is an argument of a call is reserved
      until the call, when it becomes mutable (a <i>two-phase borrow</i>).
      Until then the place may still be read,
      as in @('f(r, *r)') with the type @('&mut u8') of @('r').")
    (xdoc::li
     "While a guard of a @('match') is evaluated,
      it may not change the places that the patterns have tested.
      They have loans of the kind @(':guard').
      Such a loan is for the place itself, and not for the parts of it.")))
  (:shared ())
  (:mut ())
  (:reserved ())
  (:guard ())
  :pred loan-kindp)

(fty::deftagsum loan
  :short "Fixtype of loans."
  :long
  (xdoc::topstring
   (xdoc::p
    "A loan is of a place of the function, by a borrow,
     or it is what the caller of the function borrowed
     for one of the references in the types of the parameters,
     which are numbered as in @(tsee origin).
     Two borrows of the same place and kind make the same loan.
     They need no distinction:
     unless both are shared, the second one conflicts with the first,
     so what has the loan from the first is lost by then.")
   (xdoc::p
    "There is no loan for a place behind a shared reference,
     as in @('&*r') with the type @('&u8') of @('r'):
     nothing that can be done to @('r') affects what it refers to.
     The new reference has only the loans of @('r')."))
  (:borrow ((place static-place)
            (kind loan-kind)))
  (:caller ((index nat)))
  :pred loanp)

(fty::defset loan-set
  :short "Fixtype of sets of loans."
  :elt-type loan
  :elementp-of-nil nil
  :pred loan-setp)

(fty::deftagsum origin
  :short "Fixtype of origins."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each reference in the type of a variable has an origin.
     The references are numbered from 0, in the order in which
     they are written in the type:
     those of @('(&u8, &mut &u8)') are 0 for the first element,
     1 for the second, and 2 for what the second refers to.
     All the elements of an array have the same origins.
     rustc calls an origin a <i>region</i>, or a lifetime.")
   (xdoc::p
    "The caller has the origins of the references
     in the types of the parameters, numbered together in their order.
     These stand for the lifetimes of the function:
     in R0, each reference in the type of a parameter has its own,
     and the references in the type of the result
     have that of the only one.
     A parameter that is a name, and not another pattern,
     has the origins of the caller also after it is assigned,
     as in rustc:
     @('fn f(mut x: &u8) { let b = 1; x = &b; }') is not accepted."))
  (:variable ((variable stack-variable)
              (index nat)))
  (:caller ((index nat)))
  :pred originp)

(fty::defset origin-set
  :short "Fixtype of sets of origins."
  :elt-type origin
  :elementp-of-nil nil
  :pred origin-setp)

(fty::defprod origin-loan
  :short "Fixtype of pairs of an origin and a loan that it may come from."
  ((origin origin)
   (loan loan))
  :pred origin-loanp)

(fty::defset origin-loan-set
  :short "Fixtype of sets of pairs of an origin and a loan."
  :elt-type origin-loan
  :elementp-of-nil nil
  :pred origin-loan-setp)

(fty::defprod origin-flow
  :short "Fixtype of pairs of an origin and another one that it flows into."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second origin has all the loans of the first,
     also those that the first has later."))
  ((from origin)
   (to origin))
  :pred origin-flowp)

(fty::defset origin-flow-set
  :short "Fixtype of sets of pairs of an origin
          and another one that it flows into."
  :elt-type origin-flow
  :elementp-of-nil nil
  :pred origin-flow-setp)

(fty::deflist origin-list
  :short "Fixtype of lists of origins."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are for the references in a type, in their order.
     The same origin may be there more than once:
     all the references in the type of the result of a function
     have that of the caller that the signature gives them."))
  :elt-type origin
  :true-listp t
  :elementp-of-nil nil
  :pred origin-listp)

(fty::defprod type-flow
  :short "Fixtype of the flows from a value into a place of its type,
          for one of the references in the type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flow is in both directions if the reference can be changed
     through the value as well as through the place:
     if it is behind a @('&mut')."))
  ((from origin)
   (to origin)
   (mutual bool))
  :pred type-flowp)

(fty::deflist type-flow-list
  :short "Fixtype of lists of the flows from a value
          into a place of its type."
  :elt-type type-flow
  :true-listp t
  :elementp-of-nil nil
  :pred type-flow-listp)

(fty::deftagsum borrow-rules
  :short "Fixtype of the sets of rules for borrow checking."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules differ in what they take to be possible,
     as to which references may come from which loans.
     The <i>essential</i> rules are those that
     the absence of undefined behavior needs.
     Those of <i>Polonius</i> give the verdicts of rustc
     with the option @('-Zpolonius=legacy'),
     which are the same in rustc 1.87.0 and 1.100.0.
     They take more to be possible, in two ways:")
   (xdoc::ul
    (xdoc::li
     "After @('let q = p;'), the variable @('q') has the loans of @('p').
      In Polonius it also has those that @('p') gets later,
      as in the example in @(see loans),
      although @('q') does not change
      (see @(tsee borrow-state-add-type-flow)).")
    (xdoc::li
     "After @('if c { q = &b; } else { r = q; }'),
      the variable @('r') does not have the loan of @('b'),
      since no run goes both ways.
      In Polonius it does, if @('q') may be used after that
      (see @(tsee borrow-state-combine))."))
   (xdoc::p
    "So a program that is accepted with the rules of Polonius
     is also accepted with the essential ones."))
  (:essential ())
  (:polonius ())
  :pred borrow-rulesp)

(fty::defset stack-variable-set
  :short "Fixtype of sets of variables."
  :elt-type stack-variable
  :elementp-of-nil nil
  :pred stack-variable-setp)

(fty::defprod borrow-state
  :short "Fixtype of the states of borrow checking."
  :long
  (xdoc::topstring
   (xdoc::p
    "A state is for a point of a function, and says what may be the case there:
     which loans each origin has;
     which origins flow into which others;
     which variables are lost,
     because of a conflict with a loan of one of their references;
     and which places had their values moved out of them,
     and have no new ones.")
   (xdoc::p
    "A variable is lost as a whole, as in rustc:
     with @('let t = (&a, &b);'), a write to @('b')
     makes @('t.0') unusable too."))
  ((loans origin-loan-set)
   (flows origin-flow-set)
   (lost stack-variable-set)
   (moved static-place-set))
  :pred borrow-statep)

(fty::deftagsum access-kind
  :short "Fixtype of the kinds of accesses to places."
  :long
  (xdoc::topstring
   (xdoc::p
    "A copy of a value and a shared borrow read the place.
     An assignment, a mutable borrow, and the end of the storage
     of a variable write it.
     A mutable borrow that is an argument of a call reserves its place,
     and the call activates it (see @(tsee loan-kind)).
     A move takes the value out of the place."))
  (:read ())
  (:reserve ())
  (:activate ())
  (:write ())
  (:move ())
  :pred access-kindp)

(fty::defprod place-access
  :short "Fixtype of accesses to places."
  :long
  (xdoc::topstring
   (xdoc::p
    "An access is to the place and to what the references in it refer to,
     or, if it is shallow, only to the place.
     Assignments and the ends of storage are shallow,
     and so is the test that finds the variant of an enumeration."))
  ((place static-place)
   (kind access-kind)
   (shallow bool))
  :pred place-accessp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Conflicts.

(define loan-kind-conflicts-p ((loan loan-kindp) (access access-kindp))
  :returns (yes/no booleanp)
  :short "Check if a kind of loan does not allow a kind of access."
  :long
  (xdoc::topstring
   (xdoc::p
    "A read conflicts only with a mutable loan.
     To reserve a place also conflicts with a loan that is reserved,
     but not with a shared one:
     @('f(r, *s)') is allowed after @('let s = &*r;'),
     where @('s') is not used after the call has begun.
     The other accesses conflict with every loan,
     but a guard may move a value:
     then it is moved also for what comes after the guard."))
  (access-kind-case
   access
   :read (loan-kind-case loan :mut)
   :reserve (or (loan-kind-case loan :mut)
                (loan-kind-case loan :reserved))
   :activate t
   :write t
   :move (not (loan-kind-case loan :guard))))

(define loan-conflicts-p ((loan loanp) (access place-accessp))
  :returns (yes/no booleanp)
  :short "Check if an access conflicts with a loan."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is as in rustc 1.87.0 and 1.100.0.
     The places overlap, and the kinds conflict.
     A shallow access does not conflict with a loan
     of a place behind a reference in the place that is accessed.
     A loan for a guard does not conflict with an access to a part of its place.
     When a borrow that is an argument is activated,
     it does not conflict with its own loan.")
   (xdoc::p
    "What the caller borrowed has no conflict with any access of the function:
     the accesses go through the references of the parameters,
     whose loans the caller has taken into account."))
  (b* (((place-access access) access))
    (loan-case
     loan
     :caller nil
     :borrow
     (and (static-place-overlap-p loan.place access.place)
          (loan-kind-conflicts-p loan.kind access.kind)
          (not (and access.shallow
                    (static-place-behind-p loan.place access.place)))
          (not (and (loan-kind-case loan.kind :guard)
                    (static-place-deeper-p access.place loan.place)))
          (not (and (access-kind-case access.kind :activate)
                    (loan-kind-case loan.kind :reserved)
                    (equal loan.place access.place)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; States that include others.

(define borrow-state-empty ()
  :returns (st borrow-statep)
  :short "The state in which nothing is borrowed, lost, or moved."
  (make-borrow-state :loans nil :flows nil :lost nil :moved nil))

(define borrow-state-included-p ((st1 borrow-statep) (st2 borrow-statep))
  :returns (yes/no booleanp)
  :short "Check if all that may be the case in a state
          may be the case in another one."
  :long
  (xdoc::topstring
   (xdoc::p
    "Then what is accepted from the second state
     is accepted from the first:
     the theorems about the operations on states say
     that they keep this relation,
     and those about the conditions of the rules
     that the conditions hold for the first state
     if they hold for the second.
     A loop needs this:
     it is checked once, from a state that includes those
     at the start of all its iterations."))
  (b* (((borrow-state st1) st1)
       ((borrow-state st2) st2))
    (and (set::subset st1.loans st2.loans)
         (set::subset st1.flows st2.flows)
         (set::subset st1.lost st2.lost)
         (set::subset st1.moved st2.moved)))
  ///

  (defrule borrow-state-included-p-reflexive
    (borrow-state-included-p st st))

  (defruled borrow-state-included-p-transitive
    (implies (and (borrow-state-included-p st1 st2)
                  (borrow-state-included-p st2 st3))
             (borrow-state-included-p st1 st3))
    :enable set::subset-transitive
    :rule-classes (:rewrite
                   (:rewrite
                    :corollary
                    (implies (and (borrow-state-included-p st2 st3)
                                  (borrow-state-included-p st1 st2))
                             (borrow-state-included-p st1 st3))))))

(define borrow-state-join ((st1 borrow-statep) (st2 borrow-statep))
  :returns (st borrow-statep)
  :short "The state where two ways through a function come together."
  :long
  (xdoc::topstring
   (xdoc::p
    "What may be the case after one of the ways may be the case here.
     For what the two ways give together, see @(tsee borrow-state-combine)."))
  (b* (((borrow-state st1) st1)
       ((borrow-state st2) st2))
    (make-borrow-state :loans (set::union st1.loans st2.loans)
                       :flows (set::union st1.flows st2.flows)
                       :lost (set::union st1.lost st2.lost)
                       :moved (set::union st1.moved st2.moved)))
  ///

  (defret borrow-state-join-extends
    (implies (or (borrow-state-included-p st0 st1)
                 (borrow-state-included-p st0 st2))
             (borrow-state-included-p st0 st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-included-p-of-borrow-state-join
    :short "The join is the smallest state that includes the two."
    (implies (and (borrow-state-included-p st1 st)
                  (borrow-state-included-p st2 st))
             (borrow-state-included-p (borrow-state-join st1 st2) st))
    :enable (borrow-state-included-p set::expensive-rules))

  (defrule borrow-state-join-monotone
    (implies (and (borrow-state-included-p st1 st3)
                  (borrow-state-included-p st2 st4))
             (borrow-state-included-p (borrow-state-join st1 st2)
                                      (borrow-state-join st3 st4)))
    :disable borrow-state-join))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The loans and the flows of an origin.

(define origin-loan-set-loans ((origin originp) (loans origin-loan-setp))
  :returns (origin-loans loan-setp)
  :hooks ((:fix :omit (loans)))
  :short "The loans of an origin."
  (b* (((when (set::emptyp loans)) nil)
       ((origin-loan first) (set::head loans))
       (rest (origin-loan-set-loans origin (set::tail loans))))
    (if (equal first.origin (origin-fix origin))
        (set::insert first.loan rest)
      rest))
  :verify-guards :after-returns
  ///

  (defrule in-of-origin-loan-set-loans
    (implies (origin-loan-setp loans)
             (equal (set::in loan (origin-loan-set-loans origin loans))
                    (and (loanp loan)
                         (set::in (origin-loan origin loan) loans))))
    :induct t
    :enable set::in))

(define origin-flow-set-from ((origin originp) (flows origin-flow-setp))
  :returns (origins origin-setp)
  :hooks ((:fix :omit (flows)))
  :short "The origins into which an origin flows."
  (b* (((when (set::emptyp flows)) nil)
       ((origin-flow first) (set::head flows))
       (rest (origin-flow-set-from origin (set::tail flows))))
    (if (equal first.from (origin-fix origin))
        (set::insert first.to rest)
      rest))
  :verify-guards :after-returns
  ///

  (defrule in-of-origin-flow-set-from
    (implies (origin-flow-setp flows)
             (equal (set::in to (origin-flow-set-from origin flows))
                    (and (originp to)
                         (set::in (origin-flow origin to) flows))))
    :induct t
    :enable set::in))

(define origin-flow-set-into ((origin originp) (flows origin-flow-setp))
  :returns (origins origin-setp)
  :hooks ((:fix :omit (flows)))
  :short "The origins that flow into an origin."
  (b* (((when (set::emptyp flows)) nil)
       ((origin-flow first) (set::head flows))
       (rest (origin-flow-set-into origin (set::tail flows))))
    (if (equal first.to (origin-fix origin))
        (set::insert first.from rest)
      rest))
  :verify-guards :after-returns
  ///

  (defrule in-of-origin-flow-set-into
    (implies (origin-flow-setp flows)
             (equal (set::in from (origin-flow-set-into origin flows))
                    (and (originp from)
                         (set::in (origin-flow from origin) flows))))
    :induct t
    :enable set::in))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; All the pairs of two sets.

(define origin-loan-pairs ((origins origin-setp) (loans loan-setp))
  :returns (pairs origin-loan-setp)
  :hooks nil
  :short "The pairs of one of some origins and one of some loans."
  (if (set::emptyp origins)
      nil
    (set::union (origin-loan-pairs-of-origin (set::head origins) loans)
                (origin-loan-pairs (set::tail origins) loans)))
  :verify-guards :after-returns

  :prepwork
  ((define origin-loan-pairs-of-origin ((origin originp) (loans loan-setp))
     :returns (pairs origin-loan-setp)
     :hooks nil
     :parents (origin-loan-pairs)
     :short "The pairs of an origin and one of some loans."
     (if (set::emptyp loans)
         nil
       (set::insert (origin-loan origin (set::head loans))
                    (origin-loan-pairs-of-origin origin (set::tail loans))))
     :verify-guards :after-returns
     ///

     (defrule in-of-origin-loan-pairs-of-origin
       (implies (and (loan-setp loans)
                     (originp origin))
                (equal (set::in pair (origin-loan-pairs-of-origin origin loans))
                       (and (origin-loanp pair)
                            (equal (origin-loan->origin pair) origin)
                            (set::in (origin-loan->loan pair) loans))))
       :induct (origin-loan-pairs-of-origin origin loans)
       :enable set::in)))

  ///

  (defrule in-of-origin-loan-pairs
    (implies (and (origin-setp origins)
                  (loan-setp loans))
             (equal (set::in pair (origin-loan-pairs origins loans))
                    (and (origin-loanp pair)
                         (set::in (origin-loan->origin pair) origins)
                         (set::in (origin-loan->loan pair) loans))))
    :induct (origin-loan-pairs origins loans)
    :enable set::in))

(define origin-flow-pairs ((froms origin-setp) (tos origin-setp))
  :returns (pairs origin-flow-setp)
  :hooks nil
  :short "The flows from each of some origins into each of some others."
  (if (set::emptyp froms)
      nil
    (set::union (origin-flow-pairs-of-origin (set::head froms) tos)
                (origin-flow-pairs (set::tail froms) tos)))
  :verify-guards :after-returns

  :prepwork
  ((define origin-flow-pairs-of-origin ((from originp) (tos origin-setp))
     :returns (pairs origin-flow-setp)
     :hooks nil
     :parents (origin-flow-pairs)
     :short "The flows from an origin into each of some others."
     (if (set::emptyp tos)
         nil
       (set::insert (origin-flow from (set::head tos))
                    (origin-flow-pairs-of-origin from (set::tail tos))))
     :verify-guards :after-returns
     ///

     (defrule in-of-origin-flow-pairs-of-origin
       (implies (and (origin-setp tos)
                     (originp from))
                (equal (set::in pair (origin-flow-pairs-of-origin from tos))
                       (and (origin-flowp pair)
                            (equal (origin-flow->from pair) from)
                            (set::in (origin-flow->to pair) tos))))
       :induct (origin-flow-pairs-of-origin from tos)
       :enable set::in)))

  ///

  (defrule in-of-origin-flow-pairs
    (implies (and (origin-setp froms)
                  (origin-setp tos))
             (equal (set::in pair (origin-flow-pairs froms tos))
                    (and (origin-flowp pair)
                         (set::in (origin-flow->from pair) froms)
                         (set::in (origin-flow->to pair) tos))))
    :induct (origin-flow-pairs froms tos)
    :enable set::in))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Adding loans and flows.

(define borrow-state-add-loan ((origin originp)
                               (loan loanp)
                               (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "Give a loan to an origin, and so to those into which it flows."
  (b* (((borrow-state st) st)
       (origins (set::insert (origin-fix origin)
                             (origin-flow-set-from origin st.flows)))
       (loans (set::insert (loan-fix loan) nil)))
    (change-borrow-state st
                         :loans (set::union (origin-loan-pairs origins loans)
                                            st.loans)))
  ///

  (defret borrow-state-add-loan-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-add-loan-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-add-loan origin loan st1)
                                      (borrow-state-add-loan origin loan st2)))
    :enable (borrow-state-included-p set::expensive-rules)))

(define borrow-state-add-flow ((from originp)
                               (to originp)
                               (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "Let an origin flow into another one, now and later."
  :long
  (xdoc::topstring
   (xdoc::p
    "What flows into the first then flows into the second,
     and into those into which the second flows,
     and these have the loans of the first."))
  (b* (((borrow-state st) st)
       (from (origin-fix from))
       (to (origin-fix to))
       (froms (set::insert from (origin-flow-set-into from st.flows)))
       (tos (set::insert to (origin-flow-set-from to st.flows)))
       (loans (origin-loan-set-loans from st.loans)))
    (change-borrow-state st
                         :loans (set::union (origin-loan-pairs tos loans)
                                            st.loans)
                         :flows (set::union (origin-flow-pairs froms tos)
                                            st.flows)))
  ///

  (defret borrow-state-add-flow-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-add-flow-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-add-flow from to st1)
                                      (borrow-state-add-flow from to st2)))
    :enable (borrow-state-included-p set::expensive-rules)))

(define borrow-state-copy-loans ((from originp)
                                 (to originp)
                                 (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "Give the loans that an origin has now to another one."
  :long
  (xdoc::topstring
   (xdoc::p
    "Those into which the second flows get them too.
     This is what @(tsee borrow-state-add-flow) does at once;
     but the flow is not recorded,
     so the second origin does not get what the first one gets later."))
  (b* (((borrow-state st) st)
       (to (origin-fix to))
       (tos (set::insert to (origin-flow-set-from to st.flows)))
       (loans (origin-loan-set-loans from st.loans)))
    (change-borrow-state st
                         :loans (set::union (origin-loan-pairs tos loans)
                                            st.loans)))
  ///

  (defret borrow-state-copy-loans-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-copy-loans-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-copy-loans from to st1)
                                      (borrow-state-copy-loans from to st2)))
    :enable (borrow-state-included-p set::expensive-rules))

  (defrule borrow-state-copy-loans-included-in-add-flow
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-copy-loans from to st1)
                                      (borrow-state-add-flow from to st2)))
    :enable (borrow-state-add-flow
             borrow-state-included-p
             set::expensive-rules)))

(define borrow-state-add-type-flow ((flow type-flowp)
                                    (rules borrow-rulesp)
                                    (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after a value is put at a place,
          as to one of the references in its type."
  :long
  (xdoc::topstring
   (xdoc::p
    "Flows in both directions are recorded,
     since each of the two references can then be changed through the other.
     A flow in one direction is a copy of the reference.
     It is recorded only in Polonius."))
  (b* (((type-flow flow) flow))
    (cond (flow.mutual
           (borrow-state-add-flow flow.to
                                  flow.from
                                  (borrow-state-add-flow flow.from
                                                         flow.to
                                                         st)))
          ((borrow-rules-case rules :polonius)
           (borrow-state-add-flow flow.from flow.to st))
          (t (borrow-state-copy-loans flow.from flow.to st))))
  ///

  (defret borrow-state-add-type-flow-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st)))

  (defrule borrow-state-add-type-flow-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p
              (borrow-state-add-type-flow flow rules st1)
              (borrow-state-add-type-flow flow rules st2))))

  (defruled borrow-state-add-type-flow-essential
    (implies (and (borrow-rules-case rules1 :essential)
                  (borrow-state-included-p st1 st2))
             (borrow-state-included-p
              (borrow-state-add-type-flow flow rules1 st1)
              (borrow-state-add-type-flow flow rules2 st2)))))

(define stack-variable-origins ((var stack-variablep)
                                (index natp)
                                (count natp))
  :returns (origins origin-listp)
  :short "Some of the origins of a variable:
          those of as many references in its type, from an index on."
  (if (zp count)
      nil
    (cons (make-origin-variable :variable var :index index)
          (stack-variable-origins var (1+ (lnfix index)) (1- count))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(defines type-flows
  :short "The flows from the origins of a value
          into those of a place of its type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The origins of the value and those of the place
     are those of the references in the type, in order.
     Each origin of the value flows into that of the place.
     What is behind a @('&mut') can be changed through both references,
     so its origins also flow in the other direction,
     as they all do if @('mutual').
     If a @('&mut T') becomes a @('&T'), the type is the second one:
     then the place cannot be used to change the value."))

  (define type-flows ((type typep)
                      (froms origin-listp)
                      (tos origin-listp)
                      (mutual booleanp))
    :returns (flows type-flow-listp)
    :measure (type-count type)
    (type-case
     type
     :reference
     (b* (((unless (and (consp froms) (consp tos))) nil))
       (cons (make-type-flow :from (car froms) :to (car tos) :mutual mutual)
             (type-flows type.type
                         (cdr froms)
                         (cdr tos)
                         (or mutual type.mut))))
     :tuple (type-list-flows type.elements froms tos mutual)
     :array (type-flows type.type froms tos mutual)
     :otherwise nil))

  (define type-list-flows ((types type-listp)
                           (froms origin-listp)
                           (tos origin-listp)
                           (mutual booleanp))
    :returns (flows type-flow-listp)
    :measure (type-list-count types)
    (b* (((when (endp types)) nil)
         (count (type-references (car types))))
      (append (type-flows (car types) froms tos mutual)
              (type-list-flows (cdr types)
                               (nthcdr count (origin-list-fix froms))
                               (nthcdr count (origin-list-fix tos))
                               mutual))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual type-flows))

(define borrow-state-add-type-flows ((flows type-flow-listp)
                                     (rules borrow-rulesp)
                                     (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after a value is put at a place,
          as to the references in its type."
  (if (endp flows)
      (borrow-state-fix st)
    (borrow-state-add-type-flows
     (cdr flows)
     rules
     (borrow-state-add-type-flow (car flows) rules st)))
  ///

  (defret borrow-state-add-type-flows-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :induct (borrow-state-add-type-flows flows rules st))))

  (defrule borrow-state-add-type-flows-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p
              (borrow-state-add-type-flows flows rules st1)
              (borrow-state-add-type-flows flows rules st2)))
    :induct (list (borrow-state-add-type-flows flows rules st1)
                  (borrow-state-add-type-flows flows rules st2)))

  (defruled borrow-state-add-type-flows-essential
    (implies (and (borrow-rules-case rules1 :essential)
                  (borrow-state-included-p st1 st2))
             (borrow-state-included-p
              (borrow-state-add-type-flows flows rules1 st1)
              (borrow-state-add-type-flows flows rules2 st2)))
    :induct (list (borrow-state-add-type-flows flows rules1 st1)
                  (borrow-state-add-type-flows flows rules2 st2))
    :enable borrow-state-add-type-flow-essential))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What two ways through a function give together.

(define borrow-state-combine-through ((origin originp) (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "Let what flows into an origin, and the loans that it has,
          go on to those into which it flows."
  (b* (((borrow-state st) st)
       (froms (origin-flow-set-into origin st.flows))
       (tos (origin-flow-set-from origin st.flows))
       (loans (origin-loan-set-loans origin st.loans)))
    (change-borrow-state st
                         :loans (set::union (origin-loan-pairs tos loans)
                                            st.loans)
                         :flows (set::union (origin-flow-pairs froms tos)
                                            st.flows)))
  ///

  (defret borrow-state-combine-through-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-combine-through-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-combine-through origin st1)
                                      (borrow-state-combine-through origin
                                                                    st2)))
    :enable (borrow-state-included-p set::expensive-rules)))

(define borrow-state-combine-through-all ((origins origin-setp)
                                          (st borrow-statep))
  :returns (new-st borrow-statep)
  :hooks ((:fix :omit (origins)))
  :short "Do this for some origins, one after another."
  :long
  (xdoc::topstring
   (xdoc::p
    "Going through them once is enough to find
     everything that a chain of flows through these origins gives:
     this is the algorithm of Warshall for the transitive closure."))
  (if (set::emptyp origins)
      (borrow-state-fix st)
    (borrow-state-combine-through-all
     (set::tail origins)
     (borrow-state-combine-through (set::head origins) st)))
  ///

  (defret borrow-state-combine-through-all-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :induct (borrow-state-combine-through-all origins st))))

  (defrule borrow-state-combine-through-all-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p
              (borrow-state-combine-through-all origins st1)
              (borrow-state-combine-through-all origins st2)))
    :induct (list (borrow-state-combine-through-all origins st1)
                  (borrow-state-combine-through-all origins st2))))

(define borrow-state-combine ((live origin-setp)
                              (rules borrow-rulesp)
                              (st borrow-statep))
  :returns (new-st borrow-statep)
  :hooks ((:fix :omit (live)))
  :short "The state at a point where ways come together,
          given that of what each way gives,
          and the origins of the variables that may be used later."
  :long
  (xdoc::topstring
   (xdoc::p
    "A flow of one way, and a flow or a loan of another,
     give more together only in Polonius,
     and there only through an origin that matters after this point.
     After @('if c { q = &b; } else { r = q; }'),
     @('r') has the loan of @('b') if @('q') may be used later
     with the value that it has here.
     The origins of the caller always matter.
     At the other points there is nothing to do,
     since @(tsee borrow-state-add-flow) follows the flows there are."))
  (borrow-rules-case
   rules
   :essential (borrow-state-fix st)
   :polonius (borrow-state-combine-through-all live st))
  ///

  (defret borrow-state-combine-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st)))

  (defrule borrow-state-combine-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-combine live rules st1)
                                      (borrow-state-combine live rules st2))))

  (defruled borrow-state-combine-essential
    (implies (and (borrow-rules-case rules1 :essential)
                  (borrow-state-included-p st1 st2))
             (borrow-state-included-p
              (borrow-state-combine live1 rules1 st1)
              (borrow-state-combine live2 rules2 st2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Accesses.

(define origin-loan-set-lost ((access place-accessp) (loans origin-loan-setp))
  :returns (vars stack-variable-setp)
  :hooks ((:fix :omit (loans)))
  :short "The variables that have a loan with which an access conflicts."
  (b* (((when (set::emptyp loans)) nil)
       ((origin-loan first) (set::head loans))
       (rest (origin-loan-set-lost access (set::tail loans))))
    (if (loan-conflicts-p first.loan access)
        (origin-case first.origin
                     :variable (set::insert first.origin.variable rest)
                     :caller rest)
      rest))
  :verify-guards :after-returns
  ///

  (defruled in-origin-loan-set-lost-when-loan-conflicts-p
    (implies (and (set::in pair loans)
                  (loan-conflicts-p (origin-loan->loan pair) access)
                  (origin-case (origin-loan->origin pair) :variable))
             (set::in (origin-variable->variable (origin-loan->origin pair))
                      (origin-loan-set-lost access loans)))
    :induct (origin-loan-set-lost access loans)
    :enable set::in)

  (defrule origin-loan-set-lost-monotone
    (implies (set::subset loans1 loans2)
             (set::subset (origin-loan-set-lost access loans1)
                          (origin-loan-set-lost access loans2)))
    :induct (origin-loan-set-lost access loans1)
    :enable (in-origin-loan-set-lost-when-loan-conflicts-p
             set::expensive-rules)))

(define borrow-state-access ((access place-accessp) (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after an access:
          the variables that have a loan with which it conflicts are lost."
  :long
  (xdoc::topstring
   (xdoc::p
    "For the conflicts with the loans of the caller's origins,
     see @(tsee borrow-state-access-allowed-p)."))
  (b* (((borrow-state st) st))
    (change-borrow-state st
                         :lost (set::union (origin-loan-set-lost access
                                                                 st.loans)
                                           st.lost)))
  ///

  (defret borrow-state-access-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-access-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-access access st1)
                                      (borrow-state-access access st2)))
    :enable (borrow-state-included-p set::expensive-rules)))

(define origin-loan-set-caller-conflict-p ((access place-accessp)
                                           (loans origin-loan-setp))
  :returns (yes/no booleanp)
  :hooks ((:fix :omit (loans)))
  :short "Check if one of the caller's origins has a loan
          with which an access conflicts."
  (b* (((when (set::emptyp loans)) nil)
       ((origin-loan first) (set::head loans)))
    (or (and (origin-case first.origin :caller)
             (loan-conflicts-p first.loan access))
        (origin-loan-set-caller-conflict-p access (set::tail loans))))
  ///

  (defruled origin-loan-set-caller-conflict-p-when-in
    (implies (and (loan-conflicts-p (origin-loan->loan pair) access)
                  (origin-case (origin-loan->origin pair) :caller)
                  (set::in pair loans))
             (origin-loan-set-caller-conflict-p access loans))
    :induct (origin-loan-set-caller-conflict-p access loans)
    :enable set::in)

  (defruled origin-loan-set-caller-conflict-p-monotone
    (implies (and (set::subset loans1 loans2)
                  (origin-loan-set-caller-conflict-p access loans1))
             (origin-loan-set-caller-conflict-p access loans2))
    :induct (origin-loan-set-caller-conflict-p access loans1)
    :enable (origin-loan-set-caller-conflict-p-when-in
             set::expensive-rules)))

(define borrow-state-access-allowed-p ((access place-accessp)
                                       (st borrow-statep))
  :returns (yes/no booleanp)
  :short "Check if an access does not conflict with a loan
          that one of the caller's origins has."
  :long
  (xdoc::topstring
   (xdoc::p
    "The caller may use a reference that it gets, or whose place it has,
     whatever the rest of the function does.
     So such a conflict is an error right away,
     as in @('fn f(x: &mut u8) -> &mut u8 { let p = &mut *x; *x = 1; p }')."))
  (not (origin-loan-set-caller-conflict-p access (borrow-state->loans st)))
  ///

  (defruled borrow-state-access-allowed-p-monotone
    (implies (and (borrow-state-included-p st1 st2)
                  (borrow-state-access-allowed-p access st2))
             (borrow-state-access-allowed-p access st1))
    :enable (borrow-state-included-p
             origin-loan-set-caller-conflict-p-monotone)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Activation.

(define origin-loan-activate ((place static-placep) (pair origin-loanp))
  :returns (new-pair origin-loanp)
  :short "Make a loan mutable, if it is reserved and of a given place."
  (b* (((origin-loan pair) pair))
    (loan-case
     pair.loan
     :borrow (if (and (equal pair.loan.place (static-place-fix place))
                      (loan-kind-case pair.loan.kind :reserved))
                 (change-origin-loan
                  pair
                  :loan (make-loan-borrow :place place :kind (loan-kind-mut)))
               (origin-loan-fix pair))
     :caller (origin-loan-fix pair))))

(define origin-loan-set-activate ((place static-placep)
                                  (loans origin-loan-setp))
  :returns (new-loans origin-loan-setp)
  :hooks ((:fix :omit (loans)))
  :short "Make the reserved loans of a place mutable."
  (if (set::emptyp loans)
      nil
    (set::insert (origin-loan-activate place (set::head loans))
                 (origin-loan-set-activate place (set::tail loans))))
  :verify-guards :after-returns
  ///

  (defruled in-of-origin-loan-activate
    (implies (set::in pair loans)
             (set::in (origin-loan-activate place pair)
                      (origin-loan-set-activate place loans)))
    :induct (origin-loan-set-activate place loans)
    :enable set::in)

  (defrule origin-loan-set-activate-monotone
    (implies (set::subset loans1 loans2)
             (set::subset (origin-loan-set-activate place loans1)
                          (origin-loan-set-activate place loans2)))
    :induct (origin-loan-set-activate place loans1)
    :enable (in-of-origin-loan-activate set::expensive-rules)))

(define borrow-state-activate ((place static-placep) (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after a call activates the loan of a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an access to the place, which conflicts with the other loans of it,
     such as a shared one that was made before.
     Then the loan is mutable."))
  (b* ((access (make-place-access :place place
                                  :kind (access-kind-activate)
                                  :shallow nil))
       ((borrow-state st) (borrow-state-access access st)))
    (change-borrow-state st :loans (origin-loan-set-activate place st.loans)))
  ///

  (defrule borrow-state-activate-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-activate place st1)
                                      (borrow-state-activate place st2)))
    :enable (borrow-state-included-p
             borrow-state-access
             set::expensive-rules)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What the caller's origins may have.

(define borrow-state-initial ((count natp))
  :returns (st borrow-statep)
  :short "The state at the start of a function,
          given the number of references in the types of its parameters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each of the caller's origins has the loan that stands for
     what the caller borrowed for it."))
  (make-borrow-state :loans (caller-origin-loans count)
                     :flows nil
                     :lost nil
                     :moved nil)
  :prepwork
  ((define caller-origin-loans ((count natp))
     :returns (loans origin-loan-setp)
     :parents (borrow-state-initial)
     :short "The loans of the caller's origins at the start of a function."
     (b* (((when (zp count)) nil)
          (index (1- count)))
       (set::insert (make-origin-loan :origin (origin-caller index)
                                      :loan (loan-caller index))
                    (caller-origin-loans index)))
     :verify-guards :after-returns
     :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))))

(define origin-loan-caller-valid-p ((pair origin-loanp))
  :returns (yes/no booleanp)
  :short "Check if an origin may have a loan, as far as the caller matters."
  :long
  (xdoc::topstring
   (xdoc::p
    "One of the caller's origins may have what the caller borrowed for it,
     and no loan that the caller made for another one:
     the caller does not know of this flow.
     It may have a loan of a place behind a reference.
     But it may not have a loan of a variable or a part of one,
     since that ends when the function returns.
     rustc also reports this when the function never returns.")
   (xdoc::p
    "In a parameter of type @('&&u8'),
     what the inner reference refers to lives at least as long
     as what the outer one does.
     So Rust would allow a flow from the inner origin to the outer one.
     But this cannot arise in R0:
     it would need a type that is a part of itself."))
  (b* (((origin-loan pair) pair))
    (origin-case
     pair.origin
     :variable t
     :caller (loan-case pair.loan
                        :borrow (static-place-indirect-p pair.loan.place)
                        :caller (equal pair.loan.index pair.origin.index)))))

(define origin-loan-set-caller-valid-p ((loans origin-loan-setp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if some origins may have their loans,
          as far as the caller matters."
  (or (set::emptyp loans)
      (and (origin-loan-caller-valid-p (set::head loans))
           (origin-loan-set-caller-valid-p (set::tail loans))))
  ///

  (defruled origin-loan-caller-valid-p-when-in
    (implies (and (origin-loan-set-caller-valid-p loans)
                  (set::in pair loans))
             (origin-loan-caller-valid-p pair))
    :induct (origin-loan-set-caller-valid-p loans)
    :enable set::in)

  (defruled origin-loan-set-caller-valid-p-monotone
    (implies (and (set::subset loans1 loans2)
                  (origin-loan-set-caller-valid-p loans2))
             (origin-loan-set-caller-valid-p loans1))
    :induct (origin-loan-set-caller-valid-p loans1)
    :enable (origin-loan-caller-valid-p-when-in set::expensive-rules)))

(define borrow-state-caller-valid-p ((st borrow-statep))
  :returns (yes/no booleanp)
  :short "Check if the caller's origins have only loans that they may have."
  (origin-loan-set-caller-valid-p (borrow-state->loans st))
  ///

  (defruled borrow-state-caller-valid-p-monotone
    (implies (and (borrow-state-included-p st1 st2)
                  (borrow-state-caller-valid-p st2))
             (borrow-state-caller-valid-p st1))
    :enable (borrow-state-included-p
             origin-loan-set-caller-valid-p-monotone)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; New values.

(define loan-within-p ((loan loanp) (place static-placep))
  :returns (yes/no booleanp)
  :short "Check if a loan is of a place that goes through another one."
  (loan-case loan
             :borrow (static-place-within-p loan.place place)
             :caller nil))

(define origin-loan-set-not-within ((place static-placep)
                                    (loans origin-loan-setp))
  :returns (new-loans origin-loan-setp)
  :hooks ((:fix :omit (loans)))
  :short "Leave out the loans of places that go through a given one."
  (b* (((when (set::emptyp loans)) nil)
       (first (origin-loan-fix (set::head loans)))
       (rest (origin-loan-set-not-within place (set::tail loans))))
    (if (loan-within-p (origin-loan->loan first) place)
        rest
      (set::insert first rest)))
  :verify-guards :after-returns
  ///

  (defrule in-of-origin-loan-set-not-within
    (implies (origin-loan-setp loans)
             (equal (set::in pair (origin-loan-set-not-within place loans))
                    (and (set::in pair loans)
                         (not (loan-within-p (origin-loan->loan pair)
                                             place)))))
    :induct (origin-loan-set-not-within place loans)
    :enable set::in))

(define static-place-set-not-within ((outer static-placep)
                                     (places static-place-setp))
  :returns (new-places static-place-setp)
  :hooks ((:fix :omit (places)))
  :short "Leave out the places that go through a given one."
  (b* (((when (set::emptyp places)) nil)
       (first (static-place-fix (set::head places)))
       (rest (static-place-set-not-within outer (set::tail places))))
    (if (static-place-within-p first outer)
        rest
      (set::insert first rest)))
  :verify-guards :after-returns
  ///

  (defrule in-of-static-place-set-not-within
    (implies (static-place-setp places)
             (equal (set::in place (static-place-set-not-within outer places))
                    (and (set::in place places)
                         (not (static-place-within-p place outer)))))
    :induct (static-place-set-not-within outer places)
    :enable set::in))

(define borrow-state-renew-place ((place static-placep) (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after a new value is put at a place,
          before the value's own loans are added."
  :long
  (xdoc::topstring
   (xdoc::p
    "The place is not moved any more, and neither are its parts.
     The loans of places that go through the place end:
     after @('let p = &mut *r; r = &mut b;'),
     what @('p') refers to is not @('*r') any more,
     so nothing that is done to @('*r') matters for @('p').
     The loans of the place itself and of its parts end too,
     since the assignment conflicts with them:
     what had them is lost."))
  (b* (((borrow-state st) st))
    (change-borrow-state st
                         :loans (origin-loan-set-not-within place st.loans)
                         :moved (static-place-set-not-within place st.moved)))
  ///

  (defrule borrow-state-renew-place-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-renew-place place st1)
                                      (borrow-state-renew-place place st2)))
    :enable (borrow-state-included-p set::expensive-rules)))

(define origin-of-variable-p ((origin originp) (var stack-variablep))
  :returns (yes/no booleanp)
  :short "Check if an origin is that of a reference in the type of a variable."
  (origin-case origin
               :variable (equal origin.variable (stack-variable-fix var))
               :caller nil))

(define origin-loan-set-not-of-variable ((var stack-variablep)
                                         (loans origin-loan-setp))
  :returns (new-loans origin-loan-setp)
  :hooks ((:fix :omit (loans)))
  :short "Leave out the loans that the origins of a variable have."
  (b* (((when (set::emptyp loans)) nil)
       (first (origin-loan-fix (set::head loans)))
       (rest (origin-loan-set-not-of-variable var (set::tail loans))))
    (if (origin-of-variable-p (origin-loan->origin first) var)
        rest
      (set::insert first rest)))
  :verify-guards :after-returns
  ///

  (defrule in-of-origin-loan-set-not-of-variable
    (implies (origin-loan-setp loans)
             (equal (set::in pair (origin-loan-set-not-of-variable var loans))
                    (and (set::in pair loans)
                         (not (origin-of-variable-p (origin-loan->origin pair)
                                                    var)))))
    :induct (origin-loan-set-not-of-variable var loans)
    :enable set::in))

(define origin-flow-set-not-of-variable ((var stack-variablep)
                                         (flows origin-flow-setp))
  :returns (new-flows origin-flow-setp)
  :hooks ((:fix :omit (flows)))
  :short "Leave out the flows from and into the origins of a variable."
  (b* (((when (set::emptyp flows)) nil)
       (first (origin-flow-fix (set::head flows)))
       (rest (origin-flow-set-not-of-variable var (set::tail flows))))
    (if (or (origin-of-variable-p (origin-flow->from first) var)
            (origin-of-variable-p (origin-flow->to first) var))
        rest
      (set::insert first rest)))
  :verify-guards :after-returns
  ///

  (defrule in-of-origin-flow-set-not-of-variable
    (implies (origin-flow-setp flows)
             (equal (set::in pair (origin-flow-set-not-of-variable var flows))
                    (and (set::in pair flows)
                         (not (origin-of-variable-p (origin-flow->from pair)
                                                    var))
                         (not (origin-of-variable-p (origin-flow->to pair)
                                                    var)))))
    :induct (origin-flow-set-not-of-variable var flows)
    :enable set::in))

(define borrow-state-renew-variable ((var stack-variablep) (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after a variable is assigned,
          before the loans of its new value are added,
          or after its storage ends."
  :long
  (xdoc::topstring
   (xdoc::p
    "The variable is a place with a new value
     (see @(tsee borrow-state-renew-place)).
     Also, nothing that was known about its references matters now,
     and it is not lost any more.
     What flowed through it remains:
     if @('p') flowed into @('q') and @('q') into @('r'),
     then the state also has the flow from @('p') into @('r')."))
  (b* (((borrow-state st)
        (borrow-state-renew-place (static-place-of-variable var) st)))
    (change-borrow-state
     st
     :loans (origin-loan-set-not-of-variable var st.loans)
     :flows (origin-flow-set-not-of-variable var st.flows)
     :lost (set::delete (stack-variable-fix var) st.lost)))
  ///

  (defrule borrow-state-renew-variable-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-renew-variable var st1)
                                      (borrow-state-renew-variable var st2)))
    :enable (borrow-state-included-p
             borrow-state-renew-place
             set::expensive-rules)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lost variables and moved places.

(define borrow-state-lost-p ((var stack-variablep) (st borrow-statep))
  :returns (yes/no booleanp)
  :short "Check if a variable is lost."
  (set::in (stack-variable-fix var) (borrow-state->lost st))
  ///

  (defruled borrow-state-lost-p-monotone
    (implies (and (borrow-state-included-p st1 st2)
                  (borrow-state-lost-p var st1))
             (borrow-state-lost-p var st2))
    :enable (borrow-state-included-p set::expensive-rules)))

(define borrow-state-move ((place static-placep) (st borrow-statep))
  :returns (new-st borrow-statep)
  :short "The state after the value of a place is moved out of it."
  (b* (((borrow-state st) st))
    (change-borrow-state st
                         :moved (set::insert (static-place-fix place)
                                             st.moved)))
  ///

  (defret borrow-state-move-extends
    (implies (borrow-state-included-p st0 st)
             (borrow-state-included-p st0 new-st))
    :hints (("Goal" :in-theory (acl2::enable* borrow-state-included-p
                                              set::expensive-rules))))

  (defrule borrow-state-move-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-move place st1)
                                      (borrow-state-move place st2)))
    :enable (borrow-state-included-p set::expensive-rules)))

(define static-place-set-overlap-p ((place static-placep)
                                    (places static-place-setp))
  :returns (yes/no booleanp)
  :hooks ((:fix :omit (places)))
  :short "Check if a place overlaps with one of some others."
  (and (not (set::emptyp places))
       (or (static-place-overlap-p (set::head places) place)
           (static-place-set-overlap-p place (set::tail places))))
  ///

  (defruled static-place-set-overlap-p-when-in
    (implies (and (static-place-overlap-p place1 place)
                  (set::in place1 places))
             (static-place-set-overlap-p place places))
    :induct (static-place-set-overlap-p place places)
    :enable set::in)

  (defruled static-place-set-overlap-p-monotone
    (implies (and (set::subset places1 places2)
                  (static-place-set-overlap-p place places1))
             (static-place-set-overlap-p place places2))
    :induct (static-place-set-overlap-p place places1)
    :enable (static-place-set-overlap-p-when-in set::expensive-rules)))

(define borrow-state-moved-p ((place static-placep) (st borrow-statep))
  :returns (yes/no booleanp)
  :short "Check if the value of a place, or a part of it, may have been moved,
          so that the place cannot be used."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is also so if what the place is a part of was moved,
     or a reference that it goes through.
     After a pattern has moved one element of an array,
     no element can be used with an index expression."))
  (static-place-set-overlap-p place (borrow-state->moved st))
  ///

  (defruled borrow-state-moved-p-monotone
    (implies (and (borrow-state-included-p st1 st2)
                  (borrow-state-moved-p place st1))
             (borrow-state-moved-p place st2))
    :enable (borrow-state-included-p
             static-place-set-overlap-p-monotone)))

(define borrow-state-assignable-p ((place static-placep) (st borrow-statep))
  :returns (yes/no booleanp)
  :short "Check if a place can be assigned, as far as moved values matter."
  :long
  (xdoc::topstring
   (xdoc::p
    "What the place is a part of must not have been moved,
     nor a reference that it goes through.
     The place itself and its parts may have been moved,
     since they get a new value:
     @('t.0') can be assigned after @('t.0') is moved,
     but not after @('t') is.
     After a pattern has moved one element of an array,
     no element can be assigned with an index expression."))
  (not (borrow-state-moved-p place (borrow-state-renew-place place st)))
  ///

  (defruled borrow-state-assignable-p-monotone
    (implies (and (borrow-state-included-p st1 st2)
                  (borrow-state-assignable-p place st2))
             (borrow-state-assignable-p place st1))
    :use (:instance borrow-state-moved-p-monotone
                    (st1 (borrow-state-renew-place place st1))
                    (st2 (borrow-state-renew-place place st2)))))
