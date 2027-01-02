; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "place-matching")

(include-book "kestrel/fty/defomap" :dir :system)

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/omaps/delete" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ checking-states
  :parents (borrow-checking)
  :short "What borrow checking keeps while it goes through a function,
          and the steps that it takes."
  :long
  (xdoc::topstring
   (xdoc::p
    "Borrow checking goes through a function once,
     in the order in which the function is evaluated.
     It keeps what may be the case at the current point
     (see @(tsee borrow-state)), if control can reach this point,
     and what it has found before (see @(tsee checking-state)).
     Each step of an evaluation changes this:
     a place is read, a value is put into a variable,
     a scope ends, or control jumps.")
   (xdoc::p
    "The steps are functions on all states.
     At a point that control does not reach, they do nothing:
     as in rustc, nothing is wrong with such code.
     A step that is not allowed adds an error, and then does the same as if
     it were allowed.
     No step takes an error away,
     so if there is none at the end then there was none at any time."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deflist static-place-list
  :short "Fixtype of lists of static places."
  :elt-type static-place
  :true-listp t
  :elementp-of-nil nil
  :pred static-place-listp)

(fty::deflist stack-variable-set-list
  :short "Fixtype of lists of sets of variables."
  :elt-type stack-variable-set
  :true-listp t
  :elementp-of-nil t
  :pred stack-variable-set-listp)

(fty::defprod borrow-point
  :short "Fixtype of what is known at a point that control can reach."
  :long
  (xdoc::topstring
   (xdoc::p
    "Besides the state of the loans,
     there are the variables whose storage ends
     with each of the scopes that are open, the innermost first,
     as in @(tsee eval-state).
     A scope is named by the number of the scopes that it is in."))
  ((borrows borrow-state)
   (scopes stack-variable-set-list))
  :pred borrow-pointp)

(fty::defoption borrow-point-option
  borrow-point
  :short "Fixtype of what is known at a point,
          or none if control does not reach it."
  :pred borrow-point-optionp)

(fty::defprod jump
  :short "Fixtype of the jumps in a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "A jump is given by where it leads:
     after a loop or a labeled block, by a @('break'),
     or to the start of the next iteration of a loop, by a @('continue').
     The loop or the block is given by its node."))
  ((node nat-list)
   (continue bool))
  :pred jumpp)

(fty::defomap jump-map
  :short "Fixtype of maps from jumps to what is known when they arrive."
  :key-type jump
  :val-type borrow-point
  :pred jump-mapp)

(fty::defomap loop-state-map
  :short "Fixtype of maps from loops, given by their nodes,
          to states of the loans."
  :key-type nat-list
  :val-type borrow-state
  :pred loop-state-mapp)

(fty::deftagsum borrow-error-kind
  :short "Fixtype of the kinds of errors of borrow checking."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are, with the errors of rustc in parentheses:")
   (xdoc::ul
    (xdoc::li
     "@(':lost'): a variable is used,
      but there was a conflict with a loan of one of its references
      (E0499, E0502, E0503, E0505, E0506, E0510, E0597, E0716).")
    (xdoc::li
     "@(':moved'): a place is used, but its value was moved (E0382).")
    (xdoc::li
     "@(':caller'): a reference gets to the caller
      that may not live as long as the caller may use it
      (E0515, E0597, or @('lifetime may not live long enough')),
      or a place is accessed that the caller has borrowed
      (E0499, E0502, E0505, E0506).")
    (xdoc::li
     "@(':moved-out'): a value that is not @('Copy') is moved
      out of a reference or out of an element of an array (E0507, E0508).")
    (xdoc::li
     "@(':immutable'): a variable without @('mut') is changed
      or mutably borrowed (E0384, E0594, E0596).")
    (xdoc::li
     "@(':shared'): what is behind a shared reference is changed
      or mutably borrowed (E0594, E0596).")
    (xdoc::li
     "@(':unsupported'): the program is not in R0, or has no types.")))
  (:lost ())
  (:moved ())
  (:caller ())
  (:moved-out ())
  (:immutable ())
  (:shared ())
  (:unsupported ())
  :pred borrow-error-kind-p)

(fty::defprod borrow-error
  :short "Fixtype of errors of borrow checking."
  :long
  (xdoc::topstring
   (xdoc::p
    "An error has the node where it was found,
     which is that of the use, and not that of what it conflicts with."))
  ((kind borrow-error-kind)
   (node nat-list))
  :pred borrow-errorp)

(fty::deflist borrow-error-list
  :short "Fixtype of lists of errors of borrow checking."
  :elt-type borrow-error
  :true-listp t
  :elementp-of-nil nil
  :pred borrow-error-listp)

(fty::defprod checking-state
  :short "Fixtype of what borrow checking keeps
          while it goes through a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are:")
   (xdoc::ul
    (xdoc::li
     "what is known at the current point, if control can reach it;")
    (xdoc::li
     "what is known when the jumps arrive that have been found so far,
      and have not arrived yet;")
    (xdoc::li
     "for each loop that has been gone through,
      what may be the case at the start of an iteration;")
    (xdoc::li
     "the errors.")))
  ((point borrow-point-option)
   (jumps jump-map)
   (loops loop-state-map)
   (errors borrow-error-list))
  :pred checking-statep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The current point.

(define checking-state-borrows ((cs checking-statep))
  :returns (borrows borrow-statep)
  :short "The state of the loans at the current point."
  :long
  (xdoc::topstring
   (xdoc::p
    "If control does not reach it, nothing is borrowed, lost, or moved."))
  (b* (((checking-state cs) cs))
    (borrow-point-option-case cs.point
                              :some (borrow-point->borrows cs.point.val)
                              :none (borrow-state-empty))))

(define checking-state-change-borrows ((borrows borrow-statep)
                                       (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Replace the state of the loans at the current point,
          if control reaches it."
  (b* (((checking-state cs) cs))
    (borrow-point-option-case
     cs.point
     :some (change-checking-state cs
                                  :point (change-borrow-point cs.point.val
                                                              :borrows borrows))
     :none (checking-state-fix cs))))

(define checking-error ((kind borrow-error-kind-p)
                        (node nat-listp)
                        (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Add an error, if control reaches the current point."
  (b* (((checking-state cs) cs))
    (borrow-point-option-case
     cs.point
     :some (change-checking-state cs
                                  :errors (cons (make-borrow-error :kind kind
                                                                   :node node)
                                                cs.errors))
     :none (checking-state-fix cs))))

(define checking-error-unless ((okp booleanp)
                               (kind borrow-error-kind-p)
                               (node nat-listp)
                               (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Add an error unless a condition holds."
  (if okp
      (checking-state-fix cs)
    (checking-error kind node cs)))

(define checking-stop ((cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The state after something that has no value:
          control does not reach what comes next."
  (change-checking-state cs :point (borrow-point-option-none)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Accesses and uses.

(define checking-access ((place static-placep)
                         (kind access-kindp)
                         (shallow booleanp)
                         (node nat-listp)
                         (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "An access to a place."
  (b* ((access (make-place-access :place place :kind kind :shallow shallow))
       (borrows (checking-state-borrows cs))
       (cs (checking-error-unless (borrow-state-access-allowed-p access borrows)
                                  (borrow-error-kind-caller)
                                  node
                                  cs)))
    (checking-state-change-borrows (borrow-state-access access borrows) cs)))

(define checking-use-variable ((var stack-variablep)
                               (node nat-listp)
                               (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A use of a variable, which must not be lost."
  (checking-error-unless
   (not (borrow-state-lost-p var (checking-state-borrows cs)))
   (borrow-error-kind-lost)
   node
   cs))

(define checking-use-place ((place static-placep)
                            (node nat-listp)
                            (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A use of a place:
          its variable must not be lost,
          and neither it nor a part of it must be moved."
  (b* ((cs (checking-use-variable (static-place->variable place) node cs)))
    (checking-error-unless
     (not (borrow-state-moved-p place (checking-state-borrows cs)))
     (borrow-error-kind-moved)
     node
     cs)))

(define checking-mutable ((p typed-placep)
                          (node nat-listp)
                          (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A use of a place that changes it, or borrows it mutably."
  (b* (((typed-place p) p))
    (place-mutability-case
     p.mutability
     :mutable (checking-state-fix cs)
     :immutable-variable (checking-error (borrow-error-kind-immutable) node cs)
     :behind-shared (checking-error (borrow-error-kind-shared) node cs))))

(define checking-test ((test place-testp)
                       (node nat-listp)
                       (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A test of a place by a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "A test for a variant is a shallow read."))
  (b* (((place-test test) test)
       (cs (checking-use-place test.place node cs))
       (shallow (place-test-kind-case test.kind :variant)))
    (checking-access test.place (access-kind-read) shallow node cs)))

(define checking-tests ((tests place-test-listp)
                        (node nat-listp)
                        (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Some tests of places by a pattern."
  (if (endp tests)
      (checking-state-fix cs)
    (checking-tests (cdr tests)
                    node
                    (checking-test (car tests) node cs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Values.

(define checking-flows ((flows type-flow-listp)
                        (rules borrow-rulesp)
                        (node nat-listp)
                        (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The flows from a value into the place where it is put."
  :long
  (xdoc::topstring
   (xdoc::p
    "If this gives a loan to the caller, it must be one that it may have
     (see @(tsee borrow-state-caller-valid-p))."))
  (b* ((borrows (borrow-state-add-type-flows flows
                                             rules
                                             (checking-state-borrows cs)))
       (cs (checking-error-unless (borrow-state-caller-valid-p borrows)
                                  (borrow-error-kind-caller)
                                  node
                                  cs)))
    (checking-state-change-borrows borrows cs)))

(define checking-renew ((p typed-placep)
                        (rules borrow-rulesp)
                        (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets a new value, whose references are not known yet."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the program writes the type of the place,
     then its inner references flow into its outer ones in Polonius
     (see @(tsee typed-place)).
     The essential rules do not need this."))
  (b* (((typed-place p) p)
       (borrows (checking-state-borrows cs))
       (borrows (if (typed-place-whole-variable-p p)
                    (borrow-state-renew-variable (typed-place-variable p)
                                                 borrows)
                  (borrow-state-renew-place p.place borrows)))
       (borrows (if (and p.written
                         (borrow-rules-case rules :polonius))
                    (borrow-state-add-type-flows
                     (type-nested-flows p.type p.origins nil)
                     rules
                     borrows)
                  borrows)))
    (checking-state-change-borrows borrows cs)))

(define checking-store ((origins origin-listp)
                        (p typed-placep)
                        (rules borrow-rulesp)
                        (node nat-listp)
                        (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets a new value,
          given the origins of the references in the value."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type is that of the place:
     if a @('&mut T') is put where a @('&T') is expected,
     then it is only a @('&T') there."))
  (b* (((typed-place p) p)
       (cs (checking-renew p rules cs)))
    (checking-flows (type-flows p.type origins p.origins nil)
                    rules
                    node
                    cs)))

(define origin-list-flows-into ((froms origin-listp) (to originp))
  :returns (flows type-flow-listp)
  :short "The flows from some origins into another one."
  (if (endp froms)
      nil
    (cons (make-type-flow :from (car froms) :to to :mutual nil)
          (origin-list-flows-into (cdr froms) to))))

(define checking-store-borrow ((source typed-placep)
                               (kind loan-kindp)
                               (p typed-placep)
                               (rules borrow-rulesp)
                               (node nat-listp)
                               (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets a new reference, to another place."
  :long
  (xdoc::topstring
   (xdoc::p
    "The new reference has a loan of the place that it refers to,
     unless there is none for that place.
     It also has the loans of the references that lead to it.
     The references in what it refers to
     are those of the other place:
     they flow into those of the new type,
     and also back, if what is there can be changed
     through the new reference."))
  (b* (((typed-place source) source)
       ((typed-place p) p)
       (cs (checking-renew p rules cs))
       ((unless (and (type-case p.type :reference)
                     (consp p.origins)))
        (checking-error (borrow-error-kind-unsupported) node cs))
       (origin (car p.origins))
       (loan (make-loan-borrow :place source.place :kind kind))
       (borrows (checking-state-borrows cs))
       (borrows (if source.no-loan
                    borrows
                  (borrow-state-add-loan origin loan borrows)))
       (cs (checking-state-change-borrows borrows cs))
       (cs (checking-flows (origin-list-flows-into source.through origin)
                           rules
                           node
                           cs)))
    (checking-flows (type-flows (type-reference->type p.type)
                                source.origins
                                (cdr p.origins)
                                (type-reference->mut p.type))
                    rules
                    node
                    cs)))

(define checking-take ((source typed-placep)
                       (node nat-listp)
                       (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The value of a place is copied,
          or moved if its type is not @('Copy')."
  (b* (((typed-place source) source)
       (cs (checking-use-place source.place node cs))
       ((when (type-copy-p source.type))
        (checking-access source.place (access-kind-read) nil node cs))
       (cs (checking-error-unless (typed-place-movable-p source)
                                  (borrow-error-kind-moved-out)
                                  node
                                  cs))
       (cs (checking-access source.place (access-kind-move) nil node cs)))
    (checking-state-change-borrows
     (borrow-state-move source.place (checking-state-borrows cs))
     cs)))

(define checking-copy-or-move ((source typed-placep)
                               (p typed-placep)
                               (rules borrow-rulesp)
                               (node nat-listp)
                               (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets the value of another one,
          which is moved if its type is not @('Copy')."
  (checking-store (typed-place->origins source)
                  p
                  rules
                  node
                  (checking-take source node cs)))

(define checking-borrow ((source typed-placep)
                         (mut booleanp)
                         (reserve booleanp)
                         (p typed-placep)
                         (rules borrow-rulesp)
                         (node nat-listp)
                         (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A place gets a new reference, by a borrow of another place,
          which a call activates later if @('reserve') is set."
  (b* (((typed-place source) source)
       (cs (checking-use-place source.place node cs))
       (cs (if mut (checking-mutable source node cs) cs))
       (access (cond ((not mut) (access-kind-read))
                     (reserve (access-kind-reserve))
                     (t (access-kind-write))))
       (loan (cond ((not mut) (loan-kind-shared))
                   (reserve (loan-kind-reserved))
                   (t (loan-kind-mut))))
       (cs (checking-access source.place access nil node cs)))
    (checking-store-borrow source loan p rules node cs)))

(define checking-assign ((source typed-placep)
                         (p typed-placep)
                         (rules borrow-rulesp)
                         (node nat-listp)
                         (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "An assignment of the value of a temporary to a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "The place must be one that can be changed.
     To assign a part of a variable, or what it refers to,
     is a use of the variable.
     What the place is a part of must not be moved.
     The assignment is a shallow write.
     Then the temporary is used,
     which may have been lost since it got its value."))
  (b* (((typed-place p) p)
       (cs (if (typed-place-whole-variable-p p)
               cs
             (checking-use-variable (typed-place-variable p) node cs)))
       (cs (checking-error-unless
            (borrow-state-assignable-p p.place (checking-state-borrows cs))
            (borrow-error-kind-moved)
            node
            cs))
       (cs (checking-mutable p node cs))
       (cs (checking-access p.place (access-kind-write) t node cs))
       (cs (checking-use-variable (typed-place-variable source) node cs)))
    (checking-store (typed-place->origins source) p rules node cs)))

(define checking-activate ((places static-place-listp)
                           (node nat-listp)
                           (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A call activates the loans of the places
          that its arguments have reserved."
  (b* (((when (endp places)) (checking-state-fix cs))
       (place (static-place-fix (car places)))
       (access (make-place-access :place place
                                  :kind (access-kind-activate)
                                  :shallow nil))
       (borrows (checking-state-borrows cs))
       (cs (checking-error-unless (borrow-state-access-allowed-p access borrows)
                                  (borrow-error-kind-caller)
                                  node
                                  cs))
       (cs (checking-state-change-borrows (borrow-state-activate place borrows)
                                          cs)))
    (checking-activate (cdr places) node cs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Scopes.

(define borrow-state-end-variable ((var stack-variablep)
                                   (borrows borrow-statep))
  :returns (new-borrows borrow-statep)
  :short "The end of the storage of a variable."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a shallow write, so what has a loan of the variable is lost.
     Then nothing that was known about the variable matters.
     The caller has no loan of it,
     since that is an error as soon as it arises
     (see @(tsee borrow-state-caller-valid-p))."))
  (borrow-state-renew-variable
   var
   (borrow-state-access (make-place-access :place (static-place-of-variable var)
                                           :kind (access-kind-write)
                                           :shallow t)
                        borrows))
  ///

  (defrule borrow-state-end-variable-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-end-variable var st1)
                                      (borrow-state-end-variable var st2)))))

(define borrow-state-end-variables ((vars stack-variable-setp)
                                    (borrows borrow-statep))
  :returns (new-borrows borrow-statep)
  :hooks ((:fix :omit (vars)))
  :short "The end of the storage of some variables."
  (if (set::emptyp vars)
      (borrow-state-fix borrows)
    (borrow-state-end-variables (set::tail vars)
                                (borrow-state-end-variable (set::head vars)
                                                           borrows)))
  ///

  (defrule borrow-state-end-variables-monotone
    (implies (borrow-state-included-p st1 st2)
             (borrow-state-included-p (borrow-state-end-variables vars st1)
                                      (borrow-state-end-variables vars st2)))
    :induct (list (borrow-state-end-variables vars st1)
                  (borrow-state-end-variables vars st2))))

(define borrow-point-end-scope ((point borrow-pointp))
  :returns (new-point borrow-pointp)
  :short "The end of the innermost scope."
  (b* (((borrow-point point) point)
       ((when (endp point.scopes)) (borrow-point-fix point)))
    (make-borrow-point
     :borrows (borrow-state-end-variables (car point.scopes) point.borrows)
     :scopes (cdr point.scopes)))
  ///

  (defret len-of-borrow-point-end-scope
    (implies (consp (borrow-point->scopes point))
             (< (len (borrow-point->scopes new-point))
                (len (borrow-point->scopes point))))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable len)))))

(define borrow-point-end-scopes ((depth natp) (point borrow-pointp))
  :returns (new-point borrow-pointp)
  :short "The end of the innermost scopes, until some number of them is left."
  (if (or (<= (len (borrow-point->scopes point)) (lnfix depth))
          (endp (borrow-point->scopes point)))
      (borrow-point-fix point)
    (borrow-point-end-scopes depth (borrow-point-end-scope point)))
  :measure (len (borrow-point->scopes point)))

(define stack-variable-set-list-add ((var stack-variablep)
                                     (scope natp)
                                     (scopes stack-variable-set-listp))
  :returns (new-scopes stack-variable-set-listp)
  :short "Add a variable to the scope with a number, if it is open."
  (cond ((endp scopes) nil)
        ((equal (len (cdr scopes)) (lnfix scope))
         (cons (set::insert (stack-variable-fix var)
                            (stack-variable-set-fix (car scopes)))
               (stack-variable-set-list-fix (cdr scopes))))
        (t (cons (stack-variable-set-fix (car scopes))
                 (stack-variable-set-list-add var scope (cdr scopes))))))

(define checking-enter-scope ((cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The start of a scope."
  (b* (((checking-state cs) cs))
    (borrow-point-option-case
     cs.point
     :some (b* (((borrow-point point) cs.point.val))
             (change-checking-state
              cs
              :point (change-borrow-point point
                                          :scopes (cons nil point.scopes))))
     :none (checking-state-fix cs))))

(define checking-add-storage ((var stack-variablep)
                              (scope natp)
                              (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "Let the storage of a variable end with a scope."
  (b* (((checking-state cs) cs))
    (borrow-point-option-case
     cs.point
     :some (b* (((borrow-point point) cs.point.val))
             (change-checking-state
              cs
              :point (change-borrow-point
                      point
                      :scopes (stack-variable-set-list-add var
                                                           scope
                                                           point.scopes))))
     :none (checking-state-fix cs))))

(define checking-exit-scope ((cs checking-statep))
  :returns (new-cs checking-statep)
  :short "The end of a scope."
  (b* (((checking-state cs) cs))
    (borrow-point-option-case
     cs.point
     :some (change-checking-state cs
                                  :point (borrow-point-end-scope cs.point.val))
     :none (checking-state-fix cs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Joins.

(define stack-variable-set-list-join ((scopes1 stack-variable-set-listp)
                                      (scopes2 stack-variable-set-listp))
  :returns (scopes stack-variable-set-listp)
  :short "The variables of the open scopes after two ways come together."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two ways have the same scopes,
     but one may have temporaries that the other has not:
     in @('let x = if c { &f() } else { &g() };')
     both temporaries live as long as @('x')."))
  (b* (((when (endp scopes1)) (stack-variable-set-list-fix scopes2))
       ((when (endp scopes2)) (stack-variable-set-list-fix scopes1)))
    (cons (set::union (stack-variable-set-fix (car scopes1))
                      (stack-variable-set-fix (car scopes2)))
          (stack-variable-set-list-join (cdr scopes1) (cdr scopes2)))))

(define borrow-point-option-join ((point1 borrow-point-optionp)
                                  (point2 borrow-point-optionp))
  :returns (point borrow-point-optionp)
  :short "What is known where two ways come together,
          of which control may reach the ends or not."
  (borrow-point-option-case
   point1
   :none (borrow-point-option-fix point2)
   :some
   (borrow-point-option-case
    point2
    :none (borrow-point-option-fix point1)
    :some (b* (((borrow-point p1) point1.val)
               ((borrow-point p2) point2.val))
            (make-borrow-point
             :borrows (borrow-state-join p1.borrows p2.borrows)
             :scopes (stack-variable-set-list-join p1.scopes p2.scopes))))))

(define checking-arrive ((point borrow-point-optionp)
                         (live origin-setp)
                         (rules borrow-rulesp)
                         (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks ((:fix :omit (live)))
  :short "Another way comes to the current point,
          after which the variables with some origins may be used."
  (b* (((checking-state cs) cs)
       (point (borrow-point-option-join cs.point point))
       (cs (change-checking-state cs :point point)))
    (checking-state-change-borrows
     (borrow-state-combine live rules (checking-state-borrows cs))
     cs)))

(define checking-jump ((jump jumpp) (depth natp) (cs checking-statep))
  :returns (new-cs checking-statep)
  :short "A jump, which leaves some number of scopes open."
  (b* (((checking-state cs) cs)
       (jump (jump-fix jump)))
    (borrow-point-option-case
     cs.point
     :some
     (b* ((point (borrow-point-end-scopes depth cs.point.val))
          (before (and (omap::assoc jump cs.jumps)
                       (omap::lookup jump cs.jumps)))
          (point (borrow-point-option-join before point)))
       (change-checking-state cs
                              :point (borrow-point-option-none)
                              :jumps (if point
                                         (omap::update jump point cs.jumps)
                                       cs.jumps)))
     :none (checking-state-fix cs))))

(define checking-land ((jump jumpp)
                       (live origin-setp)
                       (rules borrow-rulesp)
                       (cs checking-statep))
  :returns (new-cs checking-statep)
  :hooks ((:fix :omit (live)))
  :short "The jumps arrive that lead to the current point."
  (b* (((checking-state cs) cs)
       (jump (jump-fix jump))
       (point (and (omap::assoc jump cs.jumps)
                   (omap::lookup jump cs.jumps))))
    (checking-arrive point
                     live
                     rules
                     (change-checking-state cs
                                            :jumps (omap::delete jump
                                                                 cs.jumps)))))
