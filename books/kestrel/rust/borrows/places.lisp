; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../evaluation/values")

(include-book "centaur/fty/baselists" :dir :system)
(include-book "kestrel/fty/defset" :dir :system)

(local (include-book "kestrel/lists-light/append" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ static-places
  :parents (borrow-checking)
  :short "The places of a function, as they are known without running it,
          and when two of them overlap."
  :long
  (xdoc::topstring
   (xdoc::p
    "A static place is a variable of the function and the steps from it:
     the fields, the elements, and the dereferences
     that lead to a part of the variable or to what it refers to.
     It is what an expression like @('(*r).1') says about a place
     before the program runs.
     The places of a run are pointers (see @(tsee pointer)),
     which have allocations instead of variables,
     and indexes instead of index expressions.")
   (xdoc::p
    "Two static places overlap unless it is certain
     that they have no part of memory in common.
     This is decided as in rustc 1.87.0 and 1.100.0,
     by comparing the steps one by one from the variables:
     two different fields do not overlap,
     nor do fields of two different variants,
     nor do two elements of an array that patterns give different indexes,
     as in @('[x, _]') and @('[_, y]').
     Elements with index expressions always overlap,
     also @('a[0]') and @('a[1]')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftagsum stack-variable
  :short "Fixtype of the variables of a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variable is a parameter, another local with a name, or a temporary ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/variables.html"
                 "Reference: Variables")
    "].
     A temporary is for the value of an expression:
     one that is used as a place, as in @('&f()'),
     or one that waits for other values,
     as the first argument of a call waits for the second.")
   (xdoc::p
    "A variable is named by a node of the function:
     the expression whose value a temporary holds,
     or what binds a local, such as a @('let').
     So the two locals of @('let x = 1; let x = 2;') are different variables.
     The number of variables does not depend on how often a loop is run.
     A node is given by the numbers of the parts that lead to it."))
  (:local ((name string)
           (node nat-list)))
  (:temporary ((node nat-list)))
  :pred stack-variablep)

(fty::deftagsum static-step
  :short "Fixtype of the steps of static places."
  :long
  (xdoc::topstring
   (xdoc::p
    "A step goes to a part of the value at a place,
     as a step of a pointer does (see @(tsee pointer-step));
     to an element of an array whose index an expression gives;
     or to what the reference at a place refers to.
     The patterns of arrays give steps with indexes.
     As in rustc, an index that is a literal, as in @('a[0]'),
     is an expression like any other."))
  (:part ((step pointer-step)))
  (:any-element ())
  (:dereference ())
  :pred static-stepp)

(fty::deflist static-step-list
  :short "Fixtype of lists of steps of static places."
  :elt-type static-step
  :true-listp t
  :elementp-of-nil nil
  :pred static-step-listp)

(fty::defprod static-place
  :short "Fixtype of static places."
  :long
  (xdoc::topstring
   (xdoc::p
    "The steps are in the order in which they are taken from the variable:
     those of @('(*r).1') are the dereference and then the field.
     (A @(tsee pointer) has its steps in the opposite order.)"))
  ((variable stack-variable)
   (steps static-step-list))
  :pred static-placep)

(fty::defset static-place-set
  :short "Fixtype of sets of static places."
  :elt-type static-place
  :elementp-of-nil nil
  :pred static-place-setp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Making places.

(define static-place-of-variable ((var stack-variablep))
  :returns (place static-placep)
  :short "The place of a whole variable."
  (make-static-place :variable var :steps nil))

(define static-place-extend ((step static-stepp) (place static-placep))
  :returns (new-place static-placep)
  :short "The place where a step leads from a place."
  (change-static-place place
                       :steps (append (static-place->steps place)
                                      (list (static-step-fix step)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Overlap.

(define pointer-step-overlap-p ((step1 pointer-stepp) (step2 pointer-stepp))
  :returns (yes/no booleanp)
  :short "Check if the parts of a value to which two steps lead
          can have something in common."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two elements, or two ranges of elements, are compared by their indexes.
     As in rustc, a range without elements that is inside another one,
     as that of @('r') in @('[_, r @ .., _]') for an array of two elements,
     overlaps with it.
     Steps of different kinds do not lead from values of the same type,
     apart from an element and a range;
     so it does not matter that they overlap here."))
  (pointer-step-case
   step1
   :element
   (pointer-step-case step2
                      :element (equal step1.index step2.index)
                      :elements (and (<= step2.start step1.index)
                                     (< step1.index
                                        (+ step2.start step2.length)))
                      :otherwise t)
   :elements
   (pointer-step-case step2
                      :element (and (<= step1.start step2.index)
                                    (< step2.index
                                       (+ step1.start step1.length)))
                      :elements (and (< step2.start
                                        (+ step1.start step1.length))
                                     (< step1.start
                                        (+ step2.start step2.length)))
                      :otherwise t)
   :field
   (pointer-step-case step2
                      :field (equal step1.index step2.index)
                      :otherwise t)
   :variant-field
   (pointer-step-case step2
                      :variant-field (and (equal step1.variant step2.variant)
                                          (equal step1.index step2.index))
                      :otherwise t))
  ///

  (defruled pointer-step-overlap-p-symmetric
    (equal (pointer-step-overlap-p step1 step2)
           (pointer-step-overlap-p step2 step1))))

(define static-step-overlap-p ((step1 static-stepp) (step2 static-stepp))
  :returns (yes/no booleanp)
  :short "Check if the places to which two steps lead from the same place
          can have something in common."
  :long
  (xdoc::topstring
   (xdoc::p
    "An element with an index expression overlaps with every element.
     Two dereferences lead to the same place."))
  (static-step-case
   step1
   :part (static-step-case step2
                           :part (pointer-step-overlap-p step1.step step2.step)
                           :otherwise t)
   :otherwise t)
  ///

  (defruled static-step-overlap-p-symmetric
    (equal (static-step-overlap-p step1 step2)
           (static-step-overlap-p step2 step1))
    :enable pointer-step-overlap-p-symmetric))

(define static-step-list-overlap-p ((steps1 static-step-listp)
                                    (steps2 static-step-listp))
  :returns (yes/no booleanp)
  :short "Check if the places to which two lists of steps lead
          from the same place can have something in common."
  :long
  (xdoc::topstring
   (xdoc::p
    "If one of the lists ends first, and no steps before differ,
     then the other leads to a part of its place,
     or to what a part of its place refers to,
     which counts as overlapping here
     (see @(tsee static-place-behind-p))."))
  (or (endp steps1)
      (endp steps2)
      (and (static-step-overlap-p (car steps1) (car steps2))
           (static-step-list-overlap-p (cdr steps1) (cdr steps2))))
  ///

  (defruled static-step-list-overlap-p-symmetric
    (equal (static-step-list-overlap-p steps1 steps2)
           (static-step-list-overlap-p steps2 steps1))
    :induct t
    :enable static-step-overlap-p-symmetric)

  (defruled static-step-list-overlap-p-of-append
    (implies (static-step-list-overlap-p (append steps1 more) steps2)
             (static-step-list-overlap-p steps1 steps2))
    :induct t
    :enable append))

(define static-place-overlap-p ((place1 static-placep) (place2 static-placep))
  :returns (yes/no booleanp)
  :short "Check if two places can have something in common,
          or if one is behind the other."
  (b* (((static-place place1) place1)
       ((static-place place2) place2))
    (and (equal place1.variable place2.variable)
         (static-step-list-overlap-p place1.steps place2.steps)))
  ///

  (defruled static-place-overlap-p-symmetric
    (equal (static-place-overlap-p place1 place2)
           (static-place-overlap-p place2 place1))
    :enable static-step-list-overlap-p-symmetric)

  (defruled static-place-overlap-p-of-static-place-extend
    :short "What overlaps with where a step leads from a place
            overlaps with the place."
    (implies (static-place-overlap-p (static-place-extend step place) place2)
             (static-place-overlap-p place place2))
    :enable (static-place-extend
             static-step-list-overlap-p-of-append)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places that go through others.

(define static-step-list-within-p ((steps static-step-listp)
                                   (outer static-step-listp))
  :returns (yes/no booleanp)
  :short "Check if some steps certainly begin with some others."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two elements with index expressions may be different,
     so this is false if the others have one."))
  (or (endp outer)
      (and (not (endp steps))
           (not (static-step-case (car outer) :any-element))
           (equal (static-step-fix (car steps))
                  (static-step-fix (car outer)))
           (static-step-list-within-p (cdr steps) (cdr outer)))))

(define static-place-within-p ((place static-placep) (outer static-placep))
  :returns (yes/no booleanp)
  :short "Check if a place certainly goes through another one,
          or is the same:
          if it is a part of the other,
          or what a part of the other refers to."
  :long
  (xdoc::topstring
   (xdoc::p
    "For example, @('t.0') and @('*t.0') are within @('t.0') and @('t'),
     but @('*a[i]') is not within @('a[i]')
     if the two are written at different points of the program:
     the values of @('i') may be different."))
  (b* (((static-place place) place)
       ((static-place outer) outer))
    (and (equal place.variable outer.variable)
         (static-step-list-within-p place.steps outer.steps))))

(define static-step-list-indirect-p ((steps static-step-listp))
  :returns (yes/no booleanp)
  :short "Check if one of some steps is a dereference."
  (and (not (endp steps))
       (or (static-step-case (car steps) :dereference)
           (static-step-list-indirect-p (cdr steps)))))

(define static-place-indirect-p ((place static-placep))
  :returns (yes/no booleanp)
  :short "Check if a place goes through a reference,
          so that it is not a part of its variable."
  (static-step-list-indirect-p (static-place->steps place)))

(define static-step-list-after ((steps static-step-listp)
                                (outer static-step-listp))
  :returns (rest static-step-listp)
  :short "The steps that come after as many as there are in another list."
  (cond ((endp outer) (static-step-list-fix steps))
        ((endp steps) nil)
        (t (static-step-list-after (cdr steps) (cdr outer)))))

(define static-place-behind-p ((place static-placep) (outer static-placep))
  :returns (yes/no booleanp)
  :short "Check if a place that overlaps with another one
          is behind a reference in it."
  :long
  (xdoc::topstring
   (xdoc::p
    "For example, @('*t.0') is behind @('t.0') and @('t'), but @('t.0') is not.
     An assignment to @('t') does not change what @('*t.0') was before,
     but makes @('t.0') refer to another place.
     Only the steps after those of the other place count."))
  (static-step-list-indirect-p
   (static-step-list-after (static-place->steps place)
                           (static-place->steps outer))))

(define static-place-deeper-p ((place static-placep) (outer static-placep))
  :returns (yes/no booleanp)
  :short "Check if a place has more steps than another one."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the two overlap, the first is then a part of the second,
     or behind a reference in it, and not the whole."))
  (> (len (static-place->steps place))
     (len (static-place->steps outer))))
