; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "loans")

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ typed-places
  :parents (borrow-checking)
  :short "The places of a function with their types and their origins."
  :long
  (xdoc::topstring
   (xdoc::p
    "An expression like @('(*r).1') says more about a place than its steps
     (see @(tsee static-place)):
     the type of what is there,
     the origins of the references in this type,
     and what can be done with the place.
     All this is known from the types of the variables,
     at any point of the function (see @(tsee typed-place))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftagsum place-mutability
  :short "Fixtype of what allows or forbids a change of a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "A place can be changed and mutably borrowed
     if it is a part of a variable with @('mut') or of a temporary,
     or if it is behind @('&mut') references only.
     It cannot if it is a part of a variable without @('mut')
     (rustc's errors E0384, E0594, and E0596),
     or if it is behind a shared reference (E0594 and E0596).
     We keep the last two apart,
     since only the last one matters for undefined behavior."))
  (:mutable ())
  (:immutable-variable ())
  (:behind-shared ())
  :pred place-mutabilityp)

(fty::defprod typed-place
  :short "Fixtype of places of a function
          with what is known about them from the types."
  :long
  (xdoc::topstring
   (xdoc::p
    "Besides the place and its type, there are:")
   (xdoc::ul
    (xdoc::li
     "The origins of the references in the type, in their order.
      There may be more than that in the list;
      those after the ones of the type do not matter.")
    (xdoc::li
     "The origins of the references that lead to the place,
      the last one first, back to the last shared one.
      A borrow of the place may come from the loans of these:
      @('&mut **r'), with the type @('&mut &mut u8') of @('r'),
      can be used only as long as @('r') and @('*r') can.
      What leads to a shared reference does not matter,
      since a shared reference can be copied.")
    (xdoc::li
     "The origins of all the references in the type of the variable.")
    (xdoc::li
     "What allows or forbids a change of the place.")
    (xdoc::li
     "Whether a borrow of the place makes no loan.
      This is so behind a shared reference (see @(tsee loan)),
      and for a constant, which is in no storage that ends.")
    (xdoc::li
     "Whether the program writes the type,
      as in @('let x: &(&u8, u8) = &p;').
      What is behind a reference lives at least as long as the reference.
      rustc adds this as a flow from each inner origin into the outer one
      if the type is written, and not if it is inferred,
      although it makes no difference for what the program does."))
   (xdoc::p
    "A name stands for a typed place.
     This is that of its variable, but for a name in a guard
     that the pattern binds by value:
     it is what a shared reference to the matched place refers to."))
  ((place static-place)
   (type type)
   (origins origin-list)
   (through origin-list)
   (variable-origins origin-set)
   (mutability place-mutability)
   (no-loan bool)
   (written bool))
  :pred typed-placep)

(fty::deflist typed-place-list
  :short "Fixtype of lists of typed places."
  :elt-type typed-place
  :true-listp t
  :elementp-of-nil nil
  :pred typed-place-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Variables.

(define origin-list-set ((origins origin-listp))
  :returns (set origin-setp)
  :short "The set of the origins in a list."
  (if (endp origins)
      nil
    (set::insert (origin-fix (car origins))
                 (origin-list-set (cdr origins))))
  :verify-guards :after-returns)

(define typed-place-of-variable ((var stack-variablep)
                                 (type typep)
                                 (mutability place-mutabilityp)
                                 (written booleanp))
  :returns (new-place typed-placep)
  :short "The typed place of a whole variable with origins of its own."
  (b* ((origins (stack-variable-origins var 0 (type-references type))))
    (make-typed-place :place (static-place-of-variable var)
                      :type type
                      :origins origins
                      :through nil
                      :variable-origins (origin-list-set origins)
                      :mutability mutability
                      :no-loan nil
                      :written written)))

(define caller-origins ((index natp) (count natp))
  :returns (origins origin-listp)
  :short "Some of the origins of the caller, from an index on."
  (if (zp count)
      nil
    (cons (origin-caller index)
          (caller-origins (1+ (lnfix index)) (1- count))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define typed-place-of-parameter ((var stack-variablep)
                                  (type typep)
                                  (index natp)
                                  (mutability place-mutabilityp))
  :returns (new-place typed-placep)
  :short "The typed place of a parameter,
          whose origins are those of the caller from an index on."
  (b* ((origins (caller-origins index (type-references type))))
    (make-typed-place :place (static-place-of-variable var)
                      :type type
                      :origins origins
                      :through nil
                      :variable-origins (origin-list-set origins)
                      :mutability mutability
                      :no-loan nil
                      :written nil)))

(define typed-place-of-result ((type typep))
  :returns (new-place typed-placep)
  :short "The typed place for the value that a function returns."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is a temporary, named by the root of the function.
     All the references in its type have the same origin,
     the first of the caller:
     if the result has references, then the types of the parameters
     have only one, whose lifetime is that of the result."))
  (b* ((var (stack-variable-temporary nil))
       (origins (repeat (type-references type) (origin-caller 0))))
    (make-typed-place :place (static-place-of-variable var)
                      :type type
                      :origins origins
                      :through nil
                      :variable-origins (origin-list-set origins)
                      :mutability (place-mutability-mutable)
                      :no-loan nil
                      :written nil)))

(define typed-place-whole-variable-p ((p typed-placep))
  :returns (yes/no booleanp)
  :short "Check if a place is a whole variable."
  (endp (static-place->steps (typed-place->place p))))

(define typed-place-variable ((p typed-placep))
  :returns (var stack-variablep)
  :short "The variable of a typed place."
  (static-place->variable (typed-place->place p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Steps.

(define typed-place-dereference ((p typed-placep))
  :returns (new-place typed-placep)
  :short "The place to which the reference at a place refers."
  :long
  (xdoc::topstring
   (xdoc::p
    "What is behind a @('&mut') can be changed
     unless that @('&mut') is itself behind a shared reference;
     whether the variable has @('mut') does not matter."))
  (b* (((typed-place p) p)
       (place (static-place-extend (static-step-dereference) p.place)))
    (type-case
     p.type
     :reference
     (b* ((origin (and (consp p.origins) (list (car p.origins)))))
       (change-typed-place
        p
        :place place
        :type p.type.type
        :origins (cdr p.origins)
        :through (if p.type.mut (append origin p.through) origin)
        :mutability (if (and p.type.mut
                             (not (place-mutability-case p.mutability
                                                         :behind-shared)))
                        (place-mutability-mutable)
                      (place-mutability-behind-shared))
        :no-loan (or p.no-loan (not p.type.mut))
        :written nil))
     :otherwise (change-typed-place p :place place :written nil))))

(define type-list-nth-or-unit ((index natp) (types type-listp))
  :returns (type typep)
  :short "The type of an index in a list, or the unit type if there is none."
  (cond ((endp types) (type-unit))
        ((zp index) (type-fix (car types)))
        (t (type-list-nth-or-unit (1- index) (cdr types))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define type-list-references-before ((index natp) (types type-listp))
  :returns (count natp)
  :short "The number of references in the types of a list before an index."
  (cond ((endp types) 0)
        ((zp index) 0)
        (t (+ (type-references (car types))
              (type-list-references-before (1- index) (cdr types)))))
  :measure (acl2-count types)
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define typed-place-field ((variantp booleanp)
                           (variant stringp)
                           (index natp)
                           (types type-listp)
                           (p typed-placep))
  :returns (new-place typed-placep)
  :short "The place of a field of a tuple or a struct, or of a variant,
          given the types of the fields."
  :long
  (xdoc::topstring
   (xdoc::p
    "No struct and no enumeration of R0 has a field with a reference,
     so for them no origins are left out before those of the field."))
  (b* (((typed-place p) p)
       (step (if variantp
                 (make-pointer-step-variant-field :variant variant
                                                  :index index)
               (pointer-step-field index)))
       (count (type-list-references-before index types)))
    (change-typed-place p
                        :place (static-place-extend (static-step-part step)
                                                    p.place)
                        :type (type-list-nth-or-unit index types)
                        :origins (nthcdr count p.origins)
                        :written nil)))

(define typed-place-element ((step static-stepp) (p typed-placep))
  :returns (new-place typed-placep)
  :short "The place of an element of an array, to which a step leads."
  (b* (((typed-place p) p))
    (change-typed-place p
                        :place (static-place-extend step p.place)
                        :type (type-case p.type
                                         :array p.type.type
                                         :otherwise (type-unit))
                        :written nil)))

(define typed-place-elements ((start natp) (length natp) (p typed-placep))
  :returns (new-place typed-placep)
  :short "The place of some consecutive elements of an array."
  (b* (((typed-place p) p)
       (step (static-step-part (make-pointer-step-elements :start start
                                                           :length length))))
    (change-typed-place p
                        :place (static-place-extend step p.place)
                        :type (type-case p.type
                                         :array (change-type-array
                                                 p.type
                                                 :length length)
                                         :otherwise (type-unit))
                        :written nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What a borrow or a move needs to know.

(define static-step-list-movable-p ((steps static-step-listp))
  :returns (yes/no booleanp)
  :short "Check if steps lead only through fields and through elements
          that patterns give."
  (or (endp steps)
      (and (static-step-case (car steps) :part)
           (static-step-list-movable-p (cdr steps)))))

(define typed-place-movable-p ((p typed-placep))
  :returns (yes/no booleanp)
  :short "Check if a value can be moved out of a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "It cannot be moved out of what a reference refers to
     (rustc's error E0507),
     nor out of an element of an array with an index expression (E0508)."))
  (static-step-list-movable-p
   (static-place->steps (typed-place->place p))))

(defines type-nested-flows
  :short "The flows from the inner references of a type to the outer ones."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are for a type that the program writes (see @(tsee typed-place)).
     The origins are those of the references in the type;
     @('outer') has that of the reference around the type, if there is one."))

  (define type-nested-flows ((type typep)
                             (origins origin-listp)
                             (outer origin-listp))
    :returns (flows type-flow-listp)
    :measure (type-count type)
    (type-case
     type
     :reference
     (b* ((origins (origin-list-fix origins))
          ((unless (consp origins)) nil)
          (flows (type-nested-flows type.type
                                    (cdr origins)
                                    (list (car origins)))))
       (if (consp outer)
           (cons (make-type-flow :from (car origins)
                                 :to (car outer)
                                 :mutual nil)
                 flows)
         flows))
     :tuple (type-list-nested-flows type.elements origins outer)
     :array (type-nested-flows type.type origins outer)
     :otherwise nil))

  (define type-list-nested-flows ((types type-listp)
                                  (origins origin-listp)
                                  (outer origin-listp))
    :returns (flows type-flow-listp)
    :measure (type-list-count types)
    (b* (((when (endp types)) nil))
      (append (type-nested-flows (car types) origins outer)
              (type-list-nested-flows
               (cdr types)
               (nthcdr (type-references (car types))
                       (origin-list-fix origins))
               outer))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual type-nested-flows))
