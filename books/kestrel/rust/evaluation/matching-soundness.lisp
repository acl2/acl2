; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "value-typing")

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/no-duplicatesp-equal" :dir :system))
(local (include-book "kestrel/lists-light/remove1-equal" :dir :system))
(local (include-book "kestrel/lists-light/subsetp-equal" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

; An option that is not nil is a value of its type.
; The rules about lists introduce fix.
(local (in-theory (enable typep-when-type-optionp fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ matching-soundness
  :parents (dynamic-semantics)
  :short "Matching a pattern against a place of its type:
          it does not get stuck, its bindings have their types,
          and exhaustive patterns match."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a part of the proof that a run of a well-typed crate
     does not get stuck.
     It uses the types of the values and of the memory
     (see @(see value-typing)).")
   (xdoc::p
    "If a pattern has a type (see @(tsee pattern-typing-p))
     and a pointer points to a place of the type, then:")
   (xdoc::ul
    (xdoc::li
     "Matching the pattern against the place is not stuck.
      It is undefined behavior if a pattern reads a dangling reference.")
    (xdoc::li
     "Each way in which the pattern matches binds the locals of the pattern
      (see @(tsee pattern-binding-types)),
      each to a place of its type.
      So the locals that are made from the bindings have their types.")
    (xdoc::li
     "If some patterns are exhaustive for the type
      (see @(tsee patterns-exhaustive-p)),
      then one of them has a way,
      unless matching is undefined behavior."))
   (xdoc::p
    "Exhaustiveness is about the values without pointers
     (see @(tsee match-value)).
     For the last point, we build such a value from the one at the place,
     by following its references through the memory
     (see @(tsee val-match-value))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bindings and ways.

(define pattern-binding-list-names ((bindings pattern-binding-listp))
  :returns (names string-listp)
  :short "The names of the locals that some bindings bind."
  (if (endp bindings)
      nil
    (cons (pattern-binding->name (car bindings))
          (pattern-binding-list-names (cdr bindings)))))

(define pattern-binding-of-type-p ((binding pattern-bindingp)
                                   (locals typed-local-listp)
                                   (alloc-types type-listp)
                                   (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a binding binds one of some locals with its type,
          given the types of the allocations."
  :long
  (xdoc::topstring
   (xdoc::p
    "A binding by @('ref') has a reference to the place as its value,
     so the place has the type that the type of the local refers to.
     Another one has a copy of the value at the place."))
  (b* (((pattern-binding binding) binding)
       (type? (typed-local-list-lookup binding.name locals))
       ((unless type?) nil))
    (if binding.ref
        (type-case type?
                   :reference (pointer-of-type-p binding.pointer
                                                 type?.type
                                                 alloc-types
                                                 sigs)
                   :otherwise nil)
      (pointer-of-type-p binding.pointer type? alloc-types sigs))))

(define pattern-binding-list-of-types-p ((bindings pattern-binding-listp)
                                         (locals typed-local-listp)
                                         (alloc-types type-listp)
                                         (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Lift @(tsee pattern-binding-of-type-p) to lists."
  (or (endp bindings)
      (and (pattern-binding-of-type-p (car bindings) locals alloc-types sigs)
           (pattern-binding-list-of-types-p (cdr bindings)
                                            locals
                                            alloc-types
                                            sigs)))
  :hooks ((:fix :hints (("Goal" :induct t)))))

(define pattern-way-of-types-p ((way pattern-binding-listp)
                                (locals typed-local-listp)
                                (alloc-types type-listp)
                                (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a way in which a pattern matches
          binds some locals with their types: all of them, and no others."
  :long
  (xdoc::topstring
   (xdoc::p
    "The order may differ, as in @('[.., (x, _), (y, _)]'),
     whose ways bind @('y') before @('x') (see @(see matching))."))
  (and (subsetp-equal (typed-local-list-names locals)
                      (pattern-binding-list-names way))
       (pattern-binding-list-of-types-p way locals alloc-types sigs)))

(define pattern-way-list-of-types-p ((ways pattern-way-listp)
                                     (locals typed-local-listp)
                                     (alloc-types type-listp)
                                     (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Lift @(tsee pattern-way-of-types-p) to lists."
  (or (endp ways)
      (and (pattern-way-of-types-p (car ways) locals alloc-types sigs)
           (pattern-way-list-of-types-p (cdr ways) locals alloc-types sigs)))
  :hooks ((:fix :hints (("Goal" :induct t)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The locals in scope.

(define local-of-type-p ((name stringp)
                         (type typep)
                         (map local-mapp)
                         (alloc-types type-listp)
                         (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a local is in scope, with a place of a type."
  (b* ((name (acl2::str-fix name))
       (map (local-map-fix map)))
    (and (consp (omap::assoc name map))
         (pointer-of-type-p (omap::lookup name map) type alloc-types sigs)))
  :guard-hints (("Goal" :in-theory (enable omap::assoc-to-in-of-keys))))

(define local-map-of-types-p ((map local-mapp)
                              (locals typed-local-listp)
                              (alloc-types type-listp)
                              (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the locals in scope in a run have the types
          that an environment of typing gives them,
          given the types of the allocations."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type of a name is that of the innermost local with the name
     (see @(tsee typed-local-list-lookup)).
     The empty name stands for a path that is not a local
     (see @(tsee path-local-name)), so it must not be in scope."))
  (and (not (omap::assoc "" (local-map-fix map)))
       (local-names-of-types-p (typed-local-list-names locals)
                               map
                               locals
                               alloc-types
                               sigs))
  :prepwork
  ((define local-names-of-types-p ((names string-listp)
                                   (map local-mapp)
                                   (locals typed-local-listp)
                                   (alloc-types type-listp)
                                   (sigs signaturesp))
     :returns (yes/no booleanp)
     :short "Check if the locals with some names have their types."
     (b* (((when (endp names)) t)
          (type? (typed-local-list-lookup (car names) locals)))
       (and type?
            (local-of-type-p (car names) type? map alloc-types sigs)
            (local-names-of-types-p (cdr names)
                                    map
                                    locals
                                    alloc-types
                                    sigs)))
     :hooks ((:fix :hints (("Goal" :induct t)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types of the allocations that matching makes.

(define bindings-alloc-types ((bindings pattern-binding-listp)
                              (locals typed-local-listp)
                              (alloc-types type-listp))
  :returns (new-alloc-types type-listp)
  :short "The types of the allocations
          after the locals of some bindings are made
          (see @(tsee bindings-allocate)), given the types of the locals."
  (b* (((when (endp bindings)) (type-list-fix alloc-types))
       (type? (typed-local-list-lookup (pattern-binding->name (car bindings))
                                       locals)))
    (bindings-alloc-types (cdr bindings)
                          locals
                          (alloc-types-add (or type? (type-unit))
                                           alloc-types)))
  :hooks ((:fix :hints (("Goal" :induct t)))))

(define irrefutable-pattern-alloc-types
  ((pattern rust$::pattern-no-top-altp)
   (type typep)
   (pointer pointerp)
   (st eval-statep)
   (alloc-types type-listp)
   (declarations typing-envp))
  :returns (new-alloc-types type-listp)
  :short "The types of the allocations after the locals of the pattern
          of a @('let') or of a parameter are made
          (see @(tsee irrefutable-pattern-bind)),
          given the type of the pattern."
  (b* (((mv & ways) (pattern-no-top-alt-ways pattern
                                             pointer
                                             (eval-state->memory st)
                                             declarations)))
    (bindings-alloc-types (pattern-ways-first ways)
                          (pattern-no-top-alt-binding-types pattern
                                                            type
                                                            declarations)
                          alloc-types)))

(define statement-pattern-alloc-types ((pattern rust$::pattern-no-top-altp)
                                       (type typep)
                                       (place deferred-placep)
                                       (st eval-statep)
                                       (alloc-types type-listp)
                                       (declarations typing-envp))
  :returns (new-alloc-types type-listp)
  :short "The types of the allocations
          after the locals of the pattern of a @('let') are made
          (see @(tsee statement-pattern-bind)),
          given the type of the pattern."
  (b* (((mv & pointer) (place-pointer place st declarations)))
    (irrefutable-pattern-alloc-types pattern
                                     type
                                     pointer
                                     st
                                     alloc-types
                                     declarations)))

(define condition-pattern-alloc-types ((pattern rust$::patternp)
                                       (type typep)
                                       (place deferred-placep)
                                       (st eval-statep)
                                       (alloc-types type-listp)
                                       (declarations typing-envp))
  :returns (new-alloc-types type-listp)
  :short "The types of the allocations
          after the pattern of a condition is matched
          (see @(tsee condition-pattern-bind)),
          given the type of the pattern."
  (b* (((mv & pointer) (place-pointer place st declarations))
       ((mv & ways)
        (pattern-ways pattern pointer (eval-state->memory st) declarations)))
    (bindings-alloc-types (pattern-ways-first ways)
                          (pattern-binding-types pattern type declarations)
                          alloc-types)))

(define parameters-alloc-types ((params rust$::function-param-listp)
                                (types type-listp)
                                (vals val-listp)
                                (scope natp)
                                (locals local-mapp)
                                (st eval-statep)
                                (alloc-types type-listp)
                                (declarations typing-envp))
  :returns (new-alloc-types type-listp)
  :short "The types of the allocations
          after the locals of the parameters of a function are made
          (see @(tsee parameters-allocate)),
          given the types of the parameters."
  (b* ((alloc-types (type-list-fix alloc-types))
       ((when (or (endp params) (endp types) (endp vals))) alloc-types)
       (param (car params))
       ((unless (rust$::function-param-case param :function-param-pattern))
        alloc-types)
       (pattern (rust$::function-param-pattern->pattern param))
       (type (car types))
       ((mv allocation st)
        (eval-state-allocate (car vals) (lnfix scope) (eval-state-fix st)))
       (pointer (pointer allocation nil))
       (alloc-types
        (irrefutable-pattern-alloc-types pattern
                                         type
                                         pointer
                                         st
                                         (alloc-types-add type alloc-types)
                                         declarations))
       ((mv stop? locals st) (irrefutable-pattern-bind pattern
                                                       pointer
                                                       scope
                                                       locals
                                                       st
                                                       declarations))
       ((when stop?) alloc-types))
    (parameters-alloc-types (cdr params)
                            (cdr types)
                            (cdr vals)
                            scope
                            locals
                            st
                            alloc-types
                            declarations))
  :hooks ((:fix :hints (("Goal" :induct t)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The candidates of a match.

(define match-candidate-list-of-types-p ((candidates match-candidate-listp)
                                         (arms rust$::match-arm-listp)
                                         (type typep)
                                         (alloc-types type-listp)
                                         (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if some candidates of a @('match') are for arms of the match,
          and their ways bind the locals of the patterns with their types,
          given the type of the scrutinee."
  (b* (((when (endp candidates)) t)
       ((match-candidate candidate) (car candidates)))
    (and (member-equal candidate.arm (rust$::match-arm-list-fix arms))
         (pattern-way-of-types-p candidate.way
                                 (pattern-binding-types
                                  (rust$::match-arm->pattern candidate.arm)
                                  type
                                  env)
                                 alloc-types
                                 (typing-env->sigs env))
         (match-candidate-list-of-types-p (cdr candidates)
                                          arms
                                          type
                                          alloc-types
                                          env)))
  :hooks ((:fix :hints (("Goal" :induct t)))))

(define match-candidate-list-some-unguarded-p
  ((candidates match-candidate-listp))
  :returns (yes/no booleanp)
  :short "Check if a candidate of a @('match') has no guard.
          Then the match does not run out of candidates."
  (and (consp candidates)
       (or (rust$::conditions-option-case
            (rust$::match-arm->guard (match-candidate->arm (car candidates)))
            :none)
           (match-candidate-list-some-unguarded-p (cdr candidates))))
  :hooks ((:fix :hints (("Goal" :induct t)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values for the check of exhaustiveness.

(define-sk signatures-fields-valid-p ((sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the fields of all structs and enumerations are valid
          (see @(tsee adts-valid-p)).
          So their types have no references."
  (forall (name)
          (implies (stringp name)
                   (adts-valid-p (list name) sigs))))

(defines val-match-values
  :short "The values for the check of exhaustiveness
          that stand for the values of a run."
  :long
  (xdoc::topstring
   (xdoc::p
    "Given a value of a type and the memory,
     we build a @(tsee match-value) of the type
     that the value stands for (see @(tsee val-represents-p)).
     A pointer becomes a reference to what is built from its target.
     If the target cannot be read, any value of the type will do,
     and the type has one (see @(tsee pointer-of-type-p)).")
   (xdoc::p
    "This follows the pointers in the memory.
     It ends since the target of a pointer has a type
     with one reference less than the type of the pointer:
     the fields of a struct or an enumeration have no references
     (see @(tsee signatures-fields-valid-p)).
     So we count the pointers that may still be followed:
     as many as the references in the type are enough."))
  :flag-local nil

  (define val-match-value ((val valp)
                           (type typep)
                           (count natp)
                           (mem memoryp)
                           (sigs signaturesp))
    :returns (v match-valuep)
    :measure (acl2::nat-list-measure (list count (val-count val)))
    (val-case
     val
     :int (match-value-integer val.value)
     :bool (match-value-bool val.value)
     :char (match-value-integer val.code)
     :tuple (match-value-tuple
             (val-list-match-values val.elements
                                    (type-tuple-elements type)
                                    count
                                    mem
                                    sigs))
     :array (match-value-tuple
             (val-list-match-values-of-type val.elements
                                            (type-array-element type)
                                            count
                                            mem
                                            sigs))
     :struct (match-value-tuple
              (val-list-match-values val.fields
                                     (b* (((mv & types)
                                           (struct-field-types val.name sigs)))
                                       types)
                                     count
                                     mem
                                     sigs))
     :variant (make-match-value-variant
               :name val.name
               :fields (val-list-match-values val.fields
                                              (variant-types val.enum
                                                             val.name
                                                             sigs)
                                              count
                                              mem
                                              sigs))
     :pointer (b* ((referent (type-referent type))
                   (count (lnfix count))
                   ((mv stop? target) (memory-read val.pointer mem))
                   ((when (or stop? (= count 0)))
                    (match-value-reference (type-some-value referent t sigs))))
                (match-value-reference
                 (val-match-value target referent (1- count) mem sigs)))))

  (define val-list-match-values ((vals val-listp)
                                 (types type-listp)
                                 (count natp)
                                 (mem memoryp)
                                 (sigs signaturesp))
    :returns (vs match-value-listp)
    :measure (acl2::nat-list-measure (list count (val-list-count vals)))
    (if (or (endp vals) (endp types))
        nil
      (cons (val-match-value (car vals) (car types) count mem sigs)
            (val-list-match-values (cdr vals) (cdr types) count mem sigs))))

  (define val-list-match-values-of-type ((vals val-listp)
                                         (type typep)
                                         (count natp)
                                         (mem memoryp)
                                         (sigs signaturesp))
    :returns (vs match-value-listp)
    :measure (acl2::nat-list-measure (list count (val-list-count vals)))
    (if (endp vals)
        nil
      (cons (val-match-value (car vals) type count mem sigs)
            (val-list-match-values-of-type (cdr vals) type count mem sigs))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual val-match-values))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of locals.

(defrulel typed-local-list-lookup-of-append
  (equal (typed-local-list-lookup name (append locals1 locals2))
         (or (typed-local-list-lookup name locals1)
             (typed-local-list-lookup name locals2)))
  :induct (typed-local-list-lookup name locals1)
  :enable typed-local-list-lookup)

(defrulel typed-local-list-lookup-under-iff
  (iff (typed-local-list-lookup name locals)
       (member-equal (acl2::str-fix name) (typed-local-list-names locals)))
  :induct (typed-local-list-lookup name locals)
  :enable (typed-local-list-lookup typed-local-list-names))

(defrulel typed-local-list-names-of-append
  (equal (typed-local-list-names (append locals1 locals2))
         (append (typed-local-list-names locals1)
                 (typed-local-list-names locals2)))
  :induct (typed-local-list-names locals1)
  :enable typed-local-list-names)

(defrulel typed-local-list-names-valid-p-of-append
  (implies (typed-local-list-names-valid-p (append locals1 locals2))
           (and (typed-local-list-names-valid-p locals1)
                (typed-local-list-names-valid-p locals2)))
  :rule-classes (:rewrite :forward-chaining)
  :enable typed-local-list-names-valid-p)

(defrulel typed-local-list-names-valid-p-of-other-locals
  (implies (typed-local-list-names-valid-p (cons local locals))
           (typed-local-list-names-valid-p locals))
  :rule-classes (:rewrite :forward-chaining)
  :enable (typed-local-list-names-valid-p typed-local-list-names))

(defrulel typed-local-list-lookup-when-in-second-part
  (implies (and (typed-local-list-names-valid-p (append locals1 locals2))
                (member-equal (acl2::str-fix name)
                              (typed-local-list-names locals2)))
           (not (typed-local-list-lookup name locals1)))
  :enable typed-local-list-names-valid-p
  :use (:instance lemma
                  (name (acl2::str-fix name))
                  (names1 (typed-local-list-names locals1))
                  (names2 (typed-local-list-names locals2)))
  :prep-lemmas
  ((defruled lemma
     (implies (and (member-equal name names1)
                   (member-equal name names2))
              (not (no-duplicatesp-equal (append names1 names2))))
     :induct (len names1)
     :enable ((:induction len) member-equal append no-duplicatesp-equal))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ways of the parts of a pattern.

(defrulel pattern-binding-list-names-of-append
  (equal (pattern-binding-list-names (append bindings1 bindings2))
         (append (pattern-binding-list-names bindings1)
                 (pattern-binding-list-names bindings2)))
  :induct (pattern-binding-list-names bindings1)
  :enable pattern-binding-list-names)

(defrulel pattern-binding-list-of-types-p-of-append
  (equal (pattern-binding-list-of-types-p (append bindings1 bindings2)
                                          locals
                                          alloc-types
                                          sigs)
         (and (pattern-binding-list-of-types-p bindings1
                                               locals
                                               alloc-types
                                               sigs)
              (pattern-binding-list-of-types-p bindings2
                                               locals
                                               alloc-types
                                               sigs)))
  :induct (pattern-binding-list-names bindings1)
  :enable (pattern-binding-list-of-types-p pattern-binding-list-names))

(defrulel pattern-binding-list-of-types-p-of-first-locals
  (implies (pattern-binding-list-of-types-p bindings locals1 alloc-types sigs)
           (pattern-binding-list-of-types-p bindings
                                            (append locals1 locals2)
                                            alloc-types
                                            sigs))
  :induct (pattern-binding-list-names bindings)
  :enable (pattern-binding-list-of-types-p
           pattern-binding-of-type-p
           pattern-binding-list-names))

(defrulel pattern-binding-list-of-types-p-of-second-locals
  (implies (and (pattern-binding-list-of-types-p bindings
                                                 locals2
                                                 alloc-types
                                                 sigs)
                (typed-local-list-names-valid-p (append locals1 locals2)))
           (pattern-binding-list-of-types-p bindings
                                            (append locals1 locals2)
                                            alloc-types
                                            sigs))
  :induct (pattern-binding-list-names bindings)
  :enable (pattern-binding-list-of-types-p
           pattern-binding-of-type-p
           pattern-binding-list-names))

(defrulel pattern-way-of-types-p-of-append
  (implies (and (pattern-way-of-types-p way1 locals1 alloc-types sigs)
                (pattern-way-of-types-p way2 locals2 alloc-types sigs)
                (typed-local-list-names-valid-p (append locals1 locals2)))
           (and (pattern-way-of-types-p (append way1 way2)
                                        (append locals1 locals2)
                                        alloc-types
                                        sigs)
                (pattern-way-of-types-p (append way2 way1)
                                        (append locals1 locals2)
                                        alloc-types
                                        sigs)))
  :enable pattern-way-of-types-p)

(defrulel pattern-way-list-of-types-p-of-append
  (equal (pattern-way-list-of-types-p (append ways1 ways2)
                                      locals
                                      alloc-types
                                      sigs)
         (and (pattern-way-list-of-types-p ways1 locals alloc-types sigs)
              (pattern-way-list-of-types-p ways2 locals alloc-types sigs)))
  :induct (len ways1)
  :enable (pattern-way-list-of-types-p (:induction len)))

(defrulel pattern-way-list-of-types-p-of-pattern-way-list-add
  (implies (and (pattern-way-of-types-p way locals1 alloc-types sigs)
                (pattern-way-list-of-types-p ways locals2 alloc-types sigs)
                (typed-local-list-names-valid-p (append locals1 locals2)))
           (pattern-way-list-of-types-p (pattern-way-list-add way ways)
                                        (append locals1 locals2)
                                        alloc-types
                                        sigs))
  :induct (pattern-way-list-add way ways)
  :enable (pattern-way-list-of-types-p pattern-way-list-add))

(defrulel pattern-way-list-of-types-p-of-pattern-way-list-add-after
  (implies (and (pattern-way-of-types-p way locals2 alloc-types sigs)
                (pattern-way-list-of-types-p ways locals1 alloc-types sigs)
                (typed-local-list-names-valid-p (append locals1 locals2)))
           (pattern-way-list-of-types-p (pattern-way-list-add way ways)
                                        (append locals1 locals2)
                                        alloc-types
                                        sigs))
  :induct (pattern-way-list-add way ways)
  :enable (pattern-way-list-of-types-p pattern-way-list-add))

(defrulel pattern-way-list-of-types-p-of-pattern-way-list-product
  (implies (and (pattern-way-list-of-types-p ways1 locals1 alloc-types sigs)
                (pattern-way-list-of-types-p ways2 locals2 alloc-types sigs)
                (typed-local-list-names-valid-p (append locals1 locals2)))
           (and (pattern-way-list-of-types-p
                 (pattern-way-list-product ways1 ways2)
                 (append locals1 locals2)
                 alloc-types
                 sigs)
                (pattern-way-list-of-types-p
                 (pattern-way-list-product ways2 ways1)
                 (append locals1 locals2)
                 alloc-types
                 sigs)))
  :use (first-order second-order)
  :prep-lemmas
  ((defruled first-order
     (implies (and (pattern-way-list-of-types-p ways1 locals1 alloc-types sigs)
                   (pattern-way-list-of-types-p ways2 locals2 alloc-types sigs)
                   (typed-local-list-names-valid-p (append locals1 locals2)))
              (pattern-way-list-of-types-p
               (pattern-way-list-product ways1 ways2)
               (append locals1 locals2)
               alloc-types
               sigs))
     :induct (pattern-way-list-product ways1 ways2)
     :enable (pattern-way-list-of-types-p pattern-way-list-product))
   (defruled second-order
     (implies (and (pattern-way-list-of-types-p ways1 locals1 alloc-types sigs)
                   (pattern-way-list-of-types-p ways2 locals2 alloc-types sigs)
                   (typed-local-list-names-valid-p (append locals1 locals2)))
              (pattern-way-list-of-types-p
               (pattern-way-list-product ways2 ways1)
               (append locals1 locals2)
               alloc-types
               sigs))
     :induct (pattern-way-list-product ways2 ways1)
     :enable (pattern-way-list-of-types-p pattern-way-list-product))))

; A binding of a local before the ways of the other locals.

(defrulel pattern-way-list-of-types-p-of-pattern-way-list-add-local
  (b* ((binding (pattern-binding name ref pointer))
       (local (typed-local name (binding-type ref mut type))))
    (implies (and (typed-local-list-names-valid-p (cons local locals))
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (pattern-way-list-of-types-p ways locals alloc-types sigs))
             (pattern-way-list-of-types-p (pattern-way-list-add (list binding)
                                                                ways)
                                          (cons local locals)
                                          alloc-types
                                          sigs)))
  :use (:instance pattern-way-list-of-types-p-of-pattern-way-list-add
                  (way (list (pattern-binding name ref pointer)))
                  (locals1 (list (typed-local name
                                              (binding-type ref mut type))))
                  (locals2 locals))
  :enable (pattern-way-of-types-p
           pattern-binding-list-of-types-p
           pattern-binding-of-type-p
           pattern-binding-list-names
           typed-local-list-names
           typed-local-list-lookup
           binding-type))

; The ways of the alternatives of a pattern bind the same locals.

(defruledl subsetp-equal-when-same-number
  (implies (and (subsetp-equal names1 names2)
                (no-duplicatesp-equal names1)
                (equal (len names1) (len names2)))
           (subsetp-equal names2 names1))
  :use (:instance lemma (names names2))
  :prep-lemmas
  ((defruled member-lemma
     (implies (and (subsetp-equal names1 names2)
                   (no-duplicatesp-equal names1)
                   (equal (len names1) (len names2))
                   (member-equal name names2))
              (member-equal name names1))
     :use (:instance
           acl2::<=-of-len-and-len-when-subsetp-equal-and-no-duplicatesp-equal
           (acl2::x names1)
           (acl2::y (remove1-equal name names2))))
   (defruled lemma
     (implies (and (subsetp-equal names1 names2)
                   (no-duplicatesp-equal names1)
                   (equal (len names1) (len names2))
                   (subsetp-equal names names2))
              (subsetp-equal names names1))
     :induct (len names)
     :enable (member-lemma subsetp-equal (:induction len)))))

(defrulel len-of-typed-local-list-names
  (equal (len (typed-local-list-names locals))
         (len locals))
  :induct (len locals)
  :enable (typed-local-list-names (:induction len)))

(defrulel lookup-when-typed-local-list-included-p
  (implies (and (typed-local-list-included-p locals1 locals2)
                (typed-local-list-lookup name locals1))
           (equal (typed-local-list-lookup name locals2)
                  (typed-local-list-lookup name locals1)))
  :induct (typed-local-list-lookup name locals1)
  :enable (typed-local-list-included-p typed-local-list-lookup)
  :disable typed-local-list-lookup-under-iff)

(defruledl typed-local-list-included-p-of-self
  (implies (typed-local-list-names-valid-p locals)
           (typed-local-list-included-p locals locals))
  :enable typed-local-list-names-valid-p
  :use (:instance lemma (part locals))
  :prep-lemmas
  ((defruled lemma
     (implies (and (no-duplicatesp-equal (typed-local-list-names locals))
                   (subsetp-equal part locals))
              (typed-local-list-included-p part locals))
     :induct (len part)
     :enable (typed-local-list-included-p subsetp-equal (:induction len))
     :disable typed-local-list-lookup-under-iff
     :prep-lemmas
     ((defrule name-of-member
        (implies (member-equal local locals)
                 (member-equal (typed-local->name local)
                               (typed-local-list-names locals)))
        :induct (len locals)
        :enable (typed-local-list-names member-equal (:induction len)))
      (defrule lookup-of-member
        (implies (and (member-equal local locals)
                      (no-duplicatesp-equal (typed-local-list-names locals)))
                 (equal (typed-local-list-lookup (typed-local->name local)
                                                 locals)
                        (typed-local->type local)))
        :induct (len locals)
        :enable (typed-local-list-lookup
                 typed-local-list-names
                 no-duplicatesp-equal
                 member-equal
                 (:induction len))
        :disable typed-local-list-lookup-under-iff)))))

(defruledl pattern-way-list-of-types-p-when-same-locals
  (implies (and (typed-local-list-included-p locals1 locals2)
                (typed-local-list-names-valid-p locals1)
                (equal (len locals1) (len locals2))
                (pattern-way-list-of-types-p ways locals1 alloc-types sigs))
           (pattern-way-list-of-types-p ways locals2 alloc-types sigs))
  :induct (len ways)
  :enable (pattern-way-list-of-types-p
           pattern-way-of-types-p
           names-lemma
           (:induction len))
  :prep-lemmas
  ((defrule bindings-lemma
     (implies (and (pattern-binding-list-of-types-p bindings
                                                    locals1
                                                    alloc-types
                                                    sigs)
                   (typed-local-list-included-p locals1 locals2))
              (pattern-binding-list-of-types-p bindings
                                               locals2
                                               alloc-types
                                               sigs))
     :induct (len bindings)
     :enable (pattern-binding-list-of-types-p
              pattern-binding-of-type-p
              (:induction len))
     :disable typed-local-list-lookup-under-iff)
   (defruled included-lemma
     (implies (typed-local-list-included-p locals1 locals2)
              (subsetp-equal (typed-local-list-names locals1)
                             (typed-local-list-names locals2)))
     :induct (len locals1)
     :enable (typed-local-list-included-p
              typed-local-list-names
              subsetp-equal
              (:induction len))
     :prep-lemmas
     ((defrule lookup-lemma
        (implies (equal (typed-local-list-lookup (typed-local->name local)
                                                 locals)
                        (typed-local->type local))
                 (member-equal (typed-local->name local)
                               (typed-local-list-names locals)))
        :use (:instance typed-local-list-lookup-under-iff
                        (name (typed-local->name local)))
        :disable typed-local-list-lookup-under-iff)))
   (defruled names-lemma
     (implies (and (typed-local-list-names-valid-p locals1)
                   (typed-local-list-included-p locals1 locals2)
                   (equal (len locals1) (len locals2)))
              (subsetp-equal (typed-local-list-names locals2)
                             (typed-local-list-names locals1)))
     :use (included-lemma
           (:instance subsetp-equal-when-same-number
                      (names1 (typed-local-list-names locals1))
                      (names2 (typed-local-list-names locals2))))
     :enable typed-local-list-names-valid-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals and ranges.

(defrulel pattern-way-list-of-types-p-without-locals
  (and (pattern-way-list-of-types-p nil locals alloc-types sigs)
       (pattern-way-list-of-types-p (list nil) nil alloc-types sigs)
       (pattern-way-list-of-types-p (pattern-ways-of-test yes/no)
                                    nil
                                    alloc-types
                                    sigs))
  :enable (pattern-way-list-of-types-p
           pattern-way-of-types-p
           pattern-binding-list-of-types-p
           pattern-ways-of-test))

(defruledl comparison-operands-p-when-literal-pattern-typing-p
  (implies (literal-pattern-typing-p negative literal type)
           (comparison-operands-p type type))
  :enable (literal-pattern-typing-p
           literal-type
           int-lit-type
           comparison-operands-p))

(defruledl literal-val-when-literal-pattern-typing-p
  (b* (((mv stop? val) (literal-val negative literal)))
    (implies (literal-pattern-typing-p negative literal type)
             (and (not stop?)
                  (val-of-type-p val type alloc-types sigs))))
  :use literal-val-of-type
  :enable literal-pattern-typing-p)

(defruledl comparison-holds-of-type
  (b* (((mv stop? &) (comparison-holds op left right)))
    (implies (and (val-of-type-p left type alloc-types sigs)
                  (val-of-type-p right type alloc-types sigs)
                  (comparison-operands-p type type))
             (not stop?)))
  :use (:instance eval-comparison-of-type (left-type type) (right-type type))
  :enable comparison-holds)

(defrulel literal-pattern-ways-of-type
  (b* (((mv stop? ways) (literal-pattern-ways negative literal pointer mem)))
    (implies (and (literal-pattern-typing-p negative literal type)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (pattern-way-list-of-types-p ways nil alloc-types sigs))))
  :use (memory-read-of-type
        comparison-operands-p-when-literal-pattern-typing-p
        literal-val-when-literal-pattern-typing-p
        (:instance comparison-holds-of-type
                   (op (rust$::comparison-operator-eq))
                   (left (mv-nth 1 (memory-read pointer mem)))
                   (right (mv-nth 1 (literal-val negative literal)))))
  :enable literal-pattern-ways)

(defruledl range-pattern-bound-holds-of-type
  (b* (((mv stop? &) (range-pattern-bound-holds op val bound)))
    (implies (and (range-pattern-bound-typing-p bound type)
                  (range-pattern-type-p type)
                  (val-of-type-p val type alloc-types sigs))
             (not stop?)))
  :use ((:instance comparison-operands-p-when-literal-pattern-typing-p
                   (negative (rust$::range-pattern-bound-literal->negative
                              bound))
                   (literal (rust$::range-pattern-bound-literal->literal
                             bound)))
        (:instance literal-val-when-literal-pattern-typing-p
                   (negative (rust$::range-pattern-bound-literal->negative
                              bound))
                   (literal (rust$::range-pattern-bound-literal->literal
                             bound)))
        (:instance comparison-holds-of-type
                   (left val)
                   (right (b* (((rust$::range-pattern-bound-literal bound) bound)
                               ((mv & val)
                                (literal-val bound.negative bound.literal)))
                            val))))
  :enable (range-pattern-bound-holds
           range-pattern-bound-typing-p
           range-pattern-type-p
           val-of-type-p))

(defrulel range-pattern-ways-without-locals
  (b* (((mv & ways) (range-pattern-ways lower? upper? inclusive pointer mem)))
    (pattern-way-list-of-types-p ways nil alloc-types sigs))
  :enable range-pattern-ways)

(defrulel stop-of-range-pattern-ways
  (b* (((mv stop? &)
        (range-pattern-ways lower? upper? inclusive pointer mem)))
    (implies (and (range-pattern-type-p type)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (or (not lower?)
                      (range-pattern-bound-typing-p lower? type))
                  (or (not upper?)
                      (range-pattern-bound-typing-p upper? type))
                  stop?)
             (stop-ends-run-p stop?)))
  :use (memory-read-of-type
        (:instance range-pattern-bound-holds-of-type
                   (op (rust$::comparison-operator-ge))
                   (val (mv-nth 1 (memory-read pointer mem)))
                   (bound (range-bound-option-some->val lower?)))
        (:instance range-pattern-bound-holds-of-type
                   (op (if inclusive
                           (rust$::comparison-operator-le)
                         (rust$::comparison-operator-lt)))
                   (val (mv-nth 1 (memory-read pointer mem)))
                   (bound (range-bound-option-some->val upper?))))
  :enable (range-pattern-ways range-bound-option-some->val))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fields of a tuple, a struct, or a variant.

; The fields from an index on have some types:
; those of the fields for the rest of the items of a pattern.

(local
 (defun-sk fields-of-types-p
   (index types variantp variant pointer alloc-types sigs)
   (declare (xargs :verify-guards nil))
   (forall (i)
           (implies (and (natp i)
                         (< i (len types)))
                    (pointer-of-type-p (pointer-to-field variantp
                                                         variant
                                                         (+ (nfix index) i)
                                                         pointer)
                                       (type-list-nth i types)
                                       alloc-types
                                       sigs)))
   :rewrite :direct))

(local (in-theory (disable fields-of-types-p)))

(defrulel first-field-when-fields-of-types-p
  (implies (and (fields-of-types-p (nfix index)
                                   types
                                   variantp
                                   variant
                                   pointer
                                   alloc-types
                                   sigs)
                (consp types))
           (pointer-of-type-p (pointer-to-field variantp variant index pointer)
                              (car types)
                              alloc-types
                              sigs))
  :use (:instance fields-of-types-p-necc (index (nfix index)) (i 0))
  :enable type-list-nth)

(defrulel other-fields-when-fields-of-types-p
  (implies (and (fields-of-types-p (nfix index)
                                   types
                                   variantp
                                   variant
                                   pointer
                                   alloc-types
                                   sigs)
                (consp types))
           (fields-of-types-p (+ 1 (nfix index))
                              (cdr types)
                              variantp
                              variant
                              pointer
                              alloc-types
                              sigs))
  :expand (fields-of-types-p (+ 1 (nfix index))
                             (cdr types)
                             variantp
                             variant
                             pointer
                             alloc-types
                             sigs)
  :use (:instance fields-of-types-p-necc
                  (index (nfix index))
                  (i (1+ (fields-of-types-p-witness (+ 1 (nfix index))
                                                    (cdr types)
                                                    variantp
                                                    variant
                                                    pointer
                                                    alloc-types
                                                    sigs))))
  :enable type-list-nth)

(defrulel len-of-type-list-last
  (implies (and (natp n)
                (<= n (len types)))
           (equal (len (type-list-last n types))
                  n))
  :induct (type-list-last n types)
  :enable type-list-last)

; The index is a variable, for the rule to fire.

(defrulel last-fields-when-fields-of-types-p
  (implies (and (fields-of-types-p index
                                   types
                                   variantp
                                   variant
                                   pointer
                                   alloc-types
                                   sigs)
                (natp n)
                (<= n (len types))
                (integerp new-index)
                (<= new-index (- (+ (nfix index) (len types)) n))
                (<= (- (+ (nfix index) (len types)) n) new-index))
           (fields-of-types-p new-index
                              (type-list-last n types)
                              variantp
                              variant
                              pointer
                              alloc-types
                              sigs))
  :expand (:free (index)
                 (fields-of-types-p index
                                    (type-list-last n types)
                                    variantp
                                    variant
                                    pointer
                                    alloc-types
                                    sigs))
  :use (:instance fields-of-types-p-necc
                  (i (+ (- (len types) n)
                        (fields-of-types-p-witness
                         (- (+ (nfix index) (len types)) n)
                         (type-list-last n types)
                         variantp
                         variant
                         pointer
                         alloc-types
                         sigs))))
  :cases ((equal new-index (- (+ (nfix index) (len types)) n)))
  :enable natp
  :prep-lemmas
  ((defrule type-list-nth-of-type-list-last
     (implies (and (natp n)
                   (<= n (len types))
                   (natp i))
              (equal (type-list-nth i (type-list-last n types))
                     (type-list-nth (+ (- (len types) n) i) types)))
     :induct (type-list-last n types)
     :enable (type-list-last type-list-nth))))

(defrulel field-when-fields-of-types-p
  (implies (and (fields-of-types-p 0
                                   types
                                   variantp
                                   variant
                                   pointer
                                   alloc-types
                                   sigs)
                (natp index)
                (type-list-nth index types)
                (equal type (type-list-nth index types)))
           (pointer-of-type-p (pointer-to-field variantp variant index pointer)
                              type
                              alloc-types
                              sigs))
  :use (:instance fields-of-types-p-necc (index 0) (i index)))

(defrulel named-field-when-fields-of-types-p
  (b* ((type? (fields-named-type name fields)))
    (implies (and (fields-of-types-p 0
                                     (fields-types fields)
                                     variantp
                                     variant
                                     pointer
                                     alloc-types
                                     sigs)
                  type?)
             (pointer-of-type-p (pointer-to-field variantp
                                                  variant
                                                  (fields-named-index name
                                                                      fields)
                                                  pointer)
                                (type-option-some->val type?)
                                alloc-types
                                sigs)))
  :use (:instance field-when-fields-of-types-p
                  (types (fields-types fields))
                  (index (fields-named-index name fields))
                  (type (fields-named-type name fields)))
  :enable type-option-some->val)

(defrulel index-when-fields-positional-type
  (b* ((type? (fields-positional-type index? fields)))
    (implies (and type?
                  (acl2::nat-optionp index?))
             (and index?
                  (natp index?)
                  (< index? (len (fields-types fields)))
                  (equal (type-list-nth index? (fields-types fields))
                         type?))))
  :rule-classes nil
  :enable (fields-positional-type fields-types)
  :prep-lemmas
  ((defrule type-list-nth-is-type-fix-of-nth
     (implies (< (nfix index) (len types))
              (equal (type-list-nth index types)
                     (type-fix (nth index types))))
     :induct (type-list-nth index types)
     :enable (type-list-nth nth nfix))))

(defrulel fields-positional-type-without-index
  (not (fields-positional-type nil fields))
  :enable fields-positional-type)

(defrulel positional-field-when-fields-of-types-p
  (b* ((index? (tuple-index-value index))
       (type? (fields-positional-type index? fields)))
    (implies (and (fields-of-types-p 0
                                     (fields-types fields)
                                     variantp
                                     variant
                                     pointer
                                     alloc-types
                                     sigs)
                  type?)
             (and index?
                  (< index? (len (fields-types fields)))
                  (pointer-of-type-p (pointer-to-field variantp
                                                       variant
                                                       index?
                                                       pointer)
                                     (type-option-some->val type?)
                                     alloc-types
                                     sigs))))
  :use ((:instance index-when-fields-positional-type
                   (index? (tuple-index-value index)))
        (:instance field-when-fields-of-types-p
                   (types (fields-types fields))
                   (index (tuple-index-value index))
                   (type (fields-positional-type (tuple-index-value index)
                                                 fields))))
  :enable type-option-some->val)

; The fields of a value that has been read.

(local
 (define field-step ((variantp booleanp) (variant stringp) (index natp))
   :returns (step pointer-stepp)
   (if variantp
       (make-pointer-step-variant-field :variant variant :index index)
     (pointer-step-field index))))

(defruledl pointer-to-field-of-type
  (b* (((mv read-stop? val) (memory-read pointer mem))
       (step (field-step variantp variant index))
       ((mv step-stop? &) (val-step val step))
       (field-type? (type-step type step sigs)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (not read-stop?)
                  (not step-stop?)
                  field-type?)
             (pointer-of-type-p (pointer-to-field variantp
                                                  variant
                                                  index
                                                  pointer)
                                field-type?
                                alloc-types
                                sigs)))
  :use (memory-read-of-type
        (:instance type-with-values-p-of-type-step-when-val-step
                   (val (mv-nth 1 (memory-read pointer mem)))
                   (step (field-step variantp variant index)))
        (:instance pointer-of-type-p-of-pointer-extend
                   (step (field-step variantp variant index))))
  :enable (pointer-to-field field-step))

(defrulel memory-read-tuple-count-of-type
  (b* (((mv stop? count) (memory-read-tuple-count pointer mem))
       (types (type-tuple->elements type)))
    (implies (and (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (equal (type-kind type) :tuple))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (equal count (len types))
                                (fields-of-types-p 0
                                                   types
                                                   nil
                                                   ""
                                                   pointer
                                                   alloc-types
                                                   sigs))))))
  :use (memory-read-of-type
        (:instance pointer-to-field-of-type
                   (variantp nil)
                   (variant "")
                   (index (fields-of-types-p-witness 0
                                                     (type-tuple->elements type)
                                                     nil
                                                     ""
                                                     pointer
                                                     alloc-types
                                                     sigs))))
  :expand (val-of-type-p (mv-nth 1 (memory-read pointer mem))
                         type
                         alloc-types
                         sigs)
  :enable (memory-read-tuple-count
           fields-of-types-p
           field-step
           val-step
           val-step-fields
           type-step
           len-when-val-list-of-types-p))

(defrulel memory-read-array-length-of-type
  (b* (((mv stop? length) (memory-read-array-length pointer mem)))
    (implies (and (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (equal (type-kind type) :array))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (equal length (type-array->length type))))))
  :use memory-read-of-type
  :expand (val-of-type-p (mv-nth 1 (memory-read pointer mem))
                         type
                         alloc-types
                         sigs)
  :enable memory-read-array-length)

(defrulel fields-types-when-tuple
  (implies (equal (fields-kind fields) :tuple)
           (equal (fields-types fields)
                  (fields-tuple->types fields)))
  :enable fields-types)

(defrulel memory-read-constructor-of-type
  (b* (((mv stop? matches variantp variant count fields)
        (memory-read-constructor path pointer mem env))
       ((mv found path-type path-fields) (path-in-expression-item path env))
       (sigs (typing-env->sigs env)))
    (implies (and found
                  (equal types (fields-types path-fields))
                  (pointer-of-type-p pointer path-type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (equal fields path-fields)
                  (implies (and (not stop?)
                                matches)
                           (and (equal count (len types))
                                (fields-of-types-p 0
                                                   types
                                                   variantp
                                                   variant
                                                   pointer
                                                   alloc-types
                                                   sigs))))))
  :use ((:instance memory-read-of-type
                   (type (mv-nth 1 (path-in-expression-item path env)))
                   (sigs (typing-env->sigs env)))
        (:instance pointer-to-field-of-type
                   (type (mv-nth 1 (path-in-expression-item path env)))
                   (variantp (mv-nth 2 (memory-read-constructor path
                                                                pointer
                                                                mem
                                                                env)))
                   (variant (mv-nth 3 (memory-read-constructor path
                                                               pointer
                                                               mem
                                                               env)))
                   (sigs (typing-env->sigs env))
                   (index (fields-of-types-p-witness
                           0
                           (fields-types (mv-nth 2 (path-in-expression-item
                                                    path
                                                    env)))
                           (mv-nth 2 (memory-read-constructor path
                                                              pointer
                                                              mem
                                                              env))
                           (mv-nth 3 (memory-read-constructor path
                                                              pointer
                                                              mem
                                                              env))
                           pointer
                           alloc-types
                           (typing-env->sigs env)))))
  :expand (:free (type)
                 (val-of-type-p (mv-nth 1 (memory-read pointer mem))
                                type
                                alloc-types
                                (typing-env->sigs env)))
  :enable (memory-read-constructor
           pattern-path-constructor
           path-in-expression-item
           fields-of-types-p
           field-step
           val-step
           val-step-fields
           type-step
           len-when-val-list-of-types-p))

; The second reference of a pattern with &&.

(defrulel stop-of-second-memory-read-pointer
  (b* (((mv stop1? pointer1) (memory-read-pointer pointer mem))
       ((mv stop2? &) (memory-read-pointer pointer1 mem)))
    (implies (and (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (equal (type-kind type) :reference)
                  (equal (type-kind (type-reference->type type)) :reference)
                  (not stop1?)
                  stop2?)
             (stop-ends-run-p stop2?)))
  :use (:instance memory-read-pointer-of-type
                  (pointer (mv-nth 1 (memory-read-pointer pointer mem)))
                  (type (type-reference->type type))))

; The elements of an array.

(defruledl pointer-to-array-when-same-length
  (implies (equal (nfix length1) (nfix length2))
           (equal (pointer-of-type-p pointer
                                     (type-array elem length1)
                                     alloc-types
                                     sigs)
                  (pointer-of-type-p pointer
                                     (type-array elem length2)
                                     alloc-types
                                     sigs)))
  :enable type-array)

(defrulel pointer-to-array-with-length
  (implies (and (pointer-of-type-p pointer type alloc-types sigs)
                (equal (type-kind type) :array)
                (equal elem (type-array->type type))
                (equal (nfix length) (type-array->length type)))
           (pointer-of-type-p pointer
                              (type-array elem length)
                              alloc-types
                              sigs))
  :use (lemma
        (:instance pointer-to-array-when-same-length
                   (length1 length)
                   (length2 (type-array->length type))
                   (elem (type-array->type type))))
  :in-theory '(natp-of-type-array->length nfix natp)
  :prep-lemmas
  ((defruled lemma
     (implies (equal (type-kind type) :array)
              (equal (pointer-of-type-p pointer
                                        (type-array (type-array->type type)
                                                    (type-array->length type))
                                        alloc-types
                                        sigs)
                     (pointer-of-type-p pointer type alloc-types sigs))))))

(defrulel pointer-to-element-of-type
  (implies (and (pointer-of-type-p pointer
                                   (type-array elem length)
                                   alloc-types
                                   sigs)
                (< (nfix index) (nfix length)))
           (pointer-of-type-p (pointer-extend (pointer-step-element index)
                                              pointer)
                              elem
                              alloc-types
                              sigs))
  :use (:instance pointer-of-type-p-of-pointer-extend
                  (type (type-array elem length))
                  (step (pointer-step-element index)))
  :enable type-step)

(defrulel pointer-to-elements-of-type
  (implies (and (pointer-of-type-p pointer
                                   (type-array elem length)
                                   alloc-types
                                   sigs)
                (<= (+ (nfix start) (nfix count)) (nfix length))
                (equal (nfix rest-length) (nfix count)))
           (pointer-of-type-p (pointer-extend (pointer-step-elements start
                                                                     count)
                                              pointer)
                              (type-array elem rest-length)
                              alloc-types
                              sigs))
  :use ((:instance pointer-of-type-p-of-pointer-extend
                   (type (type-array elem length))
                   (step (pointer-step-elements start count)))
        (:instance pointer-to-array-when-same-length
                   (length1 rest-length)
                   (length2 count)
                   (pointer (pointer-extend (pointer-step-elements start count)
                                            pointer))))
  :enable type-step)

(defrulel pattern-list-rest-count-not-more-than-patterns
  (<= (pattern-list-rest-count patterns)
      (len patterns))
  :rule-classes :linear
  :induct (len patterns)
  :enable (pattern-list-rest-count (:induction len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The locals of a pattern have valid names.

(defrulel typed-local-list-names-valid-p-of-pattern-no-top-alt-binding-types
  (implies (pattern-no-top-alt-typing-p pattern type env)
           (typed-local-list-names-valid-p
            (pattern-no-top-alt-binding-types pattern type env)))
  :expand (pattern-no-top-alt-typing-p pattern type env))

; All the alternatives bind the locals of the first, so does the first.

(defrulel pattern-no-top-alt-list-same-binding-types-p-of-first
  (b* ((locals (pattern-no-top-alt-binding-types (car patterns) type env)))
    (implies (and (consp patterns)
                  (pattern-no-top-alt-list-typing-p patterns type env)
                  (pattern-no-top-alt-list-same-binding-types-p (cdr patterns)
                                                                locals
                                                                type
                                                                env))
             (pattern-no-top-alt-list-same-binding-types-p patterns
                                                           locals
                                                           type
                                                           env)))
  :rule-classes
  ((:forward-chaining
    :trigger-terms ((pattern-no-top-alt-list-same-binding-types-p
                     (cdr patterns)
                     (pattern-no-top-alt-binding-types (car patterns) type env)
                     type
                     env))))
  :expand ((pattern-no-top-alt-list-typing-p patterns type env)
           (:free (locals)
                  (pattern-no-top-alt-list-same-binding-types-p patterns
                                                                locals
                                                                type
                                                                env)))
  :enable typed-local-list-included-p-of-self)

; The theorem for each function of the clique of matching,
; for all the types that the pattern, or the parts of it, have.
; These functions do not have the type as a parameter,
; so their induction does not say which one goes with a part of a pattern:
; a quantifier over it makes the induction hypothesis hold for any.

(local
 (defun-sk pattern-sound-p (pattern pointer mem env alloc-types)
   (declare (xargs :verify-guards nil))
   (forall (type)
           (b* (((mv stop? ways) (pattern-ways pattern pointer mem env))
                (sigs (typing-env->sigs env)))
             (implies (and (pattern-typing-p pattern type env)
                           (pointer-of-type-p pointer type alloc-types sigs))
                      (and (implies stop?
                                    (stop-ends-run-p stop?))
                           (pattern-way-list-of-types-p
                            ways
                            (pattern-binding-types pattern type env)
                            alloc-types
                            sigs)))))
   :rewrite :direct))

(local
 (defun-sk pattern-no-top-alt-list-sound-p (patterns
                                            pointer
                                            mem
                                            env
                                            alloc-types)
   (declare (xargs :verify-guards nil))
   (forall (type locals)
           (b* (((mv stop? ways)
                 (pattern-no-top-alt-list-ways patterns pointer mem env))
                (sigs (typing-env->sigs env)))
             (implies (and (pattern-no-top-alt-list-typing-p patterns type env)
                           (pattern-no-top-alt-list-same-binding-types-p
                            patterns
                            locals
                            type
                            env)
                           (pointer-of-type-p pointer type alloc-types sigs))
                      (and (implies stop?
                                    (stop-ends-run-p stop?))
                           (pattern-way-list-of-types-p ways
                                                        locals
                                                        alloc-types
                                                        sigs)))))
   :rewrite :direct))

(local
 (defun-sk pattern-no-top-alt-sound-p (pattern pointer mem env alloc-types)
   (declare (xargs :verify-guards nil))
   (forall (type)
           (b* (((mv stop? ways)
                 (pattern-no-top-alt-ways pattern pointer mem env))
                (sigs (typing-env->sigs env)))
             (implies (and (pattern-no-top-alt-typing-p pattern type env)
                           (pointer-of-type-p pointer type alloc-types sigs))
                      (and (implies stop?
                                    (stop-ends-run-p stop?))
                           (pattern-way-list-of-types-p
                            ways
                            (pattern-no-top-alt-binding-types pattern type env)
                            alloc-types
                            sigs)))))
   :rewrite :direct))

(local
 (defun-sk tuple-pattern-list-sound-p (patterns
                                       index
                                       count
                                       variantp
                                       variant
                                       pointer
                                       mem
                                       env
                                       alloc-types)
   (declare (xargs :verify-guards nil))
   (forall (types)
           (b* (((mv stop? ways)
                 (tuple-pattern-list-ways patterns
                                          index
                                          count
                                          variantp
                                          variant
                                          pointer
                                          mem
                                          env))
                (locals (tuple-pattern-list-binding-types patterns types env))
                (sigs (typing-env->sigs env)))
             (implies (and (tuple-pattern-list-typing-p patterns types env)
                           (typed-local-list-names-valid-p locals)
                           (fields-of-types-p (nfix index)
                                              types
                                              variantp
                                              variant
                                              pointer
                                              alloc-types
                                              sigs)
                           (equal (nfix count) (+ (nfix index) (len types))))
                      (and (implies stop?
                                    (stop-ends-run-p stop?))
                           (pattern-way-list-of-types-p ways
                                                        locals
                                                        alloc-types
                                                        sigs)))))
   :rewrite :direct))

; The length of the rest of the array matters only before the binding of it.

(local
 (defun-sk slice-pattern-list-sound-p (patterns
                                       index
                                       count
                                       after-rest
                                       pointer
                                       mem
                                       env
                                       alloc-types)
   (declare (xargs :verify-guards nil))
   (forall (elem rest-length)
           (b* (((mv stop? ways)
                 (slice-pattern-list-ways patterns
                                          index
                                          count
                                          after-rest
                                          pointer
                                          mem
                                          env))
                (locals (slice-pattern-list-binding-types
                         patterns
                         elem
                         (type-array elem rest-length)
                         env))
                (sigs (typing-env->sigs env))
                (rest-count (pattern-list-rest-count patterns))
                (end (+ (nfix index) (len patterns))))
             (implies (and (slice-pattern-list-typing-p patterns elem env)
                           (typed-local-list-names-valid-p locals)
                           (pointer-of-type-p pointer
                                              (type-array elem count)
                                              alloc-types
                                              sigs)
                           (<= rest-count 1)
                           (if (equal rest-count 0)
                               (equal end (nfix count))
                             (equal (+ (1- end) (nfix rest-length))
                                    (nfix count))))
                      (and (implies stop?
                                    (stop-ends-run-p stop?))
                           (pattern-way-list-of-types-p ways
                                                        locals
                                                        alloc-types
                                                        sigs)))))
   :rewrite :direct))

(local (in-theory (disable pattern-sound-p
                           pattern-no-top-alt-list-sound-p
                           pattern-no-top-alt-sound-p
                           tuple-pattern-list-sound-p
                           slice-pattern-list-sound-p)))

; The induction hypotheses have nfix around the number of the parts,
; and the variable after-rest where the goals have t.

(defrulel tuple-pattern-list-sound-p-of-nfix
  (implies (tuple-pattern-list-sound-p patterns
                                       index
                                       (nfix count)
                                       variantp
                                       variant
                                       pointer
                                       mem
                                       env
                                       alloc-types)
           (tuple-pattern-list-sound-p patterns
                                       index
                                       count
                                       variantp
                                       variant
                                       pointer
                                       mem
                                       env
                                       alloc-types))
  :rule-classes :forward-chaining
  :expand (tuple-pattern-list-sound-p patterns
                                      index
                                      count
                                      variantp
                                      variant
                                      pointer
                                      mem
                                      env
                                      alloc-types)
  :use (:instance tuple-pattern-list-sound-p-necc
                  (count (nfix count))
                  (types (tuple-pattern-list-sound-p-witness patterns
                                                             index
                                                             count
                                                             variantp
                                                             variant
                                                             pointer
                                                             mem
                                                             env
                                                             alloc-types))))

(defrulel slice-pattern-list-sound-p-of-nfix
  (implies (slice-pattern-list-sound-p patterns
                                       index
                                       (nfix count)
                                       after-rest
                                       pointer
                                       mem
                                       env
                                       alloc-types)
           (slice-pattern-list-sound-p patterns
                                       index
                                       count
                                       after-rest
                                       pointer
                                       mem
                                       env
                                       alloc-types))
  :rule-classes :forward-chaining
  :expand (slice-pattern-list-sound-p patterns
                                      index
                                      count
                                      after-rest
                                      pointer
                                      mem
                                      env
                                      alloc-types)
  :use (:instance slice-pattern-list-sound-p-necc
                  (count (nfix count))
                  (elem (mv-nth 0
                                (slice-pattern-list-sound-p-witness
                                 patterns
                                 index
                                 count
                                 after-rest
                                 pointer
                                 mem
                                 env
                                 alloc-types)))
                  (rest-length (mv-nth 1
                                       (slice-pattern-list-sound-p-witness
                                        patterns
                                        index
                                        count
                                        after-rest
                                        pointer
                                        mem
                                        env
                                        alloc-types)))))

(defrulel slice-pattern-list-sound-p-after-rest
  (implies (and (slice-pattern-list-sound-p patterns
                                            index
                                            count
                                            after-rest
                                            pointer
                                            mem
                                            env
                                            alloc-types)
                after-rest)
           (slice-pattern-list-sound-p patterns
                                       index
                                       count
                                       t
                                       pointer
                                       mem
                                       env
                                       alloc-types))
  :rule-classes :forward-chaining
  :expand (slice-pattern-list-sound-p patterns
                                      index
                                      count
                                      t
                                      pointer
                                      mem
                                      env
                                      alloc-types)
  :use (:instance slice-pattern-list-sound-p-necc
                  (elem (mv-nth 0
                                (slice-pattern-list-sound-p-witness
                                 patterns
                                 index
                                 count
                                 t
                                 pointer
                                 mem
                                 env
                                 alloc-types)))
                  (rest-length (mv-nth 1
                                       (slice-pattern-list-sound-p-witness
                                        patterns
                                        index
                                        count
                                        t
                                        pointer
                                        mem
                                        env
                                        alloc-types)))))

(local
 (defthm-pattern-ways-flag
   (defthm pattern-ways-sound
     (implies (memory-of-types-p mem alloc-types (typing-env->sigs env))
              (pattern-sound-p pattern pointer mem env alloc-types))
     :hints ('(:in-theory (enable pattern-ways)
               :expand ((pattern-sound-p pattern pointer mem env alloc-types)
                        (:free (type) (pattern-typing-p pattern type env))
                        (:free (type)
                               (pattern-binding-types pattern type env)))))
     :flag pattern-ways)
   (defthm pattern-no-top-alt-list-ways-sound
     (implies (memory-of-types-p mem alloc-types (typing-env->sigs env))
              (pattern-no-top-alt-list-sound-p patterns
                                               pointer
                                               mem
                                               env
                                               alloc-types))
     :hints ('(:expand ((pattern-no-top-alt-list-sound-p patterns
                                                         pointer
                                                         mem
                                                         env
                                                         alloc-types)
                        (:free (type)
                               (pattern-no-top-alt-list-typing-p patterns
                                                                 type
                                                                 env))
                        (:free (type locals)
                               (pattern-no-top-alt-list-same-binding-types-p
                                patterns
                                locals
                                type
                                env)))))
     :flag pattern-no-top-alt-list-ways)
   (defthm pattern-no-top-alt-ways-sound
     (implies (memory-of-types-p mem alloc-types (typing-env->sigs env))
              (pattern-no-top-alt-sound-p pattern pointer mem env alloc-types))
     :hints ('(:expand ((pattern-no-top-alt-sound-p pattern
                                                    pointer
                                                    mem
                                                    env
                                                    alloc-types)
                        (:free (type)
                               (pattern-no-top-alt-typing-p pattern type env))
                        (:free (type)
                               (pattern-no-top-alt-binding-types pattern
                                                                 type
                                                                 env)))))
     :flag pattern-no-top-alt-ways)
   (defthm tuple-pattern-list-ways-sound
     (implies (memory-of-types-p mem alloc-types (typing-env->sigs env))
              (tuple-pattern-list-sound-p patterns
                                          index
                                          count
                                          variantp
                                          variant
                                          pointer
                                          mem
                                          env
                                          alloc-types))
     :hints ('(:expand ((tuple-pattern-list-sound-p patterns
                                                    index
                                                    count
                                                    variantp
                                                    variant
                                                    pointer
                                                    mem
                                                    env
                                                    alloc-types)
                        (:free (types)
                               (tuple-pattern-list-typing-p patterns
                                                            types
                                                            env))
                        (:free (types)
                               (tuple-pattern-list-binding-types patterns
                                                                 types
                                                                 env)))))
     :flag tuple-pattern-list-ways)
   (defthm slice-pattern-list-ways-sound
     (implies (memory-of-types-p mem alloc-types (typing-env->sigs env))
              (slice-pattern-list-sound-p patterns
                                          index
                                          count
                                          after-rest
                                          pointer
                                          mem
                                          env
                                          alloc-types))
     :hints ('(:expand ((slice-pattern-list-sound-p patterns
                                                    index
                                                    count
                                                    after-rest
                                                    pointer
                                                    mem
                                                    env
                                                    alloc-types)
                        (:free (elem)
                               (slice-pattern-list-typing-p patterns elem env))
                        (:free (elem rest-type)
                               (slice-pattern-list-binding-types patterns
                                                                 elem
                                                                 rest-type
                                                                 env))
                        (pattern-list-rest-count patterns))))
     :flag slice-pattern-list-ways)
   (defthm struct-pattern-field-ways-sound
     (b* (((mv stop? ways)
           (struct-pattern-field-ways field
                                      variantp
                                      variant
                                      count
                                      fields
                                      pointer
                                      mem
                                      env))
          (locals (struct-pattern-field-binding-types field fields env))
          (sigs (typing-env->sigs env)))
       (implies (and (memory-of-types-p mem alloc-types sigs)
                     (struct-pattern-field-typing-p field fields env)
                     (typed-local-list-names-valid-p locals)
                     (fields-of-types-p 0
                                        (fields-types fields)
                                        variantp
                                        variant
                                        pointer
                                        alloc-types
                                        sigs)
                     (equal (nfix count) (len (fields-types fields))))
                (and (implies stop?
                              (stop-ends-run-p stop?))
                     (pattern-way-list-of-types-p ways
                                                  locals
                                                  alloc-types
                                                  sigs))))
     :hints ('(:expand ((struct-pattern-field-typing-p field fields env)
                        (struct-pattern-field-binding-types field
                                                            fields
                                                            env))))
     :flag struct-pattern-field-ways)
   (defthm struct-pattern-field-list-ways-sound
     (b* (((mv stop? ways)
           (struct-pattern-field-list-ways patterns
                                           variantp
                                           variant
                                           count
                                           fields
                                           pointer
                                           mem
                                           env))
          (locals
           (struct-pattern-field-list-binding-types patterns fields env))
          (sigs (typing-env->sigs env)))
       (implies (and (memory-of-types-p mem alloc-types sigs)
                     (struct-pattern-field-list-typing-p patterns fields env)
                     (typed-local-list-names-valid-p locals)
                     (fields-of-types-p 0
                                        (fields-types fields)
                                        variantp
                                        variant
                                        pointer
                                        alloc-types
                                        sigs)
                     (equal (nfix count) (len (fields-types fields))))
                (and (implies stop?
                              (stop-ends-run-p stop?))
                     (pattern-way-list-of-types-p ways
                                                  locals
                                                  alloc-types
                                                  sigs))))
     :hints ('(:expand ((struct-pattern-field-list-typing-p patterns
                                                            fields
                                                            env)
                        (struct-pattern-field-list-binding-types patterns
                                                                 fields
                                                                 env))))
     :flag struct-pattern-field-list-ways)
   ; The disabled rule removes the hypothesis that there is a first type,
   ; which the rules about the fields need.
   :hints (("Goal" :in-theory (e/d (pattern-ways
                                    pattern-no-top-alt-list-ways
                                    pattern-no-top-alt-ways
                                    tuple-pattern-list-ways
                                    slice-pattern-list-ways
                                    struct-pattern-field-ways
                                    struct-pattern-field-list-ways
                                    pattern-no-top-alt-option-typing-p
                                    pattern-no-top-alt-option-binding-types
                                    pattern-rest-binding-p
                                    pattern-way-list-of-types-p-when-same-locals
                                    typed-local-list-included-p-of-self
                                    natp)
                                   (acl2::consp-from-len-cheap))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matching is not stuck, and the ways bind the locals of the pattern.

(defrule pattern-ways-of-type
  :short "Matching a pattern against a place of its type
          gives ways that bind the locals of the pattern with their types,
          unless a reference that the pattern reads is dangling."
  (b* (((mv stop? ways) (pattern-ways pattern pointer mem env))
       (sigs (typing-env->sigs env)))
    (implies (and (pattern-typing-p pattern type env)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (pattern-way-list-of-types-p
                   ways
                   (pattern-binding-types pattern type env)
                   alloc-types
                   sigs))))
  :use pattern-sound-p-necc
  :disable pattern-sound-p-necc)

(defrule pattern-no-top-alt-ways-of-type
  :short "Matching the pattern of a @('let') or of a parameter
          against a place of its type
          gives ways that bind the locals of the pattern with their types,
          unless a reference that the pattern reads is dangling."
  (b* (((mv stop? ways) (pattern-no-top-alt-ways pattern pointer mem env))
       (sigs (typing-env->sigs env)))
    (implies (and (pattern-no-top-alt-typing-p pattern type env)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (pattern-way-list-of-types-p
                   ways
                   (pattern-no-top-alt-binding-types pattern type env)
                   alloc-types
                   sigs))))
  :use pattern-no-top-alt-sound-p-necc
  :disable pattern-no-top-alt-sound-p-necc)

(defrule typed-local-list-names-valid-p-of-pattern-binding-types
  :short "The names of the locals of a pattern are distinct,
          and none is empty."
  (implies (pattern-typing-p pattern type env)
           (typed-local-list-names-valid-p
            (pattern-binding-types pattern type env)))
  :expand ((pattern-typing-p pattern type env)
           (pattern-binding-types pattern type env)
           (pattern-no-top-alt-list-typing-p
            (rust$::pattern->alternatives pattern)
            type
            env)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The value for the check of exhaustiveness.

(defruledl value-of-type-p-of-type-some-value
  (implies (type-with-values-p type sigs)
           (value-of-type-p (type-some-value type t sigs) type valid sigs))
  :use (:instance type-with-values-p-is-type-has-value-p
                  (type (type-fix type))
                  (sigs (signatures-fix sigs)))
  :cases (valid)
  :enable (type-some-value type-has-value-p))

(defrulel type-with-values-p-when-pointer-of-type-p
  (implies (pointer-of-type-p pointer type alloc-types sigs)
           (type-with-values-p type sigs))
  :rule-classes :forward-chaining
  :enable pointer-of-type-p)

; The fields of the structs and the enumerations of a well-typed crate.

(defrule signatures-fields-valid-p-when-crate-typing-p
  :short "The fields of all structs and enumerations of a well-typed crate
          are valid."
  (implies (crate-typing-p crate typings)
           (signatures-fields-valid-p (crate-signatures crate)))
  :use (:instance adts-valid-p-of-any-name
                  (name (signatures-fields-valid-p-witness
                         (crate-signatures crate)))
                  (items (rust$::crate->items crate))
                  (structs (item-list-struct-names (rust$::crate->items crate)))
                  (enums (item-list-enum-names (rust$::crate->items crate))))
  :enable (crate-typing-p
           crate-typing-mode-p
           crate-env
           crate-signatures
           signatures-fields-valid-p)
  :prep-lemmas
  ((defrule names-of-item-list-signatures
     (b* ((sigs (item-list-signatures items structs enums)))
       (implies (not (fty::reserrp sigs))
                (and (implies (omap::assoc name (signatures->structs sigs))
                              (member-equal name
                                            (item-list-struct-names items)))
                     (implies (omap::assoc name (signatures->enums sigs))
                              (member-equal name
                                            (item-list-enum-names items))))))
     :induct (len items)
     :enable (item-list-signatures
              item-list-struct-names
              item-list-enum-names
              type-listp-when-result-not-error
              field-listp-when-result-not-error
              function-signaturep-when-result-not-error
              enum-variant-listp-when-result-not-error
              signaturesp-when-result-not-error
              (:induction len)))
   (defrule adts-valid-p-of-member
     (implies (and (adts-valid-p names sigs)
                   (member-equal name names))
              (adts-valid-p (list name) sigs))
     :induct (len names)
     :enable (adts-valid-p member-equal (:induction len)))
   (defruled adts-valid-p-of-any-name
     (b* ((sigs (item-list-signatures items structs enums))
          (names (append (item-list-struct-names items)
                         (item-list-enum-names items))))
       (implies (and (not (fty::reserrp sigs))
                     (adts-valid-p names sigs)
                     (stringp name))
                (adts-valid-p (list name) sigs)))
     :cases ((member-equal name
                           (append (item-list-struct-names items)
                                   (item-list-enum-names items))))
     :expand (adts-valid-p (list name)
                           (item-list-signatures items structs enums))
     :enable adts-valid-p)))

; The fields of structs and variants have no references.

(defruledl adts-valid-p-of-name-in-valid-signatures
  (implies (signatures-fields-valid-p sigs)
           (adts-valid-p (list (acl2::str-fix name)) sigs))
  :use (:instance signatures-fields-valid-p-necc (name (acl2::str-fix name))))

(defruledl no-references-in-variant-when-enum-variant-list-valid-p
  (b* (((mv & fields) (enum-variant-list-fields name variants)))
    (implies (enum-variant-list-valid-p variants)
             (equal (type-list-references (fields-types fields))
                    0)))
  :induct (enum-variant-list-fields name variants)
  :enable (enum-variant-list-fields enum-variant-list-valid-p fields-valid-p))

(defrulel no-references-in-struct-fields
  (b* (((mv & types) (struct-field-types name sigs)))
    (implies (signatures-fields-valid-p sigs)
             (equal (type-list-references types)
                    0)))
  :use adts-valid-p-of-name-in-valid-signatures
  :expand (:free (names) (adts-valid-p names sigs))
  :enable (struct-field-types fields-valid-p))

(defrulel no-references-in-variant-fields
  (b* (((mv & types) (variant-field-types enum variant sigs)))
    (implies (signatures-fields-valid-p sigs)
             (equal (type-list-references types)
                    0)))
  :use (:instance adts-valid-p-of-name-in-valid-signatures (name enum))
  :expand (:free (names) (adts-valid-p names sigs))
  :enable (variant-field-types
           no-references-in-variant-when-enum-variant-list-valid-p))

(defrulel len-of-val-list-match-values-of-type
  (equal (len (val-list-match-values-of-type vals type count mem sigs))
         (len vals))
  :induct (len vals)
  :enable ((:induction len))
  :expand (val-list-match-values-of-type vals type count mem sigs))

(defthm-val-match-values-flag
  (defthm val-match-value-of-type
    (b* ((v (val-match-value val type count mem sigs)))
      (implies (and (val-of-type-p val type alloc-types sigs)
                    (memory-of-types-p mem alloc-types sigs)
                    (signatures-fields-valid-p sigs)
                    (<= (type-references type) (nfix count)))
               (and (value-of-type-p v type t sigs)
                    (val-represents-p val v mem))))
    :hints ('(:expand ((val-of-type-p val type alloc-types sigs)
                       (type-references type))))
    :flag val-match-value)
  (defthm val-list-match-values-of-types
    (b* ((vs (val-list-match-values vals types count mem sigs)))
      (implies (and (val-list-of-types-p vals types alloc-types sigs)
                    (memory-of-types-p mem alloc-types sigs)
                    (signatures-fields-valid-p sigs)
                    (<= (type-list-references types) (nfix count)))
               (and (value-list-of-types-p vs types t sigs)
                    (val-list-represents-p vals vs mem))))
    :flag val-list-match-values)
  (defthm val-list-match-values-of-type-of-type
    (b* ((vs (val-list-match-values-of-type vals type count mem sigs)))
      (implies (and (val-list-of-type-p vals type alloc-types sigs)
                    (memory-of-types-p mem alloc-types sigs)
                    (signatures-fields-valid-p sigs)
                    (<= (type-references type) (nfix count)))
               (and (value-list-of-type-p vs type t sigs)
                    (val-list-represents-p vals vs mem))))
    :flag val-list-match-values-of-type)
  :hints (("Goal"
           :in-theory (enable val-match-value
                              val-list-match-values
                              val-list-match-values-of-type
                              val-of-type-p
                              val-list-of-types-p
                              val-list-of-type-p
                              val-represents-p
                              val-list-represents-p
                              value-of-type-p
                              value-list-of-types-p
                              value-list-of-type-p
                              type-references
                              type-list-references
                              value-of-type-p-of-type-some-value
                              type-tuple-elements
                              type-array-element
                              type-referent
                              variant-types
                              zp
                              nfix
                              ifix))))

(define pointer-match-value ((pointer pointerp)
                             (type typep)
                             (mem memoryp)
                             (sigs signaturesp))
  :returns (v match-valuep)
  :short "The value for the check of exhaustiveness
          that stands for what is at a place of a type."
  (b* (((mv stop? val) (memory-read pointer mem))
       ((when stop?) (type-some-value type t sigs)))
    (val-match-value val type (type-references type) mem sigs)))

(defrule pointer-match-value-of-type
  :short "The value that stands for what is at a place
          has the type of the place,
          whether the place is known to be valid or not."
  (b* ((v (pointer-match-value pointer type mem sigs)))
    (implies (and (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (signatures-fields-valid-p sigs))
             (and (value-of-type-p v type valid sigs)
                  (pointer-represents-p pointer v mem))))
  :use (memory-read-of-type
        (:instance val-match-value-of-type
                   (val (mv-nth 1 (memory-read pointer mem)))
                   (count (type-references type)))
        (:instance value-of-type-p-at-other-place
                   (v (pointer-match-value pointer type mem sigs))
                   (valid t)))
  :cases (valid)
  :enable (pointer-match-value
           pointer-represents-p
           value-of-type-p-of-type-some-value)
  :disable value-of-type-p-at-other-place)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Exhaustive patterns match.

(defrule irrefutable-pattern-has-way
  :short "An irrefutable pattern has a way,
          unless matching it stops."
  (b* (((mv stop? ways) (pattern-no-top-alt-ways pattern pointer mem env))
       (sigs (typing-env->sigs env)))
    (implies (and (pattern-irrefutable-p pattern type valid env)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (signatures-fields-valid-p sigs)
                  (not stop?))
             (pattern-way-exists-p ways)))
  :use ((:instance patterns-exhaustive-p-necc
                   (patterns (list (pattern-of-no-top-alt pattern)))
                   (valid (scrutinee-valid-p valid
                                             type
                                             (typing-env->sigs env)))
                   (v (pointer-match-value pointer
                                           type
                                           mem
                                           (typing-env->sigs env))))
        (:instance pattern-ways-agrees-with-pattern-matches-p
                   (pattern (pattern-of-no-top-alt pattern))
                   (v (pointer-match-value pointer
                                           type
                                           mem
                                           (typing-env->sigs env)))))
  :enable (pattern-irrefutable-p
           pattern-of-no-top-alt
           pattern-list-matches-some-p
           pattern-ways
           pattern-no-top-alt-list-ways)
  :disable pattern-ways-agrees-with-pattern-matches-p)

(defruledl match-arm-list-candidates-when-matches
  (b* (((mv stop? candidates)
        (match-arm-list-candidates arms pointer st env)))
    (implies (and (pattern-list-matches-some-p
                   (match-arm-list-unguarded-patterns arms) v env)
                  (pointer-represents-p pointer v (eval-state->memory st))
                  (not stop?))
             (match-candidate-list-some-unguarded-p candidates)))
  :induct (match-arm-list-candidates arms pointer st env)
  :enable (match-arm-list-candidates
           match-arm-list-unguarded-patterns
           pattern-list-matches-some-p)
  :prep-lemmas
  ((defrule match-candidate-list-some-unguarded-p-of-append
     (equal (match-candidate-list-some-unguarded-p
             (append candidates1 candidates2))
            (or (match-candidate-list-some-unguarded-p candidates1)
                (match-candidate-list-some-unguarded-p candidates2)))
     :induct (len candidates1)
     :enable (match-candidate-list-some-unguarded-p (:induction len)))
   (defrule match-candidate-list-some-unguarded-p-of-arm
     (equal (match-candidate-list-some-unguarded-p
             (match-candidate-list-of-arm arm ways))
            (and (pattern-way-exists-p ways)
                 (not (rust$::conditions-option-case
                       (rust$::match-arm->guard arm)
                       :some))))
     :induct (match-candidate-list-of-arm arm ways)
     :enable (match-candidate-list-some-unguarded-p
              match-candidate-list-of-arm
              pattern-way-exists-p))))

(defrule exhaustive-match-has-unguarded-candidate
  :short "If the patterns of the arms of a @('match') without a guard
          are exhaustive, then one of its candidates has no guard,
          unless matching stops."
  (b* (((mv stop? candidates)
        (match-arm-list-candidates arms pointer st env))
       (sigs (typing-env->sigs env)))
    (implies (and (patterns-exhaustive-p
                   (match-arm-list-unguarded-patterns arms) type valid env)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (signatures-fields-valid-p sigs)
                  (not stop?))
             (match-candidate-list-some-unguarded-p candidates)))
  :use ((:instance patterns-exhaustive-p-necc
                   (patterns (match-arm-list-unguarded-patterns arms))
                   (v (pointer-match-value pointer
                                           type
                                           (eval-state->memory st)
                                           (typing-env->sigs env))))
        (:instance match-arm-list-candidates-when-matches
                   (v (pointer-match-value pointer
                                           type
                                           (eval-state->memory st)
                                           (typing-env->sigs env)))))
  :enable eval-state-of-types-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; New allocations keep the types of the bindings and of the locals.

(defrulel pattern-binding-of-type-p-when-alloc-types-extend-p
  (implies (and (pattern-binding-of-type-p binding locals alloc-types sigs)
                (alloc-types-extend-p new alloc-types))
           (pattern-binding-of-type-p binding locals new sigs))
  :enable pattern-binding-of-type-p)

(defrulel pattern-binding-list-of-types-p-when-alloc-types-extend-p
  (implies (and (pattern-binding-list-of-types-p bindings
                                                 locals
                                                 alloc-types
                                                 sigs)
                (alloc-types-extend-p new alloc-types))
           (pattern-binding-list-of-types-p bindings locals new sigs))
  :induct (len bindings)
  :enable (pattern-binding-list-of-types-p (:induction len)))

(defrule pattern-way-of-types-p-when-alloc-types-extend-p
  (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                (alloc-types-extend-p new alloc-types))
           (pattern-way-of-types-p way locals new sigs))
  :enable pattern-way-of-types-p)

(defrule match-candidate-list-of-types-p-when-alloc-types-extend-p
  (implies (and (match-candidate-list-of-types-p candidates
                                                 arms
                                                 type
                                                 alloc-types
                                                 env)
                (alloc-types-extend-p new alloc-types))
           (match-candidate-list-of-types-p candidates arms type new env))
  :induct (len candidates)
  :enable (match-candidate-list-of-types-p (:induction len)))

(defrule local-of-type-p-when-alloc-types-extend-p
  (implies (and (local-of-type-p name type map alloc-types sigs)
                (alloc-types-extend-p new alloc-types))
           (local-of-type-p name type map new sigs))
  :enable local-of-type-p)

(defrulel local-names-of-types-p-when-alloc-types-extend-p
  (implies (and (local-names-of-types-p names map locals alloc-types sigs)
                (alloc-types-extend-p new alloc-types))
           (local-names-of-types-p names map locals new sigs))
  :induct (len names)
  :enable (local-names-of-types-p (:induction len)))

(defrule local-map-of-types-p-when-alloc-types-extend-p
  :short "New allocations keep the types of the locals in scope."
  (implies (and (local-map-of-types-p map locals alloc-types sigs)
                (alloc-types-extend-p new alloc-types))
           (local-map-of-types-p map locals new sigs))
  :enable local-map-of-types-p)

; For the rule to find the types in the middle from the later ones.
(defrulel alloc-types-extend-p-transitive-from-new
  (implies (and (alloc-types-extend-p types3 types2)
                (alloc-types-extend-p types2 types1))
           (alloc-types-extend-p types3 types1)))

(defrule alloc-types-extend-p-of-bindings-alloc-types
  (alloc-types-extend-p (bindings-alloc-types bindings locals alloc-types)
                        alloc-types)
  :induct (bindings-alloc-types bindings locals alloc-types)
  :enable bindings-alloc-types)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The locals in scope.

(defrule local-of-type-p-when-local-map-of-types-p
  :short "A local of the environment of typing is in scope, with its type."
  (b* ((type? (typed-local-list-lookup name locals)))
    (implies (and (local-map-of-types-p map locals alloc-types sigs)
                  type?)
             (local-of-type-p name type? map alloc-types sigs)))
  :use (:instance lemma
                  (name (acl2::str-fix name))
                  (names (typed-local-list-names locals)))
  :enable local-map-of-types-p
  :prep-lemmas
  ((defruled lemma
     (implies (and (local-names-of-types-p names map locals alloc-types sigs)
                   (member-equal name names))
              (local-of-type-p name
                               (typed-local-list-lookup name locals)
                               map
                               alloc-types
                               sigs))
     :induct (len names)
     :enable (local-names-of-types-p member-equal (:induction len)))))

(defrule empty-name-not-in-local-map-of-types-p
  :short "The empty name, of a path that is not a local, is not in scope."
  (implies (local-map-of-types-p map locals alloc-types sigs)
           (not (omap::assoc "" (local-map-fix map))))
  :enable local-map-of-types-p)

(defrule local-map-of-types-p-of-no-locals
  :short "At the start of a function, no locals are in scope."
  (local-map-of-types-p nil nil alloc-types sigs)
  :enable (local-map-of-types-p
           local-names-of-types-p
           typed-local-list-names))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The locals made from bindings.

; The value of a binding.

(defruledl val-of-pattern-binding-of-type
  (b* (((pattern-binding binding) binding)
       ((mv stop? val) (if binding.ref
                           (mv nil (val-pointer binding.pointer))
                         (eval-state-read binding.pointer st)))
       (type? (typed-local-list-lookup binding.name locals)))
    (implies (and (pattern-binding-of-type-p binding locals alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs))
             (and type?
                  (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type? alloc-types sigs)))))
  :use (:instance eval-state-read-of-type
                  (pointer (pattern-binding->pointer binding))
                  (type (typed-local-list-lookup (pattern-binding->name binding)
                                                 locals)))
  :expand (:free (pointer type)
                 (val-of-type-p (val-pointer pointer) type alloc-types sigs))
  :enable pattern-binding-of-type-p)

(defrulel bindings-allocate-when-not-bound
  (b* (((mv & new-map &) (bindings-allocate bindings scope map st)))
    (implies (and (stringp name)
                  (not (member-equal name
                                     (pattern-binding-list-names bindings))))
             (equal (omap::assoc name new-map)
                    (omap::assoc name (local-map-fix map)))))
  :induct (bindings-allocate bindings scope map st)
  :enable (bindings-allocate pattern-binding-list-names))

; An induction with the types of the allocations.

(local
 (defun bindings-allocate-induction (bindings scope map st locals alloc-types)
   (declare (xargs :measure (len bindings) :verify-guards nil))
   (b* (((when (endp bindings)) (list scope map st locals alloc-types))
        ((pattern-binding binding) (car bindings))
        ((mv stop? val) (if binding.ref
                            (mv nil (val-pointer binding.pointer))
                          (eval-state-read binding.pointer st)))
        ((when stop?) nil)
        (type? (typed-local-list-lookup binding.name locals))
        ((mv allocation st) (eval-state-allocate val (lnfix scope) st)))
     (bindings-allocate-induction (cdr bindings)
                                  scope
                                  (omap::update binding.name
                                                (pointer allocation nil)
                                                (local-map-fix map))
                                  st
                                  locals
                                  (alloc-types-add (or type? (type-unit))
                                                   alloc-types)))))

(defruledl bindings-allocate-state-of-types
  (b* (((mv stop? & new-st) (bindings-allocate bindings scope map st))
       (new-alloc-types (bindings-alloc-types bindings locals alloc-types)))
    (implies (and (pattern-binding-list-of-types-p bindings
                                                   locals
                                                   alloc-types
                                                   sigs)
                  (eval-state-of-types-p st alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (eval-state-of-types-p new-st
                                                  new-alloc-types
                                                  sigs)))))
  :induct (bindings-allocate-induction bindings
                                       scope
                                       map
                                       st
                                       locals
                                       alloc-types)
  :expand ((bindings-allocate bindings scope map st)
           (bindings-alloc-types bindings locals alloc-types)
           (pattern-binding-list-of-types-p bindings locals alloc-types sigs))
  :hints ('(:use (:instance val-of-pattern-binding-of-type
                            (binding (car bindings))))))

(defrulel local-of-type-p-of-bindings-allocate-when-not-bound
  (b* (((mv & new-map &) (bindings-allocate bindings scope map st)))
    (implies (and (stringp name)
                  (not (member-equal name
                                     (pattern-binding-list-names bindings))))
             (equal (local-of-type-p name type new-map alloc-types sigs)
                    (local-of-type-p name type map alloc-types sigs))))
  :enable (local-of-type-p omap::lookup))

(defrulel pointer-to-new-allocation-of-type
  (implies (type-with-values-p type sigs)
           (pointer-of-type-p (pointer (len alloc-types) nil)
                              type
                              (alloc-types-add type alloc-types)
                              sigs))
  :enable (pointer-of-type-p pointer-target-type type-at-path))

(defruledl local-of-type-p-of-new-allocation
  (b* ((new-alloc-types (alloc-types-add type alloc-types))
       (new-map (omap::update name
                              (pointer (len alloc-types) nil)
                              (local-map-fix map))))
    (implies (and (stringp name)
                  (type-with-values-p type sigs)
                  (alloc-types-extend-p later-alloc-types new-alloc-types))
             (local-of-type-p name type new-map later-alloc-types sigs)))
  :use (:instance pointer-of-type-p-when-alloc-types-extend-p
                  (pointer (pointer (len alloc-types) nil))
                  (new later-alloc-types)
                  (old (alloc-types-add type alloc-types)))
  :enable (local-of-type-p omap::lookup-of-update))

(defruledl bindings-allocate-local-of-type
  (b* (((mv stop? new-map &) (bindings-allocate bindings scope map st))
       (new-alloc-types (bindings-alloc-types bindings locals alloc-types)))
    (implies (and (pattern-binding-list-of-types-p bindings
                                                   locals
                                                   alloc-types
                                                   sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (not stop?)
                  (stringp name)
                  (member-equal name (pattern-binding-list-names bindings)))
             (local-of-type-p name
                              (typed-local-list-lookup name locals)
                              new-map
                              new-alloc-types
                              sigs)))
  :induct (bindings-allocate-induction bindings
                                       scope
                                       map
                                       st
                                       locals
                                       alloc-types)
  :expand ((bindings-allocate bindings scope map st)
           (bindings-alloc-types bindings locals alloc-types)
           (pattern-binding-list-of-types-p bindings locals alloc-types sigs)
           (pattern-binding-list-names bindings))
  :hints ('(:use (:instance val-of-pattern-binding-of-type
                            (binding (car bindings)))
            :in-theory (enable local-of-type-p-of-new-allocation))))

(defruledl bound-name-when-pattern-binding-list-of-types-p
  (implies (and (pattern-binding-list-of-types-p bindings
                                                 locals
                                                 alloc-types
                                                 sigs)
                (member-equal name (pattern-binding-list-names bindings)))
           (member-equal name (typed-local-list-names locals)))
  :induct (len bindings)
  :enable (pattern-binding-list-of-types-p
           pattern-binding-of-type-p
           pattern-binding-list-names
           (:induction len)))

; Each local, bound or not.

(defruledl bindings-allocate-any-local-of-type
  (b* (((mv stop? new-map &) (bindings-allocate way scope map st))
       (new-alloc-types (bindings-alloc-types way locals alloc-types))
       (all-locals (append locals outer-locals)))
    (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs)
                  (not stop?)
                  (stringp name)
                  (member-equal name (typed-local-list-names all-locals)))
             (local-of-type-p name
                              (typed-local-list-lookup name all-locals)
                              new-map
                              new-alloc-types
                              sigs)))
  :use ((:instance bindings-allocate-local-of-type (bindings way))
        (:instance bound-name-when-pattern-binding-list-of-types-p
                   (bindings way))
        (:instance local-of-type-p-when-local-map-of-types-p
                   (locals outer-locals)))
  :enable pattern-way-of-types-p)

(defrule bindings-allocate-of-types
  :short "The locals made from a way in which a pattern matches
          have the types that the pattern gives them,
          and the locals that were in scope keep theirs,
          unless reading a value is undefined behavior."
  (b* (((mv stop? new-map new-st) (bindings-allocate way scope map st))
       (new-alloc-types (bindings-alloc-types way locals alloc-types)))
    (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                  (typed-local-list-names-valid-p locals)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 new-map
                                 (append locals outer-locals)
                                 new-alloc-types
                                 sigs))))))
  :use ((:instance bindings-allocate-state-of-types (bindings way))
        (:instance bound-name-when-pattern-binding-list-of-types-p
                   (name "")
                   (bindings way))
        (:instance names-lemma
                   (names (typed-local-list-names
                           (append locals outer-locals)))))
  :enable (local-map-of-types-p
           pattern-way-of-types-p
           typed-local-list-names-valid-p)
  :prep-lemmas
  ((defruled names-lemma
     (b* (((mv stop? new-map &) (bindings-allocate way scope map st))
          (new-alloc-types (bindings-alloc-types way locals alloc-types))
          (all-locals (append locals outer-locals)))
       (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                     (eval-state-of-types-p st alloc-types sigs)
                     (local-map-of-types-p map outer-locals alloc-types sigs)
                     (not stop?)
                     (string-listp names)
                     (subsetp-equal names (typed-local-list-names all-locals)))
                (local-names-of-types-p names
                                        new-map
                                        all-locals
                                        new-alloc-types
                                        sigs)))
     :induct (len names)
     :enable (local-names-of-types-p
              subsetp-equal
              string-listp
              (:induction len))
     :hints ('(:use (:instance bindings-allocate-any-local-of-type
                               (name (car names))))))))

;;;;;;;;;;;;;;;;;;;;

; The locals of an arm with a guard:
; those bound by reference are made before the guard,
; and the others after it.

(defruledl pattern-binding-list-by-ref-of-types
  (implies (pattern-binding-list-of-types-p bindings locals alloc-types sigs)
           (pattern-binding-list-of-types-p
            (pattern-binding-list-by-ref ref bindings)
            locals
            alloc-types
            sigs))
  :induct (len bindings)
  :enable (pattern-binding-list-of-types-p
           pattern-binding-list-by-ref
           (:induction len)))

(defruledl bound-name-by-ref-or-not
  (b* ((names (pattern-binding-list-names bindings))
       (ref-names (pattern-binding-list-names
                   (pattern-binding-list-by-ref t bindings)))
       (value-names (pattern-binding-list-names
                     (pattern-binding-list-by-ref nil bindings))))
    (iff (member-equal name names)
         (or (member-equal name ref-names)
             (member-equal name value-names))))
  :induct (len bindings)
  :enable (pattern-binding-list-by-ref
           pattern-binding-list-names
           (:induction len)))

(defrulel bindings-places-when-not-bound
  (implies (and (stringp name)
                (not (member-equal name
                                   (pattern-binding-list-names bindings))))
           (equal (omap::assoc name (bindings-places bindings map))
                  (omap::assoc name (local-map-fix map))))
  :induct (bindings-places bindings map)
  :enable (bindings-places pattern-binding-list-names))

(defruledl bindings-places-local-of-type
  (b* ((values (pattern-binding-list-by-ref nil bindings)))
    (implies (and (pattern-binding-list-of-types-p bindings
                                                   locals
                                                   alloc-types
                                                   sigs)
                  (stringp name)
                  (member-equal name (pattern-binding-list-names values)))
             (local-of-type-p name
                              (typed-local-list-lookup name locals)
                              (bindings-places values map)
                              alloc-types
                              sigs)))
  :induct (values-induct bindings map)
  :enable (bindings-places
           pattern-binding-list-by-ref
           pattern-binding-list-names
           pattern-binding-list-of-types-p
           pattern-binding-of-type-p
           local-of-type-p
           omap::lookup)
  :prep-lemmas
  ((defun values-induct (bindings map)
     (b* (((when (endp bindings)) map)
          ((pattern-binding binding) (car bindings)))
       (values-induct (cdr bindings)
                      (if binding.ref
                          map
                        (omap::update binding.name
                                      binding.pointer
                                      (local-map-fix map))))))))

; The locals of an environment have their types in a run
; if this is so for each name.

(local
 (defun-sk each-local-of-type-p (map locals alloc-types sigs)
   (forall (name)
           (implies (and (stringp name)
                         (member-equal name (typed-local-list-names locals)))
                    (local-of-type-p name
                                     (typed-local-list-lookup name locals)
                                     map
                                     alloc-types
                                     sigs)))
   :rewrite :direct))

(local (in-theory (disable each-local-of-type-p)))

(defruledl local-map-of-types-p-when-each-local-of-type-p
  (implies (and (each-local-of-type-p map locals alloc-types sigs)
                (not (omap::assoc "" (local-map-fix map))))
           (local-map-of-types-p map locals alloc-types sigs))
  :use (:instance lemma (names (typed-local-list-names locals)))
  :enable local-map-of-types-p
  :prep-lemmas
  ((defruled lemma
     (implies (and (each-local-of-type-p map locals alloc-types sigs)
                   (string-listp names)
                   (subsetp-equal names (typed-local-list-names locals)))
              (local-names-of-types-p names map locals alloc-types sigs))
     :induct (len names)
     :enable (local-names-of-types-p
              subsetp-equal
              string-listp
              (:induction len)))))

; The locals in the guard.

(defruledl guard-local-of-type
  (b* ((refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       ((mv stop? new-map &) (bindings-allocate refs scope map st))
       (new-alloc-types (bindings-alloc-types refs locals alloc-types))
       (all-locals (append locals outer-locals)))
    (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs)
                  (not stop?)
                  (stringp name)
                  (member-equal name (typed-local-list-names all-locals)))
             (local-of-type-p name
                              (typed-local-list-lookup name all-locals)
                              (bindings-places values new-map)
                              new-alloc-types
                              sigs)))
  :use ((:instance bindings-allocate-local-of-type
                   (bindings (pattern-binding-list-by-ref t way)))
        (:instance pattern-binding-list-by-ref-of-types
                   (bindings way)
                   (ref t))
        (:instance bindings-places-local-of-type
                   (bindings way)
                   (map (mv-nth 1
                                (bindings-allocate
                                 (pattern-binding-list-by-ref t way)
                                 scope
                                 map
                                 st)))
                   (alloc-types (bindings-alloc-types
                                 (pattern-binding-list-by-ref t way)
                                 locals
                                 alloc-types)))
        (:instance bound-name-by-ref-or-not (bindings way))
        (:instance bound-name-when-pattern-binding-list-of-types-p
                   (bindings way))
        (:instance local-of-type-p-when-local-map-of-types-p
                   (locals outer-locals)))
  :enable (pattern-way-of-types-p local-of-type-p omap::lookup))

(defrule guard-locals-of-types
  :short "The locals in the guard of an arm of a @('match'):
          those bound by reference, and the places bound by value."
  (b* ((refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       ((mv stop? new-map new-st) (bindings-allocate refs scope map st))
       (new-alloc-types (bindings-alloc-types refs locals alloc-types)))
    (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                  (typed-local-list-names-valid-p locals)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 (bindings-places values new-map)
                                 (append locals outer-locals)
                                 new-alloc-types
                                 sigs))))))
  :use (lemma
        (:instance bindings-allocate-state-of-types
                   (bindings (pattern-binding-list-by-ref t way)))
        (:instance pattern-binding-list-by-ref-of-types
                   (bindings way)
                   (ref t))
        (:instance bound-name-by-ref-or-not (name "") (bindings way))
        (:instance bound-name-when-pattern-binding-list-of-types-p
                   (name "")
                   (bindings way)))
  :enable (local-map-of-types-p-when-each-local-of-type-p
           pattern-way-of-types-p
           typed-local-list-names-valid-p)
  :prep-lemmas
  ((defruled lemma
     (b* ((refs (pattern-binding-list-by-ref t way))
          (values (pattern-binding-list-by-ref nil way))
          ((mv stop? new-map &) (bindings-allocate refs scope map st))
          (new-alloc-types (bindings-alloc-types refs locals alloc-types)))
       (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                     (eval-state-of-types-p st alloc-types sigs)
                     (local-map-of-types-p map outer-locals alloc-types sigs)
                     (not stop?))
                (each-local-of-type-p (bindings-places values new-map)
                                      (append locals outer-locals)
                                      new-alloc-types
                                      sigs)))
     :expand (:free (map locals alloc-types)
                    (each-local-of-type-p map locals alloc-types sigs))
     :enable guard-local-of-type
     :disable (typed-local-list-names-of-append
               typed-local-list-lookup-of-append))))

; The locals in the body, when the guard has succeeded.

(defruledl body-local-of-type
  (b* ((refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       ((mv refs-stop? refs-map &) (bindings-allocate refs scope map st))
       (refs-alloc-types (bindings-alloc-types refs locals alloc-types))
       ((mv stop? new-map &)
        (bindings-allocate values scope1 refs-map later-st))
       (new-alloc-types (bindings-alloc-types values
                                              locals
                                              later-alloc-types))
       (all-locals (append locals outer-locals)))
    (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs)
                  (not refs-stop?)
                  (alloc-types-extend-p later-alloc-types refs-alloc-types)
                  (eval-state-of-types-p later-st later-alloc-types sigs)
                  (not stop?)
                  (stringp name)
                  (member-equal name (typed-local-list-names all-locals)))
             (local-of-type-p name
                              (typed-local-list-lookup name all-locals)
                              new-map
                              new-alloc-types
                              sigs)))
  :use ((:instance bindings-allocate-local-of-type
                   (bindings (pattern-binding-list-by-ref t way)))
        (:instance bindings-allocate-local-of-type
                   (bindings (pattern-binding-list-by-ref nil way))
                   (scope scope1)
                   (map (mv-nth 1
                                (bindings-allocate
                                 (pattern-binding-list-by-ref t way)
                                 scope
                                 map
                                 st)))
                   (st later-st)
                   (alloc-types later-alloc-types))
        (:instance pattern-binding-list-by-ref-of-types
                   (bindings way)
                   (ref t))
        (:instance pattern-binding-list-by-ref-of-types
                   (bindings way)
                   (ref nil))
        (:instance bound-name-by-ref-or-not (bindings way))
        (:instance bound-name-when-pattern-binding-list-of-types-p
                   (bindings way))
        (:instance local-of-type-p-when-local-map-of-types-p
                   (locals outer-locals))
        (:instance alloc-types-extend-p-transitive-from-new
                   (types3 (bindings-alloc-types
                            (pattern-binding-list-by-ref nil way)
                            locals
                            later-alloc-types))
                   (types2 later-alloc-types)
                   (types1 (bindings-alloc-types
                            (pattern-binding-list-by-ref t way)
                            locals
                            alloc-types)))
        (:instance alloc-types-extend-p-transitive-from-new
                   (types3 (bindings-alloc-types
                            (pattern-binding-list-by-ref nil way)
                            locals
                            later-alloc-types))
                   (types2 (bindings-alloc-types
                            (pattern-binding-list-by-ref t way)
                            locals
                            alloc-types))
                   (types1 alloc-types)))
  :enable pattern-way-of-types-p)

(defrule body-locals-of-types
  :short "The locals in the body of an arm of a @('match') with a guard:
          those bound by value are made when the guard has succeeded."
  (b* ((refs (pattern-binding-list-by-ref t way))
       (values (pattern-binding-list-by-ref nil way))
       ((mv refs-stop? refs-map &) (bindings-allocate refs scope map st))
       (refs-alloc-types (bindings-alloc-types refs locals alloc-types))
       ((mv stop? new-map new-st)
        (bindings-allocate values scope1 refs-map later-st))
       (new-alloc-types (bindings-alloc-types values
                                              locals
                                              later-alloc-types)))
    (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                  (typed-local-list-names-valid-p locals)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs)
                  (not refs-stop?)
                  (alloc-types-extend-p later-alloc-types refs-alloc-types)
                  (eval-state-of-types-p later-st later-alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 new-map
                                 (append locals outer-locals)
                                 new-alloc-types
                                 sigs))))))
  :use (lemma
        (:instance bindings-allocate-state-of-types
                   (bindings (pattern-binding-list-by-ref nil way))
                   (scope scope1)
                   (map (mv-nth 1
                                (bindings-allocate
                                 (pattern-binding-list-by-ref t way)
                                 scope
                                 map
                                 st)))
                   (st later-st)
                   (alloc-types later-alloc-types))
        (:instance pattern-binding-list-by-ref-of-types
                   (bindings way)
                   (ref nil))
        (:instance bound-name-by-ref-or-not (name "") (bindings way))
        (:instance bound-name-when-pattern-binding-list-of-types-p
                   (name "")
                   (bindings way)))
  :enable (local-map-of-types-p-when-each-local-of-type-p
           pattern-way-of-types-p
           typed-local-list-names-valid-p)
  :prep-lemmas
  ((defruled lemma
     (b* ((refs (pattern-binding-list-by-ref t way))
          (values (pattern-binding-list-by-ref nil way))
          ((mv refs-stop? refs-map &) (bindings-allocate refs scope map st))
          (refs-alloc-types (bindings-alloc-types refs locals alloc-types))
          ((mv stop? new-map &)
           (bindings-allocate values scope1 refs-map later-st))
          (new-alloc-types (bindings-alloc-types values
                                                 locals
                                                 later-alloc-types)))
       (implies (and (pattern-way-of-types-p way locals alloc-types sigs)
                     (eval-state-of-types-p st alloc-types sigs)
                     (local-map-of-types-p map outer-locals alloc-types sigs)
                     (not refs-stop?)
                     (alloc-types-extend-p later-alloc-types refs-alloc-types)
                     (eval-state-of-types-p later-st later-alloc-types sigs)
                     (not stop?))
                (each-local-of-type-p new-map
                                      (append locals outer-locals)
                                      new-alloc-types
                                      sigs)))
     :expand (:free (map locals alloc-types)
                    (each-local-of-type-p map locals alloc-types sigs))
     :enable body-local-of-type
     :disable (typed-local-list-names-of-append
               typed-local-list-lookup-of-append))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns depend only on the signatures of an environment.

; The patterns are typed in the environment of their place,
; which has the locals, the loops, and the return type,
; and matched in that of the items of the crate.

(local
 (define env-of-sigs ((sigs signaturesp))
   :returns (env typing-envp)
   (make-typing-env :sigs sigs
                    :structs nil
                    :enums nil
                    :locals nil
                    :return-type (type-unit)
                    :breakables nil
                    :beyond-r0 nil)))

(defrulel path-in-expression-item-of-env-of-sigs
  (equal (path-in-expression-item path (env-of-sigs (typing-env->sigs env)))
         (path-in-expression-item path env))
  :enable (path-in-expression-item env-struct env-variant env-of-sigs))

(defrulel memory-read-constructor-of-env-of-sigs
  (equal (memory-read-constructor path
                                  pointer
                                  mem
                                  (env-of-sigs (typing-env->sigs env)))
         (memory-read-constructor path pointer mem env))
  :enable (memory-read-constructor pattern-path-constructor))

(local
 (defthm-pattern-ways-flag
   (defthm pattern-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (pattern-ways pattern pointer mem sigs-env)
              (pattern-ways pattern pointer mem env)))
     :flag pattern-ways)
   (defthm pattern-no-top-alt-list-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (pattern-no-top-alt-list-ways patterns pointer mem sigs-env)
              (pattern-no-top-alt-list-ways patterns pointer mem env)))
     :flag pattern-no-top-alt-list-ways)
   (defthm pattern-no-top-alt-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (pattern-no-top-alt-ways pattern pointer mem sigs-env)
              (pattern-no-top-alt-ways pattern pointer mem env)))
     :flag pattern-no-top-alt-ways)
   (defthm tuple-pattern-list-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (tuple-pattern-list-ways patterns
                                       index
                                       count
                                       variantp
                                       variant
                                       pointer
                                       mem
                                       sigs-env)
              (tuple-pattern-list-ways patterns
                                       index
                                       count
                                       variantp
                                       variant
                                       pointer
                                       mem
                                       env)))
     :flag tuple-pattern-list-ways)
   (defthm slice-pattern-list-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (slice-pattern-list-ways patterns
                                       index
                                       count
                                       after-rest
                                       pointer
                                       mem
                                       sigs-env)
              (slice-pattern-list-ways patterns
                                       index
                                       count
                                       after-rest
                                       pointer
                                       mem
                                       env)))
     :flag slice-pattern-list-ways)
   (defthm struct-pattern-field-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (struct-pattern-field-ways field
                                         variantp
                                         variant
                                         count
                                         fields
                                         pointer
                                         mem
                                         sigs-env)
              (struct-pattern-field-ways field
                                         variantp
                                         variant
                                         count
                                         fields
                                         pointer
                                         mem
                                         env)))
     :flag struct-pattern-field-ways)
   (defthm struct-pattern-field-list-ways-of-env-of-sigs
     (b* ((sigs-env (env-of-sigs (typing-env->sigs env))))
       (equal (struct-pattern-field-list-ways patterns
                                              variantp
                                              variant
                                              count
                                              fields
                                              pointer
                                              mem
                                              sigs-env)
              (struct-pattern-field-list-ways patterns
                                              variantp
                                              variant
                                              count
                                              fields
                                              pointer
                                              mem
                                              env)))
     :flag struct-pattern-field-list-ways)
   :hints (("Goal"
            :expand ((:free (env) (pattern-ways pattern pointer mem env))
                     (:free (env)
                            (pattern-no-top-alt-list-ways patterns
                                                          pointer
                                                          mem
                                                          env))
                     (:free (env)
                            (pattern-no-top-alt-ways pattern pointer mem env))
                     (:free (env)
                            (tuple-pattern-list-ways patterns
                                                     index
                                                     count
                                                     variantp
                                                     variant
                                                     pointer
                                                     mem
                                                     env))
                     (:free (env)
                            (slice-pattern-list-ways patterns
                                                     index
                                                     count
                                                     after-rest
                                                     pointer
                                                     mem
                                                     env))
                     (:free (env)
                            (struct-pattern-field-ways field
                                                       variantp
                                                       variant
                                                       count
                                                       fields
                                                       pointer
                                                       mem
                                                       env))
                     (:free (env)
                            (struct-pattern-field-list-ways patterns
                                                            variantp
                                                            variant
                                                            count
                                                            fields
                                                            pointer
                                                            mem
                                                            env)))))))

(defrule pattern-ways-when-same-sigs
  :short "Matching depends only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (pattern-ways pattern pointer mem env1)
                  (pattern-ways pattern pointer mem env2)))
  :rule-classes nil
  :use ((:instance pattern-ways-of-env-of-sigs (env env1))
        (:instance pattern-ways-of-env-of-sigs (env env2)))
  :disable pattern-ways-of-env-of-sigs)

(defrule pattern-no-top-alt-ways-when-same-sigs
  :short "Matching the pattern of a @('let') or of a parameter
          depends only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (pattern-no-top-alt-ways pattern pointer mem env1)
                  (pattern-no-top-alt-ways pattern pointer mem env2)))
  :rule-classes nil
  :use ((:instance pattern-no-top-alt-ways-of-env-of-sigs (env env1))
        (:instance pattern-no-top-alt-ways-of-env-of-sigs (env env2)))
  :disable pattern-no-top-alt-ways-of-env-of-sigs)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The operations of the evaluation that match patterns.

(defrule typing-env->locals-of-env-add-locals
  :short "Adding locals to an environment puts them before the others."
  (equal (typing-env->locals (env-add-locals locals env))
         (append (typed-local-list-fix locals) (typing-env->locals env)))
  :induct (len locals)
  :enable (env-add-locals (:induction len)))

(defrulel pattern-way-of-types-p-of-pattern-ways-first
  (implies (and (pattern-way-list-of-types-p ways locals alloc-types sigs)
                (pattern-way-exists-p ways))
           (pattern-way-of-types-p (pattern-ways-first ways)
                                   locals
                                   alloc-types
                                   sigs))
  :enable (pattern-ways-first
           pattern-way-exists-p
           pattern-way-list-of-types-p))

(defrule alloc-types-extend-p-of-irrefutable-pattern-alloc-types
  (alloc-types-extend-p (irrefutable-pattern-alloc-types pattern
                                                         type
                                                         pointer
                                                         st
                                                         alloc-types
                                                         declarations)
                        alloc-types)
  :enable irrefutable-pattern-alloc-types)

(defrule irrefutable-pattern-bind-of-type
  :short "Matching the irrefutable pattern of a @('let') or of a parameter
          against a place of its type gives locals of their types,
          unless it is undefined behavior."
  (b* (((mv stop? new-map new-st)
        (irrefutable-pattern-bind pattern pointer scope map st declarations))
       (new-alloc-types (irrefutable-pattern-alloc-types pattern
                                                         type
                                                         pointer
                                                         st
                                                         alloc-types
                                                         declarations))
       (locals (pattern-no-top-alt-binding-types pattern type env))
       (sigs (typing-env->sigs declarations)))
    (implies (and (equal sigs (typing-env->sigs env))
                  (signatures-fields-valid-p sigs)
                  (pattern-no-top-alt-typing-p pattern type env)
                  (pattern-irrefutable-p pattern type valid declarations)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 new-map
                                 (append locals outer-locals)
                                 new-alloc-types
                                 sigs))))))
  :use ((:instance pattern-no-top-alt-ways-when-same-sigs
                   (mem (eval-state->memory st))
                   (env1 declarations)
                   (env2 env))
        (:instance pattern-no-top-alt-binding-types-when-same-sigs
                   (env1 declarations)
                   (env2 env))
        (:instance pattern-no-top-alt-ways-of-type
                   (mem (eval-state->memory st)))
        (:instance irrefutable-pattern-has-way
                   (mem (eval-state->memory st))
                   (env declarations))
        (:instance bindings-allocate-of-types
                   (way (pattern-ways-first
                         (mv-nth 1 (pattern-no-top-alt-ways
                                    pattern
                                    pointer
                                    (eval-state->memory st)
                                    declarations))))
                   (locals (pattern-no-top-alt-binding-types pattern type env))
                   (sigs (typing-env->sigs env))))
  :enable (irrefutable-pattern-bind irrefutable-pattern-alloc-types)
  :expand (:free (alloc-types sigs)
                 (eval-state-of-types-p st alloc-types sigs))
  :disable (pattern-no-top-alt-ways-of-type
            irrefutable-pattern-has-way
            bindings-allocate-of-types))

(defrule alloc-types-extend-p-of-statement-pattern-alloc-types
  (alloc-types-extend-p (statement-pattern-alloc-types pattern
                                                       type
                                                       place
                                                       st
                                                       alloc-types
                                                       declarations)
                        alloc-types)
  :enable statement-pattern-alloc-types)

(defrule statement-pattern-bind-of-type
  :short "Matching the pattern of a @('let') against a place of its type
          gives locals of their types, unless it is undefined behavior."
  (b* (((mv outcome new-st)
        (statement-pattern-bind pattern place scope map st declarations))
       (new-alloc-types (statement-pattern-alloc-types pattern
                                                       type
                                                       place
                                                       st
                                                       alloc-types
                                                       declarations))
       (locals (pattern-no-top-alt-binding-types pattern type env))
       (sigs (typing-env->sigs declarations)))
    (implies (and (equal sigs (typing-env->sigs env))
                  (signatures-fields-valid-p sigs)
                  (pattern-no-top-alt-typing-p pattern type env)
                  (pattern-irrefutable-p pattern type valid declarations)
                  (place-of-type-p place type alloc-types declarations)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs))
             (and (implies (equal (statement-outcome-kind outcome) :stop)
                           (stop-ends-run-p
                            (statement-outcome-stop->stop outcome)))
                  (implies (equal (statement-outcome-kind outcome) :locals)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 (statement-outcome-locals->locals outcome)
                                 (append locals outer-locals)
                                 new-alloc-types
                                 sigs))))))
  :use ((:instance place-pointer-of-type)
        (:instance irrefutable-pattern-bind-of-type
                   (pointer (mv-nth 1 (place-pointer place st declarations)))))
  :enable (statement-pattern-bind statement-pattern-alloc-types)
  :disable (place-pointer-of-type irrefutable-pattern-bind-of-type))

(defrule alloc-types-extend-p-of-condition-pattern-alloc-types
  (alloc-types-extend-p (condition-pattern-alloc-types pattern
                                                       type
                                                       place
                                                       st
                                                       alloc-types
                                                       declarations)
                        alloc-types)
  :enable condition-pattern-alloc-types)

(defrule condition-pattern-bind-of-type
  :short "Matching the pattern of a condition against a place of its type
          gives locals of their types if it matches,
          unless it is undefined behavior."
  (b* (((mv outcome new-st)
        (condition-pattern-bind pattern place scope map st declarations))
       (new-alloc-types (condition-pattern-alloc-types pattern
                                                       type
                                                       place
                                                       st
                                                       alloc-types
                                                       declarations))
       (locals (pattern-binding-types pattern type env))
       (sigs (typing-env->sigs declarations)))
    (implies (and (equal sigs (typing-env->sigs env))
                  (pattern-typing-p pattern type env)
                  (place-of-type-p place type alloc-types declarations)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs))
             (and (implies (equal (condition-outcome-kind outcome) :stop)
                           (stop-ends-run-p
                            (condition-outcome-stop->stop outcome)))
                  (implies (not (equal (condition-outcome-kind outcome) :stop))
                           (eval-state-of-types-p new-st new-alloc-types sigs))
                  (implies (equal (condition-outcome-kind outcome) :holds)
                           (local-map-of-types-p
                            (condition-outcome-holds->locals outcome)
                            (append locals outer-locals)
                            new-alloc-types
                            sigs)))))
  :use ((:instance place-pointer-of-type)
        (:instance pattern-ways-when-same-sigs
                   (pointer (mv-nth 1 (place-pointer place st declarations)))
                   (mem (eval-state->memory st))
                   (env1 declarations)
                   (env2 env))
        (:instance pattern-binding-types-when-same-sigs
                   (env1 declarations)
                   (env2 env))
        (:instance pattern-ways-of-type
                   (pointer (mv-nth 1 (place-pointer place st declarations)))
                   (mem (eval-state->memory st)))
        (:instance bindings-allocate-of-types
                   (way (pattern-ways-first
                         (mv-nth 1 (pattern-ways
                                    pattern
                                    (mv-nth 1 (place-pointer place
                                                             st
                                                             declarations))
                                    (eval-state->memory st)
                                    declarations))))
                   (locals (pattern-binding-types pattern type env))
                   (sigs (typing-env->sigs env))))
  :enable (condition-pattern-bind condition-pattern-alloc-types)
  :expand (:free (alloc-types sigs)
                 (eval-state-of-types-p st alloc-types sigs))
  :disable (place-pointer-of-type
            pattern-ways-of-type
            bindings-allocate-of-types)
  :prep-lemmas
  ((defrule bindings-alloc-types-without-way
     (implies (not (pattern-way-exists-p ways))
              (equal (bindings-alloc-types (pattern-ways-first ways)
                                           locals
                                           alloc-types)
                     (type-list-fix alloc-types)))
     :enable (pattern-ways-first bindings-alloc-types))))

; The candidates of a match.

(defrulel match-candidate-list-of-types-p-of-append
  (equal (match-candidate-list-of-types-p (append candidates1 candidates2)
                                          arms
                                          type
                                          alloc-types
                                          env)
         (and (match-candidate-list-of-types-p candidates1
                                               arms
                                               type
                                               alloc-types
                                               env)
              (match-candidate-list-of-types-p candidates2
                                               arms
                                               type
                                               alloc-types
                                               env)))
  :induct (len candidates1)
  :enable (match-candidate-list-of-types-p (:induction len)))

(defrulel match-candidate-list-of-types-p-of-match-candidate-list-of-arm
  (b* ((locals (pattern-binding-types (rust$::match-arm->pattern arm)
                                      type
                                      env)))
    (implies (and (pattern-way-list-of-types-p ways
                                               locals
                                               alloc-types
                                               (typing-env->sigs env))
                  (member-equal (rust$::match-arm-fix arm)
                                (rust$::match-arm-list-fix arms)))
             (match-candidate-list-of-types-p
              (match-candidate-list-of-arm arm ways)
              arms
              type
              alloc-types
              env)))
  :induct (match-candidate-list-of-arm arm ways)
  :enable (match-candidate-list-of-arm
           match-candidate-list-of-types-p
           pattern-way-list-of-types-p))

(defruledl match-arm-list-candidates-of-type
  (b* (((mv stop? candidates)
        (match-arm-list-candidates some-arms pointer st env))
       (sigs (typing-env->sigs env)))
    (implies (and (subsetp-equal (rust$::match-arm-list-fix some-arms)
                                 (rust$::match-arm-list-fix arms))
                  (pattern-list-typing-p (match-arm-list-patterns some-arms)
                                         type
                                         env)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (match-candidate-list-of-types-p candidates
                                                   arms
                                                   type
                                                   alloc-types
                                                   env))))
  :induct (match-arm-list-candidates some-arms pointer st env)
  :enable (match-arm-list-candidates
           match-arm-list-patterns
           match-candidate-list-of-types-p
           pattern-list-typing-p
           eval-state-of-types-p)
  :hints ('(:use (:instance pattern-ways-of-type
                            (pattern (rust$::match-arm->pattern
                                      (car some-arms)))
                            (mem (eval-state->memory st))))))

(defrulel match-arm-list-candidates-when-same-sigs
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (match-arm-list-candidates arms pointer st env1)
                  (match-arm-list-candidates arms pointer st env2)))
  :rule-classes nil
  :induct (match-arm-list-candidates arms pointer st env1)
  :enable match-arm-list-candidates
  :hints ('(:use (:instance pattern-ways-when-same-sigs
                            (pattern (rust$::match-arm->pattern (car arms)))
                            (mem (eval-state->memory st))))))

(defrule match-candidates-of-type
  :short "The candidates of a @('match') on a place of the type of its patterns
          bind locals of their types,
          and one has no guard if the patterns are exhaustive,
          unless matching is undefined behavior."
  (b* (((mv stop? candidates) (match-candidates arms place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (equal sigs (typing-env->sigs env))
                  (signatures-fields-valid-p sigs)
                  (pattern-list-typing-p (match-arm-list-patterns arms)
                                         type
                                         env)
                  (patterns-exhaustive-p
                   (match-arm-list-unguarded-patterns arms)
                   type
                   valid
                   declarations)
                  (place-of-type-p place type alloc-types declarations)
                  (eval-state-of-types-p st alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (match-candidate-list-of-types-p candidates
                                                                 arms
                                                                 type
                                                                 alloc-types
                                                                 env)
                                (match-candidate-list-some-unguarded-p
                                 candidates))))))
  :use ((:instance place-pointer-of-type)
        (:instance match-arm-list-candidates-when-same-sigs
                   (pointer (mv-nth 1 (place-pointer place st declarations)))
                   (env1 declarations)
                   (env2 env))
        (:instance match-arm-list-candidates-of-type
                   (some-arms arms)
                   (pointer (mv-nth 1 (place-pointer place st declarations))))
        (:instance exhaustive-match-has-unguarded-candidate
                   (pointer (mv-nth 1 (place-pointer place st declarations)))
                   (env declarations)))
  :enable match-candidates
  :disable (place-pointer-of-type exhaustive-match-has-unguarded-candidate))

; The parameters of a function.

(defrulel typing-env-items-of-env-add-locals
  (and (equal (typing-env->sigs (env-add-locals locals env))
              (typing-env->sigs env))
       (equal (typing-env->structs (env-add-locals locals env))
              (typing-env->structs env))
       (equal (typing-env->enums (env-add-locals locals env))
              (typing-env->enums env)))
  :induct (len locals)
  :enable (env-add-locals (:induction len)))

; After the allocation of an argument.
(defrulel alloc-types-extend-p-of-irrefutable-pattern-alloc-types-of-add
  (alloc-types-extend-p (irrefutable-pattern-alloc-types
                         pattern
                         type
                         pointer
                         st
                         (alloc-types-add new-type alloc-types)
                         declarations)
                        alloc-types)
  :use (:instance alloc-types-extend-p-transitive
                  (types3 (irrefutable-pattern-alloc-types
                           pattern
                           type
                           pointer
                           st
                           (alloc-types-add new-type alloc-types)
                           declarations))
                  (types2 (alloc-types-add new-type alloc-types))
                  (types1 alloc-types)))

; One parameter: an allocation for the argument, and then the pattern.

(defruledl argument-pattern-bind-of-type
  (b* (((mv allocation arg-st) (eval-state-allocate val arg-scope st))
       (pointer (pointer allocation nil))
       ((mv stop? new-map new-st) (irrefutable-pattern-bind pattern
                                                            pointer
                                                            scope
                                                            map
                                                            arg-st
                                                            declarations))
       (new-alloc-types (irrefutable-pattern-alloc-types
                         pattern
                         type
                         pointer
                         arg-st
                         (alloc-types-add type alloc-types)
                         declarations))
       (locals (pattern-no-top-alt-binding-types pattern type env))
       (sigs (typing-env->sigs declarations)))
    (implies (and (equal sigs (typing-env->sigs env))
                  (signatures-fields-valid-p sigs)
                  (pattern-no-top-alt-typing-p pattern type env)
                  (pattern-irrefutable-p pattern type t declarations)
                  (val-of-type-p val type alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map outer-locals alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 new-map
                                 (append locals outer-locals)
                                 new-alloc-types
                                 sigs))))))
  :use (:instance irrefutable-pattern-bind-of-type
                  (pointer (pointer (len alloc-types) nil))
                  (st (mv-nth 1 (eval-state-allocate val arg-scope st)))
                  (alloc-types (alloc-types-add type alloc-types))
                  (valid t)))

(defrule alloc-types-extend-p-of-parameters-alloc-types
  (alloc-types-extend-p (parameters-alloc-types params
                                                types
                                                vals
                                                scope
                                                map
                                                st
                                                alloc-types
                                                declarations)
                        alloc-types)
  :induct (parameters-alloc-types params
                                  types
                                  vals
                                  scope
                                  map
                                  st
                                  alloc-types
                                  declarations)
  :enable parameters-alloc-types)

(local
 (defun parameters-allocate-induction
   (params types vals scope map st alloc-types declarations env)
   (declare (xargs :measure (len params) :verify-guards nil))
   (b* (((when (endp params))
         (list types vals scope map st alloc-types declarations env))
        (pattern (rust$::function-param-pattern->pattern (car params)))
        (type (car types))
        ((mv allocation st)
         (eval-state-allocate (car vals) (lnfix scope) (eval-state-fix st)))
        (pointer (pointer allocation nil))
        (alloc-types
         (irrefutable-pattern-alloc-types pattern
                                          type
                                          pointer
                                          st
                                          (alloc-types-add type alloc-types)
                                          declarations))
        ((mv & map st) (irrefutable-pattern-bind pattern
                                                 pointer
                                                 scope
                                                 map
                                                 st
                                                 declarations)))
     (parameters-allocate-induction
      (cdr params)
      (cdr types)
      (cdr vals)
      scope
      map
      st
      alloc-types
      declarations
      (env-add-locals (pattern-no-top-alt-binding-types pattern type env)
                      env)))))

(defrule parameters-allocate-of-types
  :short "The locals of the parameters of a function have their types,
          if the arguments have the types of the parameters,
          unless matching their patterns is undefined behavior."
  (b* (((mv stop? new-map new-st)
        (parameters-allocate params vals scope map st declarations))
       (new-alloc-types (parameters-alloc-types params
                                                types
                                                vals
                                                scope
                                                map
                                                st
                                                alloc-types
                                                declarations))
       ((mv okp new-env) (function-param-list-env params env))
       (sigs (typing-env->sigs declarations)))
    (implies (and (equal sigs (typing-env->sigs env))
                  (equal (typing-env->structs declarations)
                         (typing-env->structs env))
                  (equal (typing-env->enums declarations)
                         (typing-env->enums env))
                  (signatures-fields-valid-p sigs)
                  (equal types
                         (function-param-list-types params
                                                    (typing-env->structs env)
                                                    (typing-env->enums env)))
                  (not (fty::reserrp types))
                  okp
                  (function-param-list-patterns-p params declarations)
                  (val-list-of-types-p vals types alloc-types sigs)
                  (eval-state-of-types-p st alloc-types sigs)
                  (local-map-of-types-p map
                                        (typing-env->locals env)
                                        alloc-types
                                        sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (and (eval-state-of-types-p new-st
                                                       new-alloc-types
                                                       sigs)
                                (local-map-of-types-p
                                 new-map
                                 (typing-env->locals new-env)
                                 new-alloc-types
                                 sigs))))))
  :induct (parameters-allocate-induction params
                                         types
                                         vals
                                         scope
                                         map
                                         st
                                         alloc-types
                                         declarations
                                         env)
  :expand ((parameters-allocate params vals scope map st declarations)
           (parameters-alloc-types params
                                   types
                                   vals
                                   scope
                                   map
                                   st
                                   alloc-types
                                   declarations)
           (function-param-list-env params env)
           (:free (structs enums)
                  (function-param-list-types params structs enums))
           (function-param-list-patterns-p params declarations)
           (:free (types sigs)
                  (val-list-of-types-p vals types alloc-types sigs)))
  :hints ('(:use (:instance argument-pattern-bind-of-type
                            (pattern (rust$::function-param-pattern->pattern
                                      (car params)))
                            (type (car types))
                            (val (car vals))
                            (arg-scope (nfix scope))
                            (outer-locals (typing-env->locals env))))))
