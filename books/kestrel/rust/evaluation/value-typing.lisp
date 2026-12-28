; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "evaluation")
(include-book "../types/pattern-checker-correctness")

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/member-equal" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/lists-light/subsetp-equal" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/omaps/delete" :dir :system))

(acl2::controlled-configuration)

; An option that is not nil is a value of its type.
(local (in-theory (enable typep-when-type-optionp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ value-typing
  :parents (dynamic-semantics)
  :short "The types of the values, the pointers, and the memory of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The dynamic semantics needs no types.
     They are for proving that a run of a well-typed crate
     does not get stuck: its values, and what is in its memory,
     have the types that the static semantics says.
     The operations of the dynamic semantics keep these types,
     and are not stuck on operands of the right types.")
   (xdoc::p
    "A pointer has no type by itself.
     So we keep the types of all the allocations that were ever made
     (see @(tsee memory-of-types-p)):
     a pointer points to a place of a type
     if its path leads there in the type of its allocation.
     The type of an allocation stays when the allocation is freed,
     and when its value is overwritten.
     So a value keeps its type whatever happens to the memory,
     also when a reference in it is dangling:
     what is then undefined behavior is to read through it.")
   (xdoc::p
    "The types are those up to the mutability of references
     (see @(tsee type-erase-mut)):
     a value of type @('&mut u8') is also one of type @('&u8')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

(defines type-erase-mut
  :short "Types without the mutability of their references:
          all of them are made shared."
  :long
  (xdoc::topstring
   (xdoc::p
    "A coercion from @('&mut T') to @('&T') does not change the value,
     and an adjusted crate does not write it (see @(see adjustments)).
     So we compare the types of places without the mutability."))
  :flag-local nil

  (define type-erase-mut ((type typep))
    :returns (new-type typep)
    :measure (type-count type)
    (type-case type
               :tuple (type-tuple (type-list-erase-mut type.elements))
               :array (change-type-array type :type (type-erase-mut type.type))
               :reference (make-type-reference :mut nil
                                               :type (type-erase-mut
                                                      type.type))
               :otherwise (type-fix type)))

  (define type-list-erase-mut ((types type-listp))
    :returns (new-types type-listp)
    :measure (type-list-count types)
    (if (endp types)
        nil
      (cons (type-erase-mut (car types))
            (type-list-erase-mut (cdr types)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual type-erase-mut))

(define type-list-nth ((index natp) (types type-listp))
  :returns (type? type-optionp)
  :short "The type at an index of a list, if there is one."
  (cond ((endp types) nil)
        ((zp index) (type-fix (car types)))
        (t (type-list-nth (1- index) (cdr types))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define type-with-values-p ((type typep) (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a type has values, at a place known to hold a valid one
          (see @(tsee value-of-type-p))."
  :long
  (xdoc::topstring
   (xdoc::p
    "The types without values are @('!'), an enumeration without variants,
     and those that need a value of one of these."))
  (type-inhabited-p type t (crate-inhabited-adts sigs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paths.

(define type-step ((type typep) (step pointer-stepp) (sigs signaturesp))
  :returns (type? type-optionp)
  :short "The type of the part to which a step of a path leads
          from a value of a type, if the values of the type have it."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee val-step) on types.
     The type of an array has its length, so the index is checked.
     The variant of a value of an enumeration is not in its type:
     a step into a variant has a type if the enumeration has the variant."))
  (pointer-step-case
   step
   :element (type-case type
                       :array (and (< step.index type.length)
                                   type.type)
                       :otherwise nil)
   :elements (type-case type
                        :array (and (<= (+ step.start step.length) type.length)
                                    (change-type-array type
                                                       :length step.length))
                        :otherwise nil)
   :field (type-case type
                     :tuple (type-list-nth step.index type.elements)
                     :struct (b* (((mv & types)
                                   (struct-field-types type.name sigs)))
                               (type-list-nth step.index types))
                     :otherwise nil)
   :variant-field (type-case type
                             :enum (b* (((mv & types)
                                         (variant-field-types type.name
                                                              step.variant
                                                              sigs)))
                                     (type-list-nth step.index types))
                             :otherwise nil)))

(define type-at-path ((type typep)
                      (path pointer-step-listp)
                      (sigs signaturesp))
  :returns (type? type-optionp)
  :short "The type of the part at a path of a value of a type,
          if the values of the type have it."
  (b* (((when (endp path)) (type-fix type))
       (outer? (type-at-path type (cdr path) sigs))
       ((unless outer?) nil))
    (type-step outer? (car path) sigs))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Pointers and values.

(define pointer-target-type ((pointer pointerp)
                             (alloc-types type-listp)
                             (sigs signaturesp))
  :returns (type? type-optionp)
  :short "The type of the place that a pointer points to,
          given the types of the allocations."
  (b* (((pointer pointer) pointer)
       (type? (type-list-nth pointer.allocation alloc-types))
       ((unless type?) nil))
    (type-at-path type? pointer.path sigs)))

(define pointer-of-type-p ((pointer pointerp)
                           (type typep)
                           (alloc-types type-listp)
                           (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a pointer points to a place of a type,
          given the types of the allocations."
  :long
  (xdoc::topstring
   (xdoc::p
    "The place may be gone, if the allocation has been freed,
     or if it was in a variant of an enumeration
     that is no longer the variant of the value there.")
   (xdoc::p
    "The type has values, since the place held one
     when the pointer was made.
     So no pointer points to a place of type @('!'),
     or of an enumeration without variants.
     This matters where @('r') has type @('&Void')
     and @('Void') has no variants:
     rustc accepts @('match *r {}'),
     which would be stuck if there were such a pointer."))
  (b* ((type? (pointer-target-type pointer alloc-types sigs))
       ((unless type?) nil))
    (and (equal (type-erase-mut type?)
                (type-erase-mut type))
         (type-with-values-p type sigs))))

(defines val-of-type
  :short "The values of the types, given the types of the allocations."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is like @(tsee value-of-type-p), on the values of a run:
     these have the names of the structs and the enumerations,
     and pointers instead of references to values.
     The type @('!') has no values."))
  :flag-local nil

  (define val-of-type-p ((val valp)
                         (type typep)
                         (alloc-types type-listp)
                         (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (val-count val)
    :short "Check if a value has a type."
    (val-case
     val
     :int (type-case type
                     :integer (equal val.type type.type)
                     :otherwise nil)
     :bool (type-case type :bool)
     :char (type-case type :char)
     :tuple (type-case type
                       :tuple (val-list-of-types-p val.elements
                                                   type.elements
                                                   alloc-types
                                                   sigs)
                       :otherwise nil)
     :array (type-case type
                       :array (and (equal (len val.elements) type.length)
                                   (val-list-of-type-p val.elements
                                                       type.type
                                                       alloc-types
                                                       sigs))
                       :otherwise nil)
     :struct (type-case
              type
              :struct (b* (((mv found types)
                            (struct-field-types type.name sigs)))
                        (and found
                             (equal val.name type.name)
                             (val-list-of-types-p val.fields
                                                  types
                                                  alloc-types
                                                  sigs)))
              :otherwise nil)
     :variant (type-case
               type
               :enum (b* (((mv found types)
                           (variant-field-types type.name val.name sigs)))
                       (and found
                            (equal val.enum type.name)
                            (val-list-of-types-p val.fields
                                                 types
                                                 alloc-types
                                                 sigs)))
               :otherwise nil)
     :pointer (type-case type
                         :reference (pointer-of-type-p val.pointer
                                                       type.type
                                                       alloc-types
                                                       sigs)
                         :otherwise nil)))

  (define val-list-of-types-p ((vals val-listp)
                               (types type-listp)
                               (alloc-types type-listp)
                               (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (val-list-count vals)
    :short "Check if some values have some types, one each."
    (if (endp vals)
        (endp types)
      (and (consp types)
           (val-of-type-p (car vals) (car types) alloc-types sigs)
           (val-list-of-types-p (cdr vals) (cdr types) alloc-types sigs))))

  (define val-list-of-type-p ((vals val-listp)
                              (type typep)
                              (alloc-types type-listp)
                              (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (val-list-count vals)
    :short "Check if some values all have a type."
    (or (endp vals)
        (and (val-of-type-p (car vals) type alloc-types sigs)
             (val-list-of-type-p (cdr vals) type alloc-types sigs))))

  ///

  (fty::deffixequiv-mutual val-of-type))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Memory.

(define alloc-types-add ((type typep) (alloc-types type-listp))
  :returns (new-alloc-types type-listp)
  :short "The types of the allocations after a new one with a type."
  (append (type-list-fix alloc-types) (list (type-fix type))))

(define alloc-types-extend-p ((new type-listp) (old type-listp))
  :returns (yes/no booleanp)
  :short "Check if some types of allocations are others,
          with those of newer allocations after them."
  (or (endp old)
      (and (consp new)
           (equal (type-fix (car new)) (type-fix (car old)))
           (alloc-types-extend-p (cdr new) (cdr old))))
  :hooks ((:fix :hints (("Goal" :induct t)))))

(define memory-of-types-p ((mem memoryp)
                           (alloc-types type-listp)
                           (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the allocations of a memory have some types."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is a type for each allocation that was ever made,
     in the order of their numbers.
     Each of these types has values,
     since each allocation is made with one,
     and an allocation that has not been freed holds a value of its type."))
  (and (equal (len alloc-types) (memory->next mem))
       (allocations-of-types-p (memory->next mem) mem alloc-types sigs))
  :prepwork
  ((define allocations-of-types-p ((count natp)
                                   (mem memoryp)
                                   (alloc-types type-listp)
                                   (sigs signaturesp))
     :returns (yes/no booleanp)
     :short "Check the first allocations of a memory, as many as a number."
     (b* (((when (zp count)) t)
          (allocation (1- count))
          (type? (type-list-nth allocation alloc-types))
          ((unless type?) nil)
          ((mv stop? val) (memory-allocation allocation mem)))
       (and (type-with-values-p type? sigs)
            (or (and stop? t)
                (val-of-type-p val type? alloc-types sigs))
            (allocations-of-types-p allocation mem alloc-types sigs)))
     :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Stops.

(define stop-ends-run-p ((stop stopp))
  :returns (yes/no booleanp)
  :short "Check if a stop is one that ends a run of a Rust program:
          a panic or undefined behavior."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the ways in which the operations on values and on memory stop
     when their operands have the right types."))
  (or (stop-case stop :panic)
      (stop-case stop :undefined)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places and states.

(define place-target-type ((place deferred-placep)
                           (alloc-types type-listp)
                           (declarations typing-envp))
  :returns (type? type-optionp)
  :short "The type of a place, whose dereferences are not done yet,
          given the types of the allocations."
  (place-steps-target-type (deferred-place->steps place)
                           (deferred-place->allocation place)
                           alloc-types
                           declarations)
  :prepwork
  ((define place-steps-target-type ((steps place-step-listp)
                                    (allocation natp)
                                    (alloc-types type-listp)
                                    (declarations typing-envp))
     :returns (type? type-optionp)
     :short "The type of the place to which some steps lead
             from an allocation."
     :long
     (xdoc::topstring
      (xdoc::p
       "A step into a variant of an enumeration has no type:
        only a pattern goes there, not an expression."))
     (b* (((when (endp steps)) (type-list-nth allocation alloc-types))
          (outer? (place-steps-target-type (cdr steps)
                                           allocation
                                           alloc-types
                                           declarations))
          ((unless outer?) nil)
          (step (car steps)))
       (place-step-case
        step
        :part (and (not (pointer-step-case step.step :variant-field))
                   (type-step outer?
                              step.step
                              (typing-env->sigs declarations)))
        :named-field (type-case
                      outer?
                      :struct (b* (((mv found fields)
                                    (env-struct outer?.name declarations)))
                                (and found
                                     (fields-named-type step.name fields)))
                      :otherwise nil)
        :dereference (type-case outer?
                                :reference outer?.type
                                :otherwise nil)))
     :verify-guards :after-returns)))

(define place-of-type-p ((place deferred-placep)
                         (type typep)
                         (alloc-types type-listp)
                         (declarations typing-envp))
  :returns (yes/no booleanp)
  :short "Check if a place has a type, given the types of the allocations."
  (b* ((type? (place-target-type place alloc-types declarations))
       ((unless type?) nil))
    (equal (type-erase-mut type?)
           (type-erase-mut type))))

(define eval-state-of-types-p ((st eval-statep)
                               (alloc-types type-listp)
                               (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the allocations of a state have some types."
  :long
  (xdoc::topstring
   (xdoc::p
    "The scopes need no condition:
     freeing an allocation that is not live does nothing."))
  (memory-of-types-p (eval-state->memory st) alloc-types sigs))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The mutability of references does not matter.

(defthm-type-erase-mut-flag
  (defthm type-erase-mut-of-type-erase-mut
    (equal (type-erase-mut (type-erase-mut type))
           (type-erase-mut type))
    :flag type-erase-mut)
  (defthm type-list-erase-mut-of-type-list-erase-mut
    (equal (type-list-erase-mut (type-list-erase-mut types))
           (type-list-erase-mut types))
    :flag type-list-erase-mut)
  :hints (("Goal" :in-theory (enable type-erase-mut type-list-erase-mut))))

(defrule type-kind-of-type-erase-mut
  (equal (type-kind (type-erase-mut type))
         (type-kind type))
  :expand (type-erase-mut type))

(defrulel type-parts-of-type-erase-mut
  (and (implies (equal (type-kind type) :integer)
                (equal (type-integer->type (type-erase-mut type))
                       (type-integer->type type)))
       (implies (equal (type-kind type) :tuple)
                (equal (type-tuple->elements (type-erase-mut type))
                       (type-list-erase-mut (type-tuple->elements type))))
       (implies (equal (type-kind type) :array)
                (and (equal (type-array->type (type-erase-mut type))
                            (type-erase-mut (type-array->type type)))
                     (equal (type-array->length (type-erase-mut type))
                            (type-array->length type))))
       (implies (equal (type-kind type) :reference)
                (equal (type-reference->type (type-erase-mut type))
                       (type-erase-mut (type-reference->type type))))
       (implies (equal (type-kind type) :struct)
                (equal (type-struct->name (type-erase-mut type))
                       (type-struct->name type)))
       (implies (equal (type-kind type) :enum)
                (equal (type-enum->name (type-erase-mut type))
                       (type-enum->name type))))
  :expand (type-erase-mut type))

(defrulel type-without-constructors-p-of-type-erase-mut
  (equal (type-without-constructors-p (type-erase-mut type) sigs)
         (type-without-constructors-p type sigs))
  :enable type-without-constructors-p)

(local
 (defthm-value-of-type-flag
   (defthm value-of-type-p-of-type-erase-mut
     (equal (value-of-type-p v (type-erase-mut type) valid sigs)
            (value-of-type-p v type valid sigs))
     :flag value-of-type-p)
   (defthm value-list-of-types-p-of-type-list-erase-mut
     (equal (value-list-of-types-p vs (type-list-erase-mut types) valid sigs)
            (value-list-of-types-p vs types valid sigs))
     :flag value-list-of-types-p)
   (defthm value-list-of-type-p-of-type-erase-mut
     (equal (value-list-of-type-p vs (type-erase-mut type) valid sigs)
            (value-list-of-type-p vs type valid sigs))
     :flag value-list-of-type-p)
   :hints (("Goal"
            :in-theory (enable value-of-type-p
                               value-list-of-types-p
                               value-list-of-type-p)
            :expand (type-list-erase-mut types)))))

(defruled type-with-values-p-is-type-has-value-p
  (equal (type-with-values-p type sigs)
         (type-has-value-p type t sigs))
  :use (:instance type-inhabited-p-when-inhabited-adts-correct
                  (valid t)
                  (inh (crate-inhabited-adts sigs)))
  :enable type-with-values-p)

(defrulel type-has-value-p-of-type-erase-mut
  (equal (type-has-value-p (type-erase-mut type) valid sigs)
         (type-has-value-p type valid sigs))
  :use ((:instance type-has-value-p-suff
         (v (type-has-value-p-witness type valid sigs))
         (type (type-erase-mut type)))
        (:instance type-has-value-p-suff
         (v (type-has-value-p-witness (type-erase-mut type) valid sigs))))
  :enable type-has-value-p)

(defrule type-with-values-p-of-type-erase-mut
  (equal (type-with-values-p (type-erase-mut type) sigs)
         (type-with-values-p type sigs))
  :enable type-with-values-p-is-type-has-value-p)

(defrule pointer-of-type-p-of-type-erase-mut
  (equal (pointer-of-type-p pointer (type-erase-mut type) alloc-types sigs)
         (pointer-of-type-p pointer type alloc-types sigs))
  :enable pointer-of-type-p)

(defthm-val-of-type-flag
  (defthm val-of-type-p-of-type-erase-mut
    (equal (val-of-type-p val (type-erase-mut type) alloc-types sigs)
           (val-of-type-p val type alloc-types sigs))
    :flag val-of-type-p)
  (defthm val-list-of-types-p-of-type-list-erase-mut
    (equal (val-list-of-types-p vals
                                (type-list-erase-mut types)
                                alloc-types
                                sigs)
           (val-list-of-types-p vals types alloc-types sigs))
    :flag val-list-of-types-p)
  (defthm val-list-of-type-p-of-type-erase-mut
    (equal (val-list-of-type-p vals (type-erase-mut type) alloc-types sigs)
           (val-list-of-type-p vals type alloc-types sigs))
    :flag val-list-of-type-p)
  :hints (("Goal"
           :in-theory (enable val-of-type-p
                              val-list-of-types-p
                              val-list-of-type-p)
           :expand (type-list-erase-mut types))))

(defrule val-of-type-p-when-same-type-erase-mut
  :short "A value of a type also has the types
          that differ from it in the mutability of references."
  (implies (and (val-of-type-p val type1 alloc-types sigs)
                (equal (type-erase-mut type1)
                       (type-erase-mut type2)))
           (val-of-type-p val type2 alloc-types sigs))
  :rule-classes nil
  :use ((:instance val-of-type-p-of-type-erase-mut (type type1))
        (:instance val-of-type-p-of-type-erase-mut (type type2)))
  :disable val-of-type-p-of-type-erase-mut)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The type of a value has values.

; A value of a type at a place known to be valid
; is also one at another place.

(local
 (defthm-value-of-type-flag
   (defthm value-of-type-p-at-other-place
     (implies (value-of-type-p v type valid sigs)
              (value-of-type-p v type nil sigs))
     :flag value-of-type-p)
   (defthm value-list-of-types-p-at-other-place
     (implies (value-list-of-types-p vs types valid sigs)
              (value-list-of-types-p vs types nil sigs))
     :flag value-list-of-types-p)
   (defthm value-list-of-type-p-at-other-place
     (implies (value-list-of-type-p vs type valid sigs)
              (value-list-of-type-p vs type nil sigs))
     :flag value-list-of-type-p)
   :hints (("Goal" :in-theory (enable value-of-type-p
                                      value-list-of-types-p
                                      value-list-of-type-p)))))

; A match value of the type of a value,
; with some value of the type that a pointer in it points to.

(local
 (defines val-match-value
   (define val-match-value ((val valp) (type typep) (sigs signaturesp))
     :returns (v match-valuep)
     :measure (val-count val)
     (val-case
      val
      :int (match-value-integer val.value)
      :bool (match-value-bool val.value)
      :char (match-value-integer val.code)
      :tuple (match-value-tuple
              (val-list-match-values val.elements
                                     (type-tuple-elements type)
                                     sigs))
      :array (match-value-tuple
              (val-list-match-values-of-type val.elements
                                             (type-array-element type)
                                             sigs))
      :struct (match-value-tuple
               (val-list-match-values val.fields
                                      (b* (((mv & types)
                                            (struct-field-types val.name
                                                                sigs)))
                                        types)
                                      sigs))
      :variant (make-match-value-variant
                :name val.name
                :fields (val-list-match-values val.fields
                                               (variant-types val.enum
                                                              val.name
                                                              sigs)
                                               sigs))
      :pointer (match-value-reference
                (type-has-value-p-witness (type-referent type) t sigs))))
   (define val-list-match-values ((vals val-listp)
                                  (types type-listp)
                                  (sigs signaturesp))
     :returns (vs match-value-listp)
     :measure (val-list-count vals)
     (if (or (endp vals) (endp types))
         nil
       (cons (val-match-value (car vals) (car types) sigs)
             (val-list-match-values (cdr vals) (cdr types) sigs))))
   (define val-list-match-values-of-type ((vals val-listp)
                                          (type typep)
                                          (sigs signaturesp))
     :returns (vs match-value-listp)
     :measure (val-list-count vals)
     (if (endp vals)
         nil
       (cons (val-match-value (car vals) type sigs)
             (val-list-match-values-of-type (cdr vals) type sigs))))
   :verify-guards nil))

(defrulel integer-type-value-p-when-integer-in-range-p
  (implies (integer-in-range-p n type)
           (integer-type-value-p n type))
  :enable (integer-in-range-p
           integer-type-value-p
           integer-type-min
           integer-type-signedp))

(defrulel value-of-type-p-of-witness-when-type-with-values-p
  (implies (type-with-values-p type sigs)
           (value-of-type-p (type-has-value-p-witness type t sigs)
                            type
                            valid
                            sigs))
  :cases (valid)
  :enable (type-with-values-p-is-type-has-value-p
           type-has-value-p))

(defrulel value-of-type-p-of-match-value-reference
  (equal (value-of-type-p (match-value-reference v) type valid sigs)
         (and (equal (type-kind type) :reference)
              (value-of-type-p v (type-reference->type type) nil sigs)))
  :expand (value-of-type-p (match-value-reference v) type valid sigs))

(defrulel len-of-val-list-match-values-of-type
  (equal (len (val-list-match-values-of-type vals type sigs))
         (len vals))
  :induct (len vals)
  :enable ((:induction len))
  :expand (val-list-match-values-of-type vals type sigs))

(local
 (defthm-val-of-type-flag
   (defthm value-of-type-p-of-val-match-value
     (implies (val-of-type-p val type alloc-types sigs)
              (value-of-type-p (val-match-value val type sigs) type t sigs))
     :flag val-of-type-p)
   (defthm value-list-of-types-p-of-val-list-match-values
     (implies (val-list-of-types-p vals types alloc-types sigs)
              (value-list-of-types-p (val-list-match-values vals types sigs)
                                     types
                                     t
                                     sigs))
     :flag val-list-of-types-p)
   (defthm value-list-of-type-p-of-val-list-match-values-of-type
     (implies (val-list-of-type-p vals type alloc-types sigs)
              (value-list-of-type-p (val-list-match-values-of-type vals
                                                                   type
                                                                   sigs)
                                    type
                                    t
                                    sigs))
     :flag val-list-of-type-p)
   :hints (("Goal"
            :in-theory (enable val-of-type-p
                               val-list-of-types-p
                               val-list-of-type-p
                               val-match-value
                               val-list-match-values
                               val-list-match-values-of-type
                               value-of-type-p
                               value-list-of-types-p
                               value-list-of-type-p
                               pointer-of-type-p
                               type-tuple-elements
                               type-array-element
                               type-referent
                               variant-types)))))

(defrule type-with-values-p-when-val-of-type-p
  :short "The type of a value has values."
  (implies (val-of-type-p val type alloc-types sigs)
           (type-with-values-p type sigs))
  :use (:instance type-has-value-p-suff
                  (v (val-match-value val type sigs))
                  (valid t))
  :enable type-with-values-p-is-type-has-value-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types of the parts of a value.

(defrulel type-list-nth-of-type-list-erase-mut
  (equal (type-list-nth index (type-list-erase-mut types))
         (and (type-list-nth index types)
              (type-erase-mut (type-list-nth index types))))
  :induct (type-list-nth index types)
  :enable type-list-nth
  :expand (type-list-erase-mut types))

(defruledl type-step-of-type-erase-mut
  (and (iff (type-step (type-erase-mut type) step sigs)
            (type-step type step sigs))
       (equal (type-erase-mut (type-step (type-erase-mut type) step sigs))
              (type-erase-mut (type-step type step sigs))))
  :enable type-step
  :expand ((:free (type length)
                  (type-erase-mut (type-array type length)))))

(defrule type-step-when-same-type-erase-mut
  :short "The mutability of references does not matter for a step."
  (implies (equal (type-erase-mut type1)
                  (type-erase-mut type2))
           (and (iff (type-step type1 step sigs)
                     (type-step type2 step sigs))
                (equal (type-erase-mut (type-step type1 step sigs))
                       (type-erase-mut (type-step type2 step sigs)))))
  :rule-classes nil
  :use ((:instance type-step-of-type-erase-mut (type type1))
        (:instance type-step-of-type-erase-mut (type type2))))

; For the parts of a value: its witness is a value of each part.

(defruledl type-with-values-p-of-type-list-nth
  (implies (and (value-list-of-types-p vs types t sigs)
                (match-value-listp vs)
                (type-list-nth index types))
           (type-with-values-p (type-list-nth index types) sigs))
  :use (lemma
        (:instance type-has-value-p-suff
                   (v (match-value-fix (nth (nfix index) vs)))
                   (type (type-list-nth index types))
                   (valid t)))
  :enable type-with-values-p-is-type-has-value-p
  :prep-lemmas
  ((defruled lemma
     (implies (and (value-list-of-types-p vs types t sigs)
                   (type-list-nth index types))
              (value-of-type-p (nth (nfix index) vs)
                               (type-list-nth index types)
                               t
                               sigs))
     :induct (list (type-list-nth index types)
                   (nth index vs))
     :enable (type-list-nth nth nfix)
     :expand (value-list-of-types-p vs types t sigs))))

(defrulel type-with-values-p-of-tuple-element
  (implies (and (type-with-values-p type sigs)
                (equal (type-kind type) :tuple)
                (type-list-nth index (type-tuple->elements type)))
           (type-with-values-p (type-list-nth index (type-tuple->elements type))
                               sigs))
  :use (:instance type-with-values-p-of-type-list-nth
                  (vs (match-value-tuple->elements
                       (type-has-value-p-witness type t sigs)))
                  (types (type-tuple->elements type)))
  :expand (value-of-type-p (type-has-value-p-witness type t sigs)
                           type
                           t
                           sigs)
  :enable (type-with-values-p-is-type-has-value-p
           type-has-value-p))

(defrulel type-with-values-p-of-struct-field
  (b* (((mv & types) (struct-field-types (type-struct->name type) sigs)))
    (implies (and (type-with-values-p type sigs)
                  (equal (type-kind type) :struct)
                  (type-list-nth index types))
             (type-with-values-p (type-list-nth index types) sigs)))
  :use (:instance type-with-values-p-of-type-list-nth
                  (vs (match-value-tuple->elements
                       (type-has-value-p-witness type t sigs)))
                  (types (mv-nth 1 (struct-field-types (type-struct->name type)
                                                       sigs))))
  :expand (value-of-type-p (type-has-value-p-witness type t sigs)
                           type
                           t
                           sigs)
  :enable (type-with-values-p-is-type-has-value-p
           type-has-value-p))

(defrulel type-with-values-p-of-type-array
  (implies (equal (type-kind type) :array)
           (equal (type-with-values-p type sigs)
                  (or (equal (type-array->length type) 0)
                      (type-with-values-p (type-array->type type) sigs))))
  :expand (type-inhabited-p type t (crate-inhabited-adts sigs))
  :enable (type-with-values-p zp))

(defrule type-with-values-p-of-type-step
  :short "If a type has values, then so has the type of a part of its values,
          other than one in a variant of an enumeration."
  (implies (and (type-with-values-p type sigs)
                (type-step type step sigs)
                (not (equal (pointer-step-kind step) :variant-field)))
           (type-with-values-p (type-step type step sigs) sigs))
  :enable type-step)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of values.

(defruled len-when-val-list-of-types-p
  (implies (val-list-of-types-p vals types alloc-types sigs)
           (equal (len vals) (len types)))
  :induct (pairlis$ vals types)
  :enable (val-list-of-types-p pairlis$))

(defrulel val-list-nth-under-iff
  (iff (val-list-nth index vals)
       (< (nfix index) (len vals)))
  :induct (val-list-nth index vals)
  :enable (val-list-nth nfix))

(defrule type-list-nth-under-iff
  (iff (type-list-nth index types)
       (< (nfix index) (len types)))
  :induct (type-list-nth index types)
  :enable (type-list-nth nfix))

(defrulel val-list-nth-of-types
  (implies (and (val-list-of-types-p vals types alloc-types sigs)
                (< (nfix index) (len types)))
           (val-of-type-p (val-list-nth index vals)
                          (type-list-nth index types)
                          alloc-types
                          sigs))
  :induct (list (val-list-nth index vals)
                (type-list-nth index types))
  :enable (val-list-nth type-list-nth val-list-of-types-p nfix))

(defrulel val-list-nth-of-type
  (implies (and (val-list-of-type-p vals type alloc-types sigs)
                (< (nfix index) (len vals)))
           (val-of-type-p (val-list-nth index vals) type alloc-types sigs))
  :induct (val-list-nth index vals)
  :enable (val-list-nth nfix val-list-of-type-p))

(defrulel val-list-range-of-type
  (implies (val-list-of-type-p vals type alloc-types sigs)
           (val-list-of-type-p (val-list-range start length vals)
                               type
                               alloc-types
                               sigs))
  :induct (val-list-range start length vals)
  :enable (val-list-range val-list-of-type-p))

(defrulel len-of-val-list-range
  (implies (<= (+ (nfix start) (nfix length)) (len vals))
           (equal (len (val-list-range start length vals))
                  (nfix length)))
  :induct (val-list-range start length vals)
  :enable (val-list-range nfix fix))

(defrulel val-list-update-of-types
  (implies (and (val-list-of-types-p vals types alloc-types sigs)
                (type-list-nth index types)
                (val-of-type-p val
                               (type-list-nth index types)
                               alloc-types
                               sigs))
           (val-list-of-types-p (val-list-update index val vals)
                                types
                                alloc-types
                                sigs))
  :induct (list (val-list-update index val vals)
                (type-list-nth index types))
  :enable (val-list-update type-list-nth val-list-of-types-p))

(defrulel val-list-update-of-type
  (implies (and (val-list-of-type-p vals type alloc-types sigs)
                (val-of-type-p val type alloc-types sigs))
           (val-list-of-type-p (val-list-update index val vals)
                               type
                               alloc-types
                               sigs))
  :induct (val-list-update index val vals)
  :enable (val-list-update val-list-of-type-p))

(defrulel val-list-update-range-of-type
  (implies (and (val-list-of-type-p vals type alloc-types sigs)
                (val-list-of-type-p range type alloc-types sigs))
           (val-list-of-type-p (val-list-update-range start range vals)
                               type
                               alloc-types
                               sigs))
  :induct (val-list-update-range start range vals)
  :enable (val-list-update-range val-list-of-type-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The parts of a value.

(defrule val-step-of-type
  :short "A part of a value of a type has the type of the part,
          unless it is in a variant that is not the active one,
          which is undefined behavior."
  (b* (((mv stop? part) (val-step val step))
       (type? (type-step type step sigs)))
    (implies (and (val-of-type-p val type alloc-types sigs)
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p part type? alloc-types sigs)))))
  :expand ((val-of-type-p val type alloc-types sigs)
           (:free (elements type)
                  (val-of-type-p (val-array elements) type alloc-types sigs)))
  :enable (val-step
           val-step-fields
           type-step
           stop-ends-run-p
           len-when-val-list-of-types-p))

(defrule val-step-update-of-type
  :short "Replacing a part of a value of a type by a value of its type
          gives a value of the type,
          unless the part is in a variant that is not the active one."
  (b* (((mv stop? new-val) (val-step-update val step part))
       (type? (type-step type step sigs)))
    (implies (and (val-of-type-p val type alloc-types sigs)
                  type?
                  (val-of-type-p part type? alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p new-val type alloc-types sigs)))))
  :use val-step-of-type
  :expand ((:free (val) (val-of-type-p val type alloc-types sigs))
           (:free (type length)
                  (val-of-type-p part
                                 (type-array type length)
                                 alloc-types
                                 sigs)))
  :enable (val-step-update
           val-step
           val-step-fields
           val-with-fields
           type-step
           len-when-val-list-of-types-p)
  :disable val-step-of-type)

(defrule val-at-path-of-type
  :short "The part at a path of a value of a type has the type of the part,
          unless the path is through a variant that is not the active one."
  (b* (((mv stop? part) (val-at-path val path))
       (type? (type-at-path type path sigs)))
    (implies (and (val-of-type-p val type alloc-types sigs)
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p part type? alloc-types sigs)))))
  :induct (val-at-path val path)
  :enable (val-at-path type-at-path))

(defrule val-update-at-path-of-type
  :short "Replacing the part at a path of a value of a type
          by a value of its type gives a value of the type,
          unless the path is through a variant that is not the active one."
  (b* (((mv stop? new-val) (val-update-at-path val path part))
       (type? (type-at-path type path sigs)))
    (implies (and (val-of-type-p val type alloc-types sigs)
                  type?
                  (val-of-type-p part type? alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p new-val type alloc-types sigs)))))
  :induct (val-update-at-path val path part)
  :enable (val-update-at-path type-at-path)
  :prep-lemmas
  ((defrule stop-of-val-step-update-of-val-at-path
     (b* (((mv outer-stop? outer) (val-at-path val path))
          (outer-type? (type-at-path type path sigs))
          ((mv stop? &) (val-step-update outer step part))
          (type? (type-step outer-type? step sigs)))
       (implies (and (val-of-type-p val type alloc-types sigs)
                     outer-type?
                     (not outer-stop?)
                     type?
                     (val-of-type-p part type? alloc-types sigs)
                     stop?)
                (stop-ends-run-p stop?)))
     :use (:instance val-step-update-of-type
                     (val (mv-nth 1 (val-at-path val path)))
                     (type (type-at-path type path sigs)))
     :disable val-step-update-of-type)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; New allocations.

(defrule alloc-types-extend-p-reflexive
  (alloc-types-extend-p alloc-types alloc-types)
  :induct (len alloc-types)
  :enable (alloc-types-extend-p (:induction len)))

(defrule alloc-types-extend-p-transitive
  (implies (and (alloc-types-extend-p types2 types1)
                (alloc-types-extend-p types3 types2))
           (alloc-types-extend-p types3 types1))
  :induct (list (alloc-types-extend-p types3 types1)
                (alloc-types-extend-p types2 types1))
  :enable alloc-types-extend-p)

(defrule alloc-types-extend-p-of-alloc-types-add
  (alloc-types-extend-p (alloc-types-add type alloc-types) alloc-types)
  :enable alloc-types-add
  :prep-lemmas
  ((defrule lemma
     (alloc-types-extend-p (append alloc-types types) alloc-types)
     :induct (len alloc-types)
     :enable (alloc-types-extend-p append (:induction len)))))

(defrule len-of-alloc-types-add
  (equal (len (alloc-types-add type alloc-types))
         (1+ (len alloc-types)))
  :enable alloc-types-add)

(defrule type-list-nth-of-alloc-types-add
  :short "The new allocation has the type that is added."
  (equal (type-list-nth (len alloc-types) (alloc-types-add type alloc-types))
         (type-fix type))
  :enable alloc-types-add
  :prep-lemmas
  ((defrule lemma
     (equal (type-list-nth (len alloc-types)
                           (append alloc-types (list type)))
            (type-fix type))
     :induct (len alloc-types)
     :enable (type-list-nth append (:induction len)))))

(defrule len-when-alloc-types-extend-p
  (implies (alloc-types-extend-p new old)
           (<= (len old) (len new)))
  :rule-classes :linear
  :induct (alloc-types-extend-p new old)
  :enable alloc-types-extend-p)

(defrule type-list-nth-when-alloc-types-extend-p
  (implies (and (alloc-types-extend-p new old)
                (< (nfix index) (len old)))
           (equal (type-list-nth index new)
                  (type-list-nth index old)))
  :induct (list (alloc-types-extend-p new old)
                (type-list-nth index old))
  :enable (alloc-types-extend-p type-list-nth nfix))

(defrule pointer-of-type-p-when-alloc-types-extend-p
  (implies (and (pointer-of-type-p pointer type old sigs)
                (alloc-types-extend-p new old))
           (pointer-of-type-p pointer type new sigs))
  :enable (pointer-of-type-p pointer-target-type))

(defthm-val-of-type-flag
  (defthm val-of-type-p-when-alloc-types-extend-p
    (implies (and (val-of-type-p val type alloc-types sigs)
                  (alloc-types-extend-p new alloc-types))
             (val-of-type-p val type new sigs))
    :flag val-of-type-p)
  (defthm val-list-of-types-p-when-alloc-types-extend-p
    (implies (and (val-list-of-types-p vals types alloc-types sigs)
                  (alloc-types-extend-p new alloc-types))
             (val-list-of-types-p vals types new sigs))
    :flag val-list-of-types-p)
  (defthm val-list-of-type-p-when-alloc-types-extend-p
    (implies (and (val-list-of-type-p vals type alloc-types sigs)
                  (alloc-types-extend-p new alloc-types))
             (val-list-of-type-p vals type new sigs))
    :flag val-list-of-type-p)
  :hints (("Goal" :in-theory (enable val-of-type-p
                                     val-list-of-types-p
                                     val-list-of-type-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Reading and writing.

(defruledl allocation-when-allocations-of-types-p
  (b* (((mv stop? val) (memory-allocation allocation mem))
       (type? (type-list-nth allocation alloc-types)))
    (implies (and (allocations-of-types-p count mem alloc-types sigs)
                  (natp allocation)
                  (< allocation (nfix count)))
             (and type?
                  (type-with-values-p type? sigs)
                  (implies (not stop?)
                           (val-of-type-p val type? alloc-types sigs)))))
  :induct (allocations-of-types-p count mem alloc-types sigs)
  :enable (allocations-of-types-p nfix natp fix))

(defrulel stop-of-memory-allocation
  (b* (((mv stop? &) (memory-allocation allocation mem)))
    (implies (and stop?
                  (< (nfix allocation) (memory->next mem)))
             (stop-ends-run-p stop?)))
  :enable (memory-allocation stop-ends-run-p))

(defrule memory-allocation-of-type
  :short "An allocation holds a value of its type, unless it has been freed."
  (b* (((mv stop? val) (memory-allocation allocation mem))
       (type? (type-list-nth allocation alloc-types)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  type?)
             (and (type-with-values-p type? sigs)
                  (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type? alloc-types sigs)))))
  :use (:instance allocation-when-allocations-of-types-p
                  (allocation (nfix allocation))
                  (count (memory->next mem)))
  :enable memory-of-types-p)

(defrule memory-read-of-type
  :short "Reading through a pointer to a place of a type
          gives a value of the type, or is undefined behavior."
  (b* (((mv stop? val) (memory-read pointer mem)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type alloc-types sigs)))))
  :use ((:instance memory-allocation-of-type
                   (allocation (pointer->allocation pointer)))
        (:instance val-at-path-of-type
                   (val (mv-nth 1 (memory-allocation
                                   (pointer->allocation pointer)
                                   mem)))
                   (type (type-list-nth (pointer->allocation pointer)
                                        alloc-types))
                   (path (pointer->path pointer)))
        (:instance val-of-type-p-when-same-type-erase-mut
                   (val (mv-nth 1 (memory-read pointer mem)))
                   (type1 (pointer-target-type pointer alloc-types sigs))
                   (type2 type)))
  :enable (memory-read pointer-of-type-p pointer-target-type)
  :disable (memory-allocation-of-type val-at-path-of-type))

; Writing.

(defruledl memory-allocation-of-memory-write
  (b* (((mv stop? new-mem) (memory-write pointer val mem))
       ((mv & whole) (memory-allocation (pointer->allocation pointer) mem))
       ((mv & new-whole)
        (val-update-at-path whole (pointer->path pointer) val)))
    (implies (not stop?)
             (equal (memory-allocation allocation new-mem)
                    (if (equal (nfix allocation)
                               (pointer->allocation pointer))
                        (mv nil new-whole)
                      (memory-allocation allocation mem)))))
  :enable (memory-allocation
           memory-write
           omap::lookup-of-update))

(defruledl memory-write-whole-of-type
  (b* (((mv stop? &) (memory-write pointer val mem))
       ((mv & whole) (memory-allocation (pointer->allocation pointer) mem))
       ((mv & new-whole)
        (val-update-at-path whole (pointer->path pointer) val)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (val-of-type-p val type alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p new-whole
                                          (type-list-nth
                                           (pointer->allocation pointer)
                                           alloc-types)
                                          alloc-types
                                          sigs)))))
  :use ((:instance memory-allocation-of-type
                   (allocation (pointer->allocation pointer)))
        (:instance val-update-at-path-of-type
                   (val (mv-nth 1 (memory-allocation
                                   (pointer->allocation pointer)
                                   mem)))
                   (type (type-list-nth (pointer->allocation pointer)
                                        alloc-types))
                   (path (pointer->path pointer))
                   (part val))
        (:instance val-of-type-p-when-same-type-erase-mut
                   (type1 type)
                   (type2 (pointer-target-type pointer alloc-types sigs))))
  :enable (memory-write pointer-of-type-p pointer-target-type)
  :disable (memory-allocation-of-type val-update-at-path-of-type))

(defruledl allocations-of-types-p-of-memory-write
  (b* (((mv stop? new-mem) (memory-write pointer val mem)))
    (implies (and (allocations-of-types-p count mem alloc-types sigs)
                  (memory-of-types-p mem alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (val-of-type-p val type alloc-types sigs)
                  (not stop?))
             (allocations-of-types-p count new-mem alloc-types sigs)))
  :induct (allocations-of-types-p count mem alloc-types sigs)
  :enable (allocations-of-types-p
           memory-allocation-of-memory-write
           memory-write-whole-of-type))

(defrule memory-write-of-type
  :short "Writing a value of a type through a pointer to a place of the type
          keeps the types of the allocations, or is undefined behavior."
  (b* (((mv stop? new-mem) (memory-write pointer val mem)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (val-of-type-p val type alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (memory-of-types-p new-mem alloc-types sigs))))
  :use (memory-write-whole-of-type
        (:instance allocations-of-types-p-of-memory-write
                   (count (memory->next mem))))
  :enable memory-of-types-p
  :prep-lemmas
  ((defrule memory->next-of-memory-write
     (equal (memory->next (mv-nth 1 (memory-write pointer val mem)))
            (memory->next mem))
     :enable memory-write)
   (defrule memory-write-when-stop
     (b* (((mv stop? new-mem) (memory-write pointer val mem)))
       (implies stop?
                (equal new-mem (memory-fix mem))))
     :enable memory-write)))

; Allocating and freeing.

(defruledl memory-allocation-of-memory-allocate
  (b* (((mv next new-mem) (memory-allocate val mem)))
    (equal (memory-allocation allocation new-mem)
           (cond ((equal (nfix allocation) next) (mv nil (val-fix val)))
                 (t (memory-allocation allocation mem)))))
  :enable (memory-allocation
           memory-allocate
           omap::lookup-of-update))

(defruledl allocations-of-types-p-of-memory-allocate
  (b* (((mv next new-mem) (memory-allocate val mem)))
    (implies (and (allocations-of-types-p count mem alloc-types sigs)
                  (<= (nfix count) next)
                  (alloc-types-extend-p new-alloc-types alloc-types))
             (allocations-of-types-p count new-mem new-alloc-types sigs)))
  :induct (allocations-of-types-p count mem alloc-types sigs)
  :enable (allocations-of-types-p
           memory-allocation-of-memory-allocate
           nfix))

(defrule memory-allocate-of-type
  :short "A new allocation for a value of a type has the type,
          and the others keep theirs."
  (b* (((mv allocation new-mem) (memory-allocate val mem)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  (val-of-type-p val type alloc-types sigs))
             (and (equal allocation (len alloc-types))
                  (memory-of-types-p new-mem
                                     (alloc-types-add type alloc-types)
                                     sigs))))
  :use ((:instance allocations-of-types-p-of-memory-allocate
                   (count (memory->next mem))
                   (new-alloc-types (alloc-types-add type alloc-types)))
        type-list-nth-of-alloc-types-add)
  :expand (:free (mem types)
                 (allocations-of-types-p (+ 1 (len alloc-types))
                                         mem
                                         types
                                         sigs))
  :enable (memory-of-types-p
           memory-allocation-of-memory-allocate
           fix
           nfix)
  :disable type-list-nth-of-alloc-types-add
  :prep-lemmas
  ((defrule memory->next-of-memory-allocate
     (equal (memory->next (mv-nth 1 (memory-allocate val mem)))
            (1+ (memory->next mem)))
     :enable memory-allocate)
   (defrule memory-allocate-gives-next
     (equal (mv-nth 0 (memory-allocate val mem))
            (memory->next mem))
     :enable memory-allocate)))

(defruledl memory-allocation-of-memory-free
  (b* (((mv stop? &) (memory-allocation allocation mem))
       ((mv new-stop? &)
        (memory-allocation allocation (memory-free freed mem))))
    (and (implies stop? new-stop?)
         (implies (not new-stop?)
                  (equal (memory-allocation allocation (memory-free freed mem))
                         (memory-allocation allocation mem)))))
  :enable (memory-allocation memory-free))

(defruledl allocations-of-types-p-of-memory-free
  (implies (allocations-of-types-p count mem alloc-types sigs)
           (allocations-of-types-p count
                                   (memory-free allocation mem)
                                   alloc-types
                                   sigs))
  :induct (allocations-of-types-p count mem alloc-types sigs)
  :enable (allocations-of-types-p
           memory-allocation-of-memory-free))

(defrule memory-of-types-p-of-memory-free
  :short "Freeing an allocation keeps the types of all."
  (implies (memory-of-types-p mem alloc-types sigs)
           (memory-of-types-p (memory-free allocation mem) alloc-types sigs))
  :enable (memory-of-types-p
           allocations-of-types-p-of-memory-free)
  :prep-lemmas
  ((defrule memory->next-of-memory-free
     (equal (memory->next (memory-free allocation mem))
            (memory->next mem))
     :enable memory-free)))

(defrule memory-of-types-p-of-memory-free-all
  (implies (memory-of-types-p mem alloc-types sigs)
           (memory-of-types-p (memory-free-all allocations mem)
                              alloc-types
                              sigs))
  :induct (memory-free-all allocations mem)
  :enable memory-free-all)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; States.

(defrule eval-state-of-types-p-of-eval-state-initial
  (eval-state-of-types-p (eval-state-initial) nil sigs)
  :enable (eval-state-of-types-p
           eval-state-initial
           memory-of-types-p
           allocations-of-types-p
           memory-empty))

(defrule eval-state-of-types-p-of-eval-state-enter-scope
  (b* (((mv & new-st) (eval-state-enter-scope st)))
    (equal (eval-state-of-types-p new-st alloc-types sigs)
           (eval-state-of-types-p st alloc-types sigs)))
  :enable (eval-state-of-types-p eval-state-enter-scope))

(defrule eval-state-of-types-p-of-eval-state-exit-scope
  (implies (eval-state-of-types-p st alloc-types sigs)
           (eval-state-of-types-p (eval-state-exit-scope st) alloc-types sigs))
  :enable (eval-state-of-types-p eval-state-exit-scope))

(defrule eval-state-allocate-of-type
  :short "A new allocation for a value of a type has the type,
          and the others keep theirs."
  (b* (((mv allocation new-st) (eval-state-allocate val scope st)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (val-of-type-p val type alloc-types sigs))
             (and (equal allocation (len alloc-types))
                  (eval-state-of-types-p new-st
                                         (alloc-types-add type alloc-types)
                                         sigs))))
  :enable (eval-state-of-types-p eval-state-allocate))

(defrule eval-state-read-of-type
  (b* (((mv stop? val) (eval-state-read pointer st)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type alloc-types sigs)))))
  :enable (eval-state-of-types-p eval-state-read))

(defrule eval-state-write-of-type
  (b* (((mv stop? new-st) (eval-state-write pointer val st)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (val-of-type-p val type alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (eval-state-of-types-p new-st alloc-types sigs))))
  :enable (eval-state-of-types-p eval-state-write))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Pointers.

(defrule pointer-of-type-p-of-allocation
  :short "A pointer to an allocation points to a place of its type."
  (implies (and (memory-of-types-p mem alloc-types sigs)
                (type-list-nth allocation alloc-types))
           (pointer-of-type-p (pointer allocation nil)
                              (type-list-nth allocation alloc-types)
                              alloc-types
                              sigs))
  :enable (pointer-of-type-p pointer-target-type type-at-path)
  :disable type-list-nth-under-iff)

(defrule pointer-of-type-p-of-pointer-extend
  :short "A pointer to a part of a place points to a place
          of the type of the part, if this type has values."
  (implies (and (pointer-of-type-p pointer type alloc-types sigs)
                (type-step type step sigs)
                (or (not (equal (pointer-step-kind step) :variant-field))
                    (type-with-values-p (type-step type step sigs) sigs)))
           (pointer-of-type-p (pointer-extend step pointer)
                              (type-step type step sigs)
                              alloc-types
                              sigs))
  :use (:instance type-step-when-same-type-erase-mut
                  (type1 (pointer-target-type pointer alloc-types sigs))
                  (type2 type))
  :enable (pointer-of-type-p
           pointer-target-type
           pointer-extend
           type-at-path))

(defrule type-with-values-p-of-type-step-when-val-step
  :short "If a value of a type has a part, then the type of the part
          has values, also in a variant of an enumeration."
  (b* (((mv stop? &) (val-step val step))
       (type? (type-step type step sigs)))
    (implies (and (val-of-type-p val type alloc-types sigs)
                  type?
                  (not stop?))
             (type-with-values-p type? sigs)))
  :use val-step-of-type
  :disable val-step-of-type)

(defrule memory-read-pointer-of-type
  :short "Reading a reference to a type gives a pointer to a place of the type,
          or is undefined behavior."
  (b* (((mv stop? new-pointer) (memory-read-pointer pointer mem)))
    (implies (and (memory-of-types-p mem alloc-types sigs)
                  (pointer-of-type-p pointer type alloc-types sigs)
                  (equal (type-kind type) :reference))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (pointer-of-type-p new-pointer
                                              (type-reference->type type)
                                              alloc-types
                                              sigs)))))
  :use memory-read-of-type
  :expand (val-of-type-p (mv-nth 1 (memory-read pointer mem))
                         type
                         alloc-types
                         sigs)
  :enable memory-read-pointer
  :disable memory-read-of-type)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Named fields.

(defrulel field-list-index-under-iff
  (iff (field-list-index name fields)
       (field-list-type name fields))
  :induct (len fields)
  :enable (field-list-index field-list-type (:induction len)))

(defrulel natp-of-field-list-index
  (implies (field-list-type name fields)
           (natp (field-list-index name fields)))
  :rule-classes :type-prescription
  :enable acl2::natp-when-nat-optionp)

(defrule fields-named-index-under-iff
  :short "A field with a name has an index if it has a type."
  (iff (fields-named-index name fields)
       (fields-named-type name fields))
  :enable (fields-named-index fields-named-type))

(defrule type-list-nth-of-fields-named-index
  :short "The type of a named field is that at its index."
  (implies (fields-named-type name fields)
           (equal (type-list-nth (fields-named-index name fields)
                                 (fields-types fields))
                  (fields-named-type name fields)))
  :enable (fields-named-index fields-named-type fields-types)
  :disable type-list-nth-under-iff
  :prep-lemmas
  ((defrule lemma
     (implies (field-list-type name fields)
              (equal (type-list-nth (field-list-index name fields)
                                    (field-list-types fields))
                     (field-list-type name fields)))
     :induct (len fields)
     :enable (field-list-index
              field-list-type
              field-list-types
              fix
              (:induction len))
     :expand (:free (index type types)
                    (type-list-nth index (cons type types)))
     :disable type-list-nth-under-iff)))

(defrule fields-named-index-less-than-number-of-fields
  (implies (fields-named-type name fields)
           (< (fields-named-index name fields)
              (len (fields-types fields))))
  :rule-classes :linear
  :use (type-list-nth-of-fields-named-index
        (:instance type-list-nth-under-iff
                   (index (fields-named-index name fields))
                   (types (fields-types fields))))
  :enable (nfix acl2::natp-when-nat-optionp)
  :disable (type-list-nth-of-fields-named-index type-list-nth-under-iff))

(defrule struct-field-types-is-env-struct
  :short "The types of the fields of a struct are those of its declaration."
  (equal (struct-field-types name (typing-env->sigs env))
         (b* (((mv found fields) (env-struct name env)))
           (mv found (if found (fields-types fields) nil))))
  :enable (struct-field-types env-struct))

(defrule pointer-to-named-field-of-type
  :short "The pointer to a named field of a struct of a type
          points to a place of the type of the field,
          unless reading the struct is undefined behavior."
  (b* (((mv stop? new-pointer)
        (pointer-to-named-field name pointer st declarations))
       ((mv found fields) (env-struct (type-struct->name type) declarations))
       (type? (fields-named-type name fields)))
    (implies (and (eval-state-of-types-p st
                                         alloc-types
                                         (typing-env->sigs declarations))
                  (pointer-of-type-p pointer
                                     type
                                     alloc-types
                                     (typing-env->sigs declarations))
                  (equal (type-kind type) :struct)
                  found
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (pointer-of-type-p new-pointer
                                              type?
                                              alloc-types
                                              (typing-env->sigs
                                               declarations))))))
  :use ((:instance eval-state-read-of-type
                   (sigs (typing-env->sigs declarations)))
        (:instance pointer-of-type-p-of-pointer-extend
                   (sigs (typing-env->sigs declarations))
                   (step (pointer-step-field
                          (fields-named-index
                           name
                           (mv-nth 1 (env-struct (type-struct->name type)
                                                 declarations)))))))
  :expand (val-of-type-p (mv-nth 1 (eval-state-read pointer st))
                         type
                         alloc-types
                         (typing-env->sigs declarations))
  :enable (pointer-to-named-field type-step)
  :disable (eval-state-read-of-type
            pointer-of-type-p-of-pointer-extend))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places.

(defrule pointer-of-type-p-when-same-type-erase-mut
  :short "A pointer to a place of a type also points to a place of the types
          that differ from it in the mutability of references."
  (implies (and (pointer-of-type-p pointer type1 alloc-types sigs)
                (equal (type-erase-mut type1)
                       (type-erase-mut type2)))
           (pointer-of-type-p pointer type2 alloc-types sigs))
  :rule-classes nil
  :use ((:instance pointer-of-type-p-of-type-erase-mut (type type1))
        (:instance pointer-of-type-p-of-type-erase-mut (type type2)))
  :disable pointer-of-type-p-of-type-erase-mut)

(defruledl place-steps-pointer-of-type
  (b* (((mv stop? pointer)
        (place-steps-pointer steps allocation st declarations))
       (type? (place-steps-target-type steps
                                       allocation
                                       alloc-types
                                       declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (pointer-of-type-p pointer
                                              type?
                                              alloc-types
                                              sigs)))))
  :induct (place-steps-pointer steps allocation st declarations)
  :enable (place-steps-pointer place-steps-target-type)
  :prep-lemmas
  ((defrule pointer-of-type-p-of-allocation-in-state
     (implies (and (eval-state-of-types-p st alloc-types sigs)
                   (type-list-nth allocation alloc-types))
              (pointer-of-type-p (pointer allocation nil)
                                 (type-list-nth allocation alloc-types)
                                 alloc-types
                                 sigs))
     :enable eval-state-of-types-p)
   (defrule memory-read-pointer-of-type-in-state
     (b* (((mv stop? new-pointer)
           (memory-read-pointer pointer (eval-state->memory st))))
       (implies (and (eval-state-of-types-p st alloc-types sigs)
                     (pointer-of-type-p pointer type alloc-types sigs)
                     (equal (type-kind type) :reference))
                (and (implies stop?
                              (stop-ends-run-p stop?))
                     (implies (not stop?)
                              (pointer-of-type-p new-pointer
                                                 (type-reference->type type)
                                                 alloc-types
                                                 sigs)))))
     :enable eval-state-of-types-p)))

(defrule place-pointer-of-type
  :short "The pointer to a place of a type points to a place of the type,
          unless a reference on the way is dangling."
  (b* (((mv stop? pointer) (place-pointer place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (place-of-type-p place type alloc-types declarations))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (pointer-of-type-p pointer
                                              type
                                              alloc-types
                                              sigs)))))
  :use ((:instance place-steps-pointer-of-type
                   (steps (deferred-place->steps place))
                   (allocation (deferred-place->allocation place)))
        (:instance pointer-of-type-p-when-same-type-erase-mut
                   (pointer (mv-nth 1 (place-pointer place st declarations)))
                   (type1 (place-target-type place alloc-types declarations))
                   (type2 type)
                   (sigs (typing-env->sigs declarations))))
  :enable (place-pointer place-of-type-p place-target-type))

(defrule place-read-of-type
  :short "Reading a place of a type gives a value of the type,
          or is undefined behavior."
  (b* (((mv stop? val) (place-read place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (place-of-type-p place type alloc-types declarations))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type alloc-types sigs)))))
  :use (:instance eval-state-read-of-type
                  (pointer (mv-nth 1 (place-pointer place st declarations)))
                  (sigs (typing-env->sigs declarations)))
  :enable place-read
  :disable eval-state-read-of-type)

(defrule place-write-of-type
  :short "Writing a value of a type at a place of the type
          keeps the types of the allocations, or is undefined behavior."
  (b* (((mv stop? new-st) (place-write place val st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (place-of-type-p place type alloc-types declarations)
                  (val-of-type-p val type alloc-types sigs))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (eval-state-of-types-p new-st alloc-types sigs))))
  :use (:instance eval-state-write-of-type
                  (pointer (mv-nth 1 (place-pointer place st declarations)))
                  (sigs (typing-env->sigs declarations)))
  :enable place-write
  :disable eval-state-write-of-type)

; The places of the parts.

(defruledl type-parts-when-same-type-erase-mut
  (implies (equal (type-erase-mut type1)
                  (type-erase-mut type2))
           (and (equal (type-kind type1)
                       (type-kind type2))
                (implies (equal (type-kind type1) :reference)
                         (equal (type-erase-mut (type-reference->type type1))
                                (type-erase-mut (type-reference->type type2))))
                (implies (equal (type-kind type1) :struct)
                         (equal (type-struct->name type1)
                                (type-struct->name type2)))))
  :use ((:instance type-kind-of-type-erase-mut (type type1))
        (:instance type-kind-of-type-erase-mut (type type2))
        (:instance type-parts-of-type-erase-mut (type type1))
        (:instance type-parts-of-type-erase-mut (type type2)))
  :disable (type-kind-of-type-erase-mut type-parts-of-type-erase-mut))

(defrule place-of-type-p-of-allocation
  :short "The place of an allocation has its type."
  (implies (type-list-nth allocation alloc-types)
           (place-of-type-p (make-deferred-place :allocation allocation
                                                 :steps nil)
                            (type-list-nth allocation alloc-types)
                            alloc-types
                            declarations))
  :enable (place-of-type-p place-target-type place-steps-target-type)
  :disable type-list-nth-under-iff)

(defrule place-of-type-p-of-dereference
  :short "The place that a reference refers to has the referenced type."
  (implies (and (place-of-type-p place type alloc-types declarations)
                (equal (type-kind type) :reference))
           (place-of-type-p (place-extend (place-step-dereference) place)
                            (type-reference->type type)
                            alloc-types
                            declarations))
  :use (:instance type-parts-when-same-type-erase-mut
                  (type1 (place-target-type place alloc-types declarations))
                  (type2 type))
  :enable (place-of-type-p
           place-extend
           place-target-type
           place-steps-target-type))

(defrule place-of-type-p-of-named-field
  :short "The place of a named field of a struct has the type of the field."
  (b* (((mv found fields) (env-struct (type-struct->name type) declarations))
       (type? (fields-named-type name fields)))
    (implies (and (place-of-type-p place type alloc-types declarations)
                  (equal (type-kind type) :struct)
                  found
                  type?)
             (place-of-type-p (place-extend (place-step-named-field name)
                                            place)
                              type?
                              alloc-types
                              declarations)))
  :use (:instance type-parts-when-same-type-erase-mut
                  (type1 (place-target-type place alloc-types declarations))
                  (type2 type))
  :enable (place-of-type-p
           place-extend
           place-target-type
           place-steps-target-type))

(defrule place-of-type-p-of-part
  :short "The place of an element or of a field with an index
          has the type of the part."
  (b* ((type? (type-step type step (typing-env->sigs declarations))))
    (implies (and (place-of-type-p place type alloc-types declarations)
                  type?
                  (not (equal (pointer-step-kind step) :variant-field)))
             (place-of-type-p (place-extend (place-step-part step) place)
                              type?
                              alloc-types
                              declarations)))
  :use (:instance type-step-when-same-type-erase-mut
                  (type1 (place-target-type place alloc-types declarations))
                  (type2 type)
                  (sigs (typing-env->sigs declarations)))
  :enable (place-of-type-p
           place-extend
           place-target-type
           place-steps-target-type))

(defrule place-element-of-type
  :short "The place of an element of an array of a type,
          at an index of type @('usize'), has the type of the elements,
          unless the index is out of bounds, which is a panic,
          or reading the array is undefined behavior."
  (b* ((outcome (place-element index place st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (place-of-type-p place type alloc-types declarations)
                  (equal (type-kind type) :array)
                  (val-of-type-p index
                                 (type-integer (integer-type-usize))
                                 alloc-types
                                 sigs))
             (and (implies (equal (place-outcome-kind outcome) :stop)
                           (stop-ends-run-p (place-outcome-stop->stop outcome)))
                  (implies (equal (place-outcome-kind outcome) :place)
                           (place-of-type-p (place-outcome-place->place outcome)
                                            (type-array->type type)
                                            alloc-types
                                            declarations)))))
  :use ((:instance place-read-of-type)
        (:instance place-of-type-p-of-part
                   (step (pointer-step-element
                          (nfix (val-int->value index))))))
  :expand ((val-of-type-p (mv-nth 1 (place-read place st declarations))
                          type
                          alloc-types
                          (typing-env->sigs declarations))
           (:free (type)
                  (val-of-type-p index
                                 type
                                 alloc-types
                                 (typing-env->sigs declarations))))
  :enable (place-element type-step stop-ends-run-p)
  :disable (place-read-of-type place-of-type-p-of-part))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Operators.

(defrulel val-of-type-p-of-int-val-wrap
  (equal (val-of-type-p (int-val-wrap itype n) type alloc-types sigs)
         (and (equal (type-kind type) :integer)
              (equal (type-integer->type type) (integer-type-fix itype))))
  :enable (val-of-type-p int-val-wrap))

(defrulel val-of-type-p-of-val-bool
  (equal (val-of-type-p (val-bool value) type alloc-types sigs)
         (equal (type-kind type) :bool))
  :enable val-of-type-p)

(defrulel val-of-type-p-of-val-char
  (equal (val-of-type-p (val-char code) type alloc-types sigs)
         (equal (type-kind type) :char))
  :enable val-of-type-p)

(defrule eval-arithmetic-or-logical-of-type
  :short "An operation on values of types that it takes
          gives a value of its type, or a panic."
  (b* (((mv stop? val) (eval-arithmetic-or-logical op left right checks))
       (type? (arithmetic-or-logical-type op left-type right-type)))
    (implies (and (val-of-type-p left left-type alloc-types sigs)
                  (val-of-type-p right right-type alloc-types sigs)
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type? alloc-types sigs)))))
  :expand ((:free (type) (val-of-type-p left type alloc-types sigs))
           (:free (type) (val-of-type-p right type alloc-types sigs)))
  :enable (eval-arithmetic-or-logical
           arithmetic-or-logical-type
           int-val-checked
           divide-integers
           shift-integer
           stop-overflow
           stop-ends-run-p)
  :disable ((:e val-bool)))

(defrule eval-negation-of-type
  :short "A negation of a value of a type that it takes
          gives a value of its type, or a panic."
  (b* (((mv stop? val) (eval-negation op operand checks))
       (type? (negation-type op operand-type)))
    (implies (and (val-of-type-p operand operand-type alloc-types sigs)
                  type?)
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (implies (not stop?)
                           (val-of-type-p val type? alloc-types sigs)))))
  :expand (val-of-type-p operand operand-type alloc-types sigs)
  :enable (eval-negation
           negation-type
           int-val-checked
           stop-overflow
           stop-ends-run-p)
  :disable ((:e val-bool)))

(defrule eval-comparison-of-type
  :short "A comparison of values of types that it takes gives a boolean."
  (b* (((mv stop? val) (eval-comparison op left right)))
    (implies (and (val-of-type-p left left-type alloc-types sigs)
                  (val-of-type-p right right-type alloc-types sigs)
                  (comparison-operands-p left-type right-type))
             (and (not stop?)
                  (val-of-type-p val (type-bool) alloc-types sigs))))
  :expand ((val-of-type-p left left-type alloc-types sigs)
           (val-of-type-p right right-type alloc-types sigs))
  :enable (eval-comparison comparison-operands-p val-ordinal)
  :disable ((:e val-bool)))

(defrule place-compound-assign-of-type
  :short "A compound assignment of a value to a place,
          of types that the operator takes,
          keeps the types of the allocations,
          or is a panic or undefined behavior."
  (b* (((mv stop? new-st)
        (place-compound-assign place op right checks st declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and (eval-state-of-types-p st alloc-types sigs)
                  (place-of-type-p place type alloc-types declarations)
                  (val-of-type-p right right-type alloc-types sigs)
                  (arithmetic-or-logical-type op type right-type))
             (and (implies stop?
                           (stop-ends-run-p stop?))
                  (eval-state-of-types-p new-st alloc-types sigs))))
  :use ((:instance eval-arithmetic-or-logical-of-type
                   (left (mv-nth 1 (place-read place st declarations)))
                   (left-type type)
                   (sigs (typing-env->sigs declarations)))
        (:instance place-write-of-type
                   (val (mv-nth 1 (eval-arithmetic-or-logical
                                   op
                                   (mv-nth 1 (place-read place
                                                         st
                                                         declarations))
                                   right
                                   checks)))))
  :enable place-compound-assign
  :disable (eval-arithmetic-or-logical-of-type place-write-of-type)
  :prep-lemmas
  ((defrule arithmetic-or-logical-type-is-left-type
     (implies (arithmetic-or-logical-type op left right)
              (equal (arithmetic-or-logical-type op left right)
                     (type-fix left)))
     :enable arithmetic-or-logical-type)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals and casts.

(defrule literal-val-of-type
  :short "A literal, or the negation of an integer literal,
          has a value of its type."
  (b* (((mv stop? val) (literal-val negative literal))
       (type? (literal-type literal)))
    (implies (and type?
                  (or (not negative)
                      (equal (type-kind type?) :integer)))
             (and (not stop?)
                  (val-of-type-p val type? alloc-types sigs))))
  :enable (literal-val literal-type int-lit-type))

(defrule eval-cast-of-type
  :short "A cast that is allowed gives a value of its type.
          Where it is a coercion of references,
          the dereferences of the coercion have been done."
  (b* (((mv stop? new-val) (eval-cast val to)))
    (implies (and (val-of-type-p val from alloc-types sigs)
                  (cast-allowed-p from to)
                  (or (not (equal (type-kind from) :reference))
                      (equal (type-erase-mut from) (type-erase-mut to))))
             (and (not stop?)
                  (val-of-type-p new-val to alloc-types sigs))))
  :use (:instance val-of-type-p-when-same-type-erase-mut
                  (type1 from)
                  (type2 to))
  :expand ((:free (type) (val-of-type-p val type alloc-types sigs)))
  :enable (eval-cast cast-allowed-p coercible-p val-ordinal))

(defrule cast-outcome-of-type
  (b* ((outcome (cast-outcome val type declarations))
       (to (denoted-type type
                         (typing-env->structs declarations)
                         (typing-env->enums declarations))))
    (implies (and (not (fty::reserrp to))
                  (val-of-type-p val from alloc-types sigs)
                  (cast-allowed-p from to)
                  (or (not (equal (type-kind from) :reference))
                      (equal (type-erase-mut from) (type-erase-mut to))))
             (and (equal (expression-outcome-kind outcome) :value)
                  (val-of-type-p (expression-outcome-value->value outcome)
                                 to
                                 alloc-types
                                 sigs))))
  :use (:instance eval-cast-of-type
                  (to (denoted-type type
                                    (typing-env->structs declarations)
                                    (typing-env->enums declarations))))
  :enable (cast-outcome expression-outcome-of)
  :disable eval-cast-of-type)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Constructors.

(defrule val-of-type-p-of-val-tuple
  :short "A tuple of values has the tuple type of their types."
  (equal (val-of-type-p (val-tuple vals) (type-tuple types) alloc-types sigs)
         (val-list-of-types-p vals types alloc-types sigs))
  :expand (val-of-type-p (val-tuple vals) (type-tuple types) alloc-types sigs))

(defrule val-of-type-p-of-val-unit
  (val-of-type-p (val-unit) (type-unit) alloc-types sigs)
  :use (:instance val-of-type-p-of-val-tuple (vals nil) (types nil))
  :enable (val-unit type-unit val-list-of-types-p))

(defrule val-of-type-p-of-val-array
  :short "An array of values of a type has an array type."
  (equal (val-of-type-p (val-array vals)
                        (make-type-array :type type :length length)
                        alloc-types
                        sigs)
         (and (equal (len vals) (nfix length))
              (val-list-of-type-p vals type alloc-types sigs)))
  :expand (val-of-type-p (val-array vals)
                         (type-array type length)
                         alloc-types
                         sigs))

(defrule val-list-repeat-of-type
  (implies (val-of-type-p val type alloc-types sigs)
           (and (equal (len (val-list-repeat count val))
                       (nfix count))
                (val-list-of-type-p (val-list-repeat count val)
                                    type
                                    alloc-types
                                    sigs)))
  :induct (val-list-repeat count val)
  :enable (val-list-repeat val-list-of-type-p nfix fix))

(defrule val-of-type-p-of-val-pointer
  :short "A pointer to a place of a type has the types of references to it."
  (equal (val-of-type-p (val-pointer pointer)
                        (make-type-reference :mut mut :type type)
                        alloc-types
                        sigs)
         (pointer-of-type-p pointer type alloc-types sigs))
  :expand (val-of-type-p (val-pointer pointer)
                         (type-reference mut type)
                         alloc-types
                         sigs))

(defrule variant-field-types-is-env-variant
  :short "The types of the fields of a variant are those of its declaration."
  (equal (variant-field-types enum variant (typing-env->sigs env))
         (b* (((mv found fields) (env-variant enum variant env)))
           (mv found (fields-types fields))))
  :enable (variant-field-types env-variant))

(defrule constructor-outcome-of-type
  :short "The constructor of a struct or of a variant,
          on values of the types of its fields, gives a value of its type."
  (b* ((outcome (constructor-outcome path vals declarations))
       ((mv found type fields) (path-in-expression-item path declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and found
                  (val-list-of-types-p vals
                                       (fields-types fields)
                                       alloc-types
                                       sigs))
             (and (equal (expression-outcome-kind outcome) :value)
                  (val-of-type-p (expression-outcome-value->value outcome)
                                 type
                                 alloc-types
                                 sigs))))
  :enable (constructor-outcome
           path-in-expression-item
           val-of-type-p
           len-when-val-list-of-types-p))

; Struct expressions.

(define struct-expr-field-vals-of-types-p
  ((exprs rust$::struct-expr-field-listp)
   (vals val-listp)
   (fields fieldsp)
   (alloc-types type-listp)
   (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the values of the fields of a struct expression,
          in the order in which they are written,
          have the types of the fields that they are for."
  (if (endp exprs)
      (endp vals)
    (b* ((type? (struct-expr-field-type (car exprs) fields)))
      (and type?
           (consp vals)
           (val-of-type-p (car vals) type? alloc-types sigs)
           (struct-expr-field-vals-of-types-p (cdr exprs)
                                              (cdr vals)
                                              fields
                                              alloc-types
                                              sigs))))
  :hooks ((:fix :hints (("Goal" :induct t)))))

(defruledl type-list-nth-is-nth
  (implies (and (natp index)
                (< index (len types)))
           (equal (type-list-nth index types)
                  (type-fix (nth index types))))
  :induct (nth index types)
  :enable (type-list-nth nth natp))

(defruledl type-list-nth-of-struct-expr-field-index
  (implies (struct-expr-field-type expr fields)
           (and (struct-expr-field-index expr fields)
                (equal (type-list-nth (struct-expr-field-index expr fields)
                                      (fields-types fields))
                       (struct-expr-field-type expr fields))))
  :enable (struct-expr-field-type
           struct-expr-field-index
           fields-positional-type)
  :disable type-list-nth-under-iff
  :prep-lemmas
  ((defrule type-list-nth-of-fields-tuple
     (implies (and (equal (fields-kind fields) :tuple)
                   (natp index)
                   (< index (len (fields-tuple->types fields))))
              (equal (type-list-nth index (fields-types fields))
                     (type-fix (nth index (fields-tuple->types fields)))))
     :enable (fields-types type-list-nth-is-nth))))

(defruledl struct-expr-field-list-val-of-type
  (b* ((val? (struct-expr-field-list-val index exprs vals fields)))
    (implies (and (struct-expr-field-vals-of-types-p exprs
                                                     vals
                                                     fields
                                                     alloc-types
                                                     sigs)
                  val?)
             (val-of-type-p val?
                            (type-list-nth index (fields-types fields))
                            alloc-types
                            sigs)))
  :induct (struct-expr-field-list-val index exprs vals fields)
  :enable (struct-expr-field-list-val
           struct-expr-field-vals-of-types-p)
  :prep-lemmas
  ((defrule struct-expr-field-type-when-index
     (implies (and (equal (struct-expr-field-index expr fields) (nfix index))
                   (struct-expr-field-type expr fields))
              (equal (type-list-nth index (fields-types fields))
                     (struct-expr-field-type expr fields)))
     :use type-list-nth-of-struct-expr-field-index)))

; Without a base, each field is written.

(defruledl struct-expr-field-index-when-key
  (implies (and (struct-expr-field-type expr fields)
                (natp index)
                (< index (len (fields-types fields)))
                (no-duplicatesp-equal (fields-keys fields))
                (equal (struct-expr-field-key expr)
                       (nth index (fields-keys fields))))
           (equal (struct-expr-field-index expr fields)
                  index))
  :enable (struct-expr-field-type
           struct-expr-field-index
           struct-expr-field-key
           fields-positional-type
           fields-named-type
           fields-named-index
           fields-types
           fields-keys
           natp
           fix)
  :prep-lemmas
  ((defrule nth-of-type-list-indices
     (implies (and (natp index)
                   (natp start)
                   (< index (len types)))
              (equal (nth index (type-list-indices start types))
                     (+ index start)))
     :induct (list (nth index types)
                   (type-list-indices start types))
     :enable (type-list-indices nth natp fix nfix))
   (defrule len-of-field-list-types
     (equal (len (field-list-types fields))
            (len fields))
     :induct (len fields)
     :enable (field-list-types (:induction len)))
   (defrule field-list-index-of-nth-name
     (implies (and (natp index)
                   (< index (len fields))
                   (no-duplicatesp-equal (field-list-names fields)))
              (equal (field-list-index (nth index (field-list-names fields))
                                       fields)
                     index))
     :induct (nth index fields)
     :enable (nth natp fix no-duplicatesp-equal)
     :expand ((field-list-names fields)
              (:free (name) (field-list-index name fields)))
     :prep-lemmas
     ((defrule len-of-field-list-names
        (equal (len (field-list-names fields))
               (len fields))
        :induct (len fields)
        :enable (field-list-names (:induction len)))
      (defrule nth-of-names-when-not-member
        (implies (and (not (member-equal name names))
                      (string-listp names)
                      (natp index)
                      (< index (len names)))
                 (not (equal name (acl2::str-fix (nth index names)))))
        :induct (nth index names)
        :enable (nth natp member-equal string-listp))))))

(defruledl struct-expr-field-list-val-when-key
  (implies (and (struct-expr-field-vals-of-types-p exprs
                                                   vals
                                                   fields
                                                   alloc-types
                                                   sigs)
                (natp index)
                (< index (len (fields-types fields)))
                (no-duplicatesp-equal (fields-keys fields))
                (member-equal (nth index (fields-keys fields))
                              (struct-expr-field-list-keys exprs)))
           (struct-expr-field-list-val index exprs vals fields))
  :induct (struct-expr-field-list-val index exprs vals fields)
  :enable (struct-expr-field-list-val
           struct-expr-field-vals-of-types-p
           struct-expr-field-list-keys
           struct-expr-field-index-when-key))

(defrulel len-of-fields-keys
  (equal (len (fields-keys fields))
         (len (fields-types fields)))
  :enable (fields-keys fields-types)
  :prep-lemmas
  ((defrule len-of-field-list-names
     (equal (len (field-list-names fields))
            (len (field-list-types fields)))
     :induct (len fields)
     :enable (field-list-names field-list-types (:induction len)))
   (defrule len-of-type-list-indices
     (equal (len (type-list-indices index types))
            (len types))
     :induct (type-list-indices index types)
     :enable type-list-indices)))

(defruledl struct-expr-field-list-val-when-all-keys
  (implies (and (struct-expr-field-vals-of-types-p exprs
                                                   vals
                                                   fields
                                                   alloc-types
                                                   sigs)
                (natp index)
                (< index (len (fields-types fields)))
                (no-duplicatesp-equal (fields-keys fields))
                (subsetp-equal (fields-keys fields)
                               (struct-expr-field-list-keys exprs)))
           (struct-expr-field-list-val index exprs vals fields))
  :use struct-expr-field-list-val-when-key
  :enable (natp nfix))

(defruledl struct-expr-field-vals-of-types
  (implies (and (struct-expr-field-vals-of-types-p exprs
                                                   vals
                                                   fields
                                                   alloc-types
                                                   sigs)
                (or (val-list-of-types-p base-vals
                                         (fields-types fields)
                                         alloc-types
                                         sigs)
                    (and (not base-vals)
                         (no-duplicatesp-equal (fields-keys fields))
                         (subsetp-equal (fields-keys fields)
                                        (struct-expr-field-list-keys exprs))))
                (natp index)
                (equal types (nthcdr index (fields-types fields))))
           (val-list-of-types-p (struct-expr-field-vals index
                                                        types
                                                        exprs
                                                        vals
                                                        base-vals
                                                        fields)
                                types
                                alloc-types
                                sigs))
  :induct (struct-expr-field-vals index types exprs vals base-vals fields)
  :enable (struct-expr-field-vals
           val-list-of-types-p
           struct-expr-field-list-val-when-all-keys
           len-when-val-list-of-types-p
           acl2::cdr-of-nthcdr
           natp
           nfix)
  :prep-lemmas
  ((defrule struct-expr-field-list-val-of-nth-type
     (b* ((val? (struct-expr-field-list-val index exprs vals fields)))
       (implies (and (struct-expr-field-vals-of-types-p exprs
                                                        vals
                                                        fields
                                                        alloc-types
                                                        sigs)
                     val?
                     (natp index)
                     (< index (len (fields-types fields))))
                (val-of-type-p val?
                               (nth index (fields-types fields))
                               alloc-types
                               sigs)))
     :use (struct-expr-field-list-val-of-type
           (:instance type-list-nth-is-nth (types (fields-types fields)))))
   (defrule val-list-nth-of-nth-type
     (implies (and (val-list-of-types-p vals types alloc-types sigs)
                   (natp index)
                   (< index (len types)))
              (val-of-type-p (val-list-nth index vals)
                             (nth index types)
                             alloc-types
                             sigs))
     :use (val-list-nth-of-types type-list-nth-is-nth)
     :enable (natp nfix)
     :disable val-list-nth-of-types)))

(defrule struct-outcome-of-type
  :short "A struct expression whose fields have values of their types
          gives a value of its type,
          if each field is written or there is a base."
  (b* ((outcome (struct-outcome path exprs vals base? declarations))
       ((mv found type fields) (path-in-expression-item path declarations))
       (sigs (typing-env->sigs declarations)))
    (implies (and found
                  (struct-expr-field-vals-of-types-p exprs
                                                     vals
                                                     fields
                                                     alloc-types
                                                     sigs)
                  (if base?
                      (and (equal (type-kind type) :struct)
                           (val-of-type-p base? type alloc-types sigs))
                    (and (no-duplicatesp-equal (fields-keys fields))
                         (subsetp-equal (fields-keys fields)
                                        (struct-expr-field-list-keys
                                         exprs)))))
             (and (equal (expression-outcome-kind outcome) :value)
                  (val-of-type-p (expression-outcome-value->value outcome)
                                 type
                                 alloc-types
                                 sigs))))
  :use ((:instance struct-expr-field-vals-of-types
                   (index 0)
                   (fields (item-fields))
                   (types (fields-types (item-fields)))
                   (base-vals (base-vals))
                   (sigs (typing-env->sigs declarations)))
        (:instance constructor-outcome-of-type
                   (vals (struct-expr-field-vals 0
                                                 (fields-types (item-fields))
                                                 exprs
                                                 vals
                                                 (base-vals)
                                                 (item-fields)))))
  :expand (:free (type)
                 (val-of-type-p base?
                                type
                                alloc-types
                                (typing-env->sigs declarations)))
  :enable (struct-outcome path-in-expression-item val-option-some->val)
  :disable constructor-outcome-of-type
  :prep-lemmas
  ((defmacro item-fields ()
     '(mv-nth 2 (path-in-expression-item path declarations)))
   (defmacro base-vals ()
     '(if base? (val-struct->fields base?) nil))))
