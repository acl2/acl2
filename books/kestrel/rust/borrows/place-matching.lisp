; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "typed-places")
(include-book "../versions")
(include-book "../types/pattern-checker")

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ place-matching
  :parents (borrow-checking)
  :short "What a pattern does with the places that it matches."
  :long
  (xdoc::topstring
   (xdoc::p
    "Matching reads some places, to test if the value is as the pattern says,
     and then binds names to some places.
     Which places these are is known without running the program.
     A pattern can match in more than one way,
     if it has alternatives, as in @('(1, x) | (x, 1)')
     (see @(tsee static-way)).
     This is what @(see matching) does with a place of a run,
     but for the outcomes of the tests, which are not known here."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftagsum place-test-kind
  :short "Fixtype of the kinds of tests of places by patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A test is for a variant of an enumeration;
     for a boolean;
     or for an integer or a character, or a range of them."))
  (:variant ())
  (:boolean ((value bool)))
  (:other ())
  :pred place-test-kind-p)

(fty::defprod place-test
  :short "Fixtype of tests of places by patterns."
  ((place static-place)
   (kind place-test-kind))
  :pred place-testp)

(fty::deflist place-test-list
  :short "Fixtype of lists of tests of places by patterns."
  :elt-type place-test
  :true-listp t
  :elementp-of-nil nil
  :pred place-test-listp)

(fty::deflist place-test-list-list
  :short "Fixtype of lists of lists of tests of places by patterns."
  :elt-type place-test-list
  :true-listp t
  :elementp-of-nil t
  :pred place-test-list-listp)

(fty::defprod place-binding
  :short "Fixtype of bindings of names to places by patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name gets the value of the place, or, with @('ref'),
     a reference to it, which is mutable with @('mut').
     Without @('ref'), @('mut') says that the local can be changed."))
  ((name string)
   (ref bool)
   (mut bool)
   (place typed-place))
  :pred place-bindingp)

(fty::deflist place-binding-list
  :short "Fixtype of lists of bindings of names to places by patterns."
  :elt-type place-binding
  :true-listp t
  :elementp-of-nil nil
  :pred place-binding-listp)

(fty::defprod static-way
  :short "Fixtype of the ways in which a pattern can match a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "All the tests come before the bindings.
     In @('x @ p'), the bindings of @('p') come before that of @('x')."))
  ((tests place-test-list)
   (bindings place-binding-list))
  :pred static-wayp)

(fty::deflist static-way-list
  :short "Fixtype of lists of ways in which a pattern can match a place."
  :elt-type static-way
  :true-listp t
  :elementp-of-nil nil
  :pred static-way-listp)

(fty::defprod matching-env
  :short "Fixtype of what the tests of a pattern depend on,
          besides the pattern and the place."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the declarations of the crate,
     the version of rustc,
     and the structs and enumerations that have values
     (see @(tsee crate-inhabited-adts))."))
  ((declarations typing-env)
   (version version)
   (inhabited inhabited-adts))
  :pred matching-envp)

(fty::defoption matching-env-option
  matching-env
  :short "Fixtype of what the tests of patterns depend on,
          or none if the crate does not have valid signatures."
  :pred matching-env-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Ways.

(defrulel true-listp-when-place-test-listp
  (implies (place-test-listp x)
           (true-listp x)))

(defrulel true-listp-when-place-binding-listp
  (implies (place-binding-listp x)
           (true-listp x)))

(defrulel true-listp-when-static-way-listp
  (implies (static-way-listp x)
           (true-listp x)))

(define static-way-empty ()
  :returns (way static-wayp)
  :short "The way of a pattern that tests and binds nothing."
  (make-static-way :tests nil :bindings nil))

(define static-way-append ((way1 static-wayp) (way2 static-wayp))
  :returns (way static-wayp)
  :short "A way for one part of a pattern, and then one for another."
  (b* (((static-way way1) way1)
       ((static-way way2) way2))
    (make-static-way :tests (append way1.tests way2.tests)
                     :bindings (append way1.bindings way2.bindings))))

(define static-way-list-product ((ways1 static-way-listp)
                                 (ways2 static-way-listp))
  :returns (ways static-way-listp)
  :short "Each way for one part of a pattern with each way for another."
  (if (endp ways1)
      nil
    (append (static-way-list-prepend (car ways1) ways2)
            (static-way-list-product (cdr ways1) ways2)))
  :prepwork
  ((define static-way-list-prepend ((way static-wayp)
                                    (ways static-way-listp))
     :returns (new-ways static-way-listp)
     :parents (static-way-list-product)
     :short "A way for one part of a pattern with each way for another."
     (if (endp ways)
         nil
       (cons (static-way-append way (car ways))
             (static-way-list-prepend way (cdr ways)))))))

(define static-ways-of-test ((place typed-placep) (kind place-test-kind-p))
  :returns (ways static-way-listp)
  :short "The only way of a pattern that tests a place and binds nothing."
  (list (make-static-way
         :tests (list (make-place-test :place (typed-place->place place)
                                       :kind kind))
         :bindings nil)))

(define static-ways-of-literal ((negative booleanp)
                                (literal rust$::literalp)
                                (place typed-placep))
  :returns (ways static-way-listp)
  :short "The only way of a literal pattern."
  (b* (((mv & value) (literal-pattern-value negative literal)))
    (static-ways-of-test place
                         (match-value-case
                          value
                          :bool (place-test-kind-boolean value.value)
                          :otherwise (place-test-kind-other)))))

(define static-ways-of-binding ((binding place-bindingp))
  :returns (ways static-way-listp)
  :short "The only way of a pattern that binds a name and tests nothing."
  (list (make-static-way :tests nil :bindings (list binding))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests.

(define enum-variant-list-others-p ((name stringp)
                                    (variants enum-variant-listp)
                                    (env matching-envp))
  :returns (yes/no booleanp)
  :short "Check if an enumeration has other variants than a given one,
          as far as rustc considers them when it tests the variant."
  :long
  (xdoc::topstring
   (xdoc::p
    "If there are none, then the variant is not tested.
     rustc 1.87.0 does not consider those without values,
     such as one with a field of type @('!').
     rustc 1.100.0 considers all."))
  (b* (((when (endp variants)) nil)
       ((enum-variant variant) (car variants))
       ((matching-env env) env))
    (or (and (not (equal variant.name (acl2::str-fix name)))
             (or (version-case env.version :1.100.0)
                 (type-list-inhabited-p (fields-types variant.fields)
                                        t
                                        env.inhabited)))
        (enum-variant-list-others-p name (cdr variants) env))))

(define variant-tested-p ((type typep) (name stringp) (env matching-envp))
  :returns (yes/no booleanp)
  :short "Check if a pattern with a variant reads which variant there is."
  (b* ((table (signatures->enums
               (typing-env->sigs (matching-env->declarations env)))))
    (type-case type
               :enum (and (omap::assoc type.name table)
                          (enum-variant-list-others-p
                           name
                           (omap::lookup type.name table)
                           env))
               :otherwise nil)))

(define range-tested-p ((type typep)
                        (lower integer-optionp)
                        (upper integer-optionp))
  :returns (yes/no booleanp)
  :short "Check if a range pattern reads the value:
          if it does not have all the values of the type.
          The bounds belong to the range."
  (type-case type
             :integer (not (and (or (null lower)
                                    (<= (lifix lower)
                                        (integer-type-min type.type)))
                                (or (null upper)
                                    (<= (integer-type-max type.type)
                                        (lifix upper)))))
             :otherwise t))

(define static-ways-of-range ((lower integer-optionp)
                              (upper integer-optionp)
                              (place typed-placep))
  :returns (ways static-way-listp)
  :short "The only way of a range pattern,
          given the bounds that it has, which belong to the range."
  (if (range-tested-p (typed-place->type place) lower upper)
      (static-ways-of-test place (place-test-kind-other))
    (list (static-way-empty))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fields of a place.

(define typed-place-tuple-types ((place typed-placep))
  :returns (types type-listp)
  :short "The types of the elements of a tuple at a place."
  (b* ((type (typed-place->type place)))
    (type-case type
               :tuple type.elements
               :otherwise nil)))

(define constructor-pattern-ways ((path rust$::path-in-expressionp)
                                  (place typed-placep)
                                  (env matching-envp))
  :returns (mv (found booleanp)
               (variantp booleanp)
               (variant stringp)
               (fields fieldsp)
               (ways static-way-listp))
  :short "What a struct or a variant that a pattern names says of a place:
          the constructor with its fields,
          and the test of the variant, if there is one."
  (b* (((matching-env env) env)
       ((mv found variantp name fields)
        (pattern-path-constructor path env.declarations))
       (type (typed-place->type place)))
    (mv found
        variantp
        name
        fields
        (if (and variantp (variant-tested-p type name env))
            (static-ways-of-test place (place-test-kind-variant))
          (list (static-way-empty))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(defrulel acl2-numberp-when-integerp
  (implies (integerp x)
           (acl2-numberp x)))

(defrulel integer-optionp-of-minus-1
  (implies (integerp x)
           (integer-optionp (+ -1 x))))

(defines static-pattern-ways
  :short "The ways in which patterns can match a place of a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is empty if the pattern is not one for the type of the place,
     or is not in R0.
     Each alternative gives ways of its own,
     and the parts of a pattern are combined
     in all the ways that they have."))
  :flag-local nil
  :ruler-extenders :all

  (define static-pattern-ways ((pattern rust$::patternp)
                               (place typed-placep)
                               (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::pattern-count pattern)
    (static-pattern-no-top-alt-list-ways (rust$::pattern->alternatives pattern)
                                         place
                                         env))

  (define static-pattern-no-top-alt-list-ways
    ((patterns rust$::pattern-no-top-alt-listp)
     (place typed-placep)
     (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (if (endp patterns)
        nil
      (append (static-pattern-no-top-alt-ways (car patterns) place env)
              (static-pattern-no-top-alt-list-ways (cdr patterns)
                                                   place
                                                   env))))

  (define static-pattern-no-top-alt-ways ((pattern rust$::pattern-no-top-altp)
                                          (place typed-placep)
                                          (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :literal-pattern
     (static-ways-of-literal pattern.negative pattern.literal place)
     :identifier-pattern
     (b* ((binding (make-place-binding
                    :name (rust$::identifier->name pattern.name)
                    :ref pattern.ref
                    :mut pattern.mut
                    :place place))
          (ways (rust$::pattern-no-top-alt-option-case
                 pattern.subpattern
                 :some (static-pattern-no-top-alt-ways pattern.subpattern.val
                                                       place
                                                       env)
                 :none (list (static-way-empty)))))
       (static-way-list-product ways (static-ways-of-binding binding)))
     :wildcard-pattern (list (static-way-empty))
     :reference-pattern
     (b* ((target (typed-place-dereference place))
          (target (if pattern.and-and
                      (typed-place-dereference target)
                    target)))
       (static-pattern-no-top-alt-ways pattern.pattern target env))
     :struct-pattern
     (b* (((mv found variantp variant fields ways)
           (constructor-pattern-ways pattern.path place env)))
       (and found
            (static-way-list-product
             ways
             (static-struct-pattern-field-list-ways pattern.fields
                                                    variantp
                                                    variant
                                                    fields
                                                    place
                                                    env))))
     :tuple-struct-pattern
     (b* (((mv found variantp variant fields ways)
           (constructor-pattern-ways pattern.path place env)))
       (and found
            (static-way-list-product
             ways
             (static-tuple-pattern-list-ways pattern.items
                                             0
                                             (fields-types fields)
                                             variantp
                                             variant
                                             place
                                             env))))
     :tuple-pattern
     (static-tuple-pattern-list-ways pattern.items
                                     0
                                     (typed-place-tuple-types place)
                                     nil
                                     ""
                                     place
                                     env)
     :grouped-pattern (static-pattern-ways pattern.pattern place env)
     :slice-pattern
     (b* ((type (typed-place->type place)))
       (type-case type
                  :array (static-slice-pattern-list-ways pattern.items
                                                         0
                                                         type.length
                                                         place
                                                         env)
                  :otherwise nil))
     :path-pattern
     (b* (((unless (rust$::path-expression-case pattern.path
                                                :path-in-expression))
           nil)
          (path (rust$::path-expression-path-in-expression->path pattern.path))
          ((mv found & & & ways) (constructor-pattern-ways path place env)))
       (and found ways))
     :range-exclusive-pattern
     (b* (((mv & lower) (range-pattern-bound-value pattern.lower))
          ((mv & upper) (range-pattern-bound-value pattern.upper)))
       (static-ways-of-range lower (1- upper) place))
     :range-inclusive-pattern
     (b* (((mv & lower) (range-pattern-bound-value pattern.lower))
          ((mv & upper) (range-pattern-bound-value pattern.upper)))
       (static-ways-of-range lower upper place))
     :range-from-pattern
     (b* (((mv & lower) (range-pattern-bound-value pattern.lower)))
       (static-ways-of-range lower nil place))
     :range-to-exclusive-pattern
     (b* (((mv & upper) (range-pattern-bound-value pattern.upper)))
       (static-ways-of-range nil (1- upper) place))
     :range-to-inclusive-pattern
     (b* (((mv & upper) (range-pattern-bound-value pattern.upper)))
       (static-ways-of-range nil upper place))
     :otherwise nil))

  (define static-tuple-pattern-list-ways ((patterns rust$::pattern-listp)
                                          (index natp)
                                          (types type-listp)
                                          (variantp booleanp)
                                          (variant stringp)
                                          (place typed-placep)
                                          (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::pattern-list-count patterns)
    :short "The ways of the items of a tuple or tuple struct pattern,
            with at most one @('..'), for the fields from an index on."
    (b* ((index (lnfix index))
         ((when (endp patterns)) (list (static-way-empty)))
         ((when (pattern-rest-p (car patterns)))
          (static-tuple-pattern-list-ways (cdr patterns)
                                          (nfix (- (len types)
                                                   (len (cdr patterns))))
                                          types
                                          variantp
                                          variant
                                          place
                                          env)))
      (static-way-list-product
       (static-pattern-ways
        (car patterns)
        (typed-place-field variantp variant index types place)
        env)
       (static-tuple-pattern-list-ways (cdr patterns)
                                       (1+ index)
                                       types
                                       variantp
                                       variant
                                       place
                                       env))))

  (define static-slice-pattern-list-ways ((patterns rust$::pattern-listp)
                                          (index natp)
                                          (count natp)
                                          (place typed-placep)
                                          (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::pattern-list-count patterns)
    :short "The ways of the items of a slice pattern,
            with at most one @('..') or binding of @('..'),
            for the elements of an array from an index on, up to its length."
    (b* ((index (lnfix index))
         ((when (endp patterns)) (list (static-way-empty)))
         ((mv rest-binding name ref mut) (pattern-rest-binding (car patterns)))
         ((when (or rest-binding (pattern-rest-p (car patterns))))
          (b* ((next (nfix (- (lnfix count) (len (cdr patterns)))))
               (ways (static-slice-pattern-list-ways (cdr patterns)
                                                     next
                                                     count
                                                     place
                                                     env))
               ((unless rest-binding) ways)
               (elements (typed-place-elements index
                                               (nfix (- next index))
                                               place)))
            (static-way-list-product
             (static-ways-of-binding (make-place-binding :name name
                                                         :ref ref
                                                         :mut mut
                                                         :place elements))
             ways)))
         (step (static-step-part (pointer-step-element index))))
      (static-way-list-product
       (static-pattern-ways (car patterns) (typed-place-element step place) env)
       (static-slice-pattern-list-ways (cdr patterns)
                                       (1+ index)
                                       count
                                       place
                                       env))))

  (define static-struct-pattern-field-ways
    ((field rust$::struct-pattern-fieldp)
     (variantp booleanp)
     (variant stringp)
     (fields fieldsp)
     (place typed-placep)
     (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::struct-pattern-field-count field)
    :short "The ways of a field of a struct pattern."
    (b* ((types (fields-types fields)))
      (rust$::struct-pattern-field-case
       field
       :tuple-index
       (b* ((index? (tuple-index-value field.index))
            ((unless index?) nil))
         (static-pattern-ways
          field.pattern
          (typed-place-field variantp variant index? types place)
          env))
       :identifier
       (b* ((index? (fields-named-index (rust$::identifier->name field.name)
                                        fields))
            ((unless index?) nil))
         (static-pattern-ways
          field.pattern
          (typed-place-field variantp variant index? types place)
          env))
       :shorthand
       (b* ((name (rust$::identifier->name field.name))
            (index? (fields-named-index name fields))
            ((unless index?) nil))
         (static-ways-of-binding
          (make-place-binding
           :name name
           :ref field.ref
           :mut field.mut
           :place (typed-place-field variantp variant index? types place))))
       :tuple-index-shorthand nil)))

  (define static-struct-pattern-field-list-ways
    ((patterns rust$::struct-pattern-field-listp)
     (variantp booleanp)
     (variant stringp)
     (fields fieldsp)
     (place typed-placep)
     (env matching-envp))
    :returns (ways static-way-listp)
    :measure (rust$::struct-pattern-field-list-count patterns)
    :short "The ways of some fields of a struct pattern."
    (if (endp patterns)
        (list (static-way-empty))
      (static-way-list-product
       (static-struct-pattern-field-ways (car patterns)
                                         variantp
                                         variant
                                         fields
                                         place
                                         env)
       (static-struct-pattern-field-list-ways (cdr patterns)
                                              variantp
                                              variant
                                              fields
                                              place
                                              env))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual static-pattern-ways))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; When all tests may fail.

(define place-test-list-only-booleans-p ((tests place-test-listp))
  :returns (yes/no booleanp)
  :short "Check if all tests are for booleans."
  (or (endp tests)
      (b* (((place-test test) (car tests)))
        (and (place-test-kind-case test.kind :boolean)
             (place-test-list-only-booleans-p (cdr tests))))))

(define place-test-list-find ((place static-placep) (tests place-test-listp))
  :returns (kind place-test-kind-p)
  :short "The kind of the test of a place, among some tests,
          or the kind @(':other') if there is none."
  (b* (((when (endp tests)) (place-test-kind-other))
       ((place-test test) (car tests)))
    (if (equal test.place (static-place-fix place))
        test.kind
      (place-test-list-find place (cdr tests)))))

(define static-way-failures ((tests place-test-listp)
                             (values place-test-listp))
  :returns (failures place-test-list-listp)
  :short "How one of some tests for booleans can fail,
          given the values that are known of some places."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each result is the known values with what makes a test fail.
     A known value is given by the test that succeeds for it."))
  (b* (((when (endp tests)) nil)
       (values (place-test-list-fix values))
       ((place-test test) (car tests))
       (value (and (place-test-kind-case test.kind :boolean)
                   (place-test-kind-boolean->value test.kind)))
       (known (place-test-list-find test.place values))
       (rest (static-way-failures (cdr tests) values)))
    (place-test-kind-case
     known
     :boolean (if (equal known.value value)
                  rest
                (cons values rest))
     :otherwise (cons (cons (make-place-test
                             :place test.place
                             :kind (place-test-kind-boolean (not value)))
                            values)
                      rest))))

(define static-way-failures-all ((tests place-test-listp)
                                 (values-list place-test-list-listp))
  :returns (failures place-test-list-listp)
  :short "How one of some tests for booleans can fail,
          for each of some possible known values."
  (if (endp values-list)
      nil
    (append (static-way-failures tests (car values-list))
            (static-way-failures-all tests (cdr values-list))))
  :prepwork
  ((defrulel true-listp-when-place-test-list-listp
     (implies (place-test-list-listp x)
              (true-listp x)))))

(define static-way-list-failures ((ways static-way-listp)
                                  (values-list place-test-list-listp))
  :returns (failures place-test-list-listp)
  :short "How all of some ways of matching can fail,
          for each of some possible known values."
  (b* (((when (endp ways)) (place-test-list-list-fix values-list))
       ((static-way way) (car ways)))
    (static-way-list-failures
     (cdr ways)
     (if (place-test-list-only-booleans-p way.tests)
         (static-way-failures-all way.tests values-list)
       values-list))))

(define static-way-list-may-fail-p ((ways static-way-listp))
  :returns (yes/no booleanp)
  :short "Check if all of some ways of matching may fail,
          as far as rustc knows."
  :long
  (xdoc::topstring
   (xdoc::p
    "The patterns of a @('match') match every value (see @(see exhaustiveness)).
     But the code that rustc makes of the tests goes on
     where all the tests of a place for variants, or for integers, have failed,
     also if they are for all the variants or for all the integers.
     Only the tests of a place for @('true') and for @('false')
     do not both fail.
     So the ways with other tests may all fail,
     and the ways with tests for booleans only may fail
     if some values of the places make each of them fail."))
  (consp (static-way-list-failures ways (list nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What a guard may not change.

(define static-place-references ((place static-placep))
  :returns (places static-place-setp)
  :short "The places of the references through which a place goes."
  (b* (((static-place place) place))
    (static-place-references-aux place.variable nil place.steps))
  :prepwork
  ((define static-place-references-aux ((var stack-variablep)
                                        (before static-step-listp)
                                        (after static-step-listp))
     :returns (places static-place-setp)
     :parents (static-place-references)
     :short "This is for the steps after some others."
     (b* (((when (endp after)) nil)
          (before (static-step-list-fix before))
          (step (static-step-fix (car after)))
          (rest (static-place-references-aux var
                                             (append before (list step))
                                             (cdr after))))
       (if (static-step-case step :dereference)
           (set::insert (make-static-place :variable var :steps before) rest)
         rest))
     :hooks nil
     :verify-guards :after-returns)))

(define static-way-guarded-places ((way static-wayp))
  :returns (places static-place-setp)
  :short "The places that a guard may not change,
          because of one of the ways in which an arm can match."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the places that are tested,
     the references through which they go,
     and those through which the places that are bound go.
     Otherwise a guard could change what an earlier arm has tested,
     so that no arm matches;
     or a name could be another place in the guard than in the body."))
  (b* (((static-way way) way))
    (set::union (place-test-list-guarded-places way.tests)
                (place-binding-list-guarded-places way.bindings)))
  :prepwork
  ((define place-test-list-guarded-places ((tests place-test-listp))
     :returns (places static-place-setp)
     :parents (static-way-guarded-places)
     :short "The places that are tested, and the references to them."
     (b* (((when (endp tests)) nil)
          ((place-test test) (car tests)))
       (set::insert test.place
                    (set::union (static-place-references test.place)
                                (place-test-list-guarded-places (cdr tests)))))
     :verify-guards :after-returns)
   (define place-binding-list-guarded-places ((bindings place-binding-listp))
     :returns (places static-place-setp)
     :parents (static-way-guarded-places)
     :short "The references to the places that are bound."
     (b* (((when (endp bindings)) nil)
          ((place-binding binding) (car bindings)))
       (set::union (static-place-references
                    (typed-place->place binding.place))
                   (place-binding-list-guarded-places (cdr bindings))))
     :verify-guards :after-returns)))

(define static-way-list-guarded-places ((ways static-way-listp))
  :returns (places static-place-setp)
  :short "The places that a guard may not change,
          because of one of some ways of matching."
  (if (endp ways)
      nil
    (set::union (static-way-guarded-places (car ways))
                (static-way-list-guarded-places (cdr ways))))
  :verify-guards :after-returns)
