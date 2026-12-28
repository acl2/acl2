; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "operations")
(include-book "../types/patterns")

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nth" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ matching
  :parents (dynamic-semantics)
  :short "How patterns match places in memory."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern is matched against a place, not a value:
     a binding by @('ref') is a pointer to a part of the place,
     and a binding by value copies only the part that it binds ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/patterns.html"
                 "Reference: Patterns")
    "].
     The pattern @('_') does not read the place.
     The patterns are those of an elaborated crate,
     in which the default binding modes are written.")
   (xdoc::p
    "A pattern with @('|') can match in more than one way,
     which matters where an arm of a @('match') has a guard:
     the guard is evaluated for each way, until it gives @('true') ["
    (xdoc::ahref
     "https://doc.rust-lang.org/1.100.0/reference/expressions/match-expr.html"
     "Reference: Match expressions, Match guards")
    "].
     So matching gives the list of the ways, each with its bindings.
     The ways are in the order in which rustc 1.87.0 and 1.100.0 try them:
     the alternatives in their order,
     and for a pattern with parts,
     the ways of a part for each way of the part before it,
     where the parts are in the order in which they are written.
     For example, @('((x, _) | (_, x), (y, _) | (_, y))')
     matches @('((1, 2), (3, 4))') in four ways,
     whose bindings of @('x') and @('y') are
     1 and 3, 1 and 4, 2 and 3, and 2 and 4.
     Two alternatives that match without bindings are two ways.")
   (xdoc::p
    "In a slice pattern with @('..'),
     rustc takes the parts after the @('..') from the last to the first:
     @('[.., (x, _) | (_, x), (y, _) | (_, y)]')
     matches @('[(1, 2), (3, 4)]') with the bindings
     1 and 3, 2 and 3, 1 and 4, and 2 and 4.
     The Reference does not say in what order the ways are tried."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::defprod pattern-binding
  :short "Fixtype of the bindings that a pattern makes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A binding has the name of the local,
     whether it is by @('ref') or @('ref mut'),
     and a pointer to the place that it binds.
     The local is that pointer, or else a copy of the value there."))
  ((name string)
   (ref bool)
   (pointer pointer))
  :pred pattern-bindingp)

(fty::deflist pattern-binding-list
  :short "Fixtype of lists of bindings that a pattern makes."
  :elt-type pattern-binding
  :true-listp t
  :elementp-of-nil nil
  :pred pattern-binding-listp)

(fty::deflist pattern-way-list
  :short "Fixtype of lists of the ways in which a pattern matches,
          each with the bindings that it makes."
  :elt-type pattern-binding-list
  :true-listp t
  :elementp-of-nil t
  :pred pattern-way-listp)

(fty::defoption range-bound-option
  rust$::range-pattern-bound
  :short "Fixtype of optional bounds of range patterns."
  :pred range-bound-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Ways.

(define pattern-way-exists-p ((ways pattern-way-listp))
  :returns (yes/no booleanp)
  :short "Check if there is a way, that is, if the pattern matches."
  (consp ways))

(define pattern-ways-of-test ((yes/no booleanp))
  :returns (ways pattern-way-listp)
  :short "The ways of a pattern without bindings:
          one if it matches, and none if it does not."
  (if yes/no (list nil) nil))

(define pattern-way-list-add ((bindings pattern-binding-listp)
                              (ways pattern-way-listp))
  :returns (new-ways pattern-way-listp)
  :short "Add some bindings before those of each way."
  (if (endp ways)
      nil
    (cons (append (pattern-binding-list-fix bindings)
                  (pattern-binding-list-fix (car ways)))
          (pattern-way-list-add bindings (cdr ways)))))

(define pattern-way-list-product ((ways1 pattern-way-listp)
                                  (ways2 pattern-way-listp))
  :returns (ways pattern-way-listp)
  :short "The ways of two parts of a pattern,
          given the ways of each part."
  (if (endp ways1)
      nil
    (append (pattern-way-list-add (car ways1) ways2)
            (pattern-way-list-product (cdr ways1) ways2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places.

(define pointer-extend ((step pointer-stepp) (pointer pointerp))
  :returns (new-pointer pointerp)
  :short "The pointer to a part of the place that a pointer points to."
  (change-pointer pointer
                  :path (cons (pointer-step-fix step)
                              (pointer->path pointer))))

(define pointer-to-field ((variantp booleanp)
                          (variant stringp)
                          (index natp)
                          (pointer pointerp))
  :returns (new-pointer pointerp)
  :short "The pointer to a field of a variant, or of a tuple or a struct."
  (pointer-extend (if variantp
                      (make-pointer-step-variant-field :variant variant
                                                       :index index)
                    (pointer-step-field index))
                  pointer))

(define memory-read-pointer ((pointer pointerp) (mem memoryp))
  :returns (mv (stop? stop-optionp) (new-pointer pointerp))
  :short "Read a pointer that a pointer points to."
  (b* (((mv stop? val) (memory-read pointer mem))
       ((when stop?) (mv stop? (pointer-fix pointer))))
    (val-case val
              :pointer (mv nil val.pointer)
              :otherwise (mv (stop-stuck "a dereference of a non-pointer")
                             (pointer-fix pointer)))))

(define memory-read-tuple-count ((pointer pointerp) (mem memoryp))
  :returns (mv (stop? stop-optionp) (count natp))
  :short "The number of the elements of the tuple that a pointer points to."
  (b* (((mv stop? val) (memory-read pointer mem))
       ((when stop?) (mv stop? 0)))
    (val-case val
              :tuple (mv nil (len val.elements))
              :otherwise (mv (stop-stuck "a tuple pattern for a non-tuple")
                             0))))

(define memory-read-array-length ((pointer pointerp) (mem memoryp))
  :returns (mv (stop? stop-optionp) (length natp))
  :short "The length of the array that a pointer points to."
  (b* (((mv stop? val) (memory-read pointer mem))
       ((when stop?) (mv stop? 0)))
    (val-case val
              :array (mv nil (len val.elements))
              :otherwise (mv (stop-stuck "a slice pattern for a non-array")
                             0))))

(define memory-read-constructor ((path rust$::path-in-expressionp)
                                 (pointer pointerp)
                                 (mem memoryp)
                                 (env typing-envp))
  :returns (mv (stop? stop-optionp)
               (matches booleanp)
               (variantp booleanp)
               (variant stringp)
               (count natp)
               (fields fieldsp))
  :short "Compare the value that a pointer points to
          with the struct or the variant that the path of a pattern names."
  :long
  (xdoc::topstring
   (xdoc::p
    "The results are whether it is of the struct or the variant;
     whether the path names a variant, and its name;
     and the number of the fields of the value, and their declaration.
     It is stuck if the value is not of the struct or of the enumeration."))
  (b* (((mv found variantp variant fields) (pattern-path-constructor path env))
       ((mv & type &) (path-in-expression-item path env))
       (stuck (stop-stuck "a pattern for a value of another type"))
       ((unless found) (mv stuck nil variantp variant 0 fields))
       ((mv stop? val) (memory-read pointer mem))
       ((when stop?) (mv stop? nil variantp variant 0 fields)))
    (val-case
     val
     :struct (if (and (not variantp)
                      (type-case type :struct)
                      (equal val.name (type-struct->name type)))
                 (mv nil t variantp variant (len val.fields) fields)
               (mv stuck nil variantp variant 0 fields))
     :variant (if (and variantp
                       (type-case type :enum)
                       (equal val.enum (type-enum->name type)))
                  (mv nil
                      (equal val.name variant)
                      variantp
                      variant
                      (len val.fields)
                      fields)
                (mv stuck nil variantp variant 0 fields))
     :otherwise (mv stuck nil variantp variant 0 fields))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals and ranges.

(define comparison-holds ((op rust$::comparison-operatorp)
                          (left valp)
                          (right valp))
  :returns (mv (stop? stop-optionp) (yes/no booleanp))
  :short "Check if a comparison holds."
  (b* (((mv stop? val) (eval-comparison op left right))
       ((when stop?) (mv stop? nil)))
    (mv nil (val-case val :bool val.value :otherwise nil))))

(define literal-pattern-ways ((negative booleanp)
                              (literal rust$::literalp)
                              (pointer pointerp)
                              (mem memoryp))
  :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
  :short "The ways of a literal pattern."
  (b* (((mv stop? literal) (literal-val negative literal))
       ((when stop?) (mv stop? nil))
       ((mv stop? val) (memory-read pointer mem))
       ((when stop?) (mv stop? nil))
       ((mv stop? yes/no)
        (comparison-holds (rust$::comparison-operator-eq) val literal)))
    (mv stop? (pattern-ways-of-test yes/no))))

(define range-pattern-bound-holds ((op rust$::comparison-operatorp)
                                   (val valp)
                                   (bound rust$::range-pattern-boundp))
  :returns (mv (stop? stop-optionp) (yes/no booleanp))
  :short "Check if a value compares with a bound of a range pattern,
          which is an integer or a character."
  (rust$::range-pattern-bound-case
   bound
   :literal (b* (((mv stop? literal) (literal-val bound.negative bound.literal))
                 ((when stop?) (mv stop? nil))
                 ((when (val-case literal :bool))
                  (mv (stop-stuck "a range with a boolean as a bound") nil)))
              (comparison-holds op val literal))
   :path-expression (mv (stop-stuck "a range with a path as a bound") nil)))

(define range-pattern-ways ((lower? range-bound-optionp)
                            (upper? range-bound-optionp)
                            (inclusive booleanp)
                            (pointer pointerp)
                            (mem memoryp))
  :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
  :short "The ways of a range pattern,
          from @('lower?') (if any) to @('upper?') (if any),
          which is included if @('inclusive')."
  (b* (((mv stop? val) (memory-read pointer mem))
       ((when stop?) (mv stop? nil))
       ((mv stop? above)
        (range-bound-option-case
         lower?
         :some (range-pattern-bound-holds (rust$::comparison-operator-ge)
                                          val
                                          lower?.val)
         :none (mv nil t)))
       ((when stop?) (mv stop? nil))
       ((mv stop? below)
        (range-bound-option-case
         upper?
         :some (range-pattern-bound-holds
                (if inclusive
                    (rust$::comparison-operator-le)
                  (rust$::comparison-operator-lt))
                val
                upper?.val)
         :none (mv nil t))))
    (mv stop? (pattern-ways-of-test (and above below)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

; For the guards of the appends of ways.

(defrulel true-listp-when-pattern-way-listp
  (implies (pattern-way-listp x)
           (true-listp x)))

(defines pattern-ways
  :short "The ways in which patterns match a place."
  :long
  (xdoc::topstring
   (xdoc::p
    "The place is given by a pointer.
     The result is a stop if reading the place is undefined behavior,
     or if the pattern is not one for the type of the place.
     The parts of a pattern are matched from left to right,
     and those after a part that does not match are not looked at.
     All alternatives are matched, although a guard may accept the first:
     this makes a difference only for undefined behavior."))
  :flag-local nil
  :ruler-extenders :all

  (define pattern-ways ((pattern rust$::patternp)
                        (pointer pointerp)
                        (mem memoryp)
                        (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-ways (rust$::pattern->alternatives pattern)
                                  pointer
                                  mem
                                  env))

  (define pattern-no-top-alt-list-ways
    ((patterns rust$::pattern-no-top-alt-listp)
     (pointer pointerp)
     (mem memoryp)
     (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (b* (((when (endp patterns)) (mv nil nil))
         ((mv stop? ways)
          (pattern-no-top-alt-ways (car patterns) pointer mem env))
         ((when stop?) (mv stop? nil))
         ((mv stop? more-ways)
          (pattern-no-top-alt-list-ways (cdr patterns) pointer mem env))
         ((when stop?) (mv stop? nil)))
      (mv nil (append ways more-ways))))

  (define pattern-no-top-alt-ways ((pattern rust$::pattern-no-top-altp)
                                   (pointer pointerp)
                                   (mem memoryp)
                                   (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :literal-pattern
     (literal-pattern-ways pattern.negative pattern.literal pointer mem)
     :identifier-pattern
     (b* ((binding (make-pattern-binding
                    :name (rust$::identifier->name pattern.name)
                    :ref pattern.ref
                    :pointer pointer))
          ((mv stop? ways)
           (rust$::pattern-no-top-alt-option-case
            pattern.subpattern
            :some (pattern-no-top-alt-ways pattern.subpattern.val
                                           pointer
                                           mem
                                           env)
            :none (mv nil (list nil)))))
       (mv stop? (pattern-way-list-add (list binding) ways)))
     :wildcard-pattern (mv nil (list nil))
     :rest-pattern (mv (stop-stuck "a pattern .. that is not in a list") nil)
     :reference-pattern
     (b* (((mv stop? target) (memory-read-pointer pointer mem))
          ((when stop?) (mv stop? nil))
          ((mv stop? target) (if pattern.and-and
                                 (memory-read-pointer target mem)
                               (mv nil target)))
          ((when stop?) (mv stop? nil)))
       (pattern-no-top-alt-ways pattern.pattern target mem env))
     :struct-pattern
     (b* (((mv stop? matches variantp variant count fields)
           (memory-read-constructor pattern.path pointer mem env))
          ((when stop?) (mv stop? nil))
          ((unless matches) (mv nil nil)))
       (struct-pattern-field-list-ways pattern.fields
                                       variantp
                                       variant
                                       count
                                       fields
                                       pointer
                                       mem
                                       env))
     :tuple-struct-pattern
     (b* (((mv stop? matches variantp variant count &)
           (memory-read-constructor pattern.path pointer mem env))
          ((when stop?) (mv stop? nil))
          ((unless matches) (mv nil nil)))
       (tuple-pattern-list-ways pattern.items
                                0
                                count
                                variantp
                                variant
                                pointer
                                mem
                                env))
     :tuple-pattern
     (b* (((mv stop? count) (memory-read-tuple-count pointer mem))
          ((when stop?) (mv stop? nil)))
       (tuple-pattern-list-ways pattern.items 0 count nil "" pointer mem env))
     :grouped-pattern (pattern-ways pattern.pattern pointer mem env)
     :slice-pattern
     (b* (((mv stop? count) (memory-read-array-length pointer mem))
          ((when stop?) (mv stop? nil)))
       (slice-pattern-list-ways pattern.items 0 count nil pointer mem env))
     :path-pattern
     (b* (((unless (rust$::path-expression-case pattern.path
                                                :path-in-expression))
           (mv (stop-stuck "a pattern with a qualified path") nil))
          ((mv stop? matches & & count &)
           (memory-read-constructor
            (rust$::path-expression-path-in-expression->path pattern.path)
            pointer
            mem
            env))
          ((when stop?) (mv stop? nil)))
       (mv nil (pattern-ways-of-test (and matches (equal count 0)))))
     :macro-invocation (mv (stop-stuck "a macro invocation") nil)
     :range-exclusive-pattern
     (range-pattern-ways pattern.lower pattern.upper nil pointer mem)
     :range-inclusive-pattern
     (range-pattern-ways pattern.lower pattern.upper t pointer mem)
     :range-from-pattern
     (range-pattern-ways pattern.lower nil t pointer mem)
     :range-to-exclusive-pattern
     (range-pattern-ways nil pattern.upper nil pointer mem)
     :range-to-inclusive-pattern
     (range-pattern-ways nil pattern.upper t pointer mem)
     :obsolete-range-pattern (mv (stop-stuck "a range with ...") nil)))

  (define tuple-pattern-list-ways ((patterns rust$::pattern-listp)
                                   (index natp)
                                   (count natp)
                                   (variantp booleanp)
                                   (variant stringp)
                                   (pointer pointerp)
                                   (mem memoryp)
                                   (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::pattern-list-count patterns)
    :short "The ways of the items of a tuple or tuple struct pattern,
            with at most one @('..'),
            for the fields from an index on, up to the number of the fields."
    (b* ((index (lnfix index))
         (count (lnfix count))
         (stuck (stop-stuck "a pattern for another number of fields"))
         ((when (endp patterns))
          (if (equal index count) (mv nil (list nil)) (mv stuck nil)))
         ((when (pattern-rest-p (car patterns)))
          (b* ((after (len (cdr patterns)))
               ((unless (<= (+ index after) count)) (mv stuck nil)))
            (tuple-pattern-list-ways (cdr patterns)
                                     (- count after)
                                     count
                                     variantp
                                     variant
                                     pointer
                                     mem
                                     env)))
         ((unless (< index count)) (mv stuck nil))
         ((mv stop? ways)
          (pattern-ways (car patterns)
                        (pointer-to-field variantp variant index pointer)
                        mem
                        env))
         ((when stop?) (mv stop? nil))
         ((unless (pattern-way-exists-p ways)) (mv nil nil))
         ((mv stop? more-ways)
          (tuple-pattern-list-ways (cdr patterns)
                                   (1+ index)
                                   count
                                   variantp
                                   variant
                                   pointer
                                   mem
                                   env))
         ((when stop?) (mv stop? nil)))
      (mv nil (pattern-way-list-product ways more-ways))))

  (define slice-pattern-list-ways ((patterns rust$::pattern-listp)
                                   (index natp)
                                   (count natp)
                                   (after-rest booleanp)
                                   (pointer pointerp)
                                   (mem memoryp)
                                   (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::pattern-list-count patterns)
    :short "The ways of the items of a slice pattern,
            with at most one @('..') or binding of @('..'),
            for the elements of an array from an index on, up to its length;
            the items are after the @('..') or not."
    (b* ((index (lnfix index))
         (count (lnfix count))
         (stuck (stop-stuck "a pattern for an array of another length"))
         ((when (endp patterns))
          (if (equal index count) (mv nil (list nil)) (mv stuck nil)))
         ((mv rest-binding name ref &) (pattern-rest-binding (car patterns)))
         ((when (or rest-binding
                    (pattern-rest-p (car patterns))))
          (b* ((after (len (cdr patterns)))
               ((unless (<= (+ index after) count)) (mv stuck nil))
               (next (- count after))
               ((mv stop? ways)
                (slice-pattern-list-ways (cdr patterns)
                                         next
                                         count
                                         t
                                         pointer
                                         mem
                                         env))
               ((unless rest-binding) (mv stop? ways))
               (binding (make-pattern-binding
                         :name name
                         :ref ref
                         :pointer (pointer-extend
                                   (make-pointer-step-elements
                                    :start index
                                    :length (- next index))
                                   pointer))))
            (mv stop? (pattern-way-list-add (list binding) ways))))
         ((unless (< index count)) (mv stuck nil))
         ((mv stop? ways)
          (pattern-ways (car patterns)
                        (pointer-extend (pointer-step-element index) pointer)
                        mem
                        env))
         ((when stop?) (mv stop? nil))
         ((unless (pattern-way-exists-p ways)) (mv nil nil))
         ((mv stop? more-ways)
          (slice-pattern-list-ways (cdr patterns)
                                   (1+ index)
                                   count
                                   after-rest
                                   pointer
                                   mem
                                   env))
         ((when stop?) (mv stop? nil)))
      (mv nil
          (if after-rest
              (pattern-way-list-product more-ways ways)
            (pattern-way-list-product ways more-ways)))))

  (define struct-pattern-field-ways ((field rust$::struct-pattern-fieldp)
                                     (variantp booleanp)
                                     (variant stringp)
                                     (count natp)
                                     (fields fieldsp)
                                     (pointer pointerp)
                                     (mem memoryp)
                                     (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::struct-pattern-field-count field)
    :short "The ways of a field of a struct pattern,
            given the number of the fields of the value
            and their declaration."
    (b* ((stuck (stop-stuck "a pattern for a field that does not exist")))
      (rust$::struct-pattern-field-case
       field
       :tuple-index
       (b* ((index? (tuple-index-value field.index))
            ((unless (and index? (< index? (lnfix count)))) (mv stuck nil)))
         (pattern-ways field.pattern
                       (pointer-to-field variantp variant index? pointer)
                       mem
                       env))
       :identifier
       (b* ((index? (fields-named-index (rust$::identifier->name field.name)
                                        fields))
            ((unless (and index? (< index? (lnfix count)))) (mv stuck nil)))
         (pattern-ways field.pattern
                       (pointer-to-field variantp variant index? pointer)
                       mem
                       env))
       :shorthand
       (b* ((name (rust$::identifier->name field.name))
            (index? (fields-named-index name fields))
            ((unless (and index? (< index? (lnfix count)))) (mv stuck nil))
            (binding (make-pattern-binding
                      :name name
                      :ref field.ref
                      :pointer (pointer-to-field variantp
                                                 variant
                                                 index?
                                                 pointer))))
         (mv nil (pattern-way-list-add (list binding) (list nil))))
       :tuple-index-shorthand (mv stuck nil))))

  (define struct-pattern-field-list-ways
    ((patterns rust$::struct-pattern-field-listp)
     (variantp booleanp)
     (variant stringp)
     (count natp)
     (fields fieldsp)
     (pointer pointerp)
     (mem memoryp)
     (env typing-envp))
    :returns (mv (stop? stop-optionp) (ways pattern-way-listp))
    :measure (rust$::struct-pattern-field-list-count patterns)
    :short "The ways of some fields of a struct pattern."
    (b* (((when (endp patterns)) (mv nil (list nil)))
         ((mv stop? ways)
          (struct-pattern-field-ways (car patterns)
                                     variantp
                                     variant
                                     count
                                     fields
                                     pointer
                                     mem
                                     env))
         ((when stop?) (mv stop? nil))
         ((unless (pattern-way-exists-p ways)) (mv nil nil))
         ((mv stop? more-ways)
          (struct-pattern-field-list-ways (cdr patterns)
                                          variantp
                                          variant
                                          count
                                          fields
                                          pointer
                                          mem
                                          env))
         ((when stop?) (mv stop? nil)))
      (mv nil (pattern-way-list-product ways more-ways))))

  :verify-guards nil ; done below

  ///

  (verify-guards pattern-ways
    :hints (("Goal" :in-theory (enable natp))))

  (fty::deffixequiv-mutual pattern-ways))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Agreement with the check of exhaustiveness.

(defines val-represents
  :short "Check if a value, in a memory, is one that a @(tsee match-value)
          stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The check of exhaustiveness (see @(see exhaustiveness))
     is about values without pointers:
     a reference is a reference to a value, not to a place.
     So the memory is needed to compare the two kinds of values.
     Nothing in a memory is the invalid value.")
   (xdoc::p
    "A value can have a reference to a place that cannot be read,
     such as a place in an allocation that has been freed.
     Any match value stands for what is in such a place:
     matching a pattern that reads the place stops,
     and whether another pattern matches does not depend on it.
     For example, @('match (r, true) { (_, b) => b }') has a way
     when the allocation that @('r') points into has been freed."))

  (define val-represents-p ((val valp) (v match-valuep) (mem memoryp))
    :returns (yes/no booleanp)
    :measure (match-value-count v)
    (match-value-case
     v
     :integer (val-case val
                        :int (equal val.value v.value)
                        :char (equal val.code v.value)
                        :otherwise nil)
     :bool (val-case val
                     :bool (equal val.value v.value)
                     :otherwise nil)
     :tuple (val-case val
                      :tuple (val-list-represents-p val.elements v.elements mem)
                      :array (val-list-represents-p val.elements v.elements mem)
                      :struct (val-list-represents-p val.fields v.elements mem)
                      :otherwise nil)
     :variant (val-case val
                        :variant (and (equal val.name v.name)
                                      (val-list-represents-p val.fields
                                                             v.fields
                                                             mem))
                        :otherwise nil)
     :reference (val-case val
                          :pointer (b* (((mv stop? target)
                                         (memory-read val.pointer mem))
                                        ((when stop?) t))
                                     (val-represents-p target v.value mem))
                          :otherwise nil)
     :invalid nil))

  (define val-list-represents-p ((vals val-listp)
                                 (vs match-value-listp)
                                 (mem memoryp))
    :returns (yes/no booleanp)
    :measure (match-value-list-count vs)
    (if (endp vs)
        (endp vals)
      (and (consp vals)
           (val-represents-p (car vals) (car vs) mem)
           (val-list-represents-p (cdr vals) (cdr vs) mem))))

  ///

  (fty::deffixequiv-mutual val-represents))

(define pointer-represents-p ((pointer pointerp)
                              (v match-valuep)
                              (mem memoryp))
  :returns (yes/no booleanp)
  :short "Check if a pointer points to a value
          that a @(tsee match-value) stands for,
          or to a place that cannot be read (see @(tsee val-represents-p))."
  (b* (((mv stop? val) (memory-read pointer mem))
       ((when stop?) t))
    (val-represents-p val v mem)))

;;;;;;;;;;;;;;;;;;;;

; The places of the parts of a value.

; The rules about lists introduce it.
(local (in-theory (enable fix)))

(local
 (define step-with-index ((index natp) (step pointer-stepp))
   :returns (new-step pointer-stepp)
   (pointer-step-case step
                      :element (pointer-step-element index)
                      :elements (pointer-step-element index)
                      :field (pointer-step-field index)
                      :variant-field (make-pointer-step-variant-field
                                      :variant step.variant
                                      :index index))))

(local
 (define first-field-step ((variantp booleanp) (variant stringp))
   :returns (step pointer-stepp)
   (if variantp
       (make-pointer-step-variant-field :variant variant :index 0)
     (pointer-step-field 0))))

; The values of a list are those of the parts from an index on.

(local
 (define parts-represent-p ((index natp)
                            (vs match-value-listp)
                            (step pointer-stepp)
                            (pointer pointerp)
                            (mem memoryp))
   :returns (yes/no booleanp)
   (or (endp vs)
       (and (pointer-represents-p (pointer-extend (step-with-index index step)
                                                  pointer)
                                  (car vs)
                                  mem)
            (parts-represent-p (1+ (lnfix index))
                               (cdr vs)
                               step
                               pointer
                               mem)))
   :measure (len vs)
   :hooks nil))

(defrulel memory-read-of-pointer-extend
  (equal (memory-read (pointer-extend step pointer) mem)
         (b* (((mv stop? val) (memory-read pointer mem)))
           (if stop?
               (mv stop? (val-unit))
             (val-step val step))))
  :enable (memory-read pointer-extend val-at-path))

(defruledl pointer-to-field-as-pointer-extend
  (equal (pointer-to-field variantp variant index pointer)
         (pointer-extend (step-with-index index
                                          (first-field-step variantp variant))
                         pointer))
  :enable (pointer-to-field step-with-index first-field-step))

(defruledl pointer-step-element-as-step-with-index
  (equal (pointer-step-element index)
         (step-with-index index (pointer-step-element 0)))
  :enable step-with-index)

(defrulel val-step-of-step-with-index
  (b* (((mv stop? vals &) (val-step-fields val step)))
    (implies (and (not stop?)
                  (natp index)
                  (< index (len vals)))
             (equal (val-step val (step-with-index index step))
                    (mv nil (val-fix (nth index vals))))))
  :enable (val-step val-step-fields step-with-index)
  :prep-lemmas
  ((defrule val-list-nth-when-less
     (implies (and (natp index)
                   (< index (len vals)))
              (equal (val-list-nth index vals)
                     (val-fix (nth index vals))))
     :induct t
     :enable val-list-nth)
   (defrule nth-when-val-listp
     (implies (and (val-listp vals)
                   (natp index)
                   (< index (len vals)))
              (nth index vals))
     :use (:instance valp-of-nth-when-val-listp (acl2::n index) (acl2::x vals))
     :disable valp-of-nth-when-val-listp)))

(defruledl parts-represent-p-when-val-list-represents-p
  (b* (((mv stop? val) (memory-read pointer mem))
       ((mv step-stop? vals &) (val-step-fields val step)))
    (implies (and (not stop?)
                  (not step-stop?)
                  (natp index)
                  (val-list-represents-p (nthcdr index vals) vs mem))
             (parts-represent-p index vs step pointer mem)))
  :induct (parts-represent-p index vs step pointer mem)
  :expand ((:free (vals) (val-list-represents-p vals vs mem)))
  :enable (parts-represent-p
           pointer-represents-p
           acl2::cdr-of-nthcdr))

(defrulel pointer-represents-p-of-part
  (implies (and (parts-represent-p index vs step pointer mem)
                (natp index)
                (natp i)
                (< i (len vs)))
           (pointer-represents-p (pointer-extend (step-with-index (+ index i)
                                                                  step)
                                                 pointer)
                                 (match-value-list-nth i vs)
                                 mem))
  :induct (list (parts-represent-p index vs step pointer mem)
                (nth i vs))
  :enable (parts-represent-p match-value-list-nth nth)
  :disable acl2::nth-of-cdr)

(defrulel pointer-represents-p-of-part-from-0
  (implies (and (parts-represent-p 0 vs step pointer mem)
                (natp i)
                (< i (len vs)))
           (pointer-represents-p (pointer-extend (step-with-index i step)
                                                 pointer)
                                 (match-value-list-nth i vs)
                                 mem))
  :use (:instance pointer-represents-p-of-part (index 0))
  :disable pointer-represents-p-of-part)

(defrulel parts-represent-p-of-cdr
  (implies (and (parts-represent-p (nfix index) vs step pointer mem)
                (consp vs))
           (and (pointer-represents-p (pointer-extend (step-with-index index
                                                                       step)
                                                      pointer)
                                      (car vs)
                                      mem)
                (parts-represent-p (1+ (nfix index))
                                   (cdr vs)
                                   step
                                   pointer
                                   mem)))
  :expand (parts-represent-p (nfix index) vs step pointer mem))

(defrulel pointer-represents-p-of-element
  (implies (and (parts-represent-p (nfix index)
                                   vs
                                   (pointer-step-element 0)
                                   pointer
                                   mem)
                (consp vs))
           (pointer-represents-p (pointer-extend (pointer-step-element index)
                                                 pointer)
                                 (car vs)
                                 mem))
  :use (:instance parts-represent-p-of-cdr (step (pointer-step-element 0)))
  :disable parts-represent-p-of-cdr
  :enable step-with-index)

(defrulel parts-represent-p-of-match-value-list-fix
  (equal (parts-represent-p index (match-value-list-fix vs) step pointer mem)
         (parts-represent-p index vs step pointer mem))
  :induct t
  :enable parts-represent-p
  :expand (parts-represent-p index
                             (match-value-list-fix vs)
                             step
                             pointer
                             mem))

(defrulel len-of-match-value-list-last
  (implies (and (natp m)
                (<= m (len vs)))
           (equal (len (match-value-list-last m vs))
                  m))
  :induct t
  :enable match-value-list-last)

; The index of the suffix is a variable, for the rule to fire.

(defrulel parts-represent-p-of-match-value-list-last
  (implies (and (parts-represent-p index vs step pointer mem)
                (natp index)
                (natp m)
                (<= m (len vs))
                (integerp index1)
                (<= index1 (- (+ index (len vs)) m))
                (<= (- (+ index (len vs)) m) index1))
           (parts-represent-p index1
                              (match-value-list-last m vs)
                              step
                              pointer
                              mem))
  :use lemma
  :cases ((equal index1 (- (+ index (len vs)) m)))
  :prep-lemmas
  ((defruled lemma
     (implies (and (parts-represent-p index vs step pointer mem)
                   (natp index)
                   (natp m)
                   (<= m (len vs)))
              (parts-represent-p (- (+ index (len vs)) m)
                                 (match-value-list-last m vs)
                                 step
                                 pointer
                                 mem))
     :induct (parts-represent-p index vs step pointer mem)
     :enable (parts-represent-p match-value-list-last))))

;;;;;;;;;;;;;;;;;;;;

; How the functions that patterns use agree,
; for a place that represents a value.

(defrulel pattern-way-exists-p-of-pattern-ways-of-test
  (equal (pattern-way-exists-p (pattern-ways-of-test yes/no))
         (and yes/no t))
  :enable pattern-ways-of-test)

(defrulel pattern-way-exists-p-of-append
  (equal (pattern-way-exists-p (append ways1 ways2))
         (or (pattern-way-exists-p ways1)
             (pattern-way-exists-p ways2)))
  :enable pattern-way-exists-p)

(defrulel pattern-way-exists-p-of-pattern-way-list-add
  (equal (pattern-way-exists-p (pattern-way-list-add bindings ways))
         (pattern-way-exists-p ways))
  :expand (pattern-way-list-add bindings ways)
  :enable pattern-way-exists-p)

(defrulel pattern-way-exists-p-of-pattern-way-list-product
  (equal (pattern-way-exists-p (pattern-way-list-product ways1 ways2))
         (and (pattern-way-exists-p ways1)
              (pattern-way-exists-p ways2)))
  :induct t
  :expand (pattern-way-exists-p ways1)
  :enable pattern-way-list-product)

(defrulel literal-pattern-ways-when-represents
  (b* (((mv stop? ways) (literal-pattern-ways negative literal pointer mem))
       ((mv okp value) (literal-pattern-value negative literal)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop?))
             (equal (pattern-way-exists-p ways)
                    (and okp
                         (equal value (match-value-fix v))))))
  :enable (literal-pattern-ways
           literal-pattern-value
           literal-val
           int-val-wrap
           comparison-holds
           eval-comparison
           val-ordinal
           pointer-represents-p
           val-represents-p
           ifix)
  :disable ((:e match-value-bool)))

(defruledl range-pattern-bound-holds-when-represents
  (b* (((mv stop? yes/no) (range-pattern-bound-holds op val bound))
       (value? (range-pattern-bound-value? bound)))
    (implies (and (val-represents-p val v mem)
                  (not stop?))
             (and value?
                  (match-value-case v :integer)
                  (equal yes/no
                         (b* ((n (match-value-integer->value v)))
                           (rust$::comparison-operator-case
                            op
                            :eq (= n value?)
                            :ne (/= n value?)
                            :gt (> n value?)
                            :lt (< n value?)
                            :ge (>= n value?)
                            :le (<= n value?)))))))
  :enable (range-pattern-bound-holds
           range-pattern-bound-value?
           range-pattern-bound-value
           literal-pattern-value
           literal-val
           int-val-wrap
           comparison-holds
           eval-comparison
           val-ordinal
           val-represents-p
           ifix))

(defrulel integerp-of-range-pattern-bound-value?
  (iff (integerp (range-pattern-bound-value? bound))
       (range-pattern-bound-value? bound))
  :enable range-pattern-bound-value?)

(defrulel range-pattern-ways-of-both-when-represents
  (b* (((mv stop? ways) (range-pattern-ways lower upper inclusive pointer mem))
       (min? (range-pattern-bound-value? lower))
       (max? (range-pattern-bound-value? upper)))
    (implies (and (pointer-represents-p pointer v mem)
                  (rust$::range-pattern-boundp lower)
                  (rust$::range-pattern-boundp upper)
                  (not stop?))
             (equal (pattern-way-exists-p ways)
                    (and min?
                         max?
                         (range-match-p v min? max? inclusive)))))
  :enable (range-pattern-ways
           range-match-p
           pointer-represents-p
           range-pattern-bound-holds-when-represents
           range-bound-option-some->val
           ifix))

(defrulel range-pattern-ways-of-lower-when-represents
  (b* (((mv stop? ways) (range-pattern-ways lower nil inclusive pointer mem))
       (min? (range-pattern-bound-value? lower)))
    (implies (and (pointer-represents-p pointer v mem)
                  (rust$::range-pattern-boundp lower)
                  (not stop?))
             (equal (pattern-way-exists-p ways)
                    (and min?
                         (range-match-p v min? nil inclusive)))))
  :enable (range-pattern-ways
           range-match-p
           pointer-represents-p
           range-pattern-bound-holds-when-represents
           range-bound-option-some->val
           ifix))

(defrulel range-pattern-ways-of-upper-when-represents
  (b* (((mv stop? ways) (range-pattern-ways nil upper inclusive pointer mem))
       (max? (range-pattern-bound-value? upper)))
    (implies (and (pointer-represents-p pointer v mem)
                  (rust$::range-pattern-boundp upper)
                  (not stop?))
             (equal (pattern-way-exists-p ways)
                    (and max?
                         (range-match-p v nil max? inclusive)))))
  :enable (range-pattern-ways
           range-match-p
           pointer-represents-p
           range-pattern-bound-holds-when-represents
           range-bound-option-some->val
           ifix))

(defrulel memory-read-pointer-when-represents
  (b* (((mv stop? target) (memory-read-pointer pointer mem)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop?))
             (and (equal (match-value-kind v) :reference)
                  (pointer-represents-p target
                                        (match-value-reference->value v)
                                        mem))))
  :expand (val-represents-p (mv-nth 1 (memory-read pointer mem)) v mem)
  :enable (memory-read-pointer pointer-represents-p))

(defrulel memory-read-pointer-twice-when-represents
  (b* (((mv stop1? target1) (memory-read-pointer pointer mem))
       ((mv stop2? target2) (memory-read-pointer target1 mem))
       (v1 (match-value-reference->value v)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop1?)
                  (not stop2?))
             (and (equal (match-value-kind v1) :reference)
                  (pointer-represents-p target2
                                        (match-value-reference->value v1)
                                        mem))))
  :use (memory-read-pointer-when-represents
        (:instance memory-read-pointer-when-represents
                   (pointer (mv-nth 1 (memory-read-pointer pointer mem)))
                   (v (match-value-reference->value v))))
  :disable memory-read-pointer-when-represents)

(defruledl len-when-val-list-represents-p
  (implies (val-list-represents-p vals vs mem)
           (equal (len vals) (len vs)))
  :induct (pairlis$ vals vs)
  :enable (val-list-represents-p pairlis$))

(defrulel memory-read-tuple-count-when-represents
  (b* (((mv stop? count) (memory-read-tuple-count pointer mem))
       (vs (match-value-tuple->elements v)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop?))
             (and (equal (match-value-kind v) :tuple)
                  (equal count (len vs))
                  (parts-represent-p 0
                                     vs
                                     (first-field-step nil "")
                                     pointer
                                     mem))))
  :expand (val-represents-p (mv-nth 1 (memory-read pointer mem)) v mem)
  :enable (memory-read-tuple-count
           pointer-represents-p
           first-field-step
           val-step-fields
           len-when-val-list-represents-p
           parts-represent-p-when-val-list-represents-p))

(defrulel memory-read-array-length-when-represents
  (b* (((mv stop? length) (memory-read-array-length pointer mem))
       (vs (match-value-tuple->elements v)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop?))
             (and (equal (match-value-kind v) :tuple)
                  (equal length (len vs))
                  (parts-represent-p 0
                                     vs
                                     (pointer-step-element 0)
                                     pointer
                                     mem))))
  :expand (val-represents-p (mv-nth 1 (memory-read pointer mem)) v mem)
  :enable (memory-read-array-length
           pointer-represents-p
           val-step-fields
           len-when-val-list-represents-p
           parts-represent-p-when-val-list-represents-p))

(defrulel memory-read-constructor-names
  (b* (((mv & & variantp variant & fields)
        (memory-read-constructor path pointer mem env))
       ((mv & variantp1 variant1 fields1) (pattern-path-constructor path env)))
    (and (equal variantp variantp1)
         (equal variant variant1)
         (equal fields fields1)))
  :enable memory-read-constructor)

(defrulel memory-read-constructor-found
  (b* (((mv stop? & & & & &) (memory-read-constructor path pointer mem env))
       ((mv found & & &) (pattern-path-constructor path env)))
    (implies (not stop?)
             found))
  :enable memory-read-constructor)

(defrulel memory-read-constructor-when-represents
  (b* (((mv stop? matches & & count &)
        (memory-read-constructor path pointer mem env))
       ((mv & variantp variant &) (pattern-path-constructor path env))
       ((mv okp vs) (constructor-value-fields variantp variant v)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop?))
             (and (equal matches okp)
                  (implies okp
                           (and (equal count (len vs))
                                (parts-represent-p 0
                                                   vs
                                                   (first-field-step variantp
                                                                     variant)
                                                   pointer
                                                   mem))))))
  :expand (val-represents-p (mv-nth 1 (memory-read pointer mem)) v mem)
  :enable (memory-read-constructor
           constructor-value-fields
           pointer-represents-p
           first-field-step
           val-step-fields
           len-when-val-list-represents-p
           parts-represent-p-when-val-list-represents-p))

;;;;;;;;;;;;;;;;;;;;

; The theorem for each function of the clique,
; for all the match values that the place, or its parts, stand for.
; The functions do not have the match value as a parameter,
; so their induction does not say which one goes with a part of a pattern:
; a quantifier over it makes the induction hypothesis hold for any.

(local
 (defun-sk pattern-agrees-p (pattern pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (v)
           (b* (((mv stop? ways) (pattern-ways pattern pointer mem env)))
             (implies (and (pointer-represents-p pointer v mem)
                           (not stop?))
                      (equal (pattern-matches-p pattern v env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local
 (defun-sk pattern-no-top-alt-list-agrees-p (patterns pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (v)
           (b* (((mv stop? ways)
                 (pattern-no-top-alt-list-ways patterns pointer mem env)))
             (implies (and (pointer-represents-p pointer v mem)
                           (not stop?))
                      (equal (pattern-no-top-alt-list-matches-some-p patterns
                                                                     v
                                                                     env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local
 (defun-sk pattern-no-top-alt-agrees-p (pattern pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (v)
           (b* (((mv stop? ways)
                 (pattern-no-top-alt-ways pattern pointer mem env)))
             (implies (and (pointer-represents-p pointer v mem)
                           (not stop?))
                      (equal (pattern-no-top-alt-matches-p pattern v env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local
 (defun-sk tuple-pattern-list-agrees-p
   (patterns index count variantp variant pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (vs)
           (b* (((mv stop? ways)
                 (tuple-pattern-list-ways patterns
                                          index
                                          count
                                          variantp
                                          variant
                                          pointer
                                          mem
                                          env)))
             (implies (and (parts-represent-p (nfix index)
                                              vs
                                              (first-field-step variantp
                                                                variant)
                                              pointer
                                              mem)
                           (equal (nfix count) (+ (nfix index) (len vs)))
                           (not stop?))
                      (equal (tuple-pattern-list-matches-p patterns vs env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local
 (defun-sk slice-pattern-list-agrees-p
   (patterns index count after-rest pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (vs)
           (b* (((mv stop? ways)
                 (slice-pattern-list-ways patterns
                                          index
                                          count
                                          after-rest
                                          pointer
                                          mem
                                          env)))
             (implies (and (parts-represent-p (nfix index)
                                              vs
                                              (pointer-step-element 0)
                                              pointer
                                              mem)
                           (equal (nfix count) (+ (nfix index) (len vs)))
                           (not stop?))
                      (equal (slice-pattern-list-matches-p patterns vs env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local
 (defun-sk struct-pattern-field-agrees-p
   (field variantp variant count fields pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (vs)
           (b* (((mv stop? ways)
                 (struct-pattern-field-ways field
                                            variantp
                                            variant
                                            count
                                            fields
                                            pointer
                                            mem
                                            env)))
             (implies (and (parts-represent-p 0
                                              vs
                                              (first-field-step variantp
                                                                variant)
                                              pointer
                                              mem)
                           (equal (nfix count) (len vs))
                           (not stop?))
                      (equal (struct-pattern-field-matches-p field
                                                             vs
                                                             fields
                                                             env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local
 (defun-sk struct-pattern-field-list-agrees-p
   (patterns variantp variant count fields pointer mem env)
   (declare (xargs :verify-guards nil))
   (forall (vs)
           (b* (((mv stop? ways)
                 (struct-pattern-field-list-ways patterns
                                                 variantp
                                                 variant
                                                 count
                                                 fields
                                                 pointer
                                                 mem
                                                 env)))
             (implies (and (parts-represent-p 0
                                              vs
                                              (first-field-step variantp
                                                                variant)
                                              pointer
                                              mem)
                           (equal (nfix count) (len vs))
                           (not stop?))
                      (equal (struct-pattern-field-list-matches-p patterns
                                                                  vs
                                                                  fields
                                                                  env)
                             (pattern-way-exists-p ways)))))
   :rewrite :direct))

(local (in-theory (disable pattern-agrees-p
                           pattern-no-top-alt-list-agrees-p
                           pattern-no-top-alt-agrees-p
                           tuple-pattern-list-agrees-p
                           slice-pattern-list-agrees-p
                           struct-pattern-field-agrees-p
                           struct-pattern-field-list-agrees-p)))

(local
 (defthm-pattern-ways-flag
   (defthm pattern-agrees
     (pattern-agrees-p pattern pointer mem env)
     :hints ('(:expand (pattern-agrees-p pattern pointer mem env)))
     :flag pattern-ways)
   (defthm pattern-no-top-alt-list-agrees
     (pattern-no-top-alt-list-agrees-p patterns pointer mem env)
     :hints ('(:expand (pattern-no-top-alt-list-agrees-p patterns
                                                         pointer
                                                         mem
                                                         env)))
     :flag pattern-no-top-alt-list-ways)
   (defthm pattern-no-top-alt-agrees
     (pattern-no-top-alt-agrees-p pattern pointer mem env)
     :hints ('(:expand (pattern-no-top-alt-agrees-p pattern pointer mem env)))
     :flag pattern-no-top-alt-ways)
   (defthm tuple-pattern-list-agrees
     (tuple-pattern-list-agrees-p patterns
                                  index
                                  count
                                  variantp
                                  variant
                                  pointer
                                  mem
                                  env)
     :hints ('(:expand (tuple-pattern-list-agrees-p patterns
                                                    index
                                                    count
                                                    variantp
                                                    variant
                                                    pointer
                                                    mem
                                                    env)))
     :flag tuple-pattern-list-ways)
   (defthm slice-pattern-list-agrees
     (slice-pattern-list-agrees-p patterns
                                  index
                                  count
                                  after-rest
                                  pointer
                                  mem
                                  env)
     :hints ('(:expand (slice-pattern-list-agrees-p patterns
                                                    index
                                                    count
                                                    after-rest
                                                    pointer
                                                    mem
                                                    env)))
     :flag slice-pattern-list-ways)
   (defthm struct-pattern-field-agrees
     (struct-pattern-field-agrees-p field
                                    variantp
                                    variant
                                    count
                                    fields
                                    pointer
                                    mem
                                    env)
     :hints ('(:expand (struct-pattern-field-agrees-p field
                                                      variantp
                                                      variant
                                                      count
                                                      fields
                                                      pointer
                                                      mem
                                                      env)))
     :flag struct-pattern-field-ways)
   (defthm struct-pattern-field-list-agrees
     (struct-pattern-field-list-agrees-p patterns
                                         variantp
                                         variant
                                         count
                                         fields
                                         pointer
                                         mem
                                         env)
     :hints ('(:expand (struct-pattern-field-list-agrees-p patterns
                                                           variantp
                                                           variant
                                                           count
                                                           fields
                                                           pointer
                                                           mem
                                                           env)))
     :flag struct-pattern-field-list-ways)
   :hints (("Goal" :in-theory (e/d (pattern-ways
                                    pattern-no-top-alt-list-ways
                                    pattern-no-top-alt-ways
                                    tuple-pattern-list-ways
                                    slice-pattern-list-ways
                                    struct-pattern-field-ways
                                    struct-pattern-field-list-ways
                                    pattern-matches-p
                                    pattern-no-top-alt-list-matches-some-p
                                    pattern-no-top-alt-matches-p
                                    tuple-pattern-list-matches-p
                                    slice-pattern-list-matches-p
                                    struct-pattern-field-matches-p
                                    struct-pattern-field-list-matches-p
                                    pattern-rest-binding-p
                                    pointer-to-field-as-pointer-extend
                                    natp)
                                   ((:e pointer-step-element)
                                    (:e first-field-step)))))))

(defrule pattern-ways-agrees-with-pattern-matches-p
  :short "Matching agrees with the check of exhaustiveness."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a place holds a value that a @(tsee match-value) stands for,
     or cannot be read,
     and matching a pattern against the place does not stop,
     then there is a way exactly if the pattern matches the match value.
     So if some patterns are exhaustive for a type
     (see @(tsee patterns-exhaustive-p)),
     and the match value is one of that type,
     then one of the patterns has a way, unless matching it stops."))
  (b* (((mv stop? ways) (pattern-ways pattern pointer mem env)))
    (implies (and (pointer-represents-p pointer v mem)
                  (not stop?))
             (equal (pattern-way-exists-p ways)
                    (pattern-matches-p pattern v env))))
  :use pattern-agrees
  :disable pattern-agrees)
