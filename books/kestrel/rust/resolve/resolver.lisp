; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "resolution")
(include-book "../syntax/abstract-syntax-operations")

(include-book "std/util/error-value-tuples" :dir :system)

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ resolver
  :parents (name-resolution)
  :short "A resolver of the names of the crates of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The resolver computes the resolved crate of a crate of R0,
     which the judgment of @(see resolution) relates to the crate,
     or an error.
     Resolution in R0 is one pass over the crate:
     the items are in scope everywhere,
     and the locals and the labels in scope at a point
     are those that the constructs around it bring.")
   (xdoc::p
    "An error is a list of a keyword, a span, and a description.
     The keyword is @(':outside-r0') for a construct outside R0,
     including a name that refers to the standard library,
     and @(':invalid') for a name or a construct that rustc rejects.
     Some names in the standard library's prelude
     are prelude names of edition 2024 only (@('Future') and @('IntoFuture'));
     the resolver puts them outside R0 in both editions."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paths.

(define path-in-expression-span ((path rust$::path-in-expressionp))
  :returns (span rust$::spanp)
  :short "The span of a path of an expression or a pattern."
  (rust$::node-info->span (rust$::path-in-expression->info path)))

(define resolve-value-path ((path rust$::path-in-expressionp)
                            (callee booleanp)
                            (scope scopep))
  :returns (mv erp (new-path rust$::path-in-expressionp))
  :short "Resolve a path that refers to a value."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the path of a path expression,
     which may be the callee of a call.
     A name refers to the innermost local with that name,
     or else to a function, a struct with positional fields,
     or a unit struct of the crate.
     @('E::V') refers to a variant of an enumeration
     without named fields.
     A function, a struct with positional fields,
     and a variant with positional fields
     are values of R0 only as callees.
     When the rules for the names beyond R0 apply,
     those and the names of the standard library resolve too
     (see @(tsee value-path-resolution-p))."))
  (b* (((reterr) (rust$::irr-path-in-expression))
       (path (rust$::path-in-expression-fix path))
       (span (path-in-expression-span path))
       (names? (path-in-expression-names path))
       ((unless names?)
        (reterr (list :outside-r0 span
                      "a path other than x, E::V, crate::x, and crate::E::V")))
       (items (scope->items scope))
       (beyond (scope->beyond-r0 scope)))
    (path-names-case
     names?
     :name
     (b* ((x names?.name)
          (resolved (if names?.crate path (path-in-expression-from-crate path)))
          ((when (and (not names?.crate)
                      (member-equal x (scope->locals scope))))
           (retok path))
          (kind (value-item-kind x items))
          ((when (eq kind :unit-struct)) (retok resolved))
          ((when kind)
           (if (or callee beyond)
               (retok resolved)
             (reterr (list :outside-r0 span "a function used as a value"))))
          ((when (and (not names?.crate)
                      (member-equal x *prelude-value-names*)))
           (if beyond
               (retok path)
             (reterr (list :outside-r0 span
                           "a value of the standard library's prelude"))))
          ((when (type-item-kind x items))
           (reterr (list :invalid span
                         "a struct or an enumeration as a value")))
          ((when names?.crate)
           (reterr (list :invalid span "a value that the crate does not have")))
          ((when (or (primitive-type-name-p x)
                     (member-equal x *prelude-type-names*)))
           (reterr (list :invalid span "a type as a value"))))
       (reterr (list :invalid span "a value that is not in scope")))
     :variant
     (b* ((e names?.enum)
          (v names?.variant)
          (resolved (if names?.crate path (path-in-expression-from-crate path)))
          (kind (type-item-kind e items))
          ((when (eq kind :enum))
           (b* ((variant-kind (enum-variant-kind e v items))
                ((when (eq variant-kind :unit)) (retok resolved))
                ((when (eq variant-kind :tuple))
                 (if (or callee beyond)
                     (retok resolved)
                   (reterr (list :outside-r0 span
                                 "a function used as a value"))))
                ((when variant-kind)
                 (reterr (list :invalid span
                               "a variant with named fields as a value")))
                ((when (member-equal v *blanket-function-names*))
                 (if beyond
                     (retok path)
                   (reterr (list :outside-r0 span
                                 "a function of the standard library")))))
             (reterr (list :invalid span
                           "a variant that the enumeration does not have"))))
          ((when (eq kind :struct))
           (cond ((not (member-equal v *blanket-function-names*))
                  (reterr (list :invalid span
                                "an associated item of a struct")))
                 (beyond (retok path))
                 (t (reterr (list :outside-r0 span
                                  "a function of the standard library")))))
          ((when names?.crate)
           (reterr (list :invalid span
                         "an enumeration that the crate does not have")))
          ((when (library-path-root-p e))
           (if beyond
               (retok path)
             (reterr (list :outside-r0 span
                           "a path into the standard library")))))
       (reterr (list :invalid span
                     "an enumeration that is not in scope"))))))

(define resolve-struct-path ((path rust$::path-in-expressionp)
                             (scope scopep))
  :returns (mv erp (new-path rust$::path-in-expressionp))
  :short "Resolve the path of a struct expression or of a struct pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a struct of the crate, of any kind,
     and @('E::V') to a variant of an enumeration, of any kind."))
  (b* (((reterr) (rust$::irr-path-in-expression))
       (path (rust$::path-in-expression-fix path))
       (span (path-in-expression-span path))
       (names? (path-in-expression-names path))
       ((unless names?)
        (reterr (list :outside-r0 span
                      "a path other than x, E::V, crate::x, and crate::E::V")))
       (items (scope->items scope)))
    (path-names-case
     names?
     :name
     (b* ((x names?.name)
          (kind (type-item-kind x items))
          ((when (eq kind :struct))
           (retok (if names?.crate path (path-in-expression-from-crate path))))
          ((when (eq kind :enum))
           (reterr (list :invalid span "an enumeration as a struct")))
          ((when (and (not names?.crate)
                      (member-equal x *prelude-type-names*)))
           (if (scope->beyond-r0 scope)
               (retok path)
             (reterr (list :outside-r0 span
                           "a struct of the standard library")))))
       (reterr (list :invalid span "a struct that is not in scope")))
     :variant
     (b* ((e names?.enum)
          (v names?.variant)
          (kind (type-item-kind e items))
          ((when (eq kind :enum))
           (if (enum-variant-kind e v items)
               (retok (if names?.crate
                          path
                        (path-in-expression-from-crate path)))
             (reterr (list :invalid span
                           "a variant that the enumeration does not have"))))
          ((when (eq kind :struct))
           (reterr (list :invalid span
                         "an associated item of a struct as a struct")))
          ((when (and (not names?.crate)
                      (library-path-root-p e)))
           (if (scope->beyond-r0 scope)
               (retok path)
             (reterr (list :outside-r0 span
                           "a path into the standard library")))))
       (reterr (list :invalid span
                     "an enumeration that is not in scope"))))))

(define resolve-tuple-struct-path ((path rust$::path-in-expressionp)
                                   (scope scopep))
  :returns (mv erp (new-path rust$::path-in-expressionp))
  :short "Resolve the path of a tuple struct pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a struct with positional fields of the crate,
     and @('E::V') to a variant with positional fields."))
  (b* (((reterr) (rust$::irr-path-in-expression))
       (path (rust$::path-in-expression-fix path))
       (span (path-in-expression-span path))
       (names? (path-in-expression-names path))
       ((unless names?)
        (reterr (list :outside-r0 span
                      "a path other than x, E::V, crate::x, and crate::E::V")))
       (items (scope->items scope)))
    (path-names-case
     names?
     :name
     (b* ((x names?.name)
          ((when (and (not names?.crate)
                      (member-equal x (scope->locals scope))))
           (reterr (list :invalid span
                         "a local as a struct with positional fields")))
          (kind (value-item-kind x items))
          ((when (eq kind :tuple-struct))
           (retok (if names?.crate path (path-in-expression-from-crate path))))
          ((when (and (not names?.crate)
                      (not kind)
                      (member-equal x '("Some" "Ok" "Err"))))
           (if (scope->beyond-r0 scope)
               (retok path)
             (reterr (list :outside-r0 span
                           "a variant of the standard library's prelude")))))
       (reterr (list :invalid span
                     "a path that is not a struct with positional fields")))
     :variant
     (b* ((e names?.enum)
          (v names?.variant)
          (kind (type-item-kind e items))
          ((when (eq kind :enum))
           (if (eq (enum-variant-kind e v items) :tuple)
               (retok (if names?.crate
                          path
                        (path-in-expression-from-crate path)))
             (reterr
              (list :invalid span
                    "a path that is not a variant with positional fields"))))
          ((when (and (not kind)
                      (not names?.crate)
                      (library-path-root-p e)))
           (if (scope->beyond-r0 scope)
               (retok path)
             (reterr (list :outside-r0 span
                           "a path into the standard library")))))
       (reterr (list :invalid span
                     "a path that is not a variant with positional fields"))))))

(define resolve-unit-path ((path rust$::path-in-expressionp) (scope scopep))
  :returns (mv erp (new-path rust$::path-in-expressionp))
  :short "Resolve the path of a path pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a unit struct of the crate,
     and @('E::V') to a variant without fields.
     A path pattern of R0 has more than one segment:
     a name alone is an identifier pattern."))
  (b* (((reterr) (rust$::irr-path-in-expression))
       (path (rust$::path-in-expression-fix path))
       (span (path-in-expression-span path))
       (names? (path-in-expression-names path))
       ((unless names?)
        (reterr (list :outside-r0 span
                      "a path other than x, E::V, crate::x, and crate::E::V")))
       (items (scope->items scope)))
    (path-names-case
     names?
     :name
     (b* ((x names?.name)
          ((when (and (not names?.crate)
                      (member-equal x (scope->locals scope))))
           (reterr (list :invalid span "a local as a unit struct")))
          ((when (eq (value-item-kind x items) :unit-struct))
           (retok (if names?.crate path (path-in-expression-from-crate path)))))
       (reterr (list :invalid span "a path that is not a unit struct")))
     :variant
     (b* ((e names?.enum)
          (v names?.variant)
          (kind (type-item-kind e items))
          ((when (eq kind :enum))
           (if (eq (enum-variant-kind e v items) :unit)
               (retok (if names?.crate
                          path
                        (path-in-expression-from-crate path)))
             (reterr (list :invalid span
                           "a path that is not a variant without fields"))))
          ((when (and (not kind)
                      (not names?.crate)
                      (library-path-root-p e)))
           (if (scope->beyond-r0 scope)
               (retok path)
             (reterr (list :outside-r0 span
                           "a path into the standard library")))))
       (reterr (list :invalid span
                     "a path that is not a variant without fields"))))))

(define resolve-type-path ((path rust$::type-pathp) (scope scopep))
  :returns (mv erp (new-path rust$::type-pathp))
  :short "Resolve a type path."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a struct or an enumeration of the crate,
     or else to a primitive type."))
  (b* (((reterr) (rust$::irr-type-path))
       (path (rust$::type-path-fix path))
       (span (rust$::node-info->span (rust$::type-path->info path)))
       (names? (type-path-names path))
       ((unless (and names? (path-names-case names? :name)))
        (reterr (list :outside-r0 span
                      "a type path other than T and crate::T")))
       (x (path-names-name->name names?))
       (crate (path-names-name->crate names?))
       (items (scope->items scope))
       ((when (type-item-kind x items))
        (retok (if crate path (type-path-from-crate path))))
       ((when crate)
        (reterr (list :invalid span "a type that the crate does not have")))
       ((when (r0-primitive-type-name-p x))
        (retok path))
       ((when (primitive-type-name-p x))
        (if (scope->beyond-r0 scope)
            (retok path)
          (reterr (list :outside-r0 span
                        "a type other than an integer type, bool, and char"))))
       ((when (member-equal x *prelude-type-names*))
        (if (scope->beyond-r0 scope)
            (retok path)
          (reterr (list :outside-r0 span
                        "a type of the standard library's prelude"))))
       ((when (value-item-kind x items))
        (reterr (list :invalid span "a value as a type"))))
    (reterr (list :invalid span "a type that is not in scope"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(define identifier-pattern-error ((name stringp)
                                  (plain booleanp)
                                  (span rust$::spanp)
                                  (scope scopep))
  :returns (erp true-listp)
  :short "The error of an identifier pattern
          that neither is a path pattern nor binds a local."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its name refers to something that a binding cannot shadow
     (rustc's error E0530):
     a unit struct, with @('ref'), @('mut'), or @('@');
     a struct with positional fields;
     or a variant of the prelude.
     @('None') alone is a path pattern into the standard library,
     outside R0."))
  (b* ((name (acl2::str-fix name))
       (span (rust$::span-fix span))
       (kind (value-item-kind name (scope->items scope))))
    (cond ((eq kind :unit-struct)
           (list :invalid span "a binding with the name of a unit struct"))
          ((eq kind :tuple-struct)
           (list :invalid span
                 "a binding with the name of a struct with positional fields"))
          ((and plain (equal name "None"))
           (list :outside-r0 span
                 "a variant of the standard library's prelude"))
          (t (list :invalid span
                   "a binding with the name of a variant of the prelude")))))

(defines resolve-patterns
  :short "Resolve patterns."
  :flag-local nil

  (define resolve-pattern ((pattern rust$::patternp) (scope scopep))
    :returns (mv erp (new-pattern rust$::patternp))
    :parents (resolver resolve-patterns)
    :short "Resolve a pattern with alternatives."
    :measure (rust$::pattern-count pattern)
    (b* (((reterr) (rust$::irr-pattern))
         ((erp alternatives)
          (resolve-pattern-no-top-alt-list
           (rust$::pattern->alternatives pattern) scope)))
      (retok (rust$::change-pattern pattern :alternatives alternatives))))

  (define resolve-pattern-no-top-alt ((pattern rust$::pattern-no-top-altp)
                                      (scope scopep))
    :returns (mv erp (new-pattern rust$::pattern-no-top-altp))
    :parents (resolver resolve-patterns)
    :short "Resolve a pattern without alternatives at the top."
    :measure (rust$::pattern-no-top-alt-count pattern)
    (b* (((reterr) (rust$::irr-pattern-no-top-alt)))
      (rust$::pattern-no-top-alt-case
       pattern
       :literal-pattern (retok (rust$::pattern-no-top-alt-fix pattern))
       :identifier-pattern
       (b* ((name (rust$::identifier->name pattern.name))
            (plain (and (not pattern.ref)
                        (not pattern.mut)
                        (rust$::pattern-no-top-alt-option-case
                         pattern.subpattern
                         :none)))
            ((when (identifier-pattern-path-p name plain scope))
             (retok (identifier-path-pattern pattern.name)))
            ((when (identifier-pattern-library-p name plain scope))
             (retok (identifier-library-path-pattern pattern.name)))
            ((unless (identifier-pattern-binding-p name scope))
             (reterr (identifier-pattern-error
                      name plain (rust$::node-info->span pattern.info) scope)))
            ((when (rust$::pattern-no-top-alt-option-case pattern.subpattern
                                                          :none))
             (retok (rust$::pattern-no-top-alt-fix pattern)))
            ((erp subpattern)
             (resolve-pattern-no-top-alt
              (rust$::pattern-no-top-alt-option-some->val pattern.subpattern)
              scope)))
         (retok (rust$::change-identifier-pattern pattern
                                                  :subpattern subpattern)))
       :wildcard-pattern (retok (rust$::pattern-no-top-alt-fix pattern))
       :rest-pattern (retok (rust$::pattern-no-top-alt-fix pattern))
       :reference-pattern
       (b* (((erp sub) (resolve-pattern-no-top-alt pattern.pattern scope)))
         (retok (rust$::change-reference-pattern pattern :pattern sub)))
       :struct-pattern
       (b* (((erp path) (resolve-struct-path pattern.path scope))
            ((erp new-fields)
             (resolve-struct-pattern-field-list pattern.fields scope)))
         (retok (rust$::change-struct-pattern pattern
                                              :path path
                                              :fields new-fields)))
       :tuple-struct-pattern
       (b* (((erp path) (resolve-tuple-struct-path pattern.path scope))
            ((erp items) (resolve-pattern-list pattern.items scope)))
         (retok (rust$::change-tuple-struct-pattern pattern
                                                    :path path
                                                    :items items)))
       :tuple-pattern
       (b* (((erp items) (resolve-pattern-list pattern.items scope)))
         (retok (rust$::change-tuple-pattern pattern :items items)))
       :grouped-pattern
       (b* (((erp sub) (resolve-pattern pattern.pattern scope)))
         (retok (rust$::change-grouped-pattern pattern :pattern sub)))
       :slice-pattern
       (b* (((erp items) (resolve-pattern-list pattern.items scope)))
         (retok (rust$::change-slice-pattern pattern :items items)))
       :path-pattern
       (rust$::path-expression-case
        pattern.path
        :path-in-expression
        (b* (((erp path)
              (resolve-unit-path
               (rust$::path-expression-path-in-expression->path pattern.path)
               scope)))
          (retok (rust$::path-pattern
                  (rust$::path-expression-path-in-expression path))))
        :qualified-path-in-expression
        (reterr (list :outside-r0
                      (rust$::node-info->span
                       (rust$::qualified-path-in-expression->info
                        pattern.path))
                      "a qualified path")))
       :macro-invocation
       (reterr (list :outside-r0
                     (rust$::node-info->span
                      (rust$::macro-invocation->info pattern.invocation))
                     "a macro invocation"))
       :range-exclusive-pattern
       (if (and (range-pattern-bound-literal-p pattern.lower)
                (range-pattern-bound-literal-p pattern.upper))
           (retok (rust$::pattern-no-top-alt-fix pattern))
         (reterr (list :outside-r0 (rust$::node-info->span pattern.info)
                       "a range pattern with a path as a bound")))
       :range-inclusive-pattern
       (if (and (range-pattern-bound-literal-p pattern.lower)
                (range-pattern-bound-literal-p pattern.upper))
           (retok (rust$::pattern-no-top-alt-fix pattern))
         (reterr (list :outside-r0 (rust$::node-info->span pattern.info)
                       "a range pattern with a path as a bound")))
       :range-from-pattern
       (if (range-pattern-bound-literal-p pattern.lower)
           (retok (rust$::pattern-no-top-alt-fix pattern))
         (reterr (list :outside-r0 (rust$::node-info->span pattern.info)
                       "a range pattern with a path as a bound")))
       :range-to-exclusive-pattern
       (if (range-pattern-bound-literal-p pattern.upper)
           (retok (rust$::pattern-no-top-alt-fix pattern))
         (reterr (list :outside-r0 (rust$::node-info->span pattern.info)
                       "a range pattern with a path as a bound")))
       :range-to-inclusive-pattern
       (if (range-pattern-bound-literal-p pattern.upper)
           (retok (rust$::pattern-no-top-alt-fix pattern))
         (reterr (list :outside-r0 (rust$::node-info->span pattern.info)
                       "a range pattern with a path as a bound")))
       :obsolete-range-pattern
       (reterr (list :outside-r0 (rust$::node-info->span pattern.info)
                     "an obsolete range pattern")))))

  (define resolve-pattern-no-top-alt-list
    ((patterns rust$::pattern-no-top-alt-listp)
     (scope scopep))
    :returns (mv erp (new-patterns rust$::pattern-no-top-alt-listp))
    :parents (resolver resolve-patterns)
    :short "Resolve some patterns without alternatives at the top."
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (b* (((reterr) nil)
         ((when (endp patterns)) (retok nil))
         ((erp new-pattern) (resolve-pattern-no-top-alt (car patterns) scope))
         ((erp new-patterns)
          (resolve-pattern-no-top-alt-list (cdr patterns) scope)))
      (retok (cons new-pattern new-patterns))))

  (define resolve-pattern-list ((patterns rust$::pattern-listp)
                                (scope scopep))
    :returns (mv erp (new-patterns rust$::pattern-listp))
    :parents (resolver resolve-patterns)
    :short "Resolve some patterns with alternatives."
    :measure (rust$::pattern-list-count patterns)
    (b* (((reterr) nil)
         ((when (endp patterns)) (retok nil))
         ((erp new-pattern) (resolve-pattern (car patterns) scope))
         ((erp new-patterns) (resolve-pattern-list (cdr patterns) scope)))
      (retok (cons new-pattern new-patterns))))

  (define resolve-struct-pattern-field ((field rust$::struct-pattern-fieldp)
                                        (scope scopep))
    :returns (mv erp (new-field rust$::struct-pattern-fieldp))
    :parents (resolver resolve-patterns)
    :short "Resolve a field of a struct pattern."
    :long
    (xdoc::topstring
     (xdoc::p
      "The shorthand @('x') is the field @('x') with the identifier pattern
       @('x') as its pattern:
       when the identifier pattern is the path pattern @('crate::x'),
       resolution writes the field with that pattern."))
    :measure (rust$::struct-pattern-field-count field)
    (b* (((reterr) (rust$::irr-struct-pattern-field)))
      (rust$::struct-pattern-field-case
       field
       :tuple-index
       (b* (((erp new-pattern) (resolve-pattern field.pattern scope)))
         (retok (rust$::change-struct-pattern-field-tuple-index
                 field :pattern new-pattern)))
       :identifier
       (b* (((erp new-pattern) (resolve-pattern field.pattern scope)))
         (retok (rust$::change-struct-pattern-field-identifier
                 field :pattern new-pattern)))
       :shorthand
       (b* ((name (rust$::identifier->name field.name))
            (plain (and (not field.ref) (not field.mut)))
            ((when (identifier-pattern-path-p name plain scope))
             (retok (struct-pattern-field-of-unit-struct field)))
            ((unless (identifier-pattern-binding-p name scope))
             (reterr (identifier-pattern-error
                      name plain (rust$::node-info->span field.info) scope))))
         (retok (rust$::struct-pattern-field-fix field)))
       :tuple-index-shorthand
       (reterr (list :invalid (rust$::node-info->span field.info)
                     "a tuple index alone as a field of a struct pattern")))))

  (define resolve-struct-pattern-field-list
    ((fields rust$::struct-pattern-field-listp)
     (scope scopep))
    :returns (mv erp (new-fields rust$::struct-pattern-field-listp))
    :parents (resolver resolve-patterns)
    :short "Resolve some fields of a struct pattern."
    :measure (rust$::struct-pattern-field-list-count fields)
    (b* (((reterr) nil)
         ((when (endp fields)) (retok nil))
         ((erp new-field) (resolve-struct-pattern-field (car fields) scope))
         ((erp new-fields)
          (resolve-struct-pattern-field-list (cdr fields) scope)))
      (retok (cons new-field new-fields))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual resolve-patterns))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

(defines resolve-types
  :short "Resolve types."
  :flag-local nil

  (define resolve-type ((type rust$::typep) (scope scopep))
    :returns (mv erp (new-type rust$::typep))
    :parents (resolver resolve-types)
    :short "Resolve a type."
    :long
    (xdoc::topstring
     (xdoc::p
      "The types of R0 are paths, tuples, references without lifetimes,
       arrays whose length is a literal, parenthesized types,
       @('!'), and @('_')."))
    :measure (rust$::type-count type)
    (b* (((reterr) (rust$::irr-type)))
      (rust$::type-case
       type
       :parenthesized-type
       (b* (((erp sub) (resolve-type type.type scope)))
         (retok (rust$::change-parenthesized-type type :type sub)))
       :type-path
       (b* (((erp path) (resolve-type-path type.path scope)))
         (retok (rust$::change-type-type-path type :path path)))
       :tuple-type
       (b* (((erp elements) (resolve-type-list type.elements scope)))
         (retok (rust$::change-tuple-type type :elements elements)))
       :never-type (retok (rust$::type-fix type))
       :reference-type
       (b* (((when (rust$::lifetime-option-case type.lifetime :some))
             (reterr (list :outside-r0 (rust$::node-info->span type.info)
                           "a lifetime")))
            ((erp sub) (resolve-type type.type scope)))
         (retok (rust$::change-reference-type type :type sub)))
       :array-type
       (b* (((unless (rust$::expression-case type.length :literal-expression))
             (reterr (list :outside-r0 (rust$::node-info->span type.info)
                           "an array type whose length is not a literal")))
            ((erp sub) (resolve-type type.type scope)))
         (retok (rust$::change-array-type type :type sub)))
       :inferred-type (retok (rust$::type-fix type))
       :impl-trait-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "an impl trait type"))
       :trait-object-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "a trait object type"))
       :raw-pointer-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "a raw pointer type"))
       :slice-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "a slice type"))
       :qualified-path-in-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "a qualified path"))
       :bare-function-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "a function pointer type"))
       :macro-invocation
       (reterr (list :outside-r0
                     (rust$::node-info->span
                      (rust$::macro-invocation->info type.invocation))
                     "a macro invocation"))
       :typeof-type
       (reterr (list :outside-r0 (rust$::node-info->span type.info)
                     "typeof")))))

  (define resolve-type-list ((types rust$::type-listp) (scope scopep))
    :returns (mv erp (new-types rust$::type-listp))
    :parents (resolver resolve-types)
    :short "Resolve some types."
    :measure (rust$::type-list-count types)
    (b* (((reterr) nil)
         ((when (endp types)) (retok nil))
         ((erp type) (resolve-type (car types) scope))
         ((erp types) (resolve-type-list (cdr types) scope)))
      (retok (cons type types))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual resolve-types))

(define resolve-type-option ((type? rust$::type-optionp) (scope scopep))
  :returns (mv erp (new-type? rust$::type-optionp))
  :short "Resolve an optional type."
  (b* (((reterr) nil))
    (rust$::type-option-case type?
                             :some (resolve-type type?.val scope)
                             :none (retok nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Labels, break, and continue.

(define label-option-error ((label rust$::lifetime-optionp))
  :returns (erp consp)
  :short "The error of the label of a loop
          whose name cannot be a label."
  (list :invalid
        (rust$::lifetime-option-case
         label
         :none (rust$::irr-span)
         :some (rust$::node-info->span (rust$::lifetime->info label.val)))
        "a label with the name of a keyword"))

(define jump-error ((label rust$::lifetime-optionp)
                    (break booleanp)
                    (span rust$::spanp)
                    (scope scopep))
  :returns (erp consp)
  :short "The error of a @('break') or a @('continue')
          that is not valid (see @(tsee jump-valid-p))."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('break') leaves the construct that its label labels,
     or without a label the innermost loop;
     @('continue') goes on with the next iteration of that loop.
     These are rustc's errors:")
   (xdoc::ul
    (xdoc::li
     "A label that is not in scope (E0426).")
    (xdoc::li
     "@('continue') with the label of a block (E0696).")
    (xdoc::li
     "@('break') with a value, from a @('while') (E0571).")
    (xdoc::li
     "Without a label: outside a loop or a labeled block (E0268);
      in a labeled block that is the innermost of these constructs (E0695);
      in the condition of a @('while'),
      outside a loop inside it (E0590)."))
   (xdoc::p
    "@('break') says whether it is a @('break') or a @('continue')."))
  (b* ((span (rust$::span-fix span)))
    (rust$::lifetime-option-case
     label
     :some
     (b* ((kind (label-list-lookup (rust$::lifetime->name label.val)
                                   (scope->labels scope)))
          ((unless kind)
           (list :invalid span "a label that is not in scope"))
          ((when (and (not break) (label-kind-case kind :block)))
           (list :invalid span "continue with the label of a block")))
       (list :invalid span "break with a value from a while"))
     :none
     (b* ((breakables (scope->breakables scope))
          ((when (endp breakables))
           (list :invalid span "break or continue outside a loop"))
          ((when (label-kind-case (car breakables) :block))
           (list :invalid span
                 "break or continue without a label in a labeled block"))
          ((when (scope->in-while-condition scope))
           (list :invalid span
                 "break or continue without a label in a while condition")))
       (list :invalid span "break with a value from a while")))))

(define let-chain-span ((conditions rust$::let-chain-condition-listp))
  :returns (span rust$::spanp)
  :short "A span for the conditions of a let chain:
          that of its first @('let'), if it starts with one."
  (if (and (consp conditions)
           (rust$::let-chain-condition-case (car conditions) :let))
      (rust$::node-info->span
       (rust$::let-chain-condition-let->info (car conditions)))
    (rust$::irr-span)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(define resolve-path-expression ((expr rust$::expressionp)
                                 (callee booleanp)
                                 (scope scopep))
  :guard (rust$::expression-case expr :path-expression)
  :returns (mv erp (new-expr rust$::expressionp))
  :short "Resolve a path expression, which may be the callee of a call."
  (b* (((reterr) (rust$::irr-expression))
       (path (rust$::expression-path-expression->path expr)))
    (rust$::path-expression-case
     path
     :path-in-expression
     (b* (((erp new-path) (resolve-value-path path.path callee scope)))
       (retok (rust$::change-expression-path-expression
               expr
               :path (rust$::path-expression-path-in-expression new-path))))
     :qualified-path-in-expression
     (reterr (list :outside-r0
                   (rust$::node-info->span
                    (rust$::expression-path-expression->info expr))
                   "a qualified path")))))

(defines resolve-expressions
  :short "Resolve expressions, blocks, and statements."
  :flag-local nil

  (define resolve-expression ((expr rust$::expressionp) (scope scopep))
    :returns (mv erp (new-expr rust$::expressionp))
    :parents (resolver resolve-expressions)
    :short "Resolve an expression."
    :measure (rust$::expression-count expr)
    (b* (((reterr) (rust$::irr-expression)))
      (rust$::expression-case
       expr
       :literal-expression (retok (rust$::expression-fix expr))
       :path-expression (resolve-path-expression expr nil scope)
       :borrow-expression
       (b* (((when expr.raw)
             (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                           "a raw borrow")))
            ((erp new-sub) (resolve-expression expr.expression scope)))
         (retok (rust$::change-borrow-expression expr :expression new-sub)))
       :dereference-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope)))
         (retok (rust$::change-dereference-expression expr
                                                      :expression new-sub)))
       :error-propagation-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "the ? operator"))
       :negation-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope)))
         (retok (rust$::change-negation-expression expr :expression new-sub)))
       :arithmetic-or-logical-expression
       (b* (((erp new-left) (resolve-expression expr.left scope))
            ((erp new-right) (resolve-expression expr.right scope)))
         (retok (rust$::change-arithmetic-or-logical-expression
                 expr :left new-left :right new-right)))
       :comparison-expression
       (b* (((erp new-left) (resolve-expression expr.left scope))
            ((erp new-right) (resolve-expression expr.right scope)))
         (retok (rust$::change-comparison-expression
                 expr :left new-left :right new-right)))
       :lazy-boolean-expression
       (b* (((erp new-left) (resolve-expression expr.left scope))
            ((erp new-right) (resolve-expression expr.right scope)))
         (retok (rust$::change-lazy-boolean-expression
                 expr :left new-left :right new-right)))
       :type-cast-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope))
            ((erp new-type) (resolve-type expr.type scope)))
         (retok (rust$::change-type-cast-expression
                 expr :expression new-sub :type new-type)))
       :assignment-expression
       (b* (((when (and (not (scope->beyond-r0 scope))
                        (destructuring-assignee-p expr.left scope)))
             (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                           "a destructuring assignment")))
            ((erp new-left) (resolve-expression expr.left scope))
            ((erp new-right) (resolve-expression expr.right scope)))
         (retok (rust$::change-assignment-expression
                 expr :left new-left :right new-right)))
       :compound-assignment-expression
       (b* (((erp new-left) (resolve-expression expr.left scope))
            ((erp new-right) (resolve-expression expr.right scope)))
         (retok (rust$::change-compound-assignment-expression
                 expr :left new-left :right new-right)))
       :grouped-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope)))
         (retok (rust$::change-grouped-expression expr :expression new-sub)))
       :array-expression
       (b* (((when (rust$::array-elements-option-case expr.elements :none))
             (retok (rust$::expression-fix expr)))
            ((erp new-elements)
             (resolve-array-elements
              (rust$::array-elements-option-some->val expr.elements)
              scope)))
         (retok (rust$::change-array-expression expr :elements new-elements)))
       :await-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "await"))
       :index-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope))
            ((erp new-index) (resolve-expression expr.index scope)))
         (retok (rust$::change-index-expression
                 expr :expression new-sub :index new-index)))
       :tuple-expression
       (b* (((erp new-elements) (resolve-expression-list expr.elements scope)))
         (retok (rust$::change-tuple-expression expr :elements new-elements)))
       :tuple-indexing-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope)))
         (retok (rust$::change-tuple-indexing-expression
                 expr :expression new-sub)))
       :struct-expr-struct
       (b* (((when expr.et-cetera)
             (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                           "a struct expression with .. and no base")))
            ((erp new-path) (resolve-struct-path expr.path scope))
            ((erp new-fields)
             (resolve-struct-expr-field-list expr.fields scope))
            ((when (rust$::expression-option-case expr.base :none))
             (retok (rust$::change-struct-expr-struct
                     expr :path new-path :fields new-fields)))
            ((erp new-base)
             (resolve-expression (rust$::expression-option-some->val expr.base)
                                 scope)))
         (retok (rust$::change-struct-expr-struct
                 expr :path new-path :fields new-fields :base new-base)))
       :call-expression
       (b* (((erp new-function)
             (if (rust$::expression-case expr.function :path-expression)
                 (resolve-path-expression expr.function t scope)
               (resolve-expression expr.function scope)))
            ((erp new-arguments)
             (resolve-expression-list expr.arguments scope)))
         (retok (rust$::change-call-expression
                 expr :function new-function :arguments new-arguments)))
       :method-call-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a method call"))
       :field-expression
       (b* (((erp new-sub) (resolve-expression expr.expression scope)))
         (retok (rust$::change-field-expression expr :expression new-sub)))
       :closure-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a closure"))
       :async-block-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "an async block"))
       :continue-expression
       (if (jump-valid-p expr.label nil nil scope)
           (retok (rust$::expression-fix expr))
         (reterr (jump-error expr.label nil
                             (rust$::node-info->span expr.info) scope)))
       :break-expression
       (b* ((value (rust$::expression-option-case expr.expression :some))
            ((unless (jump-valid-p expr.label t value scope))
             (reterr (jump-error expr.label t
                                 (rust$::node-info->span expr.info) scope)))
            ((unless value) (retok (rust$::expression-fix expr)))
            ((erp new-value)
             (resolve-expression
              (rust$::expression-option-some->val expr.expression)
              scope)))
         (retok (rust$::change-break-expression expr :expression new-value)))
       :range-expr
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a range"))
       :range-from-expr
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a range"))
       :range-to-expr
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a range"))
       :range-full-expr
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a range"))
       :range-inclusive-expr
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a range"))
       :range-to-inclusive-expr
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a range"))
       :return-expression
       (b* (((when (rust$::expression-option-case expr.expression :none))
             (retok (rust$::expression-fix expr)))
            ((erp new-value)
             (resolve-expression
              (rust$::expression-option-some->val expr.expression)
              scope)))
         (retok (rust$::change-return-expression expr :expression new-value)))
       :underscore-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "an underscore expression"))
       :macro-invocation
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a macro invocation"))
       :block-expression
       (b* (((erp new-block) (resolve-block-expression expr.block scope)))
         (retok (rust$::change-expression-block-expression expr
                                                           :block new-block)))
       :const-block-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a const block"))
       :unsafe-block-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "an unsafe block"))
       :infinite-loop-expression
       (b* (((unless (label-option-valid-p expr.label))
             (reterr (label-option-error expr.label)))
            ((erp new-block)
             (resolve-block-expression
              expr.block
              (scope-enter-loop expr.label (label-kind-loop) scope))))
         (retok (rust$::change-infinite-loop-expression expr
                                                        :block new-block)))
       :predicate-loop-expression
       (b* (((unless (label-option-valid-p expr.label))
             (reterr (label-option-error expr.label)))
            ((erp new-conditions)
             (resolve-conditions expr.conditions
                                 (scope-enter-while-condition expr.label
                                                              scope)))
            ((erp new-block)
             (resolve-block-expression
              expr.block
              (scope-add-locals (conditions-binding-names new-conditions)
                                (scope-enter-loop expr.label
                                                  (label-kind-while)
                                                  scope)))))
         (retok (rust$::change-predicate-loop-expression
                 expr :conditions new-conditions :block new-block)))
       :iterator-loop-expression
       (reterr (list :outside-r0 (rust$::node-info->span expr.info)
                     "a for loop"))
       :label-block-expression
       (b* (((unless (label-name-valid-p expr.label))
             (reterr (list :invalid
                           (rust$::node-info->span
                            (rust$::lifetime->info expr.label))
                           "a label with the name of a keyword")))
            ((erp new-block)
             (resolve-block-expression
              expr.block
              (scope-enter-labeled-block expr.label scope))))
         (retok (rust$::change-label-block-expression expr
                                                      :block new-block)))
       :if-expression
       (b* (((erp new-conditions) (resolve-conditions expr.conditions scope))
            ((erp new-block)
             (resolve-block-expression
              expr.block
              (scope-add-locals (conditions-binding-names new-conditions)
                                scope)))
            ((when (rust$::expression-option-case expr.else :none))
             (retok (rust$::change-if-expression
                     expr :conditions new-conditions :block new-block)))
            ((erp new-else)
             (resolve-expression (rust$::expression-option-some->val expr.else)
                                 scope)))
         (retok (rust$::change-if-expression expr
                                             :conditions new-conditions
                                             :block new-block
                                             :else new-else)))
       :match-expression
       (b* (((erp new-scrutinee) (resolve-expression expr.scrutinee scope))
            ((erp new-arms) (resolve-match-arm-list expr.arms scope)))
         (retok (rust$::change-match-expression expr
                                                :scrutinee new-scrutinee
                                                :arms new-arms))))))

  (define resolve-expression-list ((exprs rust$::expression-listp)
                                   (scope scopep))
    :returns (mv erp (new-exprs rust$::expression-listp))
    :parents (resolver resolve-expressions)
    :short "Resolve some expressions."
    :measure (rust$::expression-list-count exprs)
    (b* (((reterr) nil)
         ((when (endp exprs)) (retok nil))
         ((erp new-expr) (resolve-expression (car exprs) scope))
         ((erp new-exprs) (resolve-expression-list (cdr exprs) scope)))
      (retok (cons new-expr new-exprs))))

  (define resolve-array-elements ((elements rust$::array-elementsp)
                                  (scope scopep))
    :returns (mv erp (new-elements rust$::array-elementsp))
    :parents (resolver resolve-expressions)
    :short "Resolve the elements of an array expression."
    :measure (rust$::array-elements-count elements)
    (b* (((reterr) (rust$::irr-array-elements)))
      (rust$::array-elements-case
       elements
       :list
       (b* (((erp new-exprs) (resolve-expression-list elements.elements scope)))
         (retok (rust$::change-array-elements-list elements
                                                   :elements new-exprs)))
       :repeat
       (b* (((erp new-repeat)
             (resolve-expression elements.repeat-operand scope))
            ((erp new-length)
             (resolve-expression elements.length-operand scope)))
         (retok (rust$::change-array-elements-repeat
                 elements
                 :repeat-operand new-repeat
                 :length-operand new-length))))))

  (define resolve-struct-expr-field ((field rust$::struct-expr-fieldp)
                                     (scope scopep))
    :returns (mv erp (new-field rust$::struct-expr-fieldp))
    :parents (resolver resolve-expressions)
    :short "Resolve a field of a struct expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "The shorthand @('x') is the field @('x') with the path expression
       @('x') as its expression:
       when the name refers to an item,
       resolution writes the field with the expression @('crate::x')."))
    :measure (rust$::struct-expr-field-count field)
    (b* (((reterr) (rust$::irr-struct-expr-field)))
      (rust$::struct-expr-field-case
       field
       :shorthand
       (b* ((name (rust$::identifier->name field.name))
            ((when (member-equal name (scope->locals scope)))
             (retok (rust$::struct-expr-field-fix field)))
            (kind (value-item-kind name (scope->items scope)))
            (span (rust$::node-info->span field.info))
            ((when (eq kind :unit-struct))
             (retok (struct-expr-field-of-item field)))
            ((when kind)
             (if (scope->beyond-r0 scope)
                 (retok (struct-expr-field-of-item field))
               (reterr (list :outside-r0 span
                             "a function used as a value"))))
            ((when (member-equal name *prelude-value-names*))
             (if (scope->beyond-r0 scope)
                 (retok (rust$::struct-expr-field-fix field))
               (reterr (list :outside-r0 span
                             "a value of the standard library's prelude")))))
         (reterr (list :invalid span "a value that is not in scope")))
       :identifier
       (b* (((erp new-expr) (resolve-expression field.expression scope)))
         (retok (rust$::change-struct-expr-field-identifier
                 field :expression new-expr)))
       :tuple-index
       (b* (((erp new-expr) (resolve-expression field.expression scope)))
         (retok (rust$::change-struct-expr-field-tuple-index
                 field :expression new-expr))))))

  (define resolve-struct-expr-field-list
    ((fields rust$::struct-expr-field-listp)
     (scope scopep))
    :returns (mv erp (new-fields rust$::struct-expr-field-listp))
    :parents (resolver resolve-expressions)
    :short "Resolve some fields of a struct expression."
    :measure (rust$::struct-expr-field-list-count fields)
    (b* (((reterr) nil)
         ((when (endp fields)) (retok nil))
         ((erp new-field) (resolve-struct-expr-field (car fields) scope))
         ((erp new-fields)
          (resolve-struct-expr-field-list (cdr fields) scope)))
      (retok (cons new-field new-fields))))

  (define resolve-match-arm ((arm rust$::match-armp) (scope scopep))
    :returns (mv erp (new-arm rust$::match-armp))
    :parents (resolver resolve-expressions)
    :short "Resolve an arm of a @('match')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The bindings of the pattern are in scope
       in the guard and in the body.
       A guard of R0 is an expression."))
    :measure (rust$::match-arm-count arm)
    (b* (((reterr) (rust$::irr-match-arm))
         ((rust$::match-arm arm) arm)
         (span (rust$::node-info->span arm.info))
         ((erp new-pattern) (resolve-pattern arm.pattern scope))
         ((unless (pattern-bindings-valid-p new-pattern))
          (reterr (list :invalid span "a pattern with invalid bindings")))
         (arm-scope (scope-add-locals
                     (binding-list-names (pattern-bindings new-pattern))
                     scope))
         ((when (rust$::conditions-option-case arm.guard :none))
          (b* (((erp new-body) (resolve-expression arm.body arm-scope)))
            (retok (rust$::change-match-arm arm
                                            :pattern new-pattern
                                            :body new-body))))
         (guard-conditions (rust$::conditions-option-some->val arm.guard))
         ((unless (rust$::conditions-case guard-conditions :expression))
          (reterr (list :outside-r0 span "a let in a match guard")))
         ((erp new-guard)
          (resolve-expression
           (rust$::conditions-expression->expression guard-conditions)
           arm-scope))
         ((erp new-body) (resolve-expression arm.body arm-scope)))
      (retok (rust$::change-match-arm
              arm
              :pattern new-pattern
              :guard (rust$::conditions-expression new-guard)
              :body new-body))))

  (define resolve-match-arm-list ((arms rust$::match-arm-listp)
                                  (scope scopep))
    :returns (mv erp (new-arms rust$::match-arm-listp))
    :parents (resolver resolve-expressions)
    :short "Resolve some arms of a @('match')."
    :measure (rust$::match-arm-list-count arms)
    (b* (((reterr) nil)
         ((when (endp arms)) (retok nil))
         ((erp new-arm) (resolve-match-arm (car arms) scope))
         ((erp new-arms) (resolve-match-arm-list (cdr arms) scope)))
      (retok (cons new-arm new-arms))))

  (define resolve-conditions ((conditions rust$::conditionsp)
                              (scope scopep))
    :returns (mv erp (new-conditions rust$::conditionsp))
    :parents (resolver resolve-expressions)
    :short "Resolve the conditions of an @('if') or a @('while')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The conditions of R0 are an expression or one @('let').
       The names that the pattern of the @('let') binds
       are in scope in the block that the conditions guard
       (see @(tsee conditions-binding-names))."))
    :measure (rust$::conditions-count conditions)
    (b* (((reterr) (rust$::irr-conditions)))
      (rust$::conditions-case
       conditions
       :expression
       (b* (((erp new-expr) (resolve-expression conditions.expression scope)))
         (retok (rust$::change-conditions-expression conditions
                                                     :expression new-expr)))
       :let-chain
       (b* ((lets conditions.conditions)
            (span (let-chain-span lets))
            ((unless (and (consp lets)
                          (endp (cdr lets))
                          (rust$::let-chain-condition-case (car lets) :let)))
             (reterr (list :outside-r0 span "a let chain")))
            (let-condition (car lets))
            ((erp new-scrutinee)
             (resolve-expression
              (rust$::let-chain-condition-let->scrutinee let-condition)
              scope))
            ((erp new-pattern)
             (resolve-pattern
              (rust$::let-chain-condition-let->pattern let-condition)
              scope))
            ((unless (pattern-bindings-valid-p new-pattern))
             (reterr (list :invalid span "a pattern with invalid bindings"))))
         (retok (rust$::change-conditions-let-chain
                 conditions
                 :conditions (list (rust$::change-let-chain-condition-let
                                    let-condition
                                    :pattern new-pattern
                                    :scrutinee new-scrutinee))))))))

  (define resolve-block-expression ((block rust$::block-expressionp)
                                    (scope scopep))
    :returns (mv erp (new-block rust$::block-expressionp))
    :parents (resolver resolve-expressions)
    :short "Resolve a block."
    :long
    (xdoc::topstring
     (xdoc::p
      "The locals that the @('let') statements of the block bind
       are in scope in the statements after them,
       and in the final operand."))
    :measure (rust$::block-expression-count block)
    (b* (((reterr) (rust$::irr-block-expression))
         ((rust$::block-expression block) block)
         ((erp new-stmts) (resolve-statement-list block.statements scope))
         ((when (rust$::expression-option-case block.final-operand :none))
          (retok (rust$::change-block-expression block
                                                 :statements new-stmts)))
         ((erp new-final)
          (resolve-expression
           (rust$::expression-option-some->val block.final-operand)
           (scope-add-locals (statement-list-binding-names new-stmts)
                             scope))))
      (retok (rust$::change-block-expression block
                                             :statements new-stmts
                                             :final-operand new-final))))

  (define resolve-statement-list ((stmts rust$::statement-listp)
                                  (scope scopep))
    :returns (mv erp (new-stmts rust$::statement-listp))
    :parents (resolver resolve-expressions)
    :short "Resolve the statements of a block, in order."
    :long
    (xdoc::topstring
     (xdoc::p
      "A @('let') statement of R0 has an initializer and no @('else').
       The locals that its pattern binds are in scope after it,
       not in its initializer."))
    :measure (rust$::statement-list-count stmts)
    (b* (((reterr) nil)
         ((when (endp stmts)) (retok nil))
         (stmt (car stmts)))
      (rust$::statement-case
       stmt
       :empty
       (b* (((erp new-stmts) (resolve-statement-list (cdr stmts) scope)))
         (retok (cons (rust$::statement-fix stmt) new-stmts)))
       :item
       (reterr (list :outside-r0 (item-span stmt.item) "an item in a block"))
       :let-statement
       (b* ((span (rust$::node-info->span stmt.info))
            ((unless (rust$::expression-option-case stmt.expression :some))
             (reterr (list :outside-r0 span "a let without an initializer")))
            ((unless (rust$::block-expression-option-case stmt.else :none))
             (reterr (list :outside-r0 span "a let with else")))
            ((erp new-type) (resolve-type-option stmt.type scope))
            ((erp new-init)
             (resolve-expression
              (rust$::expression-option-some->val stmt.expression)
              scope))
            ((erp new-pattern) (resolve-pattern-no-top-alt stmt.pattern scope))
            ((unless (pattern-no-top-alt-bindings-valid-p new-pattern))
             (reterr (list :invalid span "a pattern with invalid bindings")))
            ((erp new-stmts)
             (resolve-statement-list
              (cdr stmts)
              (scope-add-locals
               (binding-list-names (pattern-no-top-alt-bindings new-pattern))
               scope))))
         (retok (cons (rust$::change-let-statement stmt
                                                   :pattern new-pattern
                                                   :type new-type
                                                   :expression new-init)
                      new-stmts)))
       :expression-statement
       (b* (((erp new-expr) (resolve-expression stmt.expression scope))
            ((erp new-stmts) (resolve-statement-list (cdr stmts) scope)))
         (retok (cons (rust$::change-expression-statement stmt
                                                          :expression new-expr)
                      new-stmts))))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual resolve-expressions))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items and crates.

(define resolve-function-param-list ((params rust$::function-param-listp)
                                     (scope scopep))
  :returns (mv erp (new-params rust$::function-param-listp))
  :short "Resolve the parameters of a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "A parameter of R0 is a pattern with a type."))
  (b* (((reterr) nil)
       ((when (endp params)) (retok nil))
       (param (car params)))
    (rust$::function-param-case
     param
     :function-param-pattern
     (b* (((unless (rust$::type-option-case param.type :some))
           (reterr (list :outside-r0 (rust$::node-info->span param.info)
                         "a parameter without a type")))
          ((erp new-pattern) (resolve-pattern-no-top-alt param.pattern scope))
          ((erp new-type)
           (resolve-type (rust$::type-option-some->val param.type) scope))
          ((erp new-params) (resolve-function-param-list (cdr params) scope)))
       (retok (cons (rust$::change-function-param-pattern param
                                                          :pattern new-pattern
                                                          :type new-type)
                    new-params)))
     :variadic
     (reterr (list :outside-r0 (rust$::node-info->span param.info)
                   "a variadic parameter"))
     :type
     (reterr (list :outside-r0 (rust$::node-info->span param.info)
                   "a parameter without a pattern")))))

(define resolve-struct-field-list ((fields rust$::struct-field-listp)
                                   (variant booleanp)
                                   (scope scopep))
  :returns (mv erp (new-fields rust$::struct-field-listp))
  :short "Resolve the named fields of a struct or of a variant."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fields of a variant have no visibility (rustc's error E0449);
     @('variant') says whether the fields are those of a variant."))
  (b* (((reterr) nil)
       ((when (endp fields)) (retok nil))
       ((rust$::struct-field field) (car fields))
       ((when (and variant
                   (rust$::visibility-option-case field.vis :some)))
        (reterr (list :invalid (rust$::node-info->span field.info)
                      "a visibility on a field of a variant")))
       ((erp new-type) (resolve-type field.type scope))
       ((erp new-fields)
        (resolve-struct-field-list (cdr fields) variant scope)))
    (retok (cons (rust$::change-struct-field (car fields) :type new-type)
                 new-fields))))

(define resolve-tuple-field-list ((fields rust$::tuple-field-listp)
                                  (variant booleanp)
                                  (scope scopep))
  :returns (mv erp (new-fields rust$::tuple-field-listp))
  :short "Resolve the positional fields of a struct or of a variant."
  (b* (((reterr) nil)
       ((when (endp fields)) (retok nil))
       ((rust$::tuple-field field) (car fields))
       ((when (and variant
                   (rust$::visibility-option-case field.vis :some)))
        (reterr (list :invalid (rust$::node-info->span field.info)
                      "a visibility on a field of a variant")))
       ((erp new-type) (resolve-type field.type scope))
       ((erp new-fields) (resolve-tuple-field-list (cdr fields) variant scope)))
    (retok (cons (rust$::change-tuple-field (car fields) :type new-type)
                 new-fields))))

(define resolve-enum-item ((eitem rust$::enum-itemp) (scope scopep))
  :returns (mv erp (new-eitem rust$::enum-itemp))
  :short "Resolve a variant of an enumeration."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variant has no visibility (rustc's error E0449),
     and a variant of R0 has no explicit discriminant."))
  (b* (((reterr) (rust$::irr-enum-item))
       ((rust$::enum-item eitem) eitem)
       (span (rust$::node-info->span eitem.info))
       ((when (rust$::visibility-option-case eitem.vis :some))
        (reterr (list :invalid span "a visibility on a variant")))
       ((when (rust$::expression-option-case eitem.discriminant :some))
        (reterr (list :outside-r0 span "an explicit discriminant")))
       ((when (rust$::enum-item-fields-option-case eitem.fields :none))
        (retok (rust$::enum-item-fix eitem)))
       (fields (rust$::enum-item-fields-option-some->val eitem.fields)))
    (rust$::enum-item-fields-case
     fields
     :enum-item-tuple
     (b* (((erp new-fields) (resolve-tuple-field-list fields.fields t scope)))
       (retok (rust$::change-enum-item
               eitem
               :fields (rust$::change-enum-item-tuple fields
                                                      :fields new-fields))))
     :enum-item-struct
     (b* (((erp new-fields) (resolve-struct-field-list fields.fields t scope)))
       (retok (rust$::change-enum-item
               eitem
               :fields (rust$::change-enum-item-struct fields
                                                       :fields new-fields)))))))

(define resolve-enum-item-list ((eitems rust$::enum-item-listp)
                                (scope scopep))
  :returns (mv erp (new-eitems rust$::enum-item-listp))
  :short "Resolve the variants of an enumeration."
  (b* (((reterr) nil)
       ((when (endp eitems)) (retok nil))
       ((erp new-eitem) (resolve-enum-item (car eitems) scope))
       ((erp new-eitems) (resolve-enum-item-list (cdr eitems) scope)))
    (retok (cons new-eitem new-eitems))))

(define resolve-item ((item rust$::itemp) (scope scopep))
  :returns (mv erp (new-item rust$::itemp))
  :short "Resolve an item."
  :long
  (xdoc::topstring
   (xdoc::p
    "The items of R0 are functions, structs, and enumerations,
     without generic parameters or @('where') clauses.
     A function of R0 has a body and no @('self') parameter.
     The locals that the parameters bind are in scope in the body:
     no two parameters bind the same name (rustc's error E0415)."))
  (b* (((reterr) (rust$::irr-item))
       (span (item-span item)))
    (rust$::item-case
     item
     :function
     (b* (((unless (rust$::generic-params-option-case item.generic-params
                                                      :none))
           (reterr (list :outside-r0 span "generic parameters")))
          ((unless (rust$::where-clause-option-case item.where-clause :none))
           (reterr (list :outside-r0 span "a where clause")))
          ((unless (rust$::self-param-option-case item.self-param :none))
           (reterr (list :outside-r0 span "a self parameter")))
          ((unless (rust$::block-expression-option-case item.body :some))
           (reterr (list :outside-r0 span "a function without a body")))
          ((erp new-params) (resolve-function-param-list item.parameters scope))
          ((unless (function-param-list-bindings-valid-p new-params))
           (reterr (list :invalid span "parameters with invalid bindings")))
          ((erp new-return-type) (resolve-type-option item.return-type scope))
          ((erp new-body)
           (resolve-block-expression
            (rust$::block-expression-option-some->val item.body)
            (scope-add-locals
             (binding-list-names (function-param-list-bindings new-params))
             scope))))
       (retok (rust$::change-function item
                                      :parameters new-params
                                      :return-type new-return-type
                                      :body new-body)))
     :struct-struct
     (b* (((unless (rust$::generic-params-option-case item.generic-params
                                                      :none))
           (reterr (list :outside-r0 span "generic parameters")))
          ((unless (rust$::where-clause-option-case item.where-clause :none))
           (reterr (list :outside-r0 span "a where clause")))
          ((erp new-fields) (resolve-struct-field-list item.fields nil scope)))
       (retok (rust$::change-struct-struct item :fields new-fields)))
     :tuple-struct
     (b* (((unless (rust$::generic-params-option-case item.generic-params
                                                      :none))
           (reterr (list :outside-r0 span "generic parameters")))
          ((unless (rust$::where-clause-option-case item.where-clause :none))
           (reterr (list :outside-r0 span "a where clause")))
          ((erp new-fields) (resolve-tuple-field-list item.fields nil scope)))
       (retok (rust$::change-tuple-struct item :fields new-fields)))
     :enumeration
     (b* (((unless (rust$::generic-params-option-case item.generic-params
                                                      :none))
           (reterr (list :outside-r0 span "generic parameters")))
          ((unless (rust$::where-clause-option-case item.where-clause :none))
           (reterr (list :outside-r0 span "a where clause")))
          ((erp new-eitems) (resolve-enum-item-list item.items scope)))
       (retok (rust$::change-enumeration item :items new-eitems)))
     :otherwise
     (reterr
      (list :outside-r0 span
            "an item other than a function, a struct, and an enumeration")))))

(define resolve-item-list ((items rust$::item-listp) (scope scopep))
  :returns (mv erp (new-items rust$::item-listp))
  :short "Resolve some items."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((erp new-item) (resolve-item (car items) scope))
       ((erp new-items) (resolve-item-list (cdr items) scope)))
    (retok (cons new-item new-items))))

(define resolve-crate-mode ((crate rust$::cratep) (beyond-r0 booleanp))
  :returns (mv erp (new-crate rust$::cratep))
  :short "Resolve a crate,
          with or without the rules for the names beyond R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The items of the crate define each name once in each namespace,
     and each variant once in its enumeration (rustc's error E0428).
     Each item is resolved in the scope of the items of the crate,
     with no locals and no labels."))
  (b* (((reterr) (rust$::irr-crate))
       ((rust$::crate crate) crate)
       ((unless (item-list-names-distinct-p crate.items))
        (reterr (list :invalid (rust$::node-info->span crate.info)
                      "a name that the items define twice")))
       ((erp new-items)
        (resolve-item-list crate.items
                           (make-scope :items crate.items
                                       :beyond-r0 beyond-r0))))
    (retok (rust$::change-crate crate :items new-items))))

(define resolve-crate ((crate rust$::cratep))
  :returns (mv erp (new-crate rust$::cratep))
  :short "Resolve a crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "This returns the crate that the judgment of resolution
     relates to the crate, if there is one
     (see @(tsee crate-resolution-p)).
     Otherwise, if the crate resolves
     with the rules for the names beyond R0,
     its names are beyond R0 (see @(tsee crate-names-beyond-r0-p)),
     and the error is @(':outside-r0'),
     with the span and the description of the first name beyond R0;
     if it does not, the error is that of
     the resolution with those rules,
     which is @(':invalid') unless the crate has
     a construct outside R0 that the predicate of R0 rejects."))
  (b* (((mv erp new) (resolve-crate-mode crate nil))
       ((unless erp) (mv nil new))
       ((mv erp-beyond &) (resolve-crate-mode crate t))
       ((when erp-beyond) (mv erp-beyond (rust$::irr-crate)))
       (erp (true-list-fix erp)))
    (mv (list :outside-r0 (second erp) (third erp))
        (rust$::irr-crate))))
