; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../subsets/r0")

(include-book "kestrel/fty/deffixequiv-sk" :dir :system)
(include-book "std/util/define-sk" :dir :system)

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ resolution
  :parents (name-resolution)
  :short "The judgment of name resolution for R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "The judgment relates a crate of R0 and its resolved crate:
     the same crate, with each reference to an item
     written as a path from @('crate'),
     and each identifier pattern that names a unit struct
     written as the path pattern @('crate::S').
     It has a rule for each construct,
     which carries the names in scope (see @(tsee scope)).
     A crate has a resolved crate when every name in it
     refers to something that the rules allow;
     the errors of name resolution are the cases without a rule.")
   (xdoc::p
    "Here are also the definitions that the judgment
     and the resolver share:
     the names that the standard library's prelude
     and the language put in scope,
     what the items of a crate define,
     the forms of the paths of R0
     and the paths that resolution writes,
     and the bindings of patterns."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes.

(fty::deftagsum label-kind
  :short "Fixtype of the kinds of constructs that can have labels."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are @('loop'), @('while'), and blocks.
     They are also the constructs that @('break') can leave."))
  (:loop ())
  (:while ())
  (:block ())
  :pred label-kindp)

(fty::deflist label-kind-list
  :short "Fixtype of lists of kinds of constructs that can have labels."
  :elt-type label-kind
  :true-listp t
  :elementp-of-nil nil
  :pred label-kind-listp)

(fty::defoption label-kind-option
  label-kind
  :short "Fixtype of optional kinds of constructs that can have labels."
  :pred label-kind-optionp)

(fty::defprod label
  :short "Fixtype of the labels in scope."
  :long
  (xdoc::topstring
   (xdoc::p
    "A label in scope has a name,
     and the kind of the construct that it labels."))
  ((name string)
   (kind label-kind))
  :pred labelp)

(fty::deflist label-list
  :short "Fixtype of lists of labels in scope."
  :elt-type label
  :true-listp t
  :elementp-of-nil nil
  :pred label-listp)

(fty::defprod scope
  :short "Fixtype of scopes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A scope is what is in scope at a point of a crate:")
   (xdoc::ul
    (xdoc::li
     "The items of the crate,
      which are in scope in the whole crate, in any order.")
    (xdoc::li
     "The names of the locals in scope, the innermost first.
      A local shadows an outer local with the same name,
      and a function of the crate.")
    (xdoc::li
     "The labels in scope, the innermost first,
      with the kinds of the constructs that they label.")
    (xdoc::li
     "The constructs that @('break') can leave around the point,
      loops and labeled blocks, the innermost first.")
    (xdoc::li
     "Whether the point is in the condition of a @('while')
      (or in the scrutinee of a @('while let')),
      and not in a loop inside it.")
    (xdoc::li
     "Whether the rules for the names beyond R0 apply
      (see @(tsee crate-names-beyond-r0-p))."))
   (xdoc::p
    "The third to fifth are those of the scopes of labels,
     and of the checks of @('break') and @('continue')."))
  ((items rust$::item-list)
   (locals str::string-list)
   (labels label-list)
   (breakables label-kind-list)
   (in-while-condition bool)
   (beyond-r0 bool))
  :pred scopep)

(fty::deftagsum path-names
  :short "Fixtype of the names in the paths of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "A path of R0 is one name, @('x'),
     or the name of an enumeration and the name of one of its variants,
     @('E::V'),
     with @('crate') before them or not
     (see @(tsee path-idents-r0p))."))
  (:name ((crate bool)
          (name string)))
  (:variant ((crate bool)
             (enum string)
             (variant string)))
  :pred path-namesp)

(fty::defoption path-names-option
  path-names
  :short "Fixtype of optional names in the paths of R0."
  :pred path-names-optionp)

(fty::defprod binding
  :short "Fixtype of the bindings of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A binding has the name of the local that it binds,
     and whether @('ref') and @('mut') are written before it.
     The alternatives of an or-pattern must bind
     the same names, with the same @('ref') and @('mut')."))
  ((name string)
   (ref bool)
   (mut bool))
  :pred bindingp)

(fty::deflist binding-list
  :short "Fixtype of lists of bindings of patterns."
  :elt-type binding
  :true-listp t
  :elementp-of-nil nil
  :pred binding-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Names that are in scope without the crate defining them.

(defconst *primitive-type-names*
  ;; The primitive types, which the language puts in the type namespace.
  '("bool" "char" "str"
    "i8" "i16" "i32" "i64" "i128" "isize"
    "u8" "u16" "u32" "u64" "u128" "usize"
    "f16" "f32" "f64" "f128"))

(define primitive-type-name-p ((name stringp))
  :returns (yes/no booleanp)
  :short "Check if a name is the name of a primitive type."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the primitive types that rustc 1.87.0 and 1.100.0 resolve:
     the language puts them in the type namespace,
     where an item of the crate with the same name shadows them.
     Those that are not in R0, such as @('f64') and @('str'),
     are names beyond R0 (see @(tsee crate-names-beyond-r0-p)).
     @('f16') and @('f128') resolve too,
     and rustc rejects them later, as unstable."))
  (and (member-equal (acl2::str-fix name) *primitive-type-names*) t))

(defconst *r0-primitive-type-names*
  ;; The primitive types of R0.
  '("bool" "char"
    "i8" "i16" "i32" "i64" "i128" "isize"
    "u8" "u16" "u32" "u64" "u128" "usize"))

(define r0-primitive-type-name-p ((name stringp))
  :returns (yes/no booleanp)
  :short "Check if a name is the name of a primitive type of R0:
          an integer type, @('bool'), or @('char')."
  (and (member-equal (acl2::str-fix name) *r0-primitive-type-names*) t))

; The names of the standard library, which are beyond R0.
; Some names of the prelude are names of its edition 2024 only
; (Future and IntoFuture); they are beyond R0 in both editions.

(defconst *prelude-variant-names*
  ;; The variants that the prelude puts in the value namespace.
  '("None" "Some" "Ok" "Err"))

(defconst *prelude-value-names*
  ;; The functions and the variants of the prelude.
  '("drop" "align_of" "align_of_val" "size_of" "size_of_val"
    "None" "Some" "Ok" "Err"))

(defconst *prelude-type-names*
  ;; The types and traits of the prelude, in edition 2024.
  '("Copy" "Send" "Sized" "Sync" "Unpin"
    "Drop" "Fn" "FnMut" "FnOnce" "AsyncFn" "AsyncFnMut" "AsyncFnOnce"
    "Clone" "Eq" "Ord" "PartialEq" "PartialOrd"
    "AsMut" "AsRef" "From" "Into" "Default"
    "DoubleEndedIterator" "ExactSizeIterator" "Extend" "IntoIterator"
    "Iterator" "Option" "Result" "ToOwned" "Box" "String" "ToString" "Vec"
    "FromIterator" "TryFrom" "TryInto" "Future" "IntoFuture"))

(defconst *extern-prelude-names*
  ;; The crates of the extern prelude.
  '("std" "core"))

(defconst *blanket-function-names*
  ;; The functions that every type has, through the traits of the prelude
  ;; and their blanket implementations, as in E::from(e).
  '("from" "into" "try_from" "try_into"))

(define library-path-root-p ((name stringp))
  :returns (yes/no booleanp)
  :short "Check if the first name of a path @('E::V')
          is that of a part of the standard library:
          a primitive type, a type of the prelude, or a crate of it."
  (b* ((name (acl2::str-fix name)))
    (or (primitive-type-name-p name)
        (and (member-equal name *prelude-type-names*) t)
        (and (member-equal name *extern-prelude-names*) t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What the items of a crate define.

(define item-name ((item rust$::itemp))
  :returns (name stringp)
  :short "The name of a function, a struct, or an enumeration,
          and the empty string for other items."
  (rust$::item-case
   item
   :function (rust$::identifier->name item.name)
   :struct-struct (rust$::identifier->name item.name)
   :tuple-struct (rust$::identifier->name item.name)
   :enumeration (rust$::identifier->name item.name)
   :otherwise ""))

(define item-value-kind ((item rust$::itemp))
  :returns (kind symbolp)
  :short "What an item defines in the value namespace."
  :long
  (xdoc::topstring
   (xdoc::p
    "A function defines a function (@(':function')),
     a struct with positional fields the function that builds its values
     (@(':tuple-struct')),
     and a unit struct the constant of its type (@(':unit-struct')).
     A struct with named fields and an enumeration define nothing there
     (@('nil'))."))
  (rust$::item-case
   item
   :function :function
   :tuple-struct :tuple-struct
   :struct-struct (and item.semicolon :unit-struct)
   :otherwise nil))

(define item-type-kind ((item rust$::itemp))
  :returns (kind symbolp)
  :short "What an item defines in the type namespace:
          a struct (@(':struct')), an enumeration (@(':enum')),
          or nothing (@('nil'))."
  (rust$::item-case
   item
   :struct-struct :struct
   :tuple-struct :struct
   :enumeration :enum
   :otherwise nil))

(define value-item-kind ((name stringp) (items rust$::item-listp))
  :returns (kind symbolp)
  :short "What a name is in the value namespace of the items of a crate,
          if an item defines it there."
  (b* (((when (endp items)) nil)
       (item (car items))
       ((when (and (equal (item-name item) (acl2::str-fix name))
                   (item-value-kind item)))
        (item-value-kind item)))
    (value-item-kind name (cdr items))))

(define type-item-kind ((name stringp) (items rust$::item-listp))
  :returns (kind symbolp)
  :short "What a name is in the type namespace of the items of a crate,
          if an item defines it there."
  (b* (((when (endp items)) nil)
       (item (car items))
       ((when (and (equal (item-name item) (acl2::str-fix name))
                   (item-type-kind item)))
        (item-type-kind item)))
    (type-item-kind name (cdr items))))

(define enum-item-variant-kind ((eitem rust$::enum-itemp))
  :returns (kind symbolp)
  :short "How the fields of a variant are written:
          none (@(':unit')), positional (@(':tuple')), or named (@(':named'))."
  (b* ((fields (rust$::enum-item->fields eitem)))
    (rust$::enum-item-fields-option-case
     fields
     :none :unit
     :some (rust$::enum-item-fields-case fields.val
                                         :enum-item-tuple :tuple
                                         :enum-item-struct :named))))

(define enum-item-list-variant-kind ((name stringp)
                                     (eitems rust$::enum-item-listp))
  :returns (kind symbolp)
  :short "How the fields of the variant with a name are written,
          if an enumeration has one."
  (b* (((when (endp eitems)) nil)
       (eitem (car eitems))
       ((when (equal (rust$::identifier->name (rust$::enum-item->name eitem))
                     (acl2::str-fix name)))
        (enum-item-variant-kind eitem)))
    (enum-item-list-variant-kind name (cdr eitems))))

(define enum-variant-kind ((enum stringp)
                           (variant stringp)
                           (items rust$::item-listp))
  :returns (kind symbolp)
  :short "How the fields of a variant of an enumeration are written,
          if the items of a crate have an enumeration with that name
          and it has a variant with that name."
  (b* (((when (endp items)) nil)
       (item (car items))
       ((when (and (rust$::item-case item :enumeration)
                   (equal (item-name item) (acl2::str-fix enum))))
        (enum-item-list-variant-kind variant
                                     (rust$::enumeration->items item))))
    (enum-variant-kind enum variant (cdr items))))

;;;;;;;;;;;;;;;;;;;;

(define item-list-value-names ((items rust$::item-listp))
  :returns (names string-listp)
  :short "The names that some items define in the value namespace."
  (b* (((when (endp items)) nil)
       (item (car items))
       (names (item-list-value-names (cdr items))))
    (if (item-value-kind item)
        (cons (item-name item) names)
      names)))

(define item-list-type-names ((items rust$::item-listp))
  :returns (names string-listp)
  :short "The names that some items define in the type namespace."
  (b* (((when (endp items)) nil)
       (item (car items))
       (names (item-list-type-names (cdr items))))
    (if (item-type-kind item)
        (cons (item-name item) names)
      names)))

(define enum-item-list-names ((eitems rust$::enum-item-listp))
  :returns (names string-listp)
  :short "The names of the variants of an enumeration."
  (b* (((when (endp eitems)) nil))
    (cons (rust$::identifier->name (rust$::enum-item->name (car eitems)))
          (enum-item-list-names (cdr eitems)))))

(define item-list-variant-names-distinct-p ((items rust$::item-listp))
  :returns (yes/no booleanp)
  :short "Check if each enumeration among some items
          gives different names to its variants."
  (b* (((when (endp items)) t)
       (item (car items)))
    (and (or (not (rust$::item-case item :enumeration))
             (no-duplicatesp-equal
              (enum-item-list-names (rust$::enumeration->items item))))
         (item-list-variant-names-distinct-p (cdr items)))))

(define item-list-names-distinct-p ((items rust$::item-listp))
  :returns (yes/no booleanp)
  :short "Check if the items of a crate define each name once
          in each namespace, and each variant once in its enumeration."
  :long
  (xdoc::topstring
   (xdoc::p
    "A function and a struct with named fields can have the same name,
     since one is in the value namespace and the other in the type namespace,
     but a function and a unit struct cannot.
     rustc reports a name defined twice as error E0428."))
  (and (no-duplicatesp-equal (item-list-value-names items))
       (no-duplicatesp-equal (item-list-type-names items))
       (item-list-variant-names-distinct-p items)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Scopes.

(define scope-add-locals ((names string-listp) (scope scopep))
  :returns (new-scope scopep)
  :short "Bring some locals into scope."
  (change-scope scope
                :locals (append (str::string-list-fix names)
                                (scope->locals scope))))

(define label-list-lookup ((name stringp) (labels label-listp))
  :returns (kind? label-kind-optionp)
  :short "The kind of the construct that the innermost label with a name
          labels, if a label in scope has that name."
  (b* (((when (endp labels)) nil)
       (label (car labels))
       ((when (equal (label->name label) (acl2::str-fix name)))
        (label->kind label)))
    (label-list-lookup name (cdr labels))))

(define scope-add-label ((label rust$::lifetime-optionp)
                         (kind label-kindp)
                         (scope scopep))
  :returns (labels label-listp)
  :short "The labels in scope, with an optional label added."
  (rust$::lifetime-option-case
   label
   :none (scope->labels scope)
   :some (cons (make-label :name (rust$::lifetime->name label.val)
                           :kind kind)
               (scope->labels scope))))

(define scope-enter-loop ((label rust$::lifetime-optionp)
                          (kind label-kindp)
                          (scope scopep))
  :returns (new-scope scopep)
  :short "The scope in the body of a loop,
          a @('loop') or a @('while'), with an optional label."
  (change-scope scope
                :labels (scope-add-label label kind scope)
                :breakables (cons (label-kind-fix kind)
                                  (scope->breakables scope))
                :in-while-condition nil))

(define scope-enter-while-condition ((label rust$::lifetime-optionp)
                                     (scope scopep))
  :returns (new-scope scopep)
  :short "The scope in the condition of a @('while'),
          or in the scrutinee of a @('while let'),
          with an optional label."
  :long
  (xdoc::topstring
   (xdoc::p
    "The condition is in the loop:
     its label is in scope there,
     and @('break') with the label leaves the loop.
     @('break') and @('continue') without a label are errors there,
     until a loop inside the condition."))
  (change-scope scope
                :labels (scope-add-label label (label-kind-while) scope)
                :breakables (cons (label-kind-while)
                                  (scope->breakables scope))
                :in-while-condition t))

(define scope-enter-labeled-block ((label rust$::lifetimep) (scope scopep))
  :returns (new-scope scopep)
  :short "The scope in a labeled block."
  (change-scope scope
                :labels (cons (make-label :name (rust$::lifetime->name label)
                                          :kind (label-kind-block))
                              (scope->labels scope))
                :breakables (cons (label-kind-block)
                                  (scope->breakables scope))))

(define label-name-valid-p ((label rust$::lifetimep))
  :returns (yes/no booleanp)
  :short "Check if a label has a name that can be a label."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(''static') and @(''_') cannot be labels:
     rustc 1.87.0 reports them as invalid label names,
     and rustc 1.100.0 as keyword names."))
  (not (member-equal (rust$::lifetime->name label) '("static" "_"))))

(define label-option-valid-p ((label rust$::lifetime-optionp))
  :returns (yes/no booleanp)
  :short "Check if an optional label has a name that can be a label."
  (rust$::lifetime-option-case label
                               :none t
                               :some (label-name-valid-p label.val)))

(define jump-valid-p ((label rust$::lifetime-optionp)
                      (break booleanp)
                      (value booleanp)
                      (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if a @('break') or a @('continue') is valid in a scope."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('break') is a @('break') if true and a @('continue') if false,
     and @('value') says whether a @('break') has a value.")
   (xdoc::p
    "With a label, the label is in scope;
     @('continue') does not go on with a block,
     and @('break') with a value does not leave a @('while').
     Without a label, the innermost construct that @('break') can leave
     is a loop, not a labeled block,
     the point is not in the condition of a @('while'),
     and @('break') with a value does not leave a @('while')."))
  (rust$::lifetime-option-case
   label
   :some (b* ((kind (label-list-lookup (rust$::lifetime->name label.val)
                                       (scope->labels scope))))
           (and kind
                (not (and (not break) (label-kind-case kind :block)))
                (not (and break value (label-kind-case kind :while)))))
   :none (b* ((breakables (scope->breakables scope)))
           (and (consp breakables)
                (not (label-kind-case (car breakables) :block))
                (not (scope->in-while-condition scope))
                (not (and break
                          value
                          (label-kind-case (car breakables) :while)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The paths of R0.

(define path-ident-segment-name ((ident rust$::path-ident-segmentp))
  :guard (rust$::path-ident-segment-case ident :identifier)
  :returns (name stringp)
  :short "The name of a segment of a path that is an identifier."
  (rust$::identifier->name
   (rust$::path-ident-segment-identifier->identifier ident)))

(define path-ident-segment-list-names
  ((idents rust$::path-ident-segment-listp))
  :returns (names? path-names-optionp)
  :short "The names of the segments of a path, if it is a path of R0."
  (b* (((unless (consp idents)) nil)
       (crate (rust$::path-ident-segment-case (car idents) :crate))
       (idents (if crate (cdr idents) idents))
       ((unless (and (consp idents)
                     (rust$::path-ident-segment-case (car idents)
                                                     :identifier)))
        nil)
       (first (path-ident-segment-name (car idents)))
       ((when (endp (cdr idents)))
        (make-path-names-name :crate crate :name first))
       ((unless (and (rust$::path-ident-segment-case (cadr idents)
                                                     :identifier)
                     (endp (cddr idents))))
        nil))
    (make-path-names-variant :crate crate
                             :enum first
                             :variant (path-ident-segment-name
                                       (cadr idents)))))

(define path-in-expression-names ((path rust$::path-in-expressionp))
  :returns (names? path-names-optionp)
  :short "The names of a path of an expression or a pattern,
          if it is a path of R0."
  (b* (((rust$::path-in-expression path) path)
       ((when path.leading-colons) nil)
       ((unless (path-expr-segments-plain-p path.segments)) nil))
    (path-ident-segment-list-names
     (path-expr-segment-list-idents path.segments))))

(define type-path-names ((path rust$::type-pathp))
  :returns (names? path-names-optionp)
  :short "The names of a type path, if it is a path of R0."
  (b* (((rust$::type-path path) path)
       ((when path.leading-colons) nil)
       ((unless (type-path-segments-plain-p path.segments)) nil))
    (path-ident-segment-list-names
     (type-path-segment-list-idents path.segments))))

;;;;;;;;;;;;;;;;;;;;

(define crate-path-expr-segment ()
  :returns (segment rust$::path-expr-segmentp)
  :short "The segment @('crate') of a path in an expression or a pattern,
          as resolution writes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "No text describes it, so its node information is
     @(tsee rust$::irr-node-info)."))
  (rust$::make-path-expr-segment
   :info (rust$::irr-node-info)
   :ident (rust$::path-ident-segment-crate (rust$::irr-node-info))
   :generic-args nil
   :type-path-fn nil))

(define crate-type-path-segment ()
  :returns (segment rust$::type-path-segmentp)
  :short "The segment @('crate') of a type path, as resolution writes it."
  (rust$::make-type-path-segment
   :info (rust$::irr-node-info)
   :ident (rust$::path-ident-segment-crate (rust$::irr-node-info))
   :colons nil
   :generic-args nil
   :type-path-fn nil))

(define path-in-expression-from-crate ((path rust$::path-in-expressionp))
  :returns (new-path rust$::path-in-expressionp)
  :short "A path of an expression or a pattern, with @('crate') before it."
  (rust$::change-path-in-expression
   path
   :segments (cons (crate-path-expr-segment)
                   (rust$::path-in-expression->segments path))))

(define type-path-from-crate ((path rust$::type-pathp))
  :returns (new-path rust$::type-pathp)
  :short "A type path, with @('crate') before it."
  (rust$::change-type-path
   path
   :segments (cons (crate-type-path-segment)
                   (rust$::type-path->segments path))))

(define identifier-crate-path ((ident rust$::identifierp))
  :returns (path rust$::path-in-expressionp)
  :short "The path @('crate::x') of an identifier @('x')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the path that resolution writes
     for an identifier pattern that names a unit struct,
     and for the shorthand of a field of a struct expression
     or of a struct pattern whose name refers to an item.
     The path and its segment @('x') have the node information
     of the identifier."))
  (b* ((info (rust$::identifier->info ident)))
    (rust$::make-path-in-expression
     :info info
     :leading-colons nil
     :segments (list (crate-path-expr-segment)
                     (rust$::make-path-expr-segment
                      :info info
                      :ident (rust$::path-ident-segment-identifier ident)
                      :generic-args nil
                      :type-path-fn nil)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bindings of patterns.

(define binding-list-names ((bindings binding-listp))
  :returns (names string-listp)
  :short "The names of some bindings."
  (b* (((when (endp bindings)) nil))
    (cons (binding->name (car bindings))
          (binding-list-names (cdr bindings)))))

(defines bindings-of-patterns
  :short "The bindings of the patterns of a resolved crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "In a resolved crate, every identifier pattern is a binding,
     and so is every field of a struct pattern
     written as the shorthand of an identifier,
     since resolution writes those that name a unit struct as paths.
     The bindings of a pattern with alternatives
     are those of its first alternative:
     each alternative must bind the same names
     (see @(tsee pattern-bindings-valid-p))."))

  (define pattern-bindings ((pattern rust$::patternp))
    :returns (bindings binding-listp)
    :parents (bindings-of-patterns)
    :short "The bindings of a pattern with alternatives."
    :measure (rust$::pattern-count pattern)
    (b* ((alternatives (rust$::pattern->alternatives pattern)))
      (if (consp alternatives)
          (pattern-no-top-alt-bindings (car alternatives))
        nil)))

  (define pattern-no-top-alt-bindings ((pattern rust$::pattern-no-top-altp))
    :returns (bindings binding-listp)
    :parents (bindings-of-patterns)
    :short "The bindings of a pattern without alternatives at the top."
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern
     (cons (make-binding :name (rust$::identifier->name pattern.name)
                         :ref pattern.ref
                         :mut pattern.mut)
           (pattern-no-top-alt-option-bindings pattern.subpattern))
     :reference-pattern (pattern-no-top-alt-bindings pattern.pattern)
     :struct-pattern (struct-pattern-field-list-bindings pattern.fields)
     :tuple-struct-pattern (pattern-list-bindings pattern.items)
     :tuple-pattern (pattern-list-bindings pattern.items)
     :grouped-pattern (pattern-bindings pattern.pattern)
     :slice-pattern (pattern-list-bindings pattern.items)
     :otherwise nil))

  (define pattern-no-top-alt-option-bindings
    ((pattern? rust$::pattern-no-top-alt-optionp))
    :returns (bindings binding-listp)
    :parents (bindings-of-patterns)
    :short "The bindings of an optional pattern without alternatives
            at the top."
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-bindings pattern?.val)
     :none nil))

  (define pattern-list-bindings ((patterns rust$::pattern-listp))
    :returns (bindings binding-listp)
    :parents (bindings-of-patterns)
    :short "The bindings of some patterns, in order."
    :measure (rust$::pattern-list-count patterns)
    (b* (((when (endp patterns)) nil))
      (append (pattern-bindings (car patterns))
              (pattern-list-bindings (cdr patterns)))))

  (define struct-pattern-field-bindings ((field rust$::struct-pattern-fieldp))
    :returns (bindings binding-listp)
    :parents (bindings-of-patterns)
    :short "The bindings of a field of a struct pattern."
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index (pattern-bindings field.pattern)
     :identifier (pattern-bindings field.pattern)
     :shorthand (list (make-binding :name (rust$::identifier->name field.name)
                                    :ref field.ref
                                    :mut field.mut))
     :tuple-index-shorthand nil))

  (define struct-pattern-field-list-bindings
    ((fields rust$::struct-pattern-field-listp))
    :returns (bindings binding-listp)
    :parents (bindings-of-patterns)
    :short "The bindings of some fields of a struct pattern, in order."
    :measure (rust$::struct-pattern-field-list-count fields)
    (b* (((when (endp fields)) nil))
      (append (struct-pattern-field-bindings (car fields))
              (struct-pattern-field-list-bindings (cdr fields)))))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual bindings-of-patterns))

(define binding-list-same-p ((bindings1 binding-listp)
                             (bindings2 binding-listp))
  :returns (yes/no booleanp)
  :short "Check if two lists of bindings have the same bindings,
          in any order."
  (and (subsetp-equal (binding-list-fix bindings1)
                      (binding-list-fix bindings2))
       (subsetp-equal (binding-list-fix bindings2)
                      (binding-list-fix bindings1))
       t))

(define pattern-no-top-alt-list-same-bindings-p
  ((bindings binding-listp)
   (patterns rust$::pattern-no-top-alt-listp))
  :returns (yes/no booleanp)
  :short "Check if some patterns all have some bindings."
  (b* (((when (endp patterns)) t))
    (and (binding-list-same-p (pattern-no-top-alt-bindings (car patterns))
                              bindings)
         (pattern-no-top-alt-list-same-bindings-p bindings (cdr patterns)))))

(defines validity-of-pattern-bindings
  :short "Check if the bindings of the patterns of a resolved crate
          are valid."
  :long
  (xdoc::topstring
   (xdoc::p
    "No pattern binds a name twice,
     which rustc reports as error E0416;
     and the alternatives of an or-pattern
     bind the same names with the same @('ref') and @('mut'),
     which rustc reports as errors E0408 and E0409."))

  (define pattern-bindings-valid-p ((pattern rust$::patternp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of a pattern with alternatives are valid."
    :measure (rust$::pattern-count pattern)
    (b* ((alternatives (rust$::pattern->alternatives pattern)))
      (and (pattern-no-top-alt-list-bindings-valid-p alternatives)
           (or (endp alternatives)
               (pattern-no-top-alt-list-same-bindings-p
                (pattern-no-top-alt-bindings (car alternatives))
                (cdr alternatives))))))

  (define pattern-no-top-alt-bindings-valid-p
    ((pattern rust$::pattern-no-top-altp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of a pattern without alternatives
            at the top are valid."
    :measure (rust$::pattern-no-top-alt-count pattern)
    (and (no-duplicatesp-equal
          (binding-list-names (pattern-no-top-alt-bindings pattern)))
         (rust$::pattern-no-top-alt-case
          pattern
          :identifier-pattern (pattern-no-top-alt-option-bindings-valid-p
                               pattern.subpattern)
          :reference-pattern (pattern-no-top-alt-bindings-valid-p
                              pattern.pattern)
          :struct-pattern (struct-pattern-field-list-bindings-valid-p
                           pattern.fields)
          :tuple-struct-pattern (pattern-list-bindings-valid-p pattern.items)
          :tuple-pattern (pattern-list-bindings-valid-p pattern.items)
          :grouped-pattern (pattern-bindings-valid-p pattern.pattern)
          :slice-pattern (pattern-list-bindings-valid-p pattern.items)
          :otherwise t)))

  (define pattern-no-top-alt-option-bindings-valid-p
    ((pattern? rust$::pattern-no-top-alt-optionp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of an optional pattern
            without alternatives at the top are valid."
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-bindings-valid-p pattern?.val)
     :none t))

  (define pattern-no-top-alt-list-bindings-valid-p
    ((patterns rust$::pattern-no-top-alt-listp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of some patterns
            without alternatives at the top are valid."
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (or (endp patterns)
        (and (pattern-no-top-alt-bindings-valid-p (car patterns))
             (pattern-no-top-alt-list-bindings-valid-p (cdr patterns)))))

  (define pattern-list-bindings-valid-p ((patterns rust$::pattern-listp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of some patterns are valid."
    :measure (rust$::pattern-list-count patterns)
    (or (endp patterns)
        (and (pattern-bindings-valid-p (car patterns))
             (pattern-list-bindings-valid-p (cdr patterns)))))

  (define struct-pattern-field-bindings-valid-p
    ((field rust$::struct-pattern-fieldp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of a field of a struct pattern are valid."
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index (pattern-bindings-valid-p field.pattern)
     :identifier (pattern-bindings-valid-p field.pattern)
     :shorthand t
     :tuple-index-shorthand t))

  (define struct-pattern-field-list-bindings-valid-p
    ((fields rust$::struct-pattern-field-listp))
    :returns (yes/no booleanp)
    :parents (validity-of-pattern-bindings)
    :short "Check if the bindings of some fields of a struct pattern
            are valid."
    :measure (rust$::struct-pattern-field-list-count fields)
    (or (endp fields)
        (and (struct-pattern-field-bindings-valid-p (car fields))
             (struct-pattern-field-list-bindings-valid-p (cdr fields)))))

  ///

  (fty::deffixequiv-mutual validity-of-pattern-bindings))

(define function-param-list-bindings ((params rust$::function-param-listp))
  :returns (bindings binding-listp)
  :short "The bindings of the parameters of a function, in order."
  (b* (((when (endp params)) nil)
       (param (car params)))
    (append (if (rust$::function-param-case param :function-param-pattern)
                (pattern-no-top-alt-bindings
                 (rust$::function-param-pattern->pattern param))
              nil)
            (function-param-list-bindings (cdr params)))))

(define function-param-list-patterns-valid-p
  ((params rust$::function-param-listp))
  :returns (yes/no booleanp)
  :short "Check if the bindings of the pattern of each parameter of a function
          are valid."
  (or (endp params)
      (and (or (not (rust$::function-param-case (car params)
                                                 :function-param-pattern))
               (pattern-no-top-alt-bindings-valid-p
                (rust$::function-param-pattern->pattern (car params))))
           (function-param-list-patterns-valid-p (cdr params)))))

(define function-param-list-bindings-valid-p
  ((params rust$::function-param-listp))
  :returns (yes/no booleanp)
  :short "Check if the bindings of the parameters of a function are valid."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bindings of each parameter are valid,
     and no two parameters bind the same name,
     which rustc reports as error E0415."))
  (and (function-param-list-patterns-valid-p params)
       (no-duplicatesp-equal
        (binding-list-names (function-param-list-bindings params)))))

(define conditions-binding-names ((conditions rust$::conditionsp))
  :returns (names string-listp)
  :short "The names that the conditions of an @('if') or a @('while') bind."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the names that the pattern of a @('let') binds,
     which are in scope in the block that the conditions guard."))
  (rust$::conditions-case
   conditions
   :expression nil
   :let-chain
   (b* ((lets conditions.conditions))
     (if (and (consp lets)
              (rust$::let-chain-condition-case (car lets) :let))
         (binding-list-names
          (pattern-bindings (rust$::let-chain-condition-let->pattern
                             (car lets))))
       nil))))

(define statement-list-binding-names ((stmts rust$::statement-listp))
  :returns (names string-listp)
  :short "The names that the @('let') statements of a block bind."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the locals that are in scope
     in the final operand of a block,
     besides those in scope around the block."))
  (b* (((when (endp stmts)) nil)
       (stmt (car stmts)))
    (append (if (rust$::statement-case stmt :let-statement)
                (binding-list-names
                 (pattern-no-top-alt-bindings
                  (rust$::let-statement->pattern stmt)))
              nil)
            (statement-list-binding-names (cdr stmts)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifier patterns, and what resolution writes in place of
; shorthands and identifiers.

(define identifier-pattern-path-p ((name stringp)
                                   (plain booleanp)
                                   (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if an identifier pattern is a path pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is when it is plain (no @('ref'), no @('mut'), no @('@'))
     and its name is not that of a local in scope
     but that of a unit struct of the crate."))
  (b* ((name (acl2::str-fix name)))
    (and plain
         (not (member-equal name (scope->locals scope)))
         (eq (value-item-kind name (scope->items scope)) :unit-struct))))

(define identifier-pattern-binding-p ((name stringp) (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if an identifier pattern binds a local."
  :long
  (xdoc::topstring
   (xdoc::p
    "It does when its name is that of a local in scope,
     which it shadows,
     or that of a function of the crate, which it shadows too,
     or a name that no item of the crate defines in the value namespace
     and that is not a variant of the prelude.
     A binding cannot shadow a struct with positional fields,
     a unit struct (unless it is a path pattern),
     or a variant of the prelude
     (rustc's error E0530)."))
  (b* ((name (acl2::str-fix name))
       ((when (member-equal name (scope->locals scope))) t)
       (kind (value-item-kind name (scope->items scope))))
    (or (eq kind :function)
        (and (not kind)
             (not (member-equal name *prelude-variant-names*))))))

(define identifier-pattern-library-p ((name stringp)
                                      (plain booleanp)
                                      (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if an identifier pattern is the path pattern
          of the prelude's variant @('None'),
          a name beyond R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is when the rules for the names beyond R0 apply,
     it is plain, and its name is @('None'),
     which is not that of a local in scope or of an item of the crate.
     A plain identifier pattern named after
     a variant of the prelude with positional fields
     is an error (rustc's E0530)."))
  (b* ((name (acl2::str-fix name)))
    (and (scope->beyond-r0 scope)
         plain
         (not (member-equal name (scope->locals scope)))
         (not (value-item-kind name (scope->items scope)))
         (equal name "None"))))

(define destructuring-assignee-p ((expr rust$::expressionp) (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the left operand of an assignment,
          in parentheses or not,
          is a path to a unit struct or to a variant without fields."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc reads such an assignment, as @('U = U'),
     as a destructuring assignment,
     which is beyond R0."))
  (rust$::expression-case
   expr
   :grouped-expression (destructuring-assignee-p expr.expression scope)
   :path-expression
   (and (rust$::path-expression-case expr.path :path-in-expression)
        (b* ((path (rust$::path-expression-path-in-expression->path expr.path))
             (names? (path-in-expression-names path))
             (items (scope->items scope)))
          (and names?
               (path-names-case
                names?
                :name (and (not (and (not names?.crate)
                                     (member-equal names?.name
                                                   (scope->locals scope))))
                           (eq (value-item-kind names?.name items)
                               :unit-struct))
                :variant (and (eq (type-item-kind names?.enum items) :enum)
                              (eq (enum-variant-kind names?.enum
                                                     names?.variant
                                                     items)
                                  :unit))))))
   :otherwise nil)
  :measure (rust$::expression-count expr))

(define range-pattern-bound-literal-p ((bound rust$::range-pattern-boundp))
  :returns (yes/no booleanp)
  :short "Check if a bound of a range pattern is a literal."
  (rust$::range-pattern-bound-case bound :literal))

(define identifier-path-pattern ((ident rust$::identifierp))
  :returns (pattern rust$::pattern-no-top-altp)
  :short "The path pattern @('crate::S') that resolution writes
          for an identifier pattern @('S') that names a unit struct."
  (rust$::path-pattern
   (rust$::path-expression-path-in-expression (identifier-crate-path ident))))

(define identifier-library-path-pattern ((ident rust$::identifierp))
  :returns (pattern rust$::pattern-no-top-altp)
  :short "The path pattern @('None') that resolution writes,
          with the rules for the names beyond R0,
          for an identifier pattern @('None')."
  :long
  (xdoc::topstring
   (xdoc::p
    "As a path pattern, it binds nothing,
     as in @('None | Some(0)')."))
  (b* ((info (rust$::identifier->info ident)))
    (rust$::path-pattern
     (rust$::path-expression-path-in-expression
      (rust$::make-path-in-expression
       :info info
       :leading-colons nil
       :segments (list (rust$::make-path-expr-segment
                        :info info
                        :ident (rust$::path-ident-segment-identifier ident)
                        :generic-args nil
                        :type-path-fn nil)))))))

(define struct-pattern-field-of-unit-struct
  ((field rust$::struct-pattern-fieldp))
  :guard (rust$::struct-pattern-field-case field :shorthand)
  :returns (new-field rust$::struct-pattern-fieldp)
  :short "The field @('S: crate::S') that resolution writes
          for the shorthand @('S') of a field of a struct pattern,
          when @('S') names a unit struct."
  (b* (((rust$::struct-pattern-field-shorthand field) field))
    (rust$::make-struct-pattern-field-identifier
     :info field.info
     :attrs field.attrs
     :name field.name
     :pattern (rust$::make-pattern
               :info (rust$::identifier->info field.name)
               :leading-bar nil
               :alternatives (list (identifier-path-pattern field.name))))))

(define struct-expr-field-of-item ((field rust$::struct-expr-fieldp))
  :guard (rust$::struct-expr-field-case field :shorthand)
  :returns (new-field rust$::struct-expr-fieldp)
  :short "The field @('x: crate::x') that resolution writes
          for the shorthand @('x') of a field of a struct expression,
          when @('x') refers to an item."
  (b* (((rust$::struct-expr-field-shorthand field) field))
    (rust$::make-struct-expr-field-identifier
     :info field.info
     :attrs field.attrs
     :name field.name
     :expression (rust$::make-expression-path-expression
                  :info (rust$::identifier->info field.name)
                  :attrs nil
                  :path (rust$::path-expression-path-in-expression
                         (identifier-crate-path field.name))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment: paths.

(define value-path-resolution-p ((path rust$::path-in-expressionp)
                                 (new-path rust$::path-in-expressionp)
                                 (callee booleanp)
                                 (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if a path that refers to a value resolves to a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the path of a path expression,
     which may be the callee of a call.
     A name @('x') refers to the innermost local named @('x') in scope,
     and stays @('x');
     if there is none, it refers to the function,
     the struct with positional fields, or the unit struct
     of the crate named @('x'),
     and becomes @('crate::x').
     @('crate::x') refers to such an item.
     @('E::V') and @('crate::E::V') refer to the variant @('V'),
     with positional fields or without fields,
     of the enumeration @('E') of the crate,
     and become @('crate::E::V').")
   (xdoc::p
    "A function, a struct with positional fields,
     and a variant with positional fields
     are values of R0 only as callees.
     Used otherwise, they are names beyond R0,
     and so are the names of the standard library,
     which stay as they are
     (see @(tsee crate-names-beyond-r0-p))."))
  (b* ((names? (path-in-expression-names path))
       ((unless names?) nil)
       (items (scope->items scope))
       (beyond (scope->beyond-r0 scope))
       (path (rust$::path-in-expression-fix path))
       (new-path (rust$::path-in-expression-fix new-path)))
    (path-names-case
     names?
     :name
     (b* ((x names?.name)
          (resolved (if names?.crate path (path-in-expression-from-crate path)))
          ((when (and (not names?.crate)
                      (member-equal x (scope->locals scope))))
           (equal new-path path))
          (kind (value-item-kind x items))
          ((when (eq kind :unit-struct)) (equal new-path resolved))
          ((when kind) (and (or callee beyond) (equal new-path resolved))))
       (and beyond
            (not names?.crate)
            (member-equal x *prelude-value-names*)
            (equal new-path path)))
     :variant
     (b* ((e names?.enum)
          (v names?.variant)
          (resolved (if names?.crate path (path-in-expression-from-crate path)))
          (kind (type-item-kind e items)))
       (cond ((eq kind :enum)
              (b* ((variant-kind (enum-variant-kind e v items)))
                (cond ((eq variant-kind :unit) (equal new-path resolved))
                      ((eq variant-kind :tuple)
                       (and (or callee beyond) (equal new-path resolved)))
                      (variant-kind nil)
                      (t (and beyond
                              (member-equal v *blanket-function-names*)
                              (equal new-path path))))))
             ((eq kind :struct)
              (and beyond
                   (member-equal v *blanket-function-names*)
                   (equal new-path path)))
             (names?.crate nil)
             (t (and beyond
                     (library-path-root-p e)
                     (equal new-path path))))))))

(define struct-path-resolution-p ((path rust$::path-in-expressionp)
                                  (new-path rust$::path-in-expressionp)
                                  (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the path of a struct expression or of a struct pattern
          resolves to a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a struct of the crate, of any kind,
     and @('E::V') to a variant of an enumeration of the crate,
     of any kind.
     They become paths from @('crate').
     A type of the prelude, and a path into the standard library,
     are names beyond R0, which stay as they are."))
  (b* ((names? (path-in-expression-names path))
       ((unless names?) nil)
       (items (scope->items scope))
       (beyond (scope->beyond-r0 scope))
       (path (rust$::path-in-expression-fix path))
       (new-path (rust$::path-in-expression-fix new-path)))
    (path-names-case
     names?
     :name
     (b* ((kind (type-item-kind names?.name items)))
       (cond ((eq kind :struct)
              (equal new-path
                     (if names?.crate
                         path
                       (path-in-expression-from-crate path))))
             ((eq kind :enum) nil)
             (t (and beyond
                     (not names?.crate)
                     (member-equal names?.name *prelude-type-names*)
                     (equal new-path path)))))
     :variant
     (b* ((kind (type-item-kind names?.enum items)))
       (cond ((eq kind :enum)
              (and (enum-variant-kind names?.enum names?.variant items)
                   (equal new-path
                          (if names?.crate
                              path
                            (path-in-expression-from-crate path)))))
             ((eq kind :struct) nil)
             (t (and beyond
                     (not names?.crate)
                     (library-path-root-p names?.enum)
                     (equal new-path path))))))))

(define tuple-struct-path-resolution-p ((path rust$::path-in-expressionp)
                                        (new-path rust$::path-in-expressionp)
                                        (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the path of a tuple struct pattern resolves to a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a struct with positional fields of the crate,
     unless it is a local in scope,
     and @('E::V') to a variant with positional fields.
     They become paths from @('crate').
     A variant of the prelude, and a path into the standard library,
     are names beyond R0, which stay as they are."))
  (b* ((names? (path-in-expression-names path))
       ((unless names?) nil)
       (items (scope->items scope))
       (beyond (scope->beyond-r0 scope))
       (path (rust$::path-in-expression-fix path))
       (new-path (rust$::path-in-expression-fix new-path)))
    (path-names-case
     names?
     :name
     (b* (((when (and (not names?.crate)
                      (member-equal names?.name (scope->locals scope))))
           nil)
          (kind (value-item-kind names?.name items)))
       (cond ((eq kind :tuple-struct)
              (equal new-path
                     (if names?.crate
                         path
                       (path-in-expression-from-crate path))))
             (kind nil)
             (t (and beyond
                     (not names?.crate)
                     (member-equal names?.name '("Some" "Ok" "Err"))
                     (equal new-path path)))))
     :variant
     (b* ((kind (type-item-kind names?.enum items)))
       (cond ((eq kind :enum)
              (and (eq (enum-variant-kind names?.enum names?.variant items)
                       :tuple)
                   (equal new-path
                          (if names?.crate
                              path
                            (path-in-expression-from-crate path)))))
             (kind nil)
             (t (and beyond
                     (not names?.crate)
                     (library-path-root-p names?.enum)
                     (equal new-path path))))))))

(define unit-path-resolution-p ((path rust$::path-in-expressionp)
                                (new-path rust$::path-in-expressionp)
                                (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the path of a path pattern resolves to a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name refers to a unit struct of the crate,
     unless it is a local in scope,
     and @('E::V') to a variant without fields.
     They become paths from @('crate').
     A path into the standard library is a name beyond R0,
     which stays as it is."))
  (b* ((names? (path-in-expression-names path))
       ((unless names?) nil)
       (items (scope->items scope))
       (path (rust$::path-in-expression-fix path))
       (new-path (rust$::path-in-expression-fix new-path)))
    (path-names-case
     names?
     :name
     (and (not (and (not names?.crate)
                    (member-equal names?.name (scope->locals scope))))
          (eq (value-item-kind names?.name items) :unit-struct)
          (equal new-path
                 (if names?.crate path (path-in-expression-from-crate path))))
     :variant
     (b* ((kind (type-item-kind names?.enum items)))
       (cond ((eq kind :enum)
              (and (eq (enum-variant-kind names?.enum names?.variant items)
                       :unit)
                   (equal new-path
                          (if names?.crate
                              path
                            (path-in-expression-from-crate path)))))
             (kind nil)
             (t (and (scope->beyond-r0 scope)
                     (not names?.crate)
                     (library-path-root-p names?.enum)
                     (equal new-path path))))))))

(define type-path-resolution-p ((path rust$::type-pathp)
                                (new-path rust$::type-pathp)
                                (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if a type path resolves to a type path."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name @('T') refers to a struct or an enumeration of the crate,
     and becomes @('crate::T');
     if there is none, it refers to a primitive type of R0,
     and stays @('T').
     @('crate::T') refers to a struct or an enumeration of the crate.
     The other primitive types, such as @('f64'),
     and the types of the prelude, such as @('String'),
     are names beyond R0, which stay as they are."))
  (b* ((names? (type-path-names path))
       ((unless (and names? (path-names-case names? :name))) nil)
       (name (path-names-name->name names?))
       (crate (path-names-name->crate names?))
       (items (scope->items scope))
       (path (rust$::type-path-fix path))
       (new-path (rust$::type-path-fix new-path)))
    (cond ((type-item-kind name items)
           (equal new-path (if crate path (type-path-from-crate path))))
          (crate nil)
          ((r0-primitive-type-name-p name) (equal new-path path))
          (t (and (scope->beyond-r0 scope)
                  (or (primitive-type-name-p name)
                      (and (member-equal name *prelude-type-names*) t))
                  (equal new-path path))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment: patterns.

(defines pattern-resolution
  :short "The judgment of name resolution for patterns."
  :flag-local nil
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern resolves to the same pattern,
     with each path resolved,
     and each identifier pattern that names a unit struct
     written as a path pattern (see @(tsee identifier-pattern-path-p)).
     Every other identifier pattern binds a local,
     which it must be able to do (see @(tsee identifier-pattern-binding-p))."))

  (define pattern-resolution-p ((pattern rust$::patternp)
                                (new rust$::patternp)
                                (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution pattern-resolution)
    :short "Check if a pattern with alternatives resolves to a pattern."
    :measure (rust$::pattern-count pattern)
    (b* ((new-alternatives (rust$::pattern->alternatives new)))
      (and (equal (rust$::pattern-fix new)
                  (rust$::change-pattern pattern
                                         :alternatives new-alternatives))
           (pattern-no-top-alt-list-resolution-p
            (rust$::pattern->alternatives pattern)
            new-alternatives
            scope))))

  (define pattern-no-top-alt-resolution-p
    ((pattern rust$::pattern-no-top-altp)
     (new rust$::pattern-no-top-altp)
     (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution pattern-resolution)
    :short "Check if a pattern without alternatives at the top
            resolves to a pattern."
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :literal-pattern (equal (rust$::pattern-no-top-alt-fix new)
                             (rust$::pattern-no-top-alt-fix pattern))
     :identifier-pattern
     (b* ((name (rust$::identifier->name pattern.name))
          (plain (and (not pattern.ref)
                      (not pattern.mut)
                      (rust$::pattern-no-top-alt-option-case pattern.subpattern
                                                             :none))))
       (cond ((identifier-pattern-path-p name plain scope)
              (equal (rust$::pattern-no-top-alt-fix new)
                     (identifier-path-pattern pattern.name)))
             ((identifier-pattern-library-p name plain scope)
              (equal (rust$::pattern-no-top-alt-fix new)
                     (identifier-library-path-pattern pattern.name)))
             ((not (identifier-pattern-binding-p name scope)) nil)
             ((rust$::pattern-no-top-alt-option-case pattern.subpattern :none)
              (equal (rust$::pattern-no-top-alt-fix new)
                     (rust$::pattern-no-top-alt-fix pattern)))
             (t (and (rust$::pattern-no-top-alt-case new :identifier-pattern)
                     (b* ((new-sub (rust$::identifier-pattern->subpattern new)))
                       (and (rust$::pattern-no-top-alt-option-case new-sub
                                                                   :some)
                            (equal (rust$::pattern-no-top-alt-fix new)
                                   (rust$::change-identifier-pattern
                                    pattern :subpattern new-sub))
                            (pattern-no-top-alt-resolution-p
                             (rust$::pattern-no-top-alt-option-some->val
                              pattern.subpattern)
                             (rust$::pattern-no-top-alt-option-some->val
                              new-sub)
                             scope)))))))
     :wildcard-pattern (equal (rust$::pattern-no-top-alt-fix new)
                              (rust$::pattern-no-top-alt-fix pattern))
     :rest-pattern (equal (rust$::pattern-no-top-alt-fix new)
                          (rust$::pattern-no-top-alt-fix pattern))
     :reference-pattern
     (and (rust$::pattern-no-top-alt-case new :reference-pattern)
          (b* ((new-sub (rust$::reference-pattern->pattern new)))
            (and (equal (rust$::pattern-no-top-alt-fix new)
                        (rust$::change-reference-pattern pattern
                                                         :pattern new-sub))
                 (pattern-no-top-alt-resolution-p pattern.pattern
                                                  new-sub
                                                  scope))))
     :struct-pattern
     (and (rust$::pattern-no-top-alt-case new :struct-pattern)
          (b* ((new-path (rust$::struct-pattern->path new))
               (new-fields (rust$::struct-pattern->fields new)))
            (and (equal (rust$::pattern-no-top-alt-fix new)
                        (rust$::change-struct-pattern pattern
                                                      :path new-path
                                                      :fields new-fields))
                 (struct-path-resolution-p pattern.path new-path scope)
                 (struct-pattern-field-list-resolution-p pattern.fields
                                                         new-fields
                                                         scope))))
     :tuple-struct-pattern
     (and (rust$::pattern-no-top-alt-case new :tuple-struct-pattern)
          (b* ((new-path (rust$::tuple-struct-pattern->path new))
               (new-items (rust$::tuple-struct-pattern->items new)))
            (and (equal (rust$::pattern-no-top-alt-fix new)
                        (rust$::change-tuple-struct-pattern pattern
                                                            :path new-path
                                                            :items new-items))
                 (tuple-struct-path-resolution-p pattern.path new-path scope)
                 (pattern-list-resolution-p pattern.items new-items scope))))
     :tuple-pattern
     (and (rust$::pattern-no-top-alt-case new :tuple-pattern)
          (b* ((new-items (rust$::tuple-pattern->items new)))
            (and (equal (rust$::pattern-no-top-alt-fix new)
                        (rust$::change-tuple-pattern pattern :items new-items))
                 (pattern-list-resolution-p pattern.items new-items scope))))
     :grouped-pattern
     (and (rust$::pattern-no-top-alt-case new :grouped-pattern)
          (b* ((new-sub (rust$::grouped-pattern->pattern new)))
            (and (equal (rust$::pattern-no-top-alt-fix new)
                        (rust$::change-grouped-pattern pattern
                                                       :pattern new-sub))
                 (pattern-resolution-p pattern.pattern new-sub scope))))
     :slice-pattern
     (and (rust$::pattern-no-top-alt-case new :slice-pattern)
          (b* ((new-items (rust$::slice-pattern->items new)))
            (and (equal (rust$::pattern-no-top-alt-fix new)
                        (rust$::change-slice-pattern pattern :items new-items))
                 (pattern-list-resolution-p pattern.items new-items scope))))
     :path-pattern
     (and (rust$::path-expression-case pattern.path :path-in-expression)
          (rust$::pattern-no-top-alt-case new :path-pattern)
          (b* ((new-path (rust$::path-pattern->path new)))
            (and (rust$::path-expression-case new-path :path-in-expression)
                 (unit-path-resolution-p
                  (rust$::path-expression-path-in-expression->path pattern.path)
                  (rust$::path-expression-path-in-expression->path new-path)
                  scope))))
     :macro-invocation nil
     :range-exclusive-pattern
     (and (range-pattern-bound-literal-p pattern.lower)
          (range-pattern-bound-literal-p pattern.upper)
          (equal (rust$::pattern-no-top-alt-fix new)
                 (rust$::pattern-no-top-alt-fix pattern)))
     :range-inclusive-pattern
     (and (range-pattern-bound-literal-p pattern.lower)
          (range-pattern-bound-literal-p pattern.upper)
          (equal (rust$::pattern-no-top-alt-fix new)
                 (rust$::pattern-no-top-alt-fix pattern)))
     :range-from-pattern
     (and (range-pattern-bound-literal-p pattern.lower)
          (equal (rust$::pattern-no-top-alt-fix new)
                 (rust$::pattern-no-top-alt-fix pattern)))
     :range-to-exclusive-pattern
     (and (range-pattern-bound-literal-p pattern.upper)
          (equal (rust$::pattern-no-top-alt-fix new)
                 (rust$::pattern-no-top-alt-fix pattern)))
     :range-to-inclusive-pattern
     (and (range-pattern-bound-literal-p pattern.upper)
          (equal (rust$::pattern-no-top-alt-fix new)
                 (rust$::pattern-no-top-alt-fix pattern)))
     :obsolete-range-pattern nil))

  (define pattern-no-top-alt-list-resolution-p
    ((patterns rust$::pattern-no-top-alt-listp)
     (new rust$::pattern-no-top-alt-listp)
     (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution pattern-resolution)
    :short "Check if some patterns without alternatives at the top
            resolve to some patterns, in order."
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (if (endp patterns)
        (endp new)
      (and (consp new)
           (pattern-no-top-alt-resolution-p (car patterns) (car new) scope)
           (pattern-no-top-alt-list-resolution-p (cdr patterns)
                                                 (cdr new)
                                                 scope))))

  (define pattern-list-resolution-p ((patterns rust$::pattern-listp)
                                     (new rust$::pattern-listp)
                                     (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution pattern-resolution)
    :short "Check if some patterns with alternatives resolve to some patterns,
            in order."
    :measure (rust$::pattern-list-count patterns)
    (if (endp patterns)
        (endp new)
      (and (consp new)
           (pattern-resolution-p (car patterns) (car new) scope)
           (pattern-list-resolution-p (cdr patterns) (cdr new) scope))))

  (define struct-pattern-field-resolution-p
    ((field rust$::struct-pattern-fieldp)
     (new rust$::struct-pattern-fieldp)
     (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution pattern-resolution)
    :short "Check if a field of a struct pattern resolves to a field."
    :long
    (xdoc::topstring
     (xdoc::p
      "The shorthand @('x') is the field @('x') with
       the identifier pattern @('x'):
       when that pattern is a path pattern,
       the field is written with it (see @(tsee
       struct-pattern-field-of-unit-struct))."))
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (and (rust$::struct-pattern-field-case new :tuple-index)
          (b* ((new-pattern (rust$::struct-pattern-field-tuple-index->pattern
                             new)))
            (and (equal (rust$::struct-pattern-field-fix new)
                        (rust$::change-struct-pattern-field-tuple-index
                         field :pattern new-pattern))
                 (pattern-resolution-p field.pattern new-pattern scope))))
     :identifier
     (and (rust$::struct-pattern-field-case new :identifier)
          (b* ((new-pattern (rust$::struct-pattern-field-identifier->pattern
                             new)))
            (and (equal (rust$::struct-pattern-field-fix new)
                        (rust$::change-struct-pattern-field-identifier
                         field :pattern new-pattern))
                 (pattern-resolution-p field.pattern new-pattern scope))))
     :shorthand
     (b* ((name (rust$::identifier->name field.name))
          (plain (and (not field.ref) (not field.mut))))
       (if (identifier-pattern-path-p name plain scope)
           (equal (rust$::struct-pattern-field-fix new)
                  (struct-pattern-field-of-unit-struct field))
         (and (identifier-pattern-binding-p name scope)
              (equal (rust$::struct-pattern-field-fix new)
                     (rust$::struct-pattern-field-fix field)))))
     :tuple-index-shorthand nil))

  (define struct-pattern-field-list-resolution-p
    ((fields rust$::struct-pattern-field-listp)
     (new rust$::struct-pattern-field-listp)
     (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution pattern-resolution)
    :short "Check if some fields of a struct pattern resolve to some fields,
            in order."
    :measure (rust$::struct-pattern-field-list-count fields)
    (if (endp fields)
        (endp new)
      (and (consp new)
           (struct-pattern-field-resolution-p (car fields) (car new) scope)
           (struct-pattern-field-list-resolution-p (cdr fields)
                                                   (cdr new)
                                                   scope))))

  ///

  (fty::deffixequiv-mutual pattern-resolution))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment: types.

(defines type-resolution
  :short "The judgment of name resolution for types."
  :flag-local nil
  :long
  (xdoc::topstring
   (xdoc::p
    "A type resolves to the same type, with each path resolved.
     The types of R0 are paths, tuples, references without lifetimes,
     arrays whose length is a literal, parenthesized types,
     @('!'), and @('_')."))

  (define type-resolution-p ((type rust$::typep)
                             (new rust$::typep)
                             (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution type-resolution)
    :short "Check if a type resolves to a type."
    :measure (rust$::type-count type)
    (rust$::type-case
     type
     :parenthesized-type
     (and (rust$::type-case new :parenthesized-type)
          (b* ((new-sub (rust$::parenthesized-type->type new)))
            (and (equal (rust$::type-fix new)
                        (rust$::change-parenthesized-type type :type new-sub))
                 (type-resolution-p type.type new-sub scope))))
     :type-path
     (and (rust$::type-case new :type-path)
          (type-path-resolution-p type.path
                                  (rust$::type-type-path->path new)
                                  scope))
     :tuple-type
     (and (rust$::type-case new :tuple-type)
          (b* ((new-elements (rust$::tuple-type->elements new)))
            (and (equal (rust$::type-fix new)
                        (rust$::change-tuple-type type
                                                  :elements new-elements))
                 (type-list-resolution-p type.elements new-elements scope))))
     :never-type (equal (rust$::type-fix new) (rust$::type-fix type))
     :reference-type
     (and (rust$::lifetime-option-case type.lifetime :none)
          (rust$::type-case new :reference-type)
          (b* ((new-sub (rust$::reference-type->type new)))
            (and (equal (rust$::type-fix new)
                        (rust$::change-reference-type type :type new-sub))
                 (type-resolution-p type.type new-sub scope))))
     :array-type
     (and (rust$::expression-case type.length :literal-expression)
          (rust$::type-case new :array-type)
          (b* ((new-sub (rust$::array-type->type new)))
            (and (equal (rust$::type-fix new)
                        (rust$::change-array-type type :type new-sub))
                 (type-resolution-p type.type new-sub scope))))
     :inferred-type (equal (rust$::type-fix new) (rust$::type-fix type))
     :otherwise nil))

  (define type-list-resolution-p ((types rust$::type-listp)
                                  (new rust$::type-listp)
                                  (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution type-resolution)
    :short "Check if some types resolve to some types, in order."
    :measure (rust$::type-list-count types)
    (if (endp types)
        (endp new)
      (and (consp new)
           (type-resolution-p (car types) (car new) scope)
           (type-list-resolution-p (cdr types) (cdr new) scope))))

  ///

  (fty::deffixequiv-mutual type-resolution))

(define type-option-resolution-p ((type? rust$::type-optionp)
                                  (new? rust$::type-optionp)
                                  (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if an optional type resolves to an optional type."
  (rust$::type-option-case
   type?
   :none (rust$::type-option-case new? :none)
   :some (and (rust$::type-option-case new? :some)
              (type-resolution-p type?.val
                                 (rust$::type-option-some->val new?)
                                 scope))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment: expressions, blocks, and statements.

(define path-expression-resolution-p ((expr rust$::expressionp)
                                      (new rust$::expressionp)
                                      (callee booleanp)
                                      (scope scopep))
  :guard (rust$::expression-case expr :path-expression)
  :returns (yes/no booleanp)
  :short "Check if a path expression, which may be the callee of a call,
          resolves to an expression."
  (b* ((path (rust$::expression-path-expression->path expr)))
    (and (rust$::path-expression-case path :path-in-expression)
         (rust$::expression-case new :path-expression)
         (b* ((new-path (rust$::expression-path-expression->path new)))
           (and (rust$::path-expression-case new-path :path-in-expression)
                (equal (rust$::expression-fix new)
                       (rust$::change-expression-path-expression
                        expr :path new-path))
                (value-path-resolution-p
                 (rust$::path-expression-path-in-expression->path path)
                 (rust$::path-expression-path-in-expression->path new-path)
                 callee
                 scope))))))

(defines expression-resolution
  :short "The judgment of name resolution for expressions, blocks,
          and statements."
  :flag-local nil
  :long
  (xdoc::topstring
   (xdoc::p
    "An expression resolves to the same expression,
     with each path resolved in the scope of its point.
     The constructs that bring names into scope are these:")
   (xdoc::ul
    (xdoc::li
     "A @('let') statement brings the locals that its pattern binds
      into the statements after it and the final operand of its block.")
    (xdoc::li
     "The pattern of an arm of a @('match')
      brings its locals into the guard and the body of the arm.")
    (xdoc::li
     "The @('let') of an @('if let') or a @('while let')
      brings its locals into the block that it guards.")
    (xdoc::li
     "A loop and a labeled block bring their labels into their bodies
      (and a @('while') into its condition),
      and they are the constructs that @('break') and @('continue')
      refer to (see @(tsee jump-valid-p))."))
   (xdoc::p
    "Constructs outside R0 have no rule."))

  (define expression-resolution-p ((expr rust$::expressionp)
                                   (new rust$::expressionp)
                                   (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if an expression resolves to an expression."
    :measure (rust$::expression-count expr)
    (rust$::expression-case
     expr
     :literal-expression (equal (rust$::expression-fix new)
                                (rust$::expression-fix expr))
     :path-expression (path-expression-resolution-p expr new nil scope)
     :borrow-expression
     (and (not expr.raw)
          (rust$::expression-case new :borrow-expression)
          (b* ((new-sub (rust$::borrow-expression->expression new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-borrow-expression expr
                                                         :expression new-sub))
                 (expression-resolution-p expr.expression new-sub scope))))
     :dereference-expression
     (and (rust$::expression-case new :dereference-expression)
          (b* ((new-sub (rust$::dereference-expression->expression new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-dereference-expression
                         expr :expression new-sub))
                 (expression-resolution-p expr.expression new-sub scope))))
     :negation-expression
     (and (rust$::expression-case new :negation-expression)
          (b* ((new-sub (rust$::negation-expression->expression new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-negation-expression
                         expr :expression new-sub))
                 (expression-resolution-p expr.expression new-sub scope))))
     :arithmetic-or-logical-expression
     (and (rust$::expression-case new :arithmetic-or-logical-expression)
          (b* ((new-left (rust$::arithmetic-or-logical-expression->left new))
               (new-right (rust$::arithmetic-or-logical-expression->right
                           new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-arithmetic-or-logical-expression
                         expr :left new-left :right new-right))
                 (expression-resolution-p expr.left new-left scope)
                 (expression-resolution-p expr.right new-right scope))))
     :comparison-expression
     (and (rust$::expression-case new :comparison-expression)
          (b* ((new-left (rust$::comparison-expression->left new))
               (new-right (rust$::comparison-expression->right new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-comparison-expression
                         expr :left new-left :right new-right))
                 (expression-resolution-p expr.left new-left scope)
                 (expression-resolution-p expr.right new-right scope))))
     :lazy-boolean-expression
     (and (rust$::expression-case new :lazy-boolean-expression)
          (b* ((new-left (rust$::lazy-boolean-expression->left new))
               (new-right (rust$::lazy-boolean-expression->right new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-lazy-boolean-expression
                         expr :left new-left :right new-right))
                 (expression-resolution-p expr.left new-left scope)
                 (expression-resolution-p expr.right new-right scope))))
     :type-cast-expression
     (and (rust$::expression-case new :type-cast-expression)
          (b* ((new-sub (rust$::type-cast-expression->expression new))
               (new-type (rust$::type-cast-expression->type new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-type-cast-expression
                         expr :expression new-sub :type new-type))
                 (expression-resolution-p expr.expression new-sub scope)
                 (type-resolution-p expr.type new-type scope))))
     :assignment-expression
     (and (or (scope->beyond-r0 scope)
              (not (destructuring-assignee-p expr.left scope)))
          (rust$::expression-case new :assignment-expression)
          (b* ((new-left (rust$::assignment-expression->left new))
               (new-right (rust$::assignment-expression->right new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-assignment-expression
                         expr :left new-left :right new-right))
                 (expression-resolution-p expr.left new-left scope)
                 (expression-resolution-p expr.right new-right scope))))
     :compound-assignment-expression
     (and (rust$::expression-case new :compound-assignment-expression)
          (b* ((new-left (rust$::compound-assignment-expression->left new))
               (new-right (rust$::compound-assignment-expression->right new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-compound-assignment-expression
                         expr :left new-left :right new-right))
                 (expression-resolution-p expr.left new-left scope)
                 (expression-resolution-p expr.right new-right scope))))
     :grouped-expression
     (and (rust$::expression-case new :grouped-expression)
          (b* ((new-sub (rust$::grouped-expression->expression new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-grouped-expression
                         expr :expression new-sub))
                 (expression-resolution-p expr.expression new-sub scope))))
     :array-expression
     (if (rust$::array-elements-option-case expr.elements :none)
         (equal (rust$::expression-fix new) (rust$::expression-fix expr))
       (and (rust$::expression-case new :array-expression)
            (b* ((new-elements (rust$::array-expression->elements new)))
              (and (rust$::array-elements-option-case new-elements :some)
                   (equal (rust$::expression-fix new)
                          (rust$::change-array-expression
                           expr :elements new-elements))
                   (array-elements-resolution-p
                    (rust$::array-elements-option-some->val expr.elements)
                    (rust$::array-elements-option-some->val new-elements)
                    scope)))))
     :index-expression
     (and (rust$::expression-case new :index-expression)
          (b* ((new-sub (rust$::index-expression->expression new))
               (new-index (rust$::index-expression->index new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-index-expression
                         expr :expression new-sub :index new-index))
                 (expression-resolution-p expr.expression new-sub scope)
                 (expression-resolution-p expr.index new-index scope))))
     :tuple-expression
     (and (rust$::expression-case new :tuple-expression)
          (b* ((new-elements (rust$::tuple-expression->elements new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-tuple-expression
                         expr :elements new-elements))
                 (expression-list-resolution-p expr.elements
                                               new-elements
                                               scope))))
     :tuple-indexing-expression
     (and (rust$::expression-case new :tuple-indexing-expression)
          (b* ((new-sub (rust$::tuple-indexing-expression->expression new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-tuple-indexing-expression
                         expr :expression new-sub))
                 (expression-resolution-p expr.expression new-sub scope))))
     :struct-expr-struct
     (and (not expr.et-cetera)
          (rust$::expression-case new :struct-expr-struct)
          (b* ((new-path (rust$::struct-expr-struct->path new))
               (new-fields (rust$::struct-expr-struct->fields new))
               (new-base (rust$::struct-expr-struct->base new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-struct-expr-struct expr
                                                          :path new-path
                                                          :fields new-fields
                                                          :base new-base))
                 (struct-path-resolution-p expr.path new-path scope)
                 (struct-expr-field-list-resolution-p expr.fields
                                                      new-fields
                                                      scope)
                 (if (rust$::expression-option-case expr.base :none)
                     (rust$::expression-option-case new-base :none)
                   (and (rust$::expression-option-case new-base :some)
                        (expression-resolution-p
                         (rust$::expression-option-some->val expr.base)
                         (rust$::expression-option-some->val new-base)
                         scope))))))
     :call-expression
     (and (rust$::expression-case new :call-expression)
          (b* ((new-function (rust$::call-expression->function new))
               (new-arguments (rust$::call-expression->arguments new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-call-expression
                         expr :function new-function :arguments new-arguments))
                 (if (rust$::expression-case expr.function :path-expression)
                     (path-expression-resolution-p expr.function
                                                   new-function
                                                   t
                                                   scope)
                   (expression-resolution-p expr.function new-function scope))
                 (expression-list-resolution-p expr.arguments
                                               new-arguments
                                               scope))))
     :field-expression
     (and (rust$::expression-case new :field-expression)
          (b* ((new-sub (rust$::field-expression->expression new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-field-expression
                         expr :expression new-sub))
                 (expression-resolution-p expr.expression new-sub scope))))
     :continue-expression
     (and (jump-valid-p expr.label nil nil scope)
          (equal (rust$::expression-fix new) (rust$::expression-fix expr)))
     :break-expression
     (if (rust$::expression-option-case expr.expression :none)
         (and (jump-valid-p expr.label t nil scope)
              (equal (rust$::expression-fix new) (rust$::expression-fix expr)))
       (and (jump-valid-p expr.label t t scope)
            (rust$::expression-case new :break-expression)
            (b* ((new-value (rust$::break-expression->expression new)))
              (and (rust$::expression-option-case new-value :some)
                   (equal (rust$::expression-fix new)
                          (rust$::change-break-expression
                           expr :expression new-value))
                   (expression-resolution-p
                    (rust$::expression-option-some->val expr.expression)
                    (rust$::expression-option-some->val new-value)
                    scope)))))
     :return-expression
     (if (rust$::expression-option-case expr.expression :none)
         (equal (rust$::expression-fix new) (rust$::expression-fix expr))
       (and (rust$::expression-case new :return-expression)
            (b* ((new-value (rust$::return-expression->expression new)))
              (and (rust$::expression-option-case new-value :some)
                   (equal (rust$::expression-fix new)
                          (rust$::change-return-expression
                           expr :expression new-value))
                   (expression-resolution-p
                    (rust$::expression-option-some->val expr.expression)
                    (rust$::expression-option-some->val new-value)
                    scope)))))
     :block-expression
     (and (rust$::expression-case new :block-expression)
          (b* ((new-block (rust$::expression-block-expression->block new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-expression-block-expression
                         expr :block new-block))
                 (block-expression-resolution-p expr.block new-block scope))))
     :infinite-loop-expression
     (and (label-option-valid-p expr.label)
          (rust$::expression-case new :infinite-loop-expression)
          (b* ((new-block (rust$::infinite-loop-expression->block new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-infinite-loop-expression
                         expr :block new-block))
                 (block-expression-resolution-p
                  expr.block
                  new-block
                  (scope-enter-loop expr.label (label-kind-loop) scope)))))
     :predicate-loop-expression
     (and (label-option-valid-p expr.label)
          (rust$::expression-case new :predicate-loop-expression)
          (b* ((new-conditions
                (rust$::predicate-loop-expression->conditions new))
               (new-block (rust$::predicate-loop-expression->block new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-predicate-loop-expression
                         expr :conditions new-conditions :block new-block))
                 (conditions-resolution-p
                  expr.conditions
                  new-conditions
                  (scope-enter-while-condition expr.label scope))
                 (block-expression-resolution-p
                  expr.block
                  new-block
                  (scope-add-locals (conditions-binding-names new-conditions)
                                    (scope-enter-loop expr.label
                                                      (label-kind-while)
                                                      scope))))))
     :label-block-expression
     (and (label-name-valid-p expr.label)
          (rust$::expression-case new :label-block-expression)
          (b* ((new-block (rust$::label-block-expression->block new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-label-block-expression
                         expr :block new-block))
                 (block-expression-resolution-p
                  expr.block
                  new-block
                  (scope-enter-labeled-block expr.label scope)))))
     :if-expression
     (and (rust$::expression-case new :if-expression)
          (b* ((new-conditions (rust$::if-expression->conditions new))
               (new-block (rust$::if-expression->block new))
               (new-else (rust$::if-expression->else new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-if-expression expr
                                                     :conditions new-conditions
                                                     :block new-block
                                                     :else new-else))
                 (conditions-resolution-p expr.conditions new-conditions scope)
                 (block-expression-resolution-p
                  expr.block
                  new-block
                  (scope-add-locals (conditions-binding-names new-conditions)
                                    scope))
                 (if (rust$::expression-option-case expr.else :none)
                     (rust$::expression-option-case new-else :none)
                   (and (rust$::expression-option-case new-else :some)
                        (expression-resolution-p
                         (rust$::expression-option-some->val expr.else)
                         (rust$::expression-option-some->val new-else)
                         scope))))))
     :match-expression
     (and (rust$::expression-case new :match-expression)
          (b* ((new-scrutinee (rust$::match-expression->scrutinee new))
               (new-arms (rust$::match-expression->arms new)))
            (and (equal (rust$::expression-fix new)
                        (rust$::change-match-expression
                         expr :scrutinee new-scrutinee :arms new-arms))
                 (expression-resolution-p expr.scrutinee new-scrutinee scope)
                 (match-arm-list-resolution-p expr.arms new-arms scope))))
     :otherwise nil))

  (define expression-list-resolution-p ((exprs rust$::expression-listp)
                                        (new rust$::expression-listp)
                                        (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if some expressions resolve to some expressions, in order."
    :measure (rust$::expression-list-count exprs)
    (if (endp exprs)
        (endp new)
      (and (consp new)
           (expression-resolution-p (car exprs) (car new) scope)
           (expression-list-resolution-p (cdr exprs) (cdr new) scope))))

  (define array-elements-resolution-p ((elements rust$::array-elementsp)
                                       (new rust$::array-elementsp)
                                       (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if the elements of an array expression resolve
            to elements."
    :measure (rust$::array-elements-count elements)
    (rust$::array-elements-case
     elements
     :list
     (and (rust$::array-elements-case new :list)
          (b* ((new-exprs (rust$::array-elements-list->elements new)))
            (and (equal (rust$::array-elements-fix new)
                        (rust$::change-array-elements-list
                         elements :elements new-exprs))
                 (expression-list-resolution-p elements.elements
                                               new-exprs
                                               scope))))
     :repeat
     (and (rust$::array-elements-case new :repeat)
          (b* ((new-repeat (rust$::array-elements-repeat->repeat-operand new))
               (new-length (rust$::array-elements-repeat->length-operand new)))
            (and (equal (rust$::array-elements-fix new)
                        (rust$::change-array-elements-repeat
                         elements
                         :repeat-operand new-repeat
                         :length-operand new-length))
                 (expression-resolution-p elements.repeat-operand
                                          new-repeat
                                          scope)
                 (expression-resolution-p elements.length-operand
                                          new-length
                                          scope))))))

  (define struct-expr-field-resolution-p ((field rust$::struct-expr-fieldp)
                                          (new rust$::struct-expr-fieldp)
                                          (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if a field of a struct expression resolves to a field."
    :long
    (xdoc::topstring
     (xdoc::p
      "The shorthand @('x') is the field @('x') with
       the path expression @('x'):
       when the name refers to an item, not a local,
       the field is written with the expression @('crate::x')
       (see @(tsee struct-expr-field-of-item))."))
    :measure (rust$::struct-expr-field-count field)
    (rust$::struct-expr-field-case
     field
     :shorthand
     (b* ((name (rust$::identifier->name field.name))
          ((when (member-equal name (scope->locals scope)))
           (equal (rust$::struct-expr-field-fix new)
                  (rust$::struct-expr-field-fix field)))
          (kind (value-item-kind name (scope->items scope)))
          ((when (eq kind :unit-struct))
           (equal (rust$::struct-expr-field-fix new)
                  (struct-expr-field-of-item field)))
          ((when kind)
           (and (scope->beyond-r0 scope)
                (equal (rust$::struct-expr-field-fix new)
                       (struct-expr-field-of-item field)))))
       (and (scope->beyond-r0 scope)
            (member-equal name *prelude-value-names*)
            (equal (rust$::struct-expr-field-fix new)
                   (rust$::struct-expr-field-fix field))))
     :identifier
     (and (rust$::struct-expr-field-case new :identifier)
          (b* ((new-expr (rust$::struct-expr-field-identifier->expression
                          new)))
            (and (equal (rust$::struct-expr-field-fix new)
                        (rust$::change-struct-expr-field-identifier
                         field :expression new-expr))
                 (expression-resolution-p field.expression new-expr scope))))
     :tuple-index
     (and (rust$::struct-expr-field-case new :tuple-index)
          (b* ((new-expr (rust$::struct-expr-field-tuple-index->expression
                          new)))
            (and (equal (rust$::struct-expr-field-fix new)
                        (rust$::change-struct-expr-field-tuple-index
                         field :expression new-expr))
                 (expression-resolution-p field.expression new-expr scope))))))

  (define struct-expr-field-list-resolution-p
    ((fields rust$::struct-expr-field-listp)
     (new rust$::struct-expr-field-listp)
     (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if some fields of a struct expression resolve
            to some fields, in order."
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        (endp new)
      (and (consp new)
           (struct-expr-field-resolution-p (car fields) (car new) scope)
           (struct-expr-field-list-resolution-p (cdr fields)
                                                (cdr new)
                                                scope))))

  (define match-arm-resolution-p ((arm rust$::match-armp)
                                  (new rust$::match-armp)
                                  (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if an arm of a @('match') resolves to an arm."
    :long
    (xdoc::topstring
     (xdoc::p
      "The locals that the pattern binds are in scope
       in the guard and in the body.
       A guard of R0 is an expression."))
    :measure (rust$::match-arm-count arm)
    (b* (((rust$::match-arm arm) arm)
         ((rust$::match-arm new) new)
         (arm-scope (scope-add-locals
                     (binding-list-names (pattern-bindings new.pattern))
                     scope)))
      (and (equal (rust$::match-arm-fix new)
                  (rust$::change-match-arm arm
                                           :pattern new.pattern
                                           :guard new.guard
                                           :body new.body))
           (pattern-resolution-p arm.pattern new.pattern scope)
           (pattern-bindings-valid-p new.pattern)
           (expression-resolution-p arm.body new.body arm-scope)
           (if (rust$::conditions-option-case arm.guard :none)
               (rust$::conditions-option-case new.guard :none)
             (b* ((guard (rust$::conditions-option-some->val arm.guard)))
               (and (rust$::conditions-case guard :expression)
                    (rust$::conditions-option-case new.guard :some)
                    (b* ((new-guard
                          (rust$::conditions-option-some->val new.guard)))
                      (and (rust$::conditions-case new-guard :expression)
                           (expression-resolution-p
                            (rust$::conditions-expression->expression guard)
                            (rust$::conditions-expression->expression
                             new-guard)
                            arm-scope)))))))))

  (define match-arm-list-resolution-p ((arms rust$::match-arm-listp)
                                       (new rust$::match-arm-listp)
                                       (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if some arms of a @('match') resolve to some arms,
            in order."
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        (endp new)
      (and (consp new)
           (match-arm-resolution-p (car arms) (car new) scope)
           (match-arm-list-resolution-p (cdr arms) (cdr new) scope))))

  (define conditions-resolution-p ((conditions rust$::conditionsp)
                                   (new rust$::conditionsp)
                                   (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if the conditions of an @('if') or a @('while')
            resolve to conditions."
    :long
    (xdoc::topstring
     (xdoc::p
      "The conditions of R0 are an expression or one @('let')."))
    :measure (rust$::conditions-count conditions)
    (rust$::conditions-case
     conditions
     :expression
     (and (rust$::conditions-case new :expression)
          (expression-resolution-p conditions.expression
                                   (rust$::conditions-expression->expression
                                    new)
                                   scope))
     :let-chain
     (b* ((lets conditions.conditions))
       (and (consp lets)
            (endp (cdr lets))
            (rust$::let-chain-condition-case (car lets) :let)
            (rust$::conditions-case new :let-chain)
            (b* ((new-lets (rust$::conditions-let-chain->conditions new)))
              (and (consp new-lets)
                   (endp (cdr new-lets))
                   (rust$::let-chain-condition-case (car new-lets) :let)
                   (b* ((let-condition (car lets))
                        (new-let (car new-lets))
                        (new-pattern (rust$::let-chain-condition-let->pattern
                                      new-let))
                        (new-scrutinee
                         (rust$::let-chain-condition-let->scrutinee new-let)))
                     (and (equal (rust$::let-chain-condition-fix new-let)
                                 (rust$::change-let-chain-condition-let
                                  let-condition
                                  :pattern new-pattern
                                  :scrutinee new-scrutinee))
                          (expression-resolution-p
                           (rust$::let-chain-condition-let->scrutinee
                            let-condition)
                           new-scrutinee
                           scope)
                          (pattern-resolution-p
                           (rust$::let-chain-condition-let->pattern
                            let-condition)
                           new-pattern
                           scope)
                          (pattern-bindings-valid-p new-pattern)))))))))

  (define block-expression-resolution-p ((block rust$::block-expressionp)
                                         (new rust$::block-expressionp)
                                         (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if a block resolves to a block."
    :long
    (xdoc::topstring
     (xdoc::p
      "The final operand is in the scope of the statements:
       the locals that their @('let') statements bind are in scope there."))
    :measure (rust$::block-expression-count block)
    (b* (((rust$::block-expression block) block)
         (new-stmts (rust$::block-expression->statements new))
         (new-final (rust$::block-expression->final-operand new)))
      (and (equal (rust$::block-expression-fix new)
                  (rust$::change-block-expression block
                                                  :statements new-stmts
                                                  :final-operand new-final))
           (statement-list-resolution-p block.statements new-stmts scope)
           (if (rust$::expression-option-case block.final-operand :none)
               (rust$::expression-option-case new-final :none)
             (and (rust$::expression-option-case new-final :some)
                  (expression-resolution-p
                   (rust$::expression-option-some->val block.final-operand)
                   (rust$::expression-option-some->val new-final)
                   (scope-add-locals (statement-list-binding-names new-stmts)
                                     scope)))))))

  (define statement-list-resolution-p ((stmts rust$::statement-listp)
                                       (new rust$::statement-listp)
                                       (scope scopep))
    :returns (yes/no booleanp)
    :parents (resolution expression-resolution)
    :short "Check if the statements of a block resolve to statements,
            in order."
    :long
    (xdoc::topstring
     (xdoc::p
      "A @('let') statement of R0 has an initializer and no @('else').
       The locals that its pattern binds are in scope
       in the statements after it, and not in its initializer."))
    :measure (rust$::statement-list-count stmts)
    (b* (((when (endp stmts)) (endp new))
         ((unless (consp new)) nil)
         (stmt (car stmts))
         (new-stmt (car new)))
      (rust$::statement-case
       stmt
       :empty
       (and (equal (rust$::statement-fix new-stmt)
                   (rust$::statement-fix stmt))
            (statement-list-resolution-p (cdr stmts) (cdr new) scope))
       :item nil
       :let-statement
       (and (rust$::expression-option-case stmt.expression :some)
            (rust$::block-expression-option-case stmt.else :none)
            (rust$::statement-case new-stmt :let-statement)
            (b* ((new-pattern (rust$::let-statement->pattern new-stmt))
                 (new-type (rust$::let-statement->type new-stmt))
                 (new-init (rust$::let-statement->expression new-stmt)))
              (and (rust$::expression-option-case new-init :some)
                   (equal (rust$::statement-fix new-stmt)
                          (rust$::change-let-statement stmt
                                                       :pattern new-pattern
                                                       :type new-type
                                                       :expression new-init))
                   (type-option-resolution-p stmt.type new-type scope)
                   (expression-resolution-p
                    (rust$::expression-option-some->val stmt.expression)
                    (rust$::expression-option-some->val new-init)
                    scope)
                   (pattern-no-top-alt-resolution-p stmt.pattern
                                                    new-pattern
                                                    scope)
                   (pattern-no-top-alt-bindings-valid-p new-pattern)
                   (statement-list-resolution-p
                    (cdr stmts)
                    (cdr new)
                    (scope-add-locals
                     (binding-list-names
                      (pattern-no-top-alt-bindings new-pattern))
                     scope)))))
       :expression-statement
       (and (rust$::statement-case new-stmt :expression-statement)
            (b* ((new-expr (rust$::expression-statement->expression new-stmt)))
              (and (equal (rust$::statement-fix new-stmt)
                          (rust$::change-expression-statement
                           stmt :expression new-expr))
                   (expression-resolution-p stmt.expression new-expr scope)
                   (statement-list-resolution-p (cdr stmts)
                                                (cdr new)
                                                scope)))))))

  ///

  (fty::deffixequiv-mutual expression-resolution))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment: items and crates.

(define function-param-list-resolution-p
  ((params rust$::function-param-listp)
   (new rust$::function-param-listp)
   (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the parameters of a function resolve to parameters,
          in order."
  :long
  (xdoc::topstring
   (xdoc::p
    "A parameter of R0 is a pattern with a type."))
  (b* (((when (endp params)) (endp new))
       ((unless (consp new)) nil)
       (param (car params))
       (new-param (car new)))
    (and (rust$::function-param-case param :function-param-pattern)
         (rust$::type-option-case (rust$::function-param-pattern->type param)
                                  :some)
         (rust$::function-param-case new-param :function-param-pattern)
         (b* ((new-pattern (rust$::function-param-pattern->pattern new-param))
              (new-type (rust$::function-param-pattern->type new-param)))
           (and (rust$::type-option-case new-type :some)
                (equal (rust$::function-param-fix new-param)
                       (rust$::change-function-param-pattern
                        param :pattern new-pattern :type new-type))
                (pattern-no-top-alt-resolution-p
                 (rust$::function-param-pattern->pattern param)
                 new-pattern
                 scope)
                (type-resolution-p
                 (rust$::type-option-some->val
                  (rust$::function-param-pattern->type param))
                 (rust$::type-option-some->val new-type)
                 scope)))
         (function-param-list-resolution-p (cdr params) (cdr new) scope))))

(define struct-field-list-resolution-p ((fields rust$::struct-field-listp)
                                        (new rust$::struct-field-listp)
                                        (variant booleanp)
                                        (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the named fields of a struct or of a variant resolve
          to fields, in order."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fields of a variant have no visibility (rustc's error E0449);
     @('variant') says whether the fields are those of a variant."))
  (b* (((when (endp fields)) (endp new))
       ((unless (consp new)) nil)
       ((rust$::struct-field field) (car fields))
       (new-type (rust$::struct-field->type (car new))))
    (and (not (and variant
                   (rust$::visibility-option-case field.vis :some)))
         (equal (rust$::struct-field-fix (car new))
                (rust$::change-struct-field (car fields) :type new-type))
         (type-resolution-p field.type new-type scope)
         (struct-field-list-resolution-p (cdr fields) (cdr new)
                                         variant scope))))

(define tuple-field-list-resolution-p ((fields rust$::tuple-field-listp)
                                       (new rust$::tuple-field-listp)
                                       (variant booleanp)
                                       (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the positional fields of a struct or of a variant
          resolve to fields, in order."
  (b* (((when (endp fields)) (endp new))
       ((unless (consp new)) nil)
       ((rust$::tuple-field field) (car fields))
       (new-type (rust$::tuple-field->type (car new))))
    (and (not (and variant
                   (rust$::visibility-option-case field.vis :some)))
         (equal (rust$::tuple-field-fix (car new))
                (rust$::change-tuple-field (car fields) :type new-type))
         (type-resolution-p field.type new-type scope)
         (tuple-field-list-resolution-p (cdr fields) (cdr new) variant scope))))

(define enum-item-resolution-p ((eitem rust$::enum-itemp)
                                (new rust$::enum-itemp)
                                (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if a variant of an enumeration resolves to a variant."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variant has no visibility (rustc's error E0449),
     and a variant of R0 has no explicit discriminant."))
  (b* (((rust$::enum-item eitem) eitem)
       ((when (rust$::visibility-option-case eitem.vis :some)) nil)
       ((when (rust$::expression-option-case eitem.discriminant :some)) nil)
       ((when (rust$::enum-item-fields-option-case eitem.fields :none))
        (equal (rust$::enum-item-fix new) (rust$::enum-item-fix eitem)))
       (fields (rust$::enum-item-fields-option-some->val eitem.fields))
       (new-fields? (rust$::enum-item->fields new))
       ((unless (rust$::enum-item-fields-option-case new-fields? :some)) nil)
       (new-fields (rust$::enum-item-fields-option-some->val new-fields?)))
    (and (equal (rust$::enum-item-fix new)
                (rust$::change-enum-item eitem :fields new-fields))
         (rust$::enum-item-fields-case
          fields
          :enum-item-tuple
          (and (rust$::enum-item-fields-case new-fields :enum-item-tuple)
               (b* ((new-tuple-fields (rust$::enum-item-tuple->fields
                                       new-fields)))
                 (and (equal (rust$::enum-item-fields-fix new-fields)
                             (rust$::change-enum-item-tuple
                              fields :fields new-tuple-fields))
                      (tuple-field-list-resolution-p fields.fields
                                                     new-tuple-fields
                                                     t
                                                     scope))))
          :enum-item-struct
          (and (rust$::enum-item-fields-case new-fields :enum-item-struct)
               (b* ((new-struct-fields (rust$::enum-item-struct->fields
                                        new-fields)))
                 (and (equal (rust$::enum-item-fields-fix new-fields)
                             (rust$::change-enum-item-struct
                              fields :fields new-struct-fields))
                      (struct-field-list-resolution-p fields.fields
                                                      new-struct-fields
                                                      t
                                                      scope))))))))

(define enum-item-list-resolution-p ((eitems rust$::enum-item-listp)
                                     (new rust$::enum-item-listp)
                                     (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if the variants of an enumeration resolve to variants,
          in order."
  (if (endp eitems)
      (endp new)
    (and (consp new)
         (enum-item-resolution-p (car eitems) (car new) scope)
         (enum-item-list-resolution-p (cdr eitems) (cdr new) scope))))

(define item-resolution-p ((item rust$::itemp)
                           (new rust$::itemp)
                           (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if an item resolves to an item."
  :long
  (xdoc::topstring
   (xdoc::p
    "The items of R0 are functions, structs, and enumerations,
     without generic parameters or @('where') clauses.
     A function of R0 has a body and no @('self') parameter.
     The bindings of its parameters are valid together
     (see @(tsee function-param-list-bindings-valid-p)),
     and they are in scope in its body."))
  (rust$::item-case
   item
   :function
   (and (rust$::generic-params-option-case item.generic-params :none)
        (rust$::where-clause-option-case item.where-clause :none)
        (rust$::self-param-option-case item.self-param :none)
        (rust$::block-expression-option-case item.body :some)
        (rust$::item-case new :function)
        (b* ((new-params (rust$::function->parameters new))
             (new-return-type (rust$::function->return-type new))
             (new-body (rust$::function->body new)))
          (and (rust$::block-expression-option-case new-body :some)
               (equal (rust$::item-fix new)
                      (rust$::change-function item
                                              :parameters new-params
                                              :return-type new-return-type
                                              :body new-body))
               (function-param-list-resolution-p item.parameters
                                                 new-params
                                                 scope)
               (function-param-list-bindings-valid-p new-params)
               (type-option-resolution-p item.return-type
                                         new-return-type
                                         scope)
               (block-expression-resolution-p
                (rust$::block-expression-option-some->val item.body)
                (rust$::block-expression-option-some->val new-body)
                (scope-add-locals
                 (binding-list-names (function-param-list-bindings new-params))
                 scope)))))
   :struct-struct
   (and (rust$::generic-params-option-case item.generic-params :none)
        (rust$::where-clause-option-case item.where-clause :none)
        (rust$::item-case new :struct-struct)
        (b* ((new-fields (rust$::struct-struct->fields new)))
          (and (equal (rust$::item-fix new)
                      (rust$::change-struct-struct item :fields new-fields))
               (struct-field-list-resolution-p item.fields
                                               new-fields
                                               nil
                                               scope))))
   :tuple-struct
   (and (rust$::generic-params-option-case item.generic-params :none)
        (rust$::where-clause-option-case item.where-clause :none)
        (rust$::item-case new :tuple-struct)
        (b* ((new-fields (rust$::tuple-struct->fields new)))
          (and (equal (rust$::item-fix new)
                      (rust$::change-tuple-struct item :fields new-fields))
               (tuple-field-list-resolution-p item.fields
                                              new-fields
                                              nil
                                              scope))))
   :enumeration
   (and (rust$::generic-params-option-case item.generic-params :none)
        (rust$::where-clause-option-case item.where-clause :none)
        (rust$::item-case new :enumeration)
        (b* ((new-eitems (rust$::enumeration->items new)))
          (and (equal (rust$::item-fix new)
                      (rust$::change-enumeration item :items new-eitems))
               (enum-item-list-resolution-p item.items new-eitems scope))))
   :otherwise nil))

(define item-list-resolution-p ((items rust$::item-listp)
                                (new rust$::item-listp)
                                (scope scopep))
  :returns (yes/no booleanp)
  :short "Check if some items resolve to some items, in order."
  (if (endp items)
      (endp new)
    (and (consp new)
         (item-resolution-p (car items) (car new) scope)
         (item-list-resolution-p (cdr items) (cdr new) scope))))

(define crate-resolution-mode-p ((crate rust$::cratep)
                                 (new rust$::cratep)
                                 (beyond-r0 booleanp))
  :returns (yes/no booleanp)
  :short "The judgment of name resolution,
          with or without the rules for the names beyond R0:
          check if a crate resolves to a crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "The items of the crate define each name once in each namespace,
     and each variant once in its enumeration
     (see @(tsee item-list-names-distinct-p)).
     Each item resolves in the scope of the items of the crate,
     with no locals and no labels."))
  (b* (((rust$::crate crate) crate)
       (new-items (rust$::crate->items new)))
    (and (item-list-names-distinct-p crate.items)
         (equal (rust$::crate-fix new)
                (rust$::change-crate crate :items new-items))
         (item-list-resolution-p crate.items
                                 new-items
                                 (make-scope :items crate.items
                                             :beyond-r0 beyond-r0)))))

(define crate-resolution-p ((crate rust$::cratep) (new rust$::cratep))
  :returns (yes/no booleanp)
  :short "The judgment of name resolution:
          check if a crate resolves to a crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the judgment without the rules for the names beyond R0
     (see @(tsee crate-resolution-mode-p))."))
  (crate-resolution-mode-p crate new nil))

(define-sk crate-resolves-p ((crate rust$::cratep) (beyond-r0 booleanp))
  :returns (yes/no booleanp)
  :short "Check if a crate resolves,
          with or without the rules for the names beyond R0."
  (exists (new)
          (and (rust$::cratep new)
               (crate-resolution-mode-p crate new beyond-r0)))
  ///
  (fty::deffixequiv-sk crate-resolves-p
    :args ((crate rust$::cratep) (beyond-r0 booleanp))))

(define crate-names-beyond-r0-p ((crate rust$::cratep))
  :returns (yes/no booleanp)
  :short "Check if the names of a crate are beyond R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are when the crate resolves
     with the rules for the names beyond R0, and not without them.
     Those rules resolve
     the names of the standard library that are not names of the crate
     (the values, variants, and types of the prelude;
     the functions @('from'), @('into'), @('try_from'), and @('try_into')
     that every type has;
     and paths into @('std'), @('core'), a type of the prelude,
     or a primitive type, as in @('i32::MAX')),
     the primitive types other than those of R0,
     a function, a struct with positional fields,
     or a variant with positional fields used as a value and not called,
     and an assignment to a unit struct or to a variant without fields,
     which is a destructuring assignment.")
   (xdoc::p
    "A crate in R0 is one that the predicate of R0 admits
     (see @(tsee crate-r0p)),
     whose names are not beyond R0,
     and whose operations are not beyond R0 either."))
  (and (crate-resolves-p crate t)
       (not (crate-resolves-p crate nil))))
