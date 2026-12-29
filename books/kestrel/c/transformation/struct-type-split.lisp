; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C2C")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defines" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "std/util/error-value-tuples" :dir :system)

(include-book "kestrel/abstract-domains/3vl/defs" :dir :system)
(include-book "kestrel/data/tmap/cursor/defs" :dir :system)
(include-book "kestrel/data/tmap/size-defs" :dir :system)
(include-book "kestrel/utilities/er-soft-plus" :dir :system)
(include-book "kestrel/utilities/messages" :dir :system)
(include-book "kestrel/utilities/ordinals" :dir :system)
(include-book "std/system/constant-value" :dir :system)

(include-book "centaur/fty/deftypes" :dir :system)
(include-book "kestrel/fty/msg" :dir :system)
(include-book "kestrel/fty/msg-list" :dir :system)

(include-book "../syntax/abstract-syntax-operations")
(include-book "../syntax/code-ensembles")
(include-book "../syntax/purity")
(include-book "../syntax/unambiguity")
(include-book "../syntax/validation-annotations")
(include-book "../syntax/validator")
(include-book "struct-type-split-safety")
(include-book "utilities/context-msg")
(include-book "utilities/fresh-ident")

(local (acl2::controlled-configuration :hooks nil))
(local (include-book "std/basic/controlled-configuration" :dir :system))

(local (include-book "kestrel/abstract-domains/3vl/value" :dir :system))
(local (include-book "kestrel/abstract-domains/3vl/may-must" :dir :system))
(local (include-book "kestrel/abstract-domains/3vl/or" :dir :system))
(local (include-book "kestrel/data/tmap/top" :dir :system))
(local (include-book "kestrel/data/tset/cardinality" :dir :system))
(local (include-book "kestrel/data/tset/delete" :dir :system))
(local (include-book "kestrel/data/tset/in" :dir :system))
(local (include-book "kestrel/data/tset/min-max" :dir :system))
(local (include-book "std/system/w" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable* c$::abstract-syntax-annop-rules
                           c$::abstract-syntax-unambp-rules)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::evmac-topic-implementation
  struct-type-split
  :default-parent t
  :additional
  ((xdoc::h3
    "Terminology"
    (xdoc::p
     "Various functions are prefixed with ``STS.''
      This is short for ``struct-type-split.''")
    (xdoc::p
     "When we split something, we refer to the ``left'' and ``right'' splits.
      The ``left struct type'' is the modification of the original type
      with the right members removed.
      The name is <emph>not</emph> changed.
      The ``right struct type'' is a new struct type
      with just the right members.
      A ``splittable type'' is the target struct type,
      or an array of or pointer to a splittable type
      (see @(tsee sts-splittablep)).
      The corresponding ``left type'' and ``right type''
      are obtained by replacing the target struct type
      with the left and right struct types, respectively,
      while preserving the surrounding arrays and pointers.
      A ``left object'' or ``right object'' is an object
      of the corresponding left or right type."))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(define stmts-to-compound
  ((left-stmt stmtp)
   (right-stmt stmtp))
  :returns (stmt stmtp)
  :short "Join two statements into a compound statement."
  :long
  (xdoc::topstring-p
   "This is used to absorb a statement split
    in positions which admit only a single statement,
    such as the branches of an @('if') statement.")
  (c$::make-stmt-compound
    :stmt (c$::make-comp-stmt
            :labels nil
            :items (list (c$::make-block-item-stmt :stmt left-stmt)
                         (c$::make-block-item-stmt :stmt right-stmt)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defomap uid-ident-map
  :key-type c$::uid
  :val-type ident
  :pred uid-ident-mapp)

(fty::defomap ident-ident-map
  :key-type ident
  :val-type ident
  :pred ident-ident-mapp)

(fty::defomap member-map
  :short "A map from struct type @(see UID)s to maps from member names
          to the right names of their split members."
  :long
  (xdoc::topstring-p
   "When a splittable member is split in place
    within a struct type that contains it,
    the right member is given a fresh name.
    This map records, for each struct type
    (by its @(see UID)) that has such members,
    the mapping from each split member name
    to the name of the corresponding right member.
    It is populated as struct type definitions are transformed,
    and consulted both when transforming member access expressions
    and when transforming initializers.")
  :key-type c$::uid
  :val-type ident-ident-map
  :pred member-mapp)

(fty::defprod sts-split-state
  :short "Collection of data used by @(see sts-split)."
  :long
  (xdoc::topstring-p
   "The @('right-set'), @('right-name'), @('dialect'), and @('ienv') fields
    are expected to remain constant.
    The @('target-struct-uid') field is the unique identifier
    of the struct type being split (the ``target'').
    It is constant within a single translation unit,
    but is updated for each translation unit
    (see @(tsee sts-split-trans-units)),
    since compatible struct types in different translation units
    have different unique identifiers.
    The @('right-name') field is the tag of the right struct type
    when the target struct type is tagged,
    and is ignored otherwise.
    When used, it is assumed to be globally unique.
    The @('blacklist'), @('ident-map'), and @('warnings') fields
    accumulate.
    The @('warnings') field collects warning messages,
    in reverse chronological order;
    they are printed at the end of the transformation
    (see @(tsee sts-print-warnings)).
    The @('filepath') field is the file path
    of the translation unit currently being transformed;
    it is updated for each translation unit
    (see @(tsee sts-split-trans-units)),
    and is used only to provide context in error messages
    (see @(tsee sts-error-in-translation-unit)).
    The @('member-map') field records the right names
    of split members, in struct types that contain them
    (see @(tsee member-map)); it accumulates.
    The @('completions') field holds the struct/union type completions
    of the code ensemble (constant);
    it is used to look up the types of struct members
    when transforming initializers.
    The @('vtable') field holds the validation table
    at the end of the translation unit being transformed;
    it is used to resolve the tags of struct types reachable
    from the members of the target struct type
    (see @(tsee sts-right-forward-needed-p)).")
  ((target-struct-uid c$::uid)
   (right-set ident-set)
   (right-name ident)
   (dialect c::dialect)
   (ienv c$::ienv)
   (blacklist ident-set)
   (ident-map uid-ident-map)
   (warnings acl2::msg-list)
   (filepath c$::filepath)
   (member-map member-map)
   (completions c$::type-completions)
   (vtable c$::valid-table))
  :pred sts-split-statep)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-split-state-add-warning
  ((warning msgp)
   (st sts-split-statep))
  :returns (st$ sts-split-statep)
  :short "Add a warning message to the state."
  (change-sts-split-state
    st
    :warnings (cons (acl2::msg-fix warning)
                    (sts-split-state->warnings st))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define member-map-lookup
  ((struct-uid c$::uidp)
   (member identp)
   (map member-mapp))
  :returns (right-name? ident-optionp)
  :short "Look up the right name of a split member of a struct type."
  :long
  (xdoc::topstring-p
   "Returns the name of the right member
    introduced when the member named @('member')
    of the struct type with the given @(see UID) was split,
    or @('nil') if there is no such split member.")
  (b* ((inner? (omap::assoc (c$::uid-fix struct-uid)
                            (member-map-fix map)))
       ((unless inner?) nil)
       (lookup (omap::assoc (ident-fix member) (cdr inner?))))
    (and lookup (cdr lookup))))

(define member-map-add
  ((struct-uid c$::uidp)
   (member identp)
   (right-name identp)
   (map member-mapp))
  :returns (new-map member-mapp)
  :short "Record the right name of a split member of a struct type."
  (b* ((struct-uid (c$::uid-fix struct-uid))
       (map (member-map-fix map))
       (inner? (omap::assoc struct-uid map))
       (inner (if inner? (cdr inner?) nil))
       (inner (omap::update (ident-fix member)
                            (ident-fix right-name)
                            inner)))
    (omap::update struct-uid inner map)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-member-type
  ((struct-type c$::typep)
   (member identp)
   (st sts-split-statep))
  :returns (type? c$::type-optionp)
  :short "Type of a member of a struct type,
          from the type completions in the state."
  (c$::type-case
    struct-type
    :struct (c$::type-struni-tag/members->lookup
              struct-type.tag/members
              member
              struct-type.uid
              (sts-split-state->completions st))
    :otherwise nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-error-in-translation-unit
  ((msg msgp)
   (st sts-split-statep))
  :returns (msg$ msgp)
  :short "Augment an error message with the file path
          of the translation unit currently being transformed."
  :long
  (xdoc::topstring-p
   "The file path is taken from the @('filepath') field
    of the @(tsee sts-split-state),
    which is set for each translation unit
    in @(tsee sts-split-trans-units).")
  (msg$ "In translation unit ~x0:~%~@1"
        (c$::filepath->string (sts-split-state->filepath st))
        msg))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-splittablep
  ((type c$::typep)
   (struct-uid c$::uidp))
  :returns (splittable 3vl::p)
  :short "Recognize a splittable type."
  :long
  (xdoc::topstring
   (xdoc::p
    "A ``splittable'' type,
     for the purpose of the @(see struct-type-split) transformation,
     is a struct type with the expected UID,
     or an array of or pointer to a splittable type.")
   (xdoc::p
    "Since types may be partially or completely unknown,
     we may not be able to precisely resolve whether a type is splittable.
     Therefore, this function returns a @(see acl2::3vl) instead of a boolean.
     In addition to the boolean values,
     a @(see acl2::3vl) value may also be @(':unknown').
     The contradiction type is treated like the unknown type,
     because it may come from conflicting types,
     any of which may be splittable."))
  (type-case
    type
    :unknown :unknown
    :unknown-builtin nil
    :unknown-scalar :unknown
    :unknown-arithmetic nil
    :contradiction :unknown
    :struct (c$::uid-equiv struct-uid type.uid)
    :array (sts-splittablep type.of struct-uid)
    :pointer (sts-splittablep type.to struct-uid)
    :otherwise nil)
  :measure (c$::type-count type))

(defrule sts-splittablep-type-prescription
  (3vl::p (sts-splittablep type struct-uid))
  :rule-classes
  ((:type-prescription :typed-term (sts-splittablep type struct-uid))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-direct-splittable-member-names
  ((members c$::type-struni-member-listp)
   (struct-uid c$::uidp))
  :returns (names ident-setp)
  :short "Names of directly splittable struct members."
  :long
  (xdoc::topstring-p
   "Collect the names of members whose types
    are splittable with respect to @('struct-uid').
    We inspect only direct named members,
    not members promoted from anonymous structs.")
  (b* (((when (endp members)) nil)
       ((c$::type-struni-member member) (first members))
       (names (sts-direct-splittable-member-names
                (rest members) struct-uid)))
    (if (and member.name?
             (eq (sts-splittablep member.type struct-uid) t))
        (tset::insert member.name? names)
      names))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-any-left-members-p
  ((members c$::type-struni-member-listp)
   (struct-uid c$::uidp)
   (right-members ident-setp))
  :returns (yes/no booleanp)
  :short "Check whether any member stays in the original struct type."
  :long
  (xdoc::topstring-p
   "Unnamed members, including unnamed bit-fields and anonymous structs
    and unions, stay on the left.  We therefore inspect the structured
    member list without flattening promoted members.
    Directly splittable members stay on both sides.
    Other named members stay on the left unless selected for the right.")
  (b* (((when (endp members)) nil)
       ((c$::type-struni-member member) (first members)))
    (or (not member.name?)
        (3vl::must (sts-splittablep member.type struct-uid))
        (not (tset::in member.name? right-members))
        (sts-any-left-members-p (rest members) struct-uid right-members)))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-any-right-members-p
  ((members c$::type-struni-member-listp)
   (struct-uid c$::uidp)
   (right-members ident-setp))
  :returns (yes/no booleanp)
  :short "Check whether any member goes into the right struct type."
  :long
  (xdoc::topstring-p
   "A direct named member goes right when it is selected or definitely
    splittable.  Unnamed members stay on the left, including anonymous
    structs and unions, even when their promoted names are selected.")
  (b* (((when (endp members)) nil)
       ((c$::type-struni-member member) (first members)))
    (or (and member.name?
             (or (3vl::must (sts-splittablep member.type struct-uid))
                 (and (tset::in member.name? right-members) t)))
        (sts-any-right-members-p (rest members) struct-uid right-members)))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-right-forward-members-refer-p
  ((members c$::type-struni-member-listp)
   (struct-uid c$::uidp)
   (right-members ident-setp)
   (vtable c$::valid-tablep)
   (completions c$::type-completions-p))
  :returns (yes/no booleanp)
  :short "Check whether a member retained in the left struct type
          may refer to the target struct type."
  :long
  (xdoc::topstring-p
   "A splittable member is duplicated across the two struct types,
    so its left copy refers only to the original type
    and needs no forward declaration.
    Any other member that may refer to the target struct type
    may be rewritten in place to mention the right struct type,
    either because it is a function type whose parameters are split,
    or because it is an anonymous or untagged struct type
    whose own members are split in place.
    Unnamed members always stay on the left;
    named members stay on the left when they are not selected.")
  (b* (((when (endp members)) nil)
       ((c$::type-struni-member member) (first members)))
    (or (and (or (not member.name?)
                 (not (tset::in member.name? right-members)))
             (not (3vl::must (sts-splittablep member.type struct-uid)))
             (type-may-refer-to-struct-spec-p
               member.type
               (make-sts-struct-spec :uid struct-uid)
               vtable
               completions
               nil
               1000000))
        (sts-right-forward-members-refer-p
          (rest members) struct-uid right-members vtable completions)))
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-right-forward-needed-p
  ((struct-type c$::typep)
   (st sts-split-statep))
  :guard (c$::type-case struct-type :struct)
  :returns (yes/no booleanp)
  :short "Check whether defining the right struct type
          requires declaring its tag beforehand."
  :long
  (xdoc::topstring-p
   "The left struct type is defined before the right one,
    so a member retained in the left struct type
    that is rewritten to mention the right struct type
    mentions a tag that has not been declared yet.
    Where that mention is inside a function prototype,
    the tag has prototype scope [C17:6.2.1/7],
    and therefore denotes a type distinct from the right struct type.
    We check this conservatively,
    and may declare the tag when it would not be necessary.")
  (b* (((sts-split-state st) st)
       (uid (c$::type-struct->uid struct-type))
       ((mv & members)
        (c$::type-struni-tag/members->members
          (c$::type-struct->tag/members struct-type) uid st.completions)))
    (sts-right-forward-members-refer-p members
                                       uid
                                       st.right-set
                                       st.vtable
                                       st.completions)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines type/type-list-struct-occurs-unsupported-p
  :short "Check whether the split struct type occurs
          in an unsupported context within types."
  (define type-struct-occurs-unsupported-p
    ((type c$::typep)
     (struct-uid c$::uidp)
     (in-chain booleanp))
    :returns (occurs 3vl::p)
    :parents (type/type-list-struct-occurs-unsupported-p)
    :short "Check whether the split struct type occurs in a type
            in an unsupported context."
    :long
    (xdoc::topstring
     (xdoc::p
      "We check for occurrences of the split struct type at any depth.
       All occurrences are unsupported,
       except for function parameters of splittable type
       (see @(tsee type-param-list-struct-occurs-unsupported-p))
       and directly splittable members of a struct type
       (which are split in place;
       see @(tsee type-member-list-struct-occurs-unsupported-p)).
       Note that a splittable type
       contains an occurrence of the split struct type by definition,
       so this function reports it as unsupported;
       an occurrence is only really unsupported
       in a type which is not itself splittable.
       Callers are expected to check splittability first
       (see @(tsee sts-check-type)).
       The result is @(':unknown') when it cannot be determined,
       due to unknown types or the contradiction type,
       which may come from conflicting types.
       Tagged struct and union types other than the split struct type itself
       are not followed,
       since their members are checked separately,
       via the type completions
       (see @(tsee sts-check-completions)).
       Note that the unique identifier comparison
       applies only to struct types;
       union types cannot be the split struct type,
       but their untagged members are still checked.")
     (xdoc::p
      "The @('in-chain') flag indicates whether the members of a struct type
       reached here are accessible from a struct type,
       so that a directly splittable member can be split in place.
       It is @('t') for the type of an object, parameter, or type name
       (and through pointers to it),
       and stays @('t') through struct types and their members
       (including anonymous struct members,
       whose members are promoted into the containing struct type),
       but becomes @('nil') through unions and through arrays
       that are not themselves splittable."))
    (type-case
      type
      :unknown :unknown
      :unknown-builtin nil
      :unknown-scalar :unknown
      :unknown-arithmetic nil
      :contradiction :unknown
      :struct (if (c$::uid-equiv struct-uid type.uid)
                  t
                (c$::type-struni-tag/members-case
                  type.tag/members
                  :tagged nil
                  :untagged (type-member-list-struct-occurs-unsupported-p
                              type.tag/members.members
                              struct-uid
                              in-chain)))
      :union (c$::type-struni-tag/members-case
               type.tag/members
               :tagged nil
               :untagged (type-member-list-struct-occurs-unsupported-p
                           type.tag/members.members
                           struct-uid
                           nil))
      :array (type-struct-occurs-unsupported-p type.of struct-uid nil)
      :pointer (type-struct-occurs-unsupported-p type.to struct-uid in-chain)
      :function (3vl::or
                  (type-struct-occurs-unsupported-p type.ret struct-uid t)
                  (type-params-struct-occurs-unsupported-p type.params struct-uid))
      :otherwise nil)
    :measure (c$::type-count type))

  (define type-params-struct-occurs-unsupported-p
    ((params c$::type-params-p)
     (struct-uid c$::uidp))
    :returns (occurs 3vl::p)
    :parents (type/type-list-struct-occurs-unsupported-p)
    :short "Check whether the split struct type occurs
            in function type parameters
            in an unsupported context."
    (c$::type-params-case
      params
      :prototype (type-param-list-struct-occurs-unsupported-p params.params
                                                    struct-uid)
      :old-style (type-param-list-struct-occurs-unsupported-p params.params
                                                    struct-uid)
      :unspecified :unknown)
    :measure (c$::type-params-count params))

  (define type-param-list-struct-occurs-unsupported-p
    ((types type-listp)
     (struct-uid c$::uidp))
    :returns (occurs 3vl::p)
    :parents (type/type-list-struct-occurs-unsupported-p)
    :short "Check whether the split struct type occurs
            in any function parameter type
            in an unsupported context."
    :long
    (xdoc::topstring-p
     "Parameters of splittable type
      (i.e. the split struct type, possibly within arrays or behind pointers)
      are not unsupported occurrences,
      because such parameters are supported:
      they are split in place,
      in function definitions, function declarations, and call sites.
      A parameter of any other type is checked like an object type
      (with @('in-chain') @('t')),
      so the split struct type may occur within it as a member,
      since such an occurrence is split in the member's struct type
      and leaves the parameter type unchanged.")
    (if (endp types)
        nil
      (3vl::or
        (b* ((type (first types)))
          (if (eq (sts-splittablep type struct-uid) t)
              nil
            (type-struct-occurs-unsupported-p type struct-uid t)))
        (type-param-list-struct-occurs-unsupported-p (rest types) struct-uid)))
    :measure (type-list-count types))

  (define type-member-list-struct-occurs-unsupported-p
    ((members c$::type-struni-member-listp)
     (struct-uid c$::uidp)
     (in-chain booleanp))
    :returns (occurs 3vl::p)
    :parents (type/type-list-struct-occurs-unsupported-p)
    :short "Check whether the split struct type occurs
            in any struct/union member type
            in an unsupported context."
    :long
    (xdoc::topstring-p
     "A directly splittable member of a struct type
      (@('in-chain') is @('t')) is supported:
      it is split in place, so it is not an unsupported occurrence.
      For other members, we descend into the member type,
      propagating @('in-chain'):
      it stays @('t') through named members and anonymous struct members
      (whose splittable members are promoted into,
      and registered under, the containing struct type),
      and is cleared through unions and nonsplittable arrays
      (see @(tsee type-struct-occurs-unsupported-p)).")
    (if (endp members)
        nil
      (b* (((c$::type-struni-member member) (first members)))
        (if (and in-chain
                 (eq (sts-splittablep member.type struct-uid) t))
            (type-member-list-struct-occurs-unsupported-p
              (rest members) struct-uid in-chain)
          (3vl::or
            (type-struct-occurs-unsupported-p
              member.type
              struct-uid
              in-chain)
            (type-member-list-struct-occurs-unsupported-p
              (rest members) struct-uid in-chain)))))
    :measure (c$::type-struni-member-list-count members))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-check-type
  ((type c$::typep)
   (st sts-split-statep))
  :returns (mv (er? maybe-msgp)
               (splitp booleanp))
  :short "Check that a type is consistent with the split,
          and determine whether it is subject to the split."
  :long
  (xdoc::topstring-p
   "The type must either be splittable
    (see @(tsee sts-splittablep)),
    in which case @('splitp') is @('t'),
    or the split struct type must not occur in it
    in an unsupported context,
    in which case @('splitp') is @('nil').
    Any other type
    (e.g. a union containing the split struct type,
    or a function type whose return type
    is the split struct type)
    is rejected, since the transformation cannot split it.
    Function parameters of splittable type are an exception:
    they are supported, being split in place
    (see @(tsee type-param-list-struct-occurs-unsupported-p)).
    Unknown types are also rejected,
    since we cannot determine whether
    the split struct type occurs in them.")
  (b* (((reterr) nil)
       (struct-uid (sts-split-state->target-struct-uid st))
       (dialect (sts-split-state->dialect st))
       (ienv (sts-split-state->ienv st))
       (splittablep (sts-splittablep type struct-uid))
       ((when (eq splittablep :unknown))
        (retmsg$ "The type is unknown, ~
                  so it cannot be determined whether it is splittable.~%~@0"
                 (context-msg-type type ienv dialect)))
       ((when (eq splittablep t))
        (retok t))
       (occurs (type-struct-occurs-unsupported-p type struct-uid t))
       ((when (eq occurs :unknown))
        (retmsg$ "It cannot be determined whether ~
                  the split struct type occurs in the type.~%~@0"
                 (context-msg-type type ienv dialect)))
       ((when (eq occurs t))
        (retmsg$ "The split struct type may appear in a type ~
                  only as the struct type itself, ~
                  possibly within arrays or behind pointers, ~
                  but it occurs in an unsupported context.~%~@0"
                 (context-msg-type type ienv dialect))))
    (retok nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-check-completion-members
  ((members c$::type-struni-member-listp)
   (struct-uid c$::uidp)
   (targetp booleanp))
  :returns (er? maybe-msgp)
  :short "Check that the split struct type occurs in the members of a
          struct or union type only as a directly splittable member."
  :long
  (xdoc::topstring-p
   "A member of splittable type (the split struct type, possibly within arrays
    or behind pointers) is supported: it is split in place when the enclosing type
    is a struct (see @(tsee struct-declon-sts-split)), and rejected later
    when the enclosing type is a union.
    This includes the split struct type itself:
    a directly splittable self-referential member is duplicated
    across the left and right struct types.
    In a non-target struct type, a directly splittable member
    of an anonymous struct member is also supported
    (split in place, registered under the enclosing struct type).
    In the target type,
    an occurrence promoted from an anonymous struct is rejected here.
    Other occurrences of the split struct type within a member
    (e.g. in a union or function type)
    are rejected.")
  (b* (((when (endp members)) nil)
       ((c$::type-struni-member member) (first members))
       (anonymous-occurs
         (and targetp
              (not member.name?)
              (type-case
                member.type
                :struct
                (c$::type-struni-tag/members-case
                  member.type.tag/members
                  :tagged nil
                  :untagged
                  (type-member-list-struct-occurs-unsupported-p
                    member.type.tag/members.members struct-uid nil))
                :otherwise nil)))
       ((when anonymous-occurs)
        (msg$ "A self-reference promoted from an anonymous struct ~
               is not supported."))
       ((when (sts-splittablep member.type struct-uid))
        (sts-check-completion-members (rest members) struct-uid targetp))
       (occurs (type-struct-occurs-unsupported-p member.type struct-uid t))
       ((when (eq occurs :unknown))
        (msg$ "It cannot be determined whether the split struct type ~
               occurs in a member of a struct or union type."))
       ((when (eq occurs t))
        (msg$ "The split struct type may appear in a member ~
               of a struct or union type only directly ~
               (possibly within arrays or behind pointers) as a member of a ~
               struct type, not e.g. in a union or function type.")))
    (sts-check-completion-members (rest members) struct-uid targetp)))

;;;;;;;;;;;;;;;;;;;;

(define sts-check-completions-loop
  ((cursor tmap::cursorp)
   (struct-uid c$::uidp))
  :guard (and (c$::type-completions-p (tmap::from-cursor cursor))
              (or (tmap::entryp cursor)
                  (tmap::endp cursor)))
  :returns (er? maybe-msgp)
  :short "Cursor loop implementing @(tsee sts-check-completions)."
  :measure (tmap::nexts cursor)
  (b* (((when (not (tmap::entryp cursor)))
        nil)
       (msg? (sts-check-completion-members
               (tmap::entry-val cursor)
               struct-uid
               (c$::uid-equiv (tmap::entry-key cursor) struct-uid)))
       ((when msg?) msg?))
    (sts-check-completions-loop (tmap::next cursor) struct-uid)))

;;;;;;;;;;;;;;;;;;;;

(define sts-check-completions
  ((completions c$::type-completions-p)
   (struct-uid c$::uidp))
  :returns (er? maybe-msgp)
  :short "Check that the split struct type appears in the members of
          struct or union types only as a directly splittable member."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee sts-check-completion-members) for the per-type check.")
   (xdoc::p
    "The logical definition walks the map
     by repeatedly removing its least key.
     The executable definition is a single forward pass
     with a cursor (see @(tsee sts-check-completions-loop))."))
  :measure (tmap::size completions)
  :verify-guards nil
  (mbe :logic
       (b* (((when (tmap::emptyp completions))
             nil)
            (entry-uid (tmap::min-key completions))
            (members (tmap::min-val completions))
            (msg? (sts-check-completion-members
                    members
                    struct-uid
                    (c$::uid-equiv entry-uid struct-uid)))
            ((when msg?) msg?))
         (sts-check-completions (tmap::delete entry-uid completions)
                                struct-uid))
       :exec (sts-check-completions-loop (tmap::seek-min completions)
                                         struct-uid))

  ///

  (defruled sts-check-completions-loop-becomes-sts-check-completions
    (implies (or (tmap::entryp cursor)
                 (tmap::endp cursor))
             (equal (sts-check-completions-loop cursor struct-uid)
                    (if (tmap::entryp cursor)
                        (b* ((msg? (sts-check-completion-members
                                     (tmap::entry-val cursor)
                                     struct-uid
                                     (c$::uid-equiv (tmap::entry-key cursor)
                                                    struct-uid))))
                          (or msg?
                              (sts-check-completions (tmap::after cursor)
                                                     struct-uid)))
                      nil)))
    :induct (sts-check-completions-loop cursor struct-uid)
    :enable sts-check-completions-loop
    :expand ((sts-check-completions (tmap::after cursor) struct-uid)))

  (defrule sts-check-completions-loop-of-seek-min
    (equal (sts-check-completions-loop (tmap::seek-min completions)
                                       struct-uid)
           (sts-check-completions completions struct-uid))
    :enable sts-check-completions-loop-becomes-sts-check-completions
    :expand ((sts-check-completions completions struct-uid)))

  (verify-guards sts-check-completions
    :hints (("Goal" :expand ((sts-check-completions completions struct-uid))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-expr-type
  ((expr exprp))
  :guard (expr-annop expr)
  :returns (type c$::typep)
  :short "Best-effort type of an expression, read from its annotation."
  :long
  (xdoc::topstring-p
   "This delegates to @(tsee c$::expr-type) when the expression is
    unambiguous, and returns the unknown type otherwise.
    The unambiguity check is needed because @(tsee c$::expr-type) is
    guarded by @(tsee c$::expr-unambp), while the transformation is
    guarded only by the annotation predicates.
    This is a temporary measure;
    the long-term solution is to add an unambiguity guard to the
    @(see sts-split) clique, and then call @(tsee c$::expr-type) directly.")
  (if (c$::expr-unambp expr)
      (c$::expr-type expr)
    (c$::type-unknown)))

(define sts-param-declon-type ((pdeclon param-declonp))
  :guard (param-declon-annop pdeclon)
  :returns (type typep)
  :short "Best-effort type of a parameter declaration,
          read from its annotation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is similar in spirit to @(tsee sts-expr-type);
     see that function's documentation for motivation."))
  (if (param-declon-unambp pdeclon)
      (param-declon-type pdeclon)
    (type-unknown)))

(define sts-split-member-right-name
  ((arg-type c$::typep)
   (memberp booleanp)
   (member identp)
   (st sts-split-statep))
  :returns (right-name? ident-optionp)
  :short "Look up the right name of a split member,
          given the type of the expression it is accessed from."
  :long
  (xdoc::topstring-p
   "For an access of the form @('e.m'), @('arg-type') is the type of @('e'),
    which must be a struct type.
    For an access of the form @('e->m') (@('memberp') is @('t')),
    @('arg-type') is the type of @('e'),
    which must be a pointer to a struct type.
    The right name is looked up in the @('member-map'),
    keyed by the struct type's unique identifier.")
  (b* ((arg-type (c$::type-fix arg-type))
       (struct-type (if memberp
                        (c$::type-case arg-type
                          :pointer arg-type.to
                          :otherwise arg-type)
                      arg-type))
       ((unless (c$::type-case struct-type :struct))
        nil)
       (uid (c$::type-struct->uid struct-type)))
    (member-map-lookup uid member (sts-split-state->member-map st))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-designors-after-arrays
  ((designors designor-listp)
   (target-type c$::typep))
  :returns (mv (er? maybe-msgp)
               (remaining-designors designor-listp)
               (type c$::typep))
  :short "Follow designators through zero or more array types."
  :long
  (xdoc::topstring-p
   "While the current type is an array and a designator remains,
    the designator must be a subscript and is consumed.
    The returned type is the type reached after those subscripts,
    and @('remaining-designors') contains any designators not consumed.")
  (b* (((reterr) nil (c$::type-fix target-type))
       (target-type (c$::type-fix target-type)))
    (if (c$::type-case target-type :array)
      (b* (((when (endp designors))
            (retok nil target-type))
           (designor (designor-fix (car designors)))
           ((unless (designor-case designor :sub))
            (retmsg$ "An array subscript designator was expected while ~
                      following designators through an array type.")))
        (sts-designors-after-arrays
          (cdr designors) (c$::type-array->of target-type)))
      (retok (designor-list-fix designors) target-type)))
  :measure (designor-list-count designors))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-init-designors-split-point
  ((designors designor-listp)
   (target-type c$::typep)
   (st sts-split-statep))
  :returns (mv (er? maybe-msgp)
               (action symbolp)
               (left-designors designor-listp)
               (right-designors designor-listp)
               (type? c$::type-optionp))
  :short "Scan an initializer's designators against the object type,
          locating where the split struct type is initialized."
  :long
  (xdoc::topstring
   (xdoc::p
    "The designators are taken relative to @('target-type'),
     the type of the object being initialized at this level.
     We walk the designators, advancing the current type,
     until we either reach a member of splittable type
     or exhaust the designators.
    The @('action') return classifies the outcome:")
   (xdoc::ul
    (xdoc::li
     "@(':inplace') --- the designators reach a whole subobject of splittable
      type, which must be split in place into a left and a right subobject.
      @('left-designors') and @('right-designors') are the designators
      of the resulting two initializers
      (the right one with the member name replaced by its right name),
      and @('type?') is the splittable subobject's type.")
    (xdoc::li
     "@(':route') --- the designators reach <emph>into</emph> a member of
      splittable type (e.g. @('.s.f') or @('.a[0].f')); the initializer is
      routed by
      rewriting the splittable member's name to its right name when the
      designated submember belongs to the right struct type.
      @('left-designors') holds the rewritten designators.")
    (xdoc::li
     "@(':recurse') --- the designators do not cross any splittable member;
      @('type?') is the type of the designated subobject,
      with which the initializer's value is recursively transformed.")))
  (b* (((reterr) :recurse nil nil nil)
       (target-type (c$::type-fix target-type))
       (target-uid (sts-split-state->target-struct-uid st))
       ((when (endp designors))
        (retok :recurse nil nil target-type))
       (designor (designor-fix (car designors)))
       (rest (designor-list-fix (cdr designors))))
    (designor-case
      designor
      :dot
      (b* (((unless (c$::type-case target-type :struct))
            (retok :recurse nil nil nil))
           (member-name designor.name)
           (member-type (sts-member-type target-type member-name st))
           ((unless member-type)
            (retok :recurse nil nil nil))
           ((when (eq (sts-splittablep member-type target-uid) t))
            ;; Found a member of splittable type.
            (b* ((struct-uid (c$::type-struct->uid target-type))
                 (right-name?
                   (member-map-lookup struct-uid
                                      member-name
                                      (sts-split-state->member-map st)))
                 ((unless right-name?)
                   (retmsg$ "INTERNAL ERROR. ~
                             The split member ~x0 has no right name."
                            member-name))
                 ((erp remaining-designors split-point-type)
                  (sts-designors-after-arrays rest member-type))
                 (left-first
                   (c$::make-designor-dot :name member-name))
                 (right-first
                   (c$::make-designor-dot :name right-name?))
                 ((unless (consp remaining-designors))
                  (retok :inplace
                         (cons left-first rest)
                         (cons right-first rest)
                         split-point-type))
                 ((unless (and
                            (c$::type-case split-point-type :struct)
                            (equal (c$::type-struct->uid split-point-type)
                                   target-uid)))
                  (retmsg$ "INTERNAL ERROR. ~
                            Designators were scanned within a nonsplittable ~
                            type."))
                 (next (designor-fix (car remaining-designors)))
                 ((unless (designor-case next :dot))
                  (retmsg$ "A member designator was expected within ~
                            the split struct type."))
                 (sub-name (c$::designor-dot->name next))
                 (rightp (and (tset::in sub-name
                                        (sts-split-state->right-set st))
                              t)))
              (retok :route
                     (cons (if rightp right-first left-first) rest)
                     nil
                     nil)))
           ;; Not splittable: descend into the member.
           ((erp action left-designors right-designors type?)
            (sts-init-designors-split-point rest member-type st)))
        (cond ((eq action :inplace)
               (retok :inplace
                      (cons designor left-designors)
                      (cons designor right-designors)
                      type?))
              ((eq action :route)
               (retok :route (cons designor left-designors) nil nil))
              (t (retok :recurse nil nil type?))))
      :sub
      (b* (((unless (c$::type-case target-type :array))
            (retok :recurse nil nil nil))
           (elem-type (c$::type-array->of target-type))
           ((erp action left-designors right-designors type?)
            (sts-init-designors-split-point rest elem-type st)))
        (cond ((eq action :inplace)
               (retok :inplace
                      (cons designor left-designors)
                      (cons designor right-designors)
                      type?))
              ((eq action :route)
               (retok :route (cons designor left-designors) nil nil))
              (t (retok :recurse nil nil type?))))))
  :measure (designor-list-count designors)
  :verify-guards :after-returns)

(define desiniter-sts-rightp
  ((target-type c$::typep)
   (desiniter desiniterp)
   (eff-designors designor-listp)
   (st sts-split-statep))
  :guard (desiniter-annop desiniter)
  :returns (mv (er? maybe-msgp)
               (rightp booleanp))
  :short "Determine whether a designated initializer
          is routed to the right structure type."
  :long
  (xdoc::topstring-p
   "After following any leading array designators,
    the first remaining effective designator determines the designated member.
    The effective designators are the syntactic designators when present,
    and otherwise the designators recorded by the validator,
    rebased relative to the object being initialized
    (see @(tsee desiniter-sts-split)).
    The initializer is routed right
    when the member is in the right member set.")
  (b* (((reterr) nil)
       (target-type (c$::type-fix target-type))
       (eff-designors (designor-list-fix eff-designors))
       ((mv scan-er remaining-designors target-type)
        (sts-designors-after-arrays eff-designors target-type))
       ((when scan-er)
        (retmsg$ "~@0~%~@1"
                 scan-er
                 (context-msg-desiniter desiniter
                                        (sts-split-state->dialect st))))
       ((unless (and (c$::type-case target-type :struct)
                     (consp remaining-designors)))
        (retmsg$ "Could not determine the member designated by an ~
                  initializer of a split structure type.~%~@0"
                 (context-msg-desiniter desiniter
                                        (sts-split-state->dialect st))))
       (designor (designor-fix (car remaining-designors)))
       ((unless (designor-case designor :dot))
        (retmsg$ "Could not determine the member designated by an ~
                  initializer of a split structure type.~%~@0"
                 (context-msg-desiniter
                   desiniter
                   (sts-split-state->dialect st))))
       (name (c$::designor-dot->name designor)))
    (retok (and (tset::in name (sts-split-state->right-set st)) t))))

(define struct-declor-sts-rightp
  ((struct-declor struct-declorp)
   (st sts-split-statep))
  :returns (rightp booleanp)
  :short "Determine whether a struct declarator
          is routed to the right structure type."
  :long
  (xdoc::topstring-p
   "The struct declarator is routed right
    when the member it declares is in the right member set.
    Unnamed members (e.g. anonymous bit-fields)
    cannot be listed in the right member set,
    so they always stay in the left struct type.")
  (b* (((struct-declor struct-declor) struct-declor)
       ((unless struct-declor.declor?)
        nil)
       (name (declor->ident struct-declor.declor?)))
    (and (tset::in name (sts-split-state->right-set st)) t)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define struct-declor-list-collect-names
  ((struct-declors struct-declor-listp)
   (acc ident-setp))
  :returns (names ident-setp)
  :short "Collect the names declared by a struct declarator list,
          into an accumulator."
  (b* ((acc (ident-set-fix acc))
       ((when (endp struct-declors)) acc)
       ((struct-declor sd) (car struct-declors))
       (acc (if sd.declor?
                (tset::insert (declor->ident sd.declor?) acc)
              acc)))
    (struct-declor-list-collect-names (cdr struct-declors) acc))
  :measure (struct-declor-list-count struct-declors)
  :verify-guards :after-returns)

(define struct-declon-list-collect-member-names
  ((struct-declons struct-declon-listp)
   (acc ident-setp))
  :returns (names ident-setp)
  :short "Collect the names of the members declared by a struct declaration list,
          into an accumulator."
  (b* ((acc (ident-set-fix acc))
       ((when (endp struct-declons)) acc)
       (declon (car struct-declons))
       (acc (struct-declon-case
              declon
              :member (struct-declor-list-collect-names
                        (c$::struct-declon-member->declors declon)
                        acc)
              :otherwise acc)))
    (struct-declon-list-collect-member-names (cdr struct-declons) acc))
  :measure (struct-declon-list-count struct-declons)
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define type-struni-member-list-collect-names
  ((members c$::type-struni-member-listp)
   (acc ident-setp))
  :returns (names ident-setp)
  :short "Collect the names of struct/union members,
          including those promoted from anonymous members,
          into an accumulator."
  :long
  (xdoc::topstring-p
   "The members of an anonymous struct or union member
    are members of the containing struct or union type [C17:6.7.2.1/13],
    so we recurse into them,
    mirroring @(tsee c$::type-struni-member-list-lookup).
    This is used to obtain the full member namespace of a struct type,
    so that a fresh right member name does not collide with a member
    promoted from an anonymous member (see @(tsee sts-host-member-names)).")
  (b* ((acc (ident-set-fix acc))
       ((when (endp members)) acc)
       ((c$::type-struni-member member) (first members))
       (acc (if member.name?
                (tset::insert (ident-fix member.name?) acc)
              (type-case
                member.type
                :struct (c$::type-struni-tag/members-case
                          member.type.tag/members
                          :tagged acc
                          :untagged (type-struni-member-list-collect-names
                                      member.type.tag/members.members acc))
                :union (c$::type-struni-tag/members-case
                         member.type.tag/members
                         :tagged acc
                         :untagged (type-struni-member-list-collect-names
                                     member.type.tag/members.members acc))
                :otherwise acc))))
    (type-struni-member-list-collect-names (rest members) acc))
  :measure (c$::type-struni-member-list-count members)
  :ruler-extenders :all
  :verify-guards :after-returns)

(define sts-host-member-names
  ((host-uid c$::uidp)
   (st sts-split-statep))
  :returns (names ident-setp)
  :short "The full member namespace of a struct type,
          from the type completions."
  :long
  (xdoc::topstring-p
   "This is the set of all member names of the struct type with the given
    @(see UID), including those promoted from anonymous members,
    used as the blacklist for fresh right member names
    (see @(tsee struni-spec-sts-split)).
    It returns @('nil') (the empty set) when the struct type is not in the
    completions, e.g. an untagged struct type,
    whose members are instead collected syntactically.")
  (b* ((completions (sts-split-state->completions st))
       ((mv foundp members)
        (tmap::lookup? (c$::uid-fix host-uid) completions))
       ((unless foundp) nil))
    (type-struni-member-list-collect-names
      (c$::type-struni-member-list-fix members)
      nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines declor/dirdeclor-explicitly-sized-arrayp-aux
  :short "Check whether the type built by a declarator is, so far,
          an explicitly sized array type."

  (define declor-explicitly-sized-arrayp-aux
    ((declor declorp)
     (arrayp booleanp))
    :returns (yes/no booleanp)
    :parents (declor/dirdeclor-explicitly-sized-arrayp-aux)
    (b* (((declor declor) declor)
         (arrayp (acl2::bool-fix arrayp))
         ;; Pointer derivation makes the current outermost type a pointer.
         (arrayp (and (endp declor.pointers) arrayp)))
      (dirdeclor-explicitly-sized-arrayp-aux declor.direct arrayp))
    :measure (declor-count declor))

  (define dirdeclor-explicitly-sized-arrayp-aux
    ((dirdeclor dirdeclorp)
     (arrayp booleanp))
    :returns (yes/no booleanp)
    :parents (declor/dirdeclor-explicitly-sized-arrayp-aux)
    (b* ((arrayp (acl2::bool-fix arrayp)))
      (dirdeclor-case
        dirdeclor
        :ident arrayp
        :paren
        (declor-explicitly-sized-arrayp-aux dirdeclor.inner arrayp)
        :array
        (dirdeclor-explicitly-sized-arrayp-aux
          dirdeclor.declor
          (and dirdeclor.size? t))
        :array-static1
        (dirdeclor-explicitly-sized-arrayp-aux dirdeclor.declor t)
        :array-static2
        (dirdeclor-explicitly-sized-arrayp-aux dirdeclor.declor t)
        :array-star
        (dirdeclor-explicitly-sized-arrayp-aux dirdeclor.declor nil)
        :function-params
        (dirdeclor-explicitly-sized-arrayp-aux dirdeclor.declor nil)
        :function-names
        (dirdeclor-explicitly-sized-arrayp-aux dirdeclor.declor nil)))
    :measure (dirdeclor-count dirdeclor))

  :verify-guards :after-returns)

(define declor-explicitly-sized-arrayp
  ((declor declorp))
  :returns (yes/no booleanp)
  :short "Check whether a declarator explicitly declares an array
          with a specified outermost size."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows the nesting of the declarator while tracking its outermost
     derived type.  It does not look through a typedef name that supplies the
     base type.")
   (xdoc::p
    "This is a temporary syntactic workaround for the fact that the type
     annotations currently distinguish array types from other types,
     but do not retain enough information to distinguish complete from
     incomplete array types.  In particular, this function neither identifies
     the last member of a struct nor recognizes a flexible array member
     semantically."))
  (declor-explicitly-sized-arrayp-aux declor nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-desiniter-effective-designors
  ((desiniter desiniterp))
  :guard (desiniter-annop desiniter)
  :returns (designors designor-listp)
  :short "The syntactic or validator-inferred designators of an initializer."
  (b* (((desiniter desiniter) desiniter)
       ((c$::desiniter-vinfo info) desiniter.info))
    (if (consp desiniter.designors)
        desiniter.designors
      info.designors)))

(define sts-array-desiniter-index
  ((desiniter desiniterp)
   (dialect c::dialectp))
  :guard (desiniter-annop desiniter)
  :returns (mv (er? maybe-msgp)
               (index natp)
               (index-expr const-exprp))
  :short "The largest outer array index selected by an initializer."
  :long
  (xdoc::topstring-p
   "The first effective designator must be an array designator with a known
    nonnegative value.  For a GCC range designator, the upper endpoint is
    returned.")
  (b* (((reterr) 0 (c$::irr-const-expr))
       (designors (sts-desiniter-effective-designors desiniter))
       ((unless (consp designors))
        (retmsg$ "Could not determine the array element designated by an ~
                  initializer of a split array type.~%~@0"
                 (context-msg-desiniter desiniter dialect)))
       (designor (designor-fix (car designors)))
       ((unless (designor-case designor :sub))
        (retmsg$ "Could not determine the array element designated by an ~
                  initializer of a split array type.~%~@0"
                 (context-msg-desiniter desiniter dialect)))
       ((c$::designor-sub designor) designor)
       (index-expr
         (c$::const-expr-option-case
           designor.range?
           :some designor.range?.val
           :none designor.index))
       ((unless (c$::const-expr-vinfop
                  (c$::const-expr->info index-expr)))
        (retmsg$ "INTERNAL ERROR. ~
                  An array initializer designator has no constant-expression ~
                  annotation.~%~@0"
                 (context-msg-desiniter desiniter dialect)))
       (index?
         (c$::value-to-integer
           (c$::const-expr-vinfo->value
             (c$::const-expr->info index-expr))))
       ((unless (natp index?))
        (retmsg$ "Could not determine the nonnegative array index designated ~
                  by an initializer of a split array type.~%~@0"
                 (context-msg-desiniter desiniter dialect))))
    (retok index? index-expr)))

(define sts-array-initer-max-index
  ((desiniters desiniter-listp)
   (dialect c::dialectp))
  :guard (desiniter-list-annop desiniters)
  :returns (mv (er? maybe-msgp)
               (index? acl2::maybe-natp)
               (index-expr? c$::const-expr-optionp))
  :short "The largest outer array index selected by an initializer list."
  (b* (((reterr) nil nil)
       ((when (endp desiniters))
        (retok nil nil))
       ((erp index index-expr)
        (sts-array-desiniter-index (car desiniters) dialect))
       ((erp rest-index? rest-index-expr?)
        (sts-array-initer-max-index (cdr desiniters) dialect)))
    (if (and rest-index? (< (nfix index) (nfix rest-index?)))
        (retok rest-index? rest-index-expr?)
      (retok index index-expr)))
  :measure (desiniter-list-count desiniters))

(define sts-zero-desiniter
  ()
  :returns (desiniter desiniterp)
  :short "An undesignated zero initializer."
  (c$::make-desiniter
    :designors nil
    :initer
    (c$::make-initer-single
      :expr
      (c$::make-expr-const
        :const
        (c$::const-int
          (c$::make-iconst
            :core (c$::make-dec/oct/hex-const-oct
                    :leading-zeros 1
                    :value 0)))))))

(define sts-array-extent-desiniter
  ((index const-exprp))
  :returns (desiniter desiniterp)
  :short "A zero initializer at an array index, used to preserve array extent."
  (c$::make-desiniter
    :designors (list (c$::make-designor-sub :index index :range? nil))
    :initer (c$::make-initer-list
              :elems (list (sts-zero-desiniter))
              :final-comma nil)))

(define sts-normalize-split-initer-lists
  ((left desiniter-listp)
   (right desiniter-listp)
   (max-index-expr? c$::const-expr-optionp)
   (left-has-max booleanp)
   (right-has-max booleanp))
  :returns (mv (left$ desiniter-listp)
               (right$ desiniter-listp))
  :short "Make two initializer partitions nonempty when necessary,
          while preserving an inferred array extent."
  :long
  (xdoc::topstring
   (xdoc::p
    "For an array initializer, @('max-index-expr?') is the largest outer
     array index selected by the original initializer.  A partition with no
     initializer at that index receives a zero initializer there, so arrays
     of unknown size are completed to the same size.")
   (xdoc::p
    "Otherwise, when exactly one partition is empty, it receives an
     undesignated zero initializer.  This avoids generating an empty
     initializer list and preserves the implicit zero-initialization of
     members omitted by the original initializer."))
  (b* ((left (desiniter-list-fix left))
       (right (desiniter-list-fix right))
       (left-has-max (acl2::bool-fix left-has-max))
       (right-has-max (acl2::bool-fix right-has-max)))
    (c$::const-expr-option-case
      max-index-expr?
      :some
      (b* ((witness (sts-array-extent-desiniter max-index-expr?.val)))
        (mv (if left-has-max left (cons witness left))
            (if right-has-max right (cons witness right))))
      :none
      (cond ((and (endp left) (consp right))
             (mv (list (sts-zero-desiniter)) right))
            ((and (consp left) (endp right))
             (mv left (list (sts-zero-desiniter))))
            (t (mv left right))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-split-member-declors
  ((struct-declors struct-declor-listp)
   (enclosing-uid c$::uidp)
   (freshenp booleanp)
   (member-names ident-setp)
   (st sts-split-statep))
  :guard (struct-declor-list-annop struct-declors)
  :returns (mv (er? maybe-msgp)
               (left-declors struct-declor-listp)
               (right-declors struct-declor-listp)
               (member-names$ ident-setp)
               (st$ sts-split-statep))
  :short "Split the declarators of a struct member
          whose type is the split struct type."
  :long
  (xdoc::topstring-p
   "Each declarator stays on the left with its original name,
    and is duplicated on the right.
    When @('freshenp') is @('t'), the right declarator is given a fresh name
    (chosen to avoid the struct type's member names
    and the right names assigned so far, in @('member-names')).
    When @('freshenp') is @('nil'), the name is preserved;
    this is used for a self-referential member of the split struct type,
    because the two declarations are placed in different struct types.
    The mapping from each original member name to its right name
    is recorded in the @('member-map') of the state,
    keyed by the unique identifier of the enclosing struct type.
    Ideally, the applicability check for a flexible array member would inspect
    the type of the last member of the struct and determine whether that type
    is incomplete.  Until the type annotations retain array completeness,
    this function instead uses @(tsee declor-explicitly-sized-arrayp) as a
    conservative syntactic check on every array member of splittable type.
    Thus this function does not itself track whether a member is last.")
  (b* ((member-names (ident-set-fix member-names))
       (st (sts-split-state-fix st))
       ((reterr) nil nil member-names st)
       ((when (endp struct-declors))
        (retok nil nil member-names st))
       ((struct-declor sd) (car struct-declors))
       ((unless sd.declor?)
        (retmsg$ "INTERNAL ERROR. ~
                  An unnamed member has the split struct type."))
       ((when sd.expr?)
        (retmsg$ "A bit-field may not have the split struct type."))
       ((c$::type-vinfo info) sd.info)
       ;; In valid standard C, an incomplete array member can only be the last
       ;; member of its struct.  The ideal check would inspect that last
       ;; member's semantic type.  Array completeness is currently absent
       ;; from the type annotation, so use the declarator syntax as a
       ;; temporary, conservative proxy instead.
       ((when (and (c$::type-case info.type :array)
                   (not (declor-explicitly-sized-arrayp sd.declor?))))
        (retmsg$ "An array member of splittable type must have an explicit ~
                  size in its member declarator; flexible array members are ~
                  not supported.~%~@0"
                 (context-msg-struct-declor
                   sd
                   (sts-split-state->dialect st))))
       (name (declor->ident sd.declor?))
       (right-name (if freshenp
                       (fresh-ident name member-names)
                     name))
       (member-names (tset::insert right-name member-names))
       (st (change-sts-split-state
             st
             :member-map (member-map-add enclosing-uid
                                         name
                                         right-name
                                         (sts-split-state->member-map st))))
       (left-declor (struct-declor-fix (car struct-declors)))
       (right-declor
         (if freshenp
             (c$::change-struct-declor
               left-declor
               :declor? (c$::declor-rename sd.declor? right-name))
           left-declor))
       ((erp left-rest right-rest member-names st)
        (sts-split-member-declors (cdr struct-declors)
                                  enclosing-uid
                                  freshenp
                                  member-names
                                  st)))
    (retok (cons left-declor left-rest)
           (cons right-declor right-rest)
           member-names
           st))
  :measure (struct-declor-list-count struct-declors)
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-member-host-override
  ((declors c$::struct-declor-listp)
   (enclosing-uid? c$::uid-optionp))
  :returns (host? c$::uid-optionp)
  :short "The host struct type under which to register the split members
          of a struct declaration, when it is an anonymous member."
  :long
  (xdoc::topstring-p
   "A struct declaration with no declarators is an anonymous struct or union
    member, whose members are promoted into the enclosing struct type;
    its split members are registered under the enclosing struct type
    (see @(tsee type-spec-sts-split)).
    Otherwise this is @('nil') and the struct's own unique identifier is used.")
  (if (endp declors)
      (c$::uid-option-fix enclosing-uid?)
    nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define attrib-sts-split
  ((attrib c$::attribp)
   (st sts-split-statep))
  :guard (c$::attrib-annop attrib)
  :returns (mv (er? maybe-msgp)
               (attrib$ c$::attribp)
               (st$ sts-split-statep))
  :parents (sts-split)
  :short "Transform a GCC attribute."
  :long
  (xdoc::topstring
   "Attribute parameters are not validated,
    so we cannot transform them as we do other items in the clique
    (and it is not clear that we should).
    For now, we leave them as is and log the decision as a warning.")
  (b* ((st (sts-split-state-fix st))
       ((reterr) (c$::attrib-fix attrib) st))
    (c$::attrib-case
      attrib
      :name-only (retok (c$::attrib-fix attrib) st)
      :name-params
      (b* ((st (sts-split-state-add-warning
                 (msg$ "Not transforming attribute parameter.~%~@0"
                       (context-msg-attrib attrib
                                           (sts-split-state->dialect st)))
                 st)))
        (retok (c$::attrib-fix attrib) st)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-right-forward-declon
  ((tag identp))
  :returns (declon declonp)
  :short "Declaration of the tag of the right struct type."
  :long
  (xdoc::topstring-p
   "This is the declaration @('struct <tag>;'),
    which declares the tag without completing the type.
    It is emitted just before the declaration
    that defines the right struct type,
    when that definition is preceded by a mention of the tag
    (see @(tsee struni-spec-sts-split)).")
  (c$::make-declon-declon
    :extension nil
    :specs (list (c$::make-decl-spec-typespec
                   :spec (c$::make-type-spec-struct
                           :spec (c$::make-struni-spec :attribs nil
                                                       :name? tag
                                                       :members nil))))
    :declors nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-callee-param-types ((type typep))
  :returns (params type-listp)
  :short "Known parameter types of a called function,
          given the type of the function expression."
  :long
  (xdoc::topstring-p
   "The type may be a function type or a pointer to one.
    If the parameter types are not known,
    either because the type is not known to be of that form
    or because the function has no prototype,
    we return the empty list.
    An ellipsis is not represented in the result.")
  (b* ((type (c$::type-fpconvert type))
       ((unless (type-case type :pointer)) nil)
       (to-type (c$::type-pointer->to type))
       ((unless (type-case to-type :function)) nil)
       (params (c$::type-function->params to-type)))
    (c$::type-params-case
      params
      :prototype params.params
      :old-style params.params
      :unspecified nil)))

(define sts-args-match-params-p
  ((splitps boolean-listp)
   (params type-listp)
   (struct-uid c$::uidp))
  :returns (yes/no booleanp)
  :short "Check that the arguments of a function call are split
          exactly when their parameters are."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('splitps') input says, for each argument, whether it is split.
     The @('params') input consists of the known parameter types
     (see @(tsee sts-callee-param-types)).")
   (xdoc::p
    "Arguments are converted to the types of their parameters,
     so an argument may be split when its parameter is not
     (e.g. a pointer to the split struct type
     passed to a @('void *') parameter)
     or vice versa (e.g. a null pointer constant).
     Either way, the transformed call would pass
     the wrong number of arguments,
     which goes unnoticed if the function is variadic
     or has no prototype.")
   (xdoc::p
    "An argument without a known parameter type must not be split."))
  (b* (((when (endp splitps)) t)
       (param-splitp (and (consp params)
                          (eq (sts-splittablep (first params) struct-uid) t))))
    (and (eq (and (first splitps) t) param-splitp)
         (sts-args-match-params-p (rest splitps) (rest params) struct-uid))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines sts-split
  :short "The core splitting phase of STS."

  (define expr-sts-split
    ((expr exprp)
     (st sts-split-statep))
    :guard (expr-annop expr)
    :returns (mv (er? maybe-msgp)
                 (left-expr exprp)
                 (right-expr? expr-optionp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "An expression splits iff it has splittable type.")
     (xdoc::p
      "If the expression is split,
       any effects of the two expressions are <emph>disjoint</emph>
       (and may therefore be reordered).
       If the expression is not split,
       the transformed expression is returned as the @('left-expr').")
     (xdoc::p
      "Splitting an lvalue may produce non-lvalues.
       In particular, the @(':member') and @(':memberp') cases
       may introduce a comma to accommodate effects.
       Therefore, in places where we need an lvalue,
       we explicitly check that the split expressions are still lvalues.
       In C17, lvalues are required as operands
       to certain unary and binary operators,
       which we check accordingly.")
     (xdoc::p
      "Note that these lvalue checks are not yet sufficient,
       because @(tsee c$::expr-syntactic-lvalue-p)
       overapproximates lvalues.
       For instance, a generic selection is considered an lvalue
       when any of its possible result expressions is an lvalue.
       The transformation might rewrite the selected result expression
       such that it is no longer an lvalue
       (e.g. by introducing a comma in a @(':member') case),
       while the overapproximation still judges
       the generic selection to be an lvalue
       due to another result expression.
       In such a case, the transformation would produce invalid code
       without reporting an error.
       Similarly, we do not check that the operand
       of the unary address operator is still well-formed
       (it must be a function designator,
       a dereference or array subscript expression,
       or an lvalue)."))
    (b* ((st (sts-split-state-fix st))
         ((reterr) (expr-fix expr) nil st))
      (expr-case
        expr
        :ident
        (b* (((sts-split-state st) st)
             ((var-vinfo info) expr.info)
             (right-ident? (omap::assoc info.uid st.ident-map)))
          (retok (expr-fix expr)
                 (if right-ident?
                     (make-expr-ident :ident (cdr right-ident?))
                   nil)
                 st))
        :const
        (retok (expr-fix expr) nil st)
        :string
        (retok (expr-fix expr) nil st)
        :paren
        (b* (((erp left right? st)
              (expr-sts-split expr.inner st)))
          (retok (c$::make-expr-paren :inner left)
                 (if right?
                     (c$::make-expr-paren :inner right?)
                   nil)
                 st))
        :gensel
        (b* (((erp left-expr right-expr? st)
              (expr-sts-split expr.control st))
             ((when right-expr?)
              (retmsg$ "Splits are not supported in generic selections.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st))))
             ((erp assocs st)
              (genassoc-list-sts-split expr.assocs st)))
          (retok (make-expr-gensel :control left-expr
                                   :assocs assocs)
                 nil
                 st))
        :arrsub
        (b* (((erp left-arg1 right-arg1? st)
              (expr-sts-split expr.arg1 st))
             ((erp left-arg2 right-arg2? st)
              (expr-sts-split expr.arg2 st))
             ((when (and right-arg1? right-arg2?))
              (retmsg$ "Splits are not supported in both subexpressions ~
                        of an array subscript expression.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st))))
             ((when (and right-arg1?
                         (not (expr-purep left-arg2))))
              (retmsg$ "Cannot split an array subscript expression ~
                        whose index expression has side effects.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st))))
             ((when (and right-arg2?
                         (not (expr-purep left-arg1))))
              (retmsg$ "Cannot split an array subscript expression ~
                        whose index expression has side effects.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)))))
          (retok (make-expr-arrsub :arg1 left-arg1
                                   :arg2 left-arg2)
                 (cond (right-arg1?
                        (make-expr-arrsub :arg1 right-arg1?
                                          :arg2 left-arg2))
                       (right-arg2?
                       (make-expr-arrsub :arg1 left-arg1
                                          :arg2 right-arg2?))
                       (t nil))
                 st))
        :funcall
        (b* (((erp left-fun right-fun? st)
              (expr-sts-split expr.fun st))
             ((when right-fun?)
              (retmsg$ "Splits are not supported in the first subexpression ~
                        of a function call.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st))))
             ((erp args splitps st)
              (expr-list-sts-split expr.args st))
             ((unless (sts-args-match-params-p
                        splitps
                        (sts-callee-param-types (sts-expr-type expr.fun))
                        (sts-split-state->target-struct-uid st)))
              (retmsg$ "The split arguments of a function call ~
                        do not match the split parameters ~
                        of the called function.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (make-expr-funcall :fun left-fun
                                    :args args)
                 nil
                 st))
        :member
        (b* (((erp left-arg right-arg? st)
              (expr-sts-split expr.arg st))
             (result-splitp
               (sts-splittablep
                 (sts-expr-type expr)
                 (sts-split-state->target-struct-uid st)))
             ((when right-arg?)
              ;; The argument is a split struct object/expression;
              ;; a self-referential member is present in both sides and
              ;; itself splits, while an ordinary member is selected from
              ;; the appropriate side.
              (b* (((when result-splitp)
                    (retok (make-expr-member :arg left-arg :name expr.name)
                           (make-expr-member :arg right-arg? :name expr.name)
                           st))
                   (rightp (tset::in expr.name (sts-split-state->right-set st)))
                   (expr (if rightp
                           (b* ((member-expr (make-expr-member :arg right-arg?
                                                               :name expr.name)))
                             (if (expr-purep left-arg)
                                 member-expr
                               (make-expr-comma :first left-arg
                                                :next member-expr)))
                           (b* ((member-expr (make-expr-member :arg left-arg
                                                               :name expr.name)))
                             (if (expr-purep right-arg?)
                                 member-expr
                               (make-expr-comma :first right-arg?
                                                :next member-expr))))))
                (retok expr nil st)))
             ((when result-splitp)
              ;; The argument is not split, but this member access has
              ;; splittable type: it is a member of splittable type of a
              ;; (non-split) struct type, split in place.
              (b* ((right-name? (sts-split-member-right-name
                                  (sts-expr-type expr.arg) nil expr.name st))
                   ((unless right-name?)
                    (retmsg$ "INTERNAL ERROR. ~
                              The split member ~x0 has no right name.~%~@1"
                             expr.name
                             (context-msg-expr expr
                                               (sts-split-state->dialect st))))
                   ((unless (expr-purep left-arg))
                    (retmsg$ "Cannot split a member access ~
                              whose target expression has side effects.~%~@0"
                             (context-msg-expr expr
                                               (sts-split-state->dialect st)))))
                (retok (make-expr-member :arg left-arg :name expr.name)
                       (make-expr-member :arg left-arg :name right-name?)
                       st))))
          (retok (make-expr-member :arg left-arg :name expr.name) nil st))
        :memberp
        (b* (((erp left-arg right-arg? st)
              (expr-sts-split expr.arg st))
             (result-splitp
               (sts-splittablep
                 (sts-expr-type expr)
                 (sts-split-state->target-struct-uid st)))
             ((when right-arg?)
              (b* (((when result-splitp)
                    (retok (make-expr-memberp :arg left-arg :name expr.name)
                           (make-expr-memberp :arg right-arg? :name expr.name)
                           st))
                   (rightp (tset::in expr.name (sts-split-state->right-set st)))
                   (expr (if rightp
                             (b* ((memberp-expr
                                    (make-expr-memberp :arg right-arg?
                                                       :name expr.name)))
                               (if (expr-purep left-arg)
                                   memberp-expr
                                 (make-expr-comma :first left-arg
                                                  :next memberp-expr)))
                           (b* ((memberp-expr (make-expr-memberp :arg left-arg
                                                                 :name expr.name)))
                             (if (expr-purep right-arg?)
                                 memberp-expr
                               (make-expr-comma :first right-arg?
                                                :next memberp-expr))))))
                (retok expr nil st)))
             ((when result-splitp)
              (b* ((right-name? (sts-split-member-right-name
                                  (sts-expr-type expr.arg) t expr.name st))
                   ((unless right-name?)
                    (retmsg$ "INTERNAL ERROR. ~
                              The split member ~x0 has no right name.~%~@1"
                             expr.name
                             (context-msg-expr expr
                                               (sts-split-state->dialect st))))
                   ((unless (expr-purep left-arg))
                    (retmsg$ "Cannot split a member access ~
                              whose target expression has side effects.~%~@0"
                             (context-msg-expr expr
                                               (sts-split-state->dialect st)))))
                (retok (make-expr-memberp :arg left-arg :name expr.name)
                       (make-expr-memberp :arg left-arg :name right-name?)
                       st))))
          (retok (make-expr-memberp :arg left-arg :name expr.name) nil st))
        :complit
        (b* (((erp splitp left-tyname right-tyname st)
              (tyname-sts-split expr.type st))
             (complit-type
               (c$::type-vinfo->type (c$::tyname->info expr.type)))
             ((erp max-index? max-index-expr?)
              (if (and splitp (c$::type-case complit-type :array))
                  (sts-array-initer-max-index
                    expr.elems
                    (sts-split-state->dialect st))
                (retok nil nil)))
             ((erp left-elems right-elems left-has-max right-has-max st)
              (desiniter-list-sts-split
                splitp complit-type max-index? expr.elems st))
             ((mv left-elems right-elems)
              (sts-normalize-split-initer-lists
                left-elems right-elems max-index-expr?
                left-has-max right-has-max)))
          (retok (make-expr-complit :type left-tyname
                                    :elems left-elems
                                    :final-comma expr.final-comma)
                 (if splitp
                     (make-expr-complit :type right-tyname
                                        :elems right-elems
                                        :final-comma expr.final-comma)
                   nil)
                 st))
        :unary
        (b* (((erp left-arg right-arg? st)
              (expr-sts-split expr.arg st))
             (left-expr (make-expr-unary :op expr.op
                                         :arg left-arg))
             ((when (and (c$::unop-requires-lvalue-p expr.op)
                         (not (c$::expr-syntactic-lvalue-p left-arg))))
              (retmsg$ "Split expression is no longer an lvalue.~%~@0~%~@1"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)
                                         :prefix "Original")
                       (context-msg-expr left-expr
                                         (sts-split-state->dialect st)
                                         :prefix "Split")))
             ((unless right-arg?)
              (retok left-expr nil st))
             ((unless (unop-case expr.op '(:address :indir)))
              (retmsg$ "Split is not supported for this unary operator.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st))))
             (right-expr (make-expr-unary :op expr.op
                                          :arg right-arg?))
             ((when (and (c$::unop-requires-lvalue-p expr.op)
                         (not (c$::expr-syntactic-lvalue-p right-arg?))))
              (retmsg$ "Split expression is no longer an lvalue.~%~@0~%~@1"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)
                                         :prefix "Original")
                       (context-msg-expr right-expr
                                         (sts-split-state->dialect st)
                                         :prefix "Split"))))
          (retok left-expr right-expr st))
        :label-addr
        (retok (expr-fix expr) nil st)
        :sizeof
        (b* (((erp splitp left-type ?right-type st)
              (tyname-sts-split expr.type st))
             ((when splitp)
              (retmsg$ "Splits are not supported in the type name ~
                        of a sizeof expression.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (c$::make-expr-sizeof :type left-type)
                 nil
                 st))
        :alignof
        (b* (((erp splitp left-type ?right-type st)
              (tyname-sts-split expr.type st))
             ((when splitp)
              (retmsg$ "Splits are not supported in the type name ~
                        of an alignof expression.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (make-expr-alignof :type left-type
                                    :uscores expr.uscores)
                 nil
                 st))
        :cast
        (b* (((erp splitp left-type right-type st)
              (tyname-sts-split expr.type st))
             ((erp left-arg right-arg? st)
              (expr-sts-split expr.arg st))
             ((when (xor splitp right-arg?))
              (retmsg$ "INTERNAL ERROR. ~
                        One of (but not both) ~
                        the type name and subexpression ~
                        of a cast was split.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)))))
          (retok (make-expr-cast :type left-type
                                 :arg left-arg)
                 (if splitp
                     (make-expr-cast :type right-type
                                     :arg right-arg?)
                   nil)
                 st))
        :binary
        (b* (((erp left-arg1 right-arg1? st)
              (expr-sts-split expr.arg1 st))
             ((erp left-arg2 right-arg2? st)
              (expr-sts-split expr.arg2 st))
             (left-expr (make-expr-binary :op expr.op
                                          :arg1 left-arg1
                                          :arg2 left-arg2))
             ((when (and (c$::binop-arg1-requires-lvalue-p expr.op)
                         (not (c$::expr-syntactic-lvalue-p left-arg1))))
              (retmsg$ "Split expression is no longer an lvalue.~%~@0~%~@1"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)
                                         :prefix "Original")
                       (context-msg-expr left-expr
                                         (sts-split-state->dialect st)
                                         :prefix "Split")))
             ((unless (or right-arg1? right-arg2?))
              (retok left-expr nil st))
             ((unless (binop-case expr.op :asg))
              (retmsg$ "Split is not supported for this binary operator.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st))))
             ((unless (and right-arg1? right-arg2?))
              (retmsg$ "INTERNAL ERROR. ~
                        One of (but not both) ~
                        the two subexpressions ~
                        of a simple assignment was split.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st))))
             (right-expr (make-expr-binary :op expr.op
                                           :arg1 right-arg1?
                                           :arg2 right-arg2?))
             ((unless (c$::expr-syntactic-lvalue-p right-arg1?))
              (retmsg$ "Split expression is no longer an lvalue.~%~@0~%~@1"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)
                                         :prefix "Original")
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)
                                         :prefix "Split"))))
          (retok left-expr right-expr st))
        :cond
        (b* (((erp left-test right-test? st)
              (expr-sts-split expr.test st))
             ((when right-test?)
              (retmsg$ "Split is not supported in the test ~
                        of a ternary operator.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st))))
             ((erp left-then right-then? st)
              (expr-option-sts-split expr.then st))
             ((erp left-else right-else? st)
              (expr-sts-split expr.else st))
             (left-expr (make-expr-cond :test left-test
                                        :then left-then
                                        :else left-else))
             ((unless (or right-then? right-else?))
              (retok left-expr nil st))
             ((unless right-else?)
              (retmsg$ "INTERNAL ERROR. ~
                        One of (but not both) ~
                        the two subexpressions ~
                        of a ternary expression was split.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st))))
             ((unless (expr-purep left-test))
              (retmsg$ "Cannot split ternary expression with impure test.~%~@0"
                       (context-msg-expr expr
                                         (sts-split-state->dialect st)))))
          (retok left-expr
                 (make-expr-cond :test left-test
                                 :then right-then?
                                 :else right-else?)
                 st))
        :comma
        (b* (((erp left-first right-first? st)
              (expr-sts-split expr.first st))
             ((erp left-next right-next? st)
              (expr-sts-split expr.next st))
             ((when right-next?)
              (retmsg$ "Split is not supported in the second operand ~
                        of a comma operator.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (if right-first?
                     (make-expr-comma
                       :first (make-expr-comma :first left-first
                                               :next right-first?)
                       :next left-next)
                   (make-expr-comma :first left-first
                                    :next left-next))
                 nil
                 st))
        :stmt
        (b* (((erp stmt st)
              (comp-stmt-sts-split expr.stmt st)))
          (retok (c$::make-expr-stmt :stmt stmt) nil st))
        :tycompat
        (b* (((erp splitp1 left-type1 ?right-type1 st)
              (tyname-sts-split expr.type1 st))
             ((erp splitp2 left-type2 ?right-type2 st)
              (tyname-sts-split expr.type2 st))
             ((when (or splitp1 splitp2))
              (retmsg$ "Split is not supported in either operands ~
                        of a __builtin_types_compatible_p call.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (make-expr-tycompat :type1 left-type1
                                     :type2 left-type2)
                 nil
                 st))
        :offsetof
        (b* (((erp splitp left-type ?right-type st)
              (tyname-sts-split expr.type st))
             ((when splitp)
              (retmsg$ "Split is not supported in the first operand ~
                        of a __builtin_offsetof call.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st))))
             ((erp member st)
              (member-designor-sts-split expr.member st)))
          (retok (make-expr-offsetof :type left-type
                                     :member member)
                 nil
                 st))
        :va-arg
        (b* (((erp left-list right-list? st)
              (expr-sts-split expr.list st))
             ((erp splitp left-type ?right-type st)
              (tyname-sts-split expr.type st))
             ((when (or right-list? splitp))
              (retmsg$ "Split is not supported in either operand ~
                        of a __builtin_va_arg call.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (make-expr-va-arg :list left-list
                                   :type left-type)
                 nil
                 st))
        :convertvector
        (b* (((erp left-vec right-vec? st)
              (expr-sts-split expr.vec st))
             ((erp splitp left-type ?right-type st)
              (tyname-sts-split expr.type st))
             ((when (or right-vec? splitp))
              (retmsg$ "Split is not supported in either operand ~
                        of a __builtin_convertvector call.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (make-expr-convertvector :vec left-vec
                                          :type left-type)
                 nil
                 st))
        :bit-cast
        (b* (((erp splitp left-type ?right-type st)
              (tyname-sts-split expr.type st))
             ((erp left-arg right-arg? st)
              (expr-sts-split expr.arg st))
             ((when (or splitp right-arg?))
              (retmsg$ "Split is not supported in either operand ~
                        of a __builtin_bit_cast call.~%~@0"
                       (context-msg-expr expr (sts-split-state->dialect st)))))
          (retok (make-expr-bit-cast :type left-type
                                     :arg left-arg)
                 nil
                 st))
        :extension
        (b* (((erp left-expr right-expr? st)
              (expr-sts-split expr.expr st)))
          (retok (c$::make-expr-extension :expr left-expr)
                 (if right-expr?
                     (c$::make-expr-extension :expr right-expr?)
                   nil)
                 st))
        :sizeof-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :alignof-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :cast/call-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :cast/mul-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :cast/add-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :cast/sub-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :cast/and-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :cast/logand-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")))
    :measure (expr-count expr))

  (define expr-list-sts-split
    ((exprs expr-listp)
     (st sts-split-statep))
    :guard (expr-list-annop exprs)
    :returns (mv (er? maybe-msgp)
                 (exprs$ expr-listp)
                 (splitps boolean-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an expression list."
    :long
    (xdoc::topstring-p
     "If an expression in the list is split,
      the two expressions are added to the new list.
      We also return a list of booleans
      saying which of the original expressions are split.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil st)
         ((when (endp exprs))
          (retok nil nil st))
         ((erp left-expr right-expr? st)
          (expr-sts-split (first exprs) st))
         ((erp exprs splitps st)
          (expr-list-sts-split (rest exprs) st)))
      (retok (cons left-expr
                   (if right-expr?
                       (cons right-expr? exprs)
                     exprs))
             (cons (and right-expr? t) splitps)
             st))
    :measure (expr-list-count exprs))

  (define expr-option-sts-split
    ((expr? expr-optionp)
     (st sts-split-statep))
    :guard (expr-option-annop expr?)
    :returns (mv (er? maybe-msgp)
                 (left-expr? expr-optionp)
                 (right-expr? expr-optionp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an optional expression."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil st)
         ((unless expr?)
          (retok nil nil st))
         ((erp left-expr right-expr? st)
          (expr-sts-split (expr-option-some->val expr?) st)))
      (retok left-expr right-expr? st))
    :measure (expr-option-count expr?))

  (define const-expr-sts-split
    ((const-expr const-exprp)
     (st sts-split-statep))
    :guard (const-expr-annop const-expr)
    :returns (mv (er? maybe-msgp)
                 (left-const-expr const-exprp)
                 (right-const-expr? const-expr-optionp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a constant expression."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::const-expr-fix const-expr) nil st)
         ((const-expr const-expr) const-expr)
         ((erp left-expr right-expr? st)
          (expr-sts-split const-expr.expr st)))
      (retok (make-const-expr :expr left-expr)
             (if right-expr?
                 (make-const-expr :expr right-expr?)
               nil)
             st))
    :measure (const-expr-count const-expr))

  (define const-expr-option-sts-split
    ((const-expr? const-expr-optionp)
     (st sts-split-statep))
    :guard (const-expr-option-annop const-expr?)
    :returns (mv (er? maybe-msgp)
                 (left-const-expr? const-expr-optionp)
                 (right-const-expr? const-expr-optionp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an optional constant expression."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil st)
         ((unless const-expr?)
          (retok nil nil st))
         ((erp left-const-expr right-const-expr? st)
          (const-expr-sts-split (c$::const-expr-option-some->val const-expr?)
                                st)))
      (retok left-const-expr right-const-expr? st))
    :measure (const-expr-option-count const-expr?))

  (define genassoc-sts-split
    ((genassoc genassocp)
     (st sts-split-statep))
    :guard (genassoc-annop genassoc)
    :returns (mv (er? maybe-msgp)
                 (genassoc$ genassocp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a generic association."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (genassoc-fix genassoc) st))
      (genassoc-case
        genassoc
        :type
        (b* (((erp splitp left-type ?right-type st)
              (tyname-sts-split genassoc.type st))
             ((erp left-expr right-expr? st)
              (expr-sts-split genassoc.expr st))
             ((when (or splitp right-expr?))
              (retmsg$ "Split is not supported in a generic association.~%~@0"
                       (context-msg-genassoc genassoc
                                             (sts-split-state->dialect st)))))
          (retok (make-genassoc-type :type left-type
                                     :expr left-expr)
                 st))
        :default
        (b* (((erp left-expr right-expr? st)
              (expr-sts-split genassoc.expr st))
             ((when right-expr?)
              (retmsg$ "Split is not supported in a generic association.~%~@0"
                       (context-msg-genassoc genassoc
                                             (sts-split-state->dialect st)))))
          (retok (c$::make-genassoc-default :expr left-expr)
                 st))))
    :measure (genassoc-count genassoc))

  (define genassoc-list-sts-split
    ((genassocs genassoc-listp)
     (st sts-split-statep))
    :guard (genassoc-list-annop genassocs)
    :returns (mv (er? maybe-msgp)
                 (genassocs$ genassoc-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a generic association list."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (genassoc-list-fix genassocs) st)
         ((when (endp genassocs))
          (retok nil st))
         ((erp genassoc st)
          (genassoc-sts-split (first genassocs) st))
         ((erp genassocs st)
          (genassoc-list-sts-split (rest genassocs) st)))
      (retok (cons genassoc genassocs)
             st))
    :measure (genassoc-list-count genassocs))

  (define member-designor-sts-split
    ((member-designor member-designorp)
     (st sts-split-statep))
    :guard (member-designor-annop member-designor)
    :returns (mv (er? maybe-msgp)
                 (member-designor$ member-designorp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a member designator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (member-designor-fix member-designor) st))
      (member-designor-case
        member-designor
        :ident (retok (member-designor-fix member-designor) st)
        :dot
        (b* (((erp member st)
              (member-designor-sts-split member-designor.member st)))
          (retok (make-member-designor-dot :member member
                                           :name member-designor.name)
                 st))
        :sub
        (b* (((erp member st)
              (member-designor-sts-split member-designor.member st))
             ((erp left-index right-index? st)
              (expr-sts-split member-designor.index st))
             ((when right-index?)
              (retmsg$ "Splits are not supported in member designators.~%~@0"
                       (context-msg-member-designor
                         member-designor
                         (sts-split-state->dialect st)))))
          (retok (make-member-designor-sub :member member
                                           :index left-index)
                 st))))
    :measure (member-designor-count member-designor))

  (define type-spec-sts-split
    ((type-spec type-specp)
     (host-override? c$::uid-optionp)
     (st sts-split-statep))
    :guard (type-spec-annop type-spec)
    :returns (mv (er? maybe-msgp)
                 (left-type-spec type-specp)
                 (right-type-spec? type-spec-optionp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a type specifier."
    :long
    (xdoc::topstring-p
     "When this type specifier is a struct definition
      that is an anonymous member of another struct type,
      @('host-override?') is the unique identifier of the struct type
      into which its members are promoted, and under which split members
      are registered; otherwise it is @('nil') and the struct's own
      unique identifier is used (see @(tsee struct-declon-sts-split)).")
    (b* ((st (sts-split-state-fix st))
         ((reterr) (type-spec-fix type-spec) nil nil st))
      (type-spec-case
        type-spec
        :void
        (retok (type-spec-fix type-spec) nil nil st)
        :char
        (retok (type-spec-fix type-spec) nil nil st)
        :short
        (retok (type-spec-fix type-spec) nil nil st)
        :int
        (retok (type-spec-fix type-spec) nil nil st)
        :long
        (retok (type-spec-fix type-spec) nil nil st)
        :float
        (retok (type-spec-fix type-spec) nil nil st)
        :double
        (retok (type-spec-fix type-spec) nil nil st)
        :signed
        (retok (type-spec-fix type-spec) nil nil st)
        :unsigned
        (retok (type-spec-fix type-spec) nil nil st)
        :bool
        (retok (type-spec-fix type-spec) nil nil st)
        :complex
        (retok (type-spec-fix type-spec) nil nil st)
        :atomic
        (b* (((erp tyname-splitp left-tyname right-tyname st)
              (tyname-sts-split type-spec.type st)))
          (retok (c$::make-type-spec-atomic :type left-tyname)
                 (if tyname-splitp
                     (c$::make-type-spec-atomic :type right-tyname)
                   nil)
                 nil
                 st))
        :struct
        (b* (((c$::type-spec-struct-vinfo info) type-spec.info)
             (uid (c$::type-struct->uid info.type))
             (splitp (equal uid (sts-split-state->target-struct-uid st)))
             ;; The validation information for this type specifier is only
             ;; available here, so this is where we decide whether defining
             ;; the right struct type needs its tag declared beforehand.
             (forward-neededp
               (and splitp
                    (sts-right-forward-needed-p info.type st)))
             ((erp left-spec right-spec requested st)
              (struni-spec-sts-split type-spec.spec splitp forward-neededp
                                     (or host-override? uid)
                                     st)))
          (retok (c$::make-type-spec-struct :spec left-spec)
                 (if splitp
                     (c$::make-type-spec-struct :spec right-spec)
                   nil)
                 requested
                 st))
        :union
        (b* (((erp spec - - st)
              (struni-spec-sts-split type-spec.spec nil nil nil st)))
          (retok (c$::make-type-spec-union :spec spec)
                 nil
                 nil
                 st))
        :enum
        (b* (((erp spec st)
              (enum-spec-sts-split type-spec.spec st)))
          (retok (c$::make-type-spec-enum :spec spec) nil nil st))
        :typedef
        (b* (((type+uid-vinfo info) type-spec.info)
             ((unless (eq (sts-splittablep
                            info.type
                            (sts-split-state->target-struct-uid st))
                          t))
              (retok (type-spec-fix type-spec) nil nil st))
             (right-ident? (omap::assoc info.uid
                                        (sts-split-state->ident-map st)))
             ((unless right-ident?)
              (retmsg$ "INTERNAL ERROR. ~
                        A use of the splittable typedef name ~x0 ~
                        has no associated right name.~%~@1"
                       (c$::type-spec-typedef->name type-spec)
                       (context-msg-type-spec
                         type-spec
                         (sts-split-state->dialect st)))))
          (retok (type-spec-fix type-spec)
                 (c$::make-type-spec-typedef :name (cdr right-ident?))
                 nil
                 st))
        :int128
        (retok (type-spec-fix type-spec) nil nil st)
        :intcap
        (retok (type-spec-fix type-spec) nil nil st)
        :locase-float128
        (retok (type-spec-fix type-spec) nil nil st)
        :float16
        (retok (type-spec-fix type-spec) nil nil st)
        :float16x
        (retok (type-spec-fix type-spec) nil nil st)
        :float32
        (retok (type-spec-fix type-spec) nil nil st)
        :float32x
        (retok (type-spec-fix type-spec) nil nil st)
        :float64
        (retok (type-spec-fix type-spec) nil nil st)
        :float64x
        (retok (type-spec-fix type-spec) nil nil st)
        :float128
        (retok (type-spec-fix type-spec) nil nil st)
        :float128x
        (retok (type-spec-fix type-spec) nil nil st)
        :bf16
        (retok (type-spec-fix type-spec) nil nil st)
        :struct-empty
        (b* (((c$::type-spec-struct-vinfo info) type-spec.info)
             (uid (c$::type-struct->uid info.type))
             (splitp (equal uid (sts-split-state->target-struct-uid st)))
             ((erp attribs st)
              (attrib-spec-list-sts-split type-spec.attribs st)))
          (retok (c$::make-type-spec-struct-empty :attribs attribs
                                                  :name? type-spec.name?)
                 (if splitp
                     (c$::make-type-spec-struct-empty
                       :attribs attribs
                       :name? (and type-spec.name?
                                   (sts-split-state->right-name st)))
                   nil)
                 nil
                 st))
        :typeof-expr
        (b* (((erp left-expr right-expr? st)
              (expr-sts-split type-spec.expr st)))
          (retok (make-type-spec-typeof-expr :expr left-expr
                                             :uscores type-spec.uscores)
                 (if right-expr?
                     (make-type-spec-typeof-expr :expr right-expr?
                                                 :uscores type-spec.uscores)
                   nil)
                 nil
                 st))
        :typeof-type
        (b* (((erp splitp left-tyname right-tyname st)
              (tyname-sts-split type-spec.type st)))
          (retok (make-type-spec-typeof-type :type left-tyname
                                             :uscores type-spec.uscores)
                 (if splitp
                     (make-type-spec-typeof-type :type right-tyname
                                                 :uscores type-spec.uscores)
                   nil)
                 nil
                 st))
        :typeof-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :auto-type
        (retmsg$ "The \"auto\" type specifier is not supported.")))
    :measure (type-spec-count type-spec))

  (define spec/qual-sts-split
    ((specqual spec/qual-p)
     (host-override? c$::uid-optionp)
     (st sts-split-statep))
    :guard (spec/qual-annop specqual)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-spec/qual spec/qual-p)
                 (right-spec/qual spec/qual-p)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a specifier or qualifier."
    :long
    (xdoc::topstring-p
     "See @(tsee type-spec-sts-split) for @('host-override?').")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil (spec/qual-fix specqual) (spec/qual-fix specqual) nil
           st))
      (spec/qual-case
        specqual
        :typespec
        (b* (((erp left-spec right-spec? requested st)
              (type-spec-sts-split specqual.spec host-override? st)))
          (retok (if right-spec? t nil)
                 (c$::make-spec/qual-typespec :spec left-spec)
                 (if right-spec?
                     (c$::make-spec/qual-typespec :spec right-spec?)
                   (spec/qual-fix specqual))
                 requested
                 st))
        :typequal
        (retok nil (spec/qual-fix specqual) (spec/qual-fix specqual) nil st)
        :align
        (b* (((erp spec st) (align-spec-sts-split specqual.spec st)))
          (retok nil
                 (c$::make-spec/qual-align :spec spec)
                 (c$::make-spec/qual-align :spec spec)
                 nil
                 st))
        :attrib
        (b* (((erp spec st) (attrib-spec-sts-split specqual.spec st)))
          (retok nil
                 (c$::make-spec/qual-attrib :spec spec)
                 (c$::make-spec/qual-attrib :spec spec)
                 nil
                 st))))
    :measure (spec/qual-count specqual))

  (define spec/qual-list-sts-split
    ((specquals spec/qual-listp)
     (host-override? c$::uid-optionp)
     (st sts-split-statep))
    :guard (spec/qual-list-annop specquals)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-spec/qual-list spec/qual-listp)
                 (right-spec/qual-list spec/qual-listp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a specifier/qualifier list."
    :long
    (xdoc::topstring-p
     "The returned @('splitp') indicates whether
      any specifier in the list split,
      which happens when the list includes
      a type specifier denoting the target struct type.
      The right list is only meaningful in that case;
      elements which do not split
      contribute their left transformation to both lists.
      See @(tsee type-spec-sts-split) for @('host-override?').")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil nil
           st)
         ((when (endp specquals))
          (retok nil nil nil nil st))
        ((erp first-splitp left-specqual right-specqual first-requested st)
         (spec/qual-sts-split (car specquals) host-override? st))
        ((erp rest-splitp left-rest right-rest rest-requested st)
         (spec/qual-list-sts-split (cdr specquals) host-override? st)))
      (retok (or first-splitp rest-splitp)
             (cons left-specqual left-rest)
             (cons (if first-splitp right-specqual left-specqual)
                   right-rest)
             (or first-requested rest-requested)
             st))
    :measure (spec/qual-list-count specquals))

  (define align-spec-sts-split
    ((align-spec align-specp)
     (st sts-split-statep))
    :guard (align-spec-annop align-spec)
    :returns (mv (er? maybe-msgp)
                 (align-spec$ align-specp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an alignment specifier."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (align-spec-fix align-spec) st))
      (align-spec-case
        align-spec
        :alignas-type
        (b* (((erp splitp left-type ?right-type st)
              (tyname-sts-split align-spec.type st))
             ((when splitp)
              (retmsg$ "Splits are not supported in alignment specifiers.~%~@0"
                       (context-msg-align-spec
                         align-spec
                         (sts-split-state->dialect st)))))
          (retok (c$::make-align-spec-alignas-type :uscore align-spec.uscore
                                                   :type left-type)
                 st))
        :alignas-expr
        (b* (((erp left-expr right-expr? st)
              (const-expr-sts-split align-spec.expr st))
             ((when right-expr?)
              (retmsg$ "Splits are not supported in alignment specifiers.~%~@0"
                       (context-msg-align-spec
                         align-spec
                         (sts-split-state->dialect st)))))
          (retok (c$::make-align-spec-alignas-expr :uscore align-spec.uscore
                                                   :expr left-expr)
                 st))
        :alignas-ambig (retmsg$ "Ambiguous ASTs are unsupported.")))
    :measure (align-spec-count align-spec))

  (define decl-spec-sts-split
    ((decl-spec decl-specp)
     (st sts-split-statep))
    :guard (decl-spec-annop decl-spec)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-decl-spec decl-specp)
                 (right-decl-spec decl-specp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a declaration specifier."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil (decl-spec-fix decl-spec) (decl-spec-fix decl-spec) nil
           st))
      (decl-spec-case
        decl-spec
        :stoclass
        (retok nil (decl-spec-fix decl-spec) (decl-spec-fix decl-spec) nil st)
        :typespec
        (b* (((erp left-spec right-spec? requested st)
              (type-spec-sts-split decl-spec.spec nil st)))
          (retok (if right-spec? t nil)
                 (c$::make-decl-spec-typespec :spec left-spec)
                 (if right-spec?
                     (c$::make-decl-spec-typespec :spec right-spec?)
                   (decl-spec-fix decl-spec))
                 requested
                 st))
        :typequal
        (retok nil (decl-spec-fix decl-spec) (decl-spec-fix decl-spec) nil st)
        :function
        (retok nil (decl-spec-fix decl-spec) (decl-spec-fix decl-spec) nil st)
        :align
        (b* (((erp spec st) (align-spec-sts-split decl-spec.spec st)))
          (retok nil
                 (c$::make-decl-spec-align :spec spec)
                 (c$::make-decl-spec-align :spec spec)
                 nil
                 st))
        :attrib
        (b* (((erp spec st) (attrib-spec-sts-split decl-spec.spec st)))
          (retok nil
                 (c$::make-decl-spec-attrib :spec spec)
                 (c$::make-decl-spec-attrib :spec spec)
                 nil
                 st))
        :stdcall
        (retok nil (decl-spec-fix decl-spec) (decl-spec-fix decl-spec) nil st)
        :declspec
        (retok nil (decl-spec-fix decl-spec) (decl-spec-fix decl-spec) nil st)))
    :measure (decl-spec-count decl-spec))

  (define decl-spec-list-sts-split
    ((decl-specs decl-spec-listp)
     (st sts-split-statep))
    :guard (decl-spec-list-annop decl-specs)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-decl-spec-list decl-spec-listp)
                 (right-decl-spec-list decl-spec-listp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a declaration specifier list."
    :long
    (xdoc::topstring-p
     "The returned @('splitp') indicates whether
      any specifier in the list split,
      which happens when the list includes
      a type specifier denoting the target struct type
      (a definition or a tagged reference).
      The right list is only meaningful in that case;
      elements which do not split
      contribute their left transformation to both lists.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil nil
           st)
         ((when (endp decl-specs))
          (retok nil nil nil nil st))
         ((erp first-splitp left-decl-spec right-decl-spec first-requested st)
          (decl-spec-sts-split (car decl-specs) st))
         ((erp rest-splitp left-rest right-rest rest-requested st)
          (decl-spec-list-sts-split (cdr decl-specs) st)))
      (retok (or first-splitp rest-splitp)
             (cons left-decl-spec left-rest)
             (cons (if first-splitp right-decl-spec left-decl-spec)
                   right-rest)
             (or first-requested rest-requested)
             st))
    :measure (decl-spec-list-count decl-specs))

  (define typequal/attribspec-sts-split
    ((tyqualattrib c$::typequal/attribspec-p)
     (st sts-split-statep))
    :guard (c$::typequal/attribspec-annop tyqualattrib)
    :returns (mv (er? maybe-msgp)
                 (tyqualattrib$ c$::typequal/attribspec-p)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a type qualifier or attribute specifier."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::typequal/attribspec-fix tyqualattrib) st))
      (c$::typequal/attribspec-case
        tyqualattrib
        :type (retok (c$::typequal/attribspec-fix tyqualattrib) st)
        :attrib
        (b* (((erp spec st)
              (attrib-spec-sts-split tyqualattrib.spec st)))
          (retok (c$::make-typequal/attribspec-attrib :spec spec) st))))
    :measure (c$::typequal/attribspec-count tyqualattrib))

  (define typequal/attribspec-list-sts-split
    ((tyqualattribs c$::typequal/attribspec-listp)
     (st sts-split-statep))
    :guard (c$::typequal/attribspec-list-annop tyqualattribs)
    :returns (mv (er? maybe-msgp)
                 (tyqualattribs$ c$::typequal/attribspec-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a type-qualifier/attribute-specifier list."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::typequal/attribspec-list-fix tyqualattribs) st)
         ((when (endp tyqualattribs))
          (retok nil st))
         ((erp head st)
          (typequal/attribspec-sts-split (car tyqualattribs) st))
         ((erp rest st)
          (typequal/attribspec-list-sts-split (cdr tyqualattribs) st)))
      (retok (cons head rest) st))
    :measure (c$::typequal/attribspec-list-count tyqualattribs))

  (define typequal/attribspec-list-list-sts-split
    ((tyqualattribs typequal/attribspec-list-listp)
     (st sts-split-statep))
    :guard (c$::typequal/attribspec-list-list-annop tyqualattribs)
    :returns (mv (er? maybe-msgp)
                 (tyqualattribs$ typequal/attribspec-list-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a list of type-qualifier/attribute-specifier lists."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::typequal/attribspec-list-list-fix tyqualattribs) st)
         ((when (endp tyqualattribs))
          (retok nil st))
         ((erp head st)
          (typequal/attribspec-list-sts-split (car tyqualattribs) st))
         ((erp rest st)
          (typequal/attribspec-list-list-sts-split (cdr tyqualattribs) st)))
      (retok (cons head rest) st))
    :measure (c$::typequal/attribspec-list-list-count tyqualattribs))

  (define initer-sts-split
    ((initer initerp)
     (splitp booleanp)
     (target-type? c$::type-optionp)
     (st sts-split-statep))
    :guard (initer-annop initer)
    :returns (mv (er? maybe-msgp)
                 (left-initer initerp)
                 (right-initer? initer-optionp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an initializer."
    :long
    (xdoc::topstring-p
     "See @(tsee desiniter-sts-split) for the meaning of
      @('splitp') and @('target-type?').")
    (b* ((st (sts-split-state-fix st))
         ((reterr) (initer-fix initer) nil st))
      (initer-case
        initer
        :single
        (b* (((erp left-expr right-expr? st)
              (expr-sts-split initer.expr st)))
          (retok (c$::make-initer-single :expr left-expr)
                 (if right-expr?
                     (c$::make-initer-single :expr right-expr?)
                   nil)
                 st))
        :list
        (b* (((erp max-index? max-index-expr?)
              (if (and splitp
                       target-type?
                       (c$::type-case target-type? :array))
                  (sts-array-initer-max-index
                    initer.elems
                    (sts-split-state->dialect st))
                (retok nil nil)))
             ((erp left-elems right-elems left-has-max right-has-max st)
              (desiniter-list-sts-split
                splitp target-type? max-index? initer.elems st))
             ((mv left-elems right-elems)
              (sts-normalize-split-initer-lists
                left-elems right-elems max-index-expr?
                left-has-max right-has-max)))
          (retok (c$::make-initer-list :elems left-elems
                                       :final-comma initer.final-comma)
                 (if splitp
                     (c$::make-initer-list :elems right-elems
                                           :final-comma initer.final-comma)
                   nil)
                 st))))
    :measure (initer-count initer))

  (define initer-option-sts-split
    ((initer? initer-optionp)
     (splitp booleanp)
     (target-type? c$::type-optionp)
     (st sts-split-statep))
    :guard (initer-option-annop initer?)
    :returns (mv (er? maybe-msgp)
                 (left-initer? initer-optionp)
                 (right-initer? initer-optionp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an optional initializer."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil st))
      (initer-option-case
        initer?
        :none (retok nil nil st)
        :some (initer-sts-split (c$::initer-option-some->val initer?)
                                splitp
                                target-type?
                                st)))
    :measure (initer-option-count initer?))

  (define desiniter-sts-split
    ((desiniter desiniterp)
     (splitp booleanp)
     (target-type? c$::type-optionp)
     (st sts-split-statep))
    :guard (desiniter-annop desiniter)
    :returns (mv (er? maybe-msgp)
                 (rightp booleanp)
                 (inplacep booleanp)
                 (left-desiniter desiniterp)
                 (right-desiniter desiniterp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a designated initializer."
    :long
    (xdoc::topstring
     (xdoc::p
      "When @('splitp') is @('t'),
       this initializer initializes the split struct type itself,
       and is routed to either @('left-desiniter') or @('right-desiniter')
       based on the field it designates;
       @('rightp') in the return indicates which.
       Initializers which are split apart
       are given explicit designations,
       drawn from the validator annotations
       when there is no syntactic designation,
       since the implicit ordering is generally not preserved
       by the partition into left and right initializer lists.")
     (xdoc::p
      "When @('splitp') is @('nil'),
       @('target-type?') is the type of the object being initialized,
       and the designators are scanned against it
       (see @(tsee sts-init-designors-split-point))
       to find where the split struct type is initialized.
       When a whole member of splittable type is initialized here,
       it is split in place: @('inplacep') is @('t') in the return,
       and @('left-desiniter') and @('right-desiniter') hold
       the two resulting initializers (for the left and right members),
       which the caller splices into the single initializer list.
       Otherwise @('inplacep') is @('nil'),
       and @('left-desiniter') (= @('right-desiniter')) holds the result.")
     (xdoc::p
      "The designators recorded by the validator are relative to the
       object being initialized at the current brace level
       (see @(tsee c$::valid-desiniter)),
       so we can use them directly when there is no syntactic designation."))
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil
          (desiniter-fix desiniter) (desiniter-fix desiniter) st)
         ((desiniter desiniter) desiniter)
         ((c$::desiniter-vinfo info) desiniter.info)
         (dialect (sts-split-state->dialect st))
         ((erp designors st)
          (designor-list-sts-split desiniter.designors st))
         ;; Effective designators, relative to the object being initialized.
         (eff-designors
           (if (consp desiniter.designors)
               designors
             info.designors))
         ;; Locate where the split struct type is initialized.
         ((mv scan-er action scan-left scan-right sub-type?)
          (if (and target-type? (consp eff-designors))
              (sts-init-designors-split-point eff-designors target-type? st)
            (mv nil :recurse nil nil nil)))
         ((when scan-er)
          (retmsg$ "~@0~%~@1"
                   scan-er
                   (context-msg-desiniter desiniter dialect))))
      (cond
        ;; A whole member of splittable type is initialized: split it in place.
        ((eq action :inplace)
         (b* ((split-subobjectp
                (and sub-type?
                     (eq (sts-splittablep
                           sub-type?
                           (sts-split-state->target-struct-uid st))
                         t)))
              ((erp left-initer right-initer? st)
               (initer-sts-split desiniter.initer split-subobjectp
                                 sub-type? st))
              ((unless right-initer?)
               (retmsg$ "Failed to split the initializer ~
                         of a member of splittable type.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              ((unless (c$::initer-purep left-initer))
               (retmsg$ "Initializers must be pure when split apart.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              (left-desiniter
                (c$::make-desiniter :designors scan-left
                                    :initer left-initer
                                    :info desiniter.info))
              (right-desiniter
                (c$::make-desiniter :designors scan-right
                                    :initer right-initer?
                                    :info desiniter.info)))
           (retok nil t left-desiniter right-desiniter st)))
        ;; A submember of a member of splittable type is designated: route it.
        ((eq action :route)
         (b* (((when splitp)
               (retmsg$ "INTERNAL ERROR. ~
                         A member of splittable type is designated within ~
                         the initializer of the split struct type itself.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              ((erp left-initer right-initer? st)
               (initer-sts-split desiniter.initer nil nil st))
              ((when right-initer?)
               (retmsg$ "Splits are not supported ~
                         within designated initializers.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              (new-desiniter
                (c$::make-desiniter :designors scan-left
                                    :initer left-initer
                                    :info desiniter.info)))
           (retok nil nil new-desiniter new-desiniter st)))
        ;; Otherwise: recurse into the value with the designated subobject type.
        (t
         (b* ((split-subobjectp
                (and sub-type?
                     (eq (sts-splittablep
                           sub-type?
                           (sts-split-state->target-struct-uid st))
                         t)))
              ((erp left-initer right-initer? st)
               (initer-sts-split desiniter.initer split-subobjectp
                                 sub-type? st))
              (new-desiniter (c$::make-desiniter :designors designors
                                                 :initer left-initer
                                                 :info desiniter.info))
              ((when (and right-initer? (not splitp)))
               (retmsg$ "INTERNAL ERROR. ~
                         A split subobject initializer was found outside ~
                         the initializer of a split type.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              ((unless splitp)
               (retok nil nil new-desiniter new-desiniter st))
              ((unless (c$::initer-purep left-initer))
               (retmsg$ "Initializers must be pure when split apart.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              ;; Make implicit designations explicit,
              ;; since the implicit ordering is generally not preserved
              ;; by the partition into left and right initializer lists.
              (new-desiniter
                (if (consp desiniter.designors)
                    new-desiniter
                  (c$::change-desiniter new-desiniter
                                        :designors eff-designors)))
              (right-desiniter
                (if right-initer?
                    (c$::change-desiniter new-desiniter
                                          :initer right-initer?)
                  new-desiniter))
              ((when right-initer?)
               (retok nil t new-desiniter right-desiniter st))
              ((unless target-type?)
               (retmsg$ "INTERNAL ERROR. ~
                         The target type of a split initializer is missing.~%~@0"
                        (context-msg-desiniter desiniter dialect)))
              ((erp rightp)
               (desiniter-sts-rightp target-type? desiniter eff-designors st)))
           (retok rightp nil new-desiniter new-desiniter st)))))
    :measure (desiniter-count desiniter))

  (define desiniter-list-sts-split
    ((splitp booleanp)
     (target-type? c$::type-optionp)
     (max-index? acl2::maybe-natp)
     (desiniter-list desiniter-listp)
     (st sts-split-statep))
    :guard (desiniter-list-annop desiniter-list)
    :returns (mv (er? maybe-msgp)
                 (left-desiniter-list desiniter-listp)
                 (right-desiniter-list desiniter-listp)
                 (left-has-max booleanp)
                 (right-has-max booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a designated initializer list."
    :long
    (xdoc::topstring-p
     "When @('splitp') is @('t'),
      each initializer is routed to either the left or right list
      based on the member it designates.
      When @('splitp') is @('nil'),
      both returned lists hold the same transformed initializers,
      with members of splittable type split in place
      (see @(tsee desiniter-sts-split)).")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil nil st)
         ((when (endp desiniter-list))
          (retok nil nil nil nil st))
         ((erp index -)
          (if max-index?
              (sts-array-desiniter-index
                (car desiniter-list)
                (sts-split-state->dialect st))
            (retok 0 (c$::irr-const-expr))))
         (head-has-max
           (and max-index?
                (equal (nfix index) (nfix max-index?))))
         ((erp rightp inplacep left-desiniter right-desiniter st)
          (desiniter-sts-split (car desiniter-list)
                               splitp target-type? st))
         ((erp left-rest right-rest left-rest-has-max right-rest-has-max st)
          (desiniter-list-sts-split splitp target-type? max-index?
                                    (cdr desiniter-list) st))
         ((unless splitp)
          (b* ((left-list (if inplacep
                              (list* left-desiniter right-desiniter left-rest)
                            (cons left-desiniter left-rest))))
            (retok left-list left-list nil nil st)))
         (left-headp (or inplacep (not rightp)))
         (right-headp (or inplacep rightp))
         (left-has-max
           (or left-rest-has-max (and head-has-max left-headp)))
         (right-has-max
           (or right-rest-has-max (and head-has-max right-headp))))
      (if inplacep
          (retok (cons left-desiniter left-rest)
                 (cons right-desiniter right-rest)
                 left-has-max
                 right-has-max
                 st)
        (if rightp
          (retok left-rest
                 (cons right-desiniter right-rest)
                 left-has-max
                 right-has-max
                 st)
        (retok (cons left-desiniter left-rest)
               right-rest
               left-has-max
               right-has-max
               st))))
    :measure (desiniter-list-count desiniter-list))

  (define designor-sts-split
    ((designor designorp)
     (st sts-split-statep))
    :guard (designor-annop designor)
    :returns (mv (er? maybe-msgp)
                 (designor$ designorp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a designator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (designor-fix designor) st))
      (designor-case
        designor
        :sub
        (b* (((erp left-index right-index? st)
              (const-expr-sts-split designor.index st))
             ((when right-index?)
              (retmsg$ "Splits are not supported in designators.~%~@0"
                       (context-msg-designor designor
                                             (sts-split-state->dialect st))))
             ((erp left-range? right-range? st)
              (const-expr-option-sts-split designor.range? st))
             ((when right-range?)
              (retmsg$ "Splits are not supported in designators.~%~@0"
                       (context-msg-designor designor
                                             (sts-split-state->dialect st)))))
          (retok (make-designor-sub :index left-index :range? left-range?) st))
        :dot (retok (designor-fix designor) st)))
    :measure (designor-count designor))

  (define designor-list-sts-split
    ((designors designor-listp)
     (st sts-split-statep))
    :guard (designor-list-annop designors)
    :returns (mv (er? maybe-msgp)
                 (designors$ designor-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a designator list."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (designor-list-fix designors) st)
         ((when (endp designors))
          (retok nil st))
         ((erp head st)
          (designor-sts-split (car designors) st))
         ((erp rest st)
          (designor-list-sts-split (cdr designors) st)))
      (retok (cons head rest) st))
    :measure (designor-list-count designors))

  (define declor-sts-split
    ((declor declorp)
     (splitp booleanp)
     (uid? c$::uid-optionp)
     (st sts-split-statep))
    :guard (declor-annop declor)
    :returns (mv (er? maybe-msgp)
                 (left-declor declorp)
                 (right-declor? declor-optionp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (declor-fix declor) nil nil
           st)
         ((declor declor) declor)
         ((erp pointers st)
          (typequal/attribspec-list-list-sts-split declor.pointers st))
         ((erp splitp left-dirdeclor right-dirdeclor requested st)
          (dirdeclor-sts-split declor.direct splitp uid? st)))
      (retok (c$::make-declor :pointers pointers
                              :direct left-dirdeclor)
             (if splitp
                 (c$::make-declor :pointers pointers
                                  :direct right-dirdeclor)
               nil)
             requested
             st))
    :measure (declor-count declor))

  (define declor-option-sts-split
    ((declor? declor-optionp)
     (splitp booleanp)
     (uid? c$::uid-optionp)
     (st sts-split-statep))
    :guard (declor-option-annop declor?)
    :returns (mv (er? maybe-msgp)
                 (left-declor? declor-optionp)
                 (right-declor? declor-optionp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an optional declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil st))
      (declor-option-case
        declor?
        :none (retok nil nil nil st)
        :some (declor-sts-split (c$::declor-option-some->val declor?)
                                splitp
                                uid?
                                st)))
    :measure (declor-option-count declor?))

  (define dirdeclor-sts-split
    ((dirdeclor dirdeclorp)
     (splitp booleanp)
     (uid? c$::uid-optionp)
     (st sts-split-statep))
    :guard (dirdeclor-annop dirdeclor)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-dirdeclor dirdeclorp)
                 (right-dirdeclor dirdeclorp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a direct declarator."
    :long
    (xdoc::topstring-p
     "When splitting and a @('uid?') is provided,
      the identifier map is extended to associate the unique identifier
      with the newly generated right identifier
      (unless an association already exists, in which case it is reused).")
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil (dirdeclor-fix dirdeclor) (dirdeclor-fix dirdeclor) nil st))
      (dirdeclor-case
        dirdeclor
        :ident
        (b* (((unless splitp)
              (retok nil
                     (dirdeclor-fix dirdeclor)
                     (dirdeclor-fix dirdeclor)
                     nil
                     st))
             ((unless uid?)
              (retmsg$ "INTERNAL ERROR. ~
                        Attempted to split a declarator ~
                        without a unique identifier.~%~@0"
                       (context-msg-dirdeclor dirdeclor
                                              (sts-split-state->dialect st))))
             ((sts-split-state st) st)
             (lookup (omap::assoc uid? st.ident-map))
             ((when lookup)
              (retok t
                     (dirdeclor-fix dirdeclor)
                     (c$::make-dirdeclor-ident :ident (cdr lookup))
                     nil
                     st))
             (right-ident (fresh-ident dirdeclor.ident st.blacklist))
             (st (change-sts-split-state
                   st
                   :blacklist (tset::insert right-ident st.blacklist)
                   :ident-map (omap::update uid? right-ident st.ident-map))))
          (retok t
                 (dirdeclor-fix dirdeclor)
                 (c$::make-dirdeclor-ident :ident right-ident)
                 nil
                 st))
        :paren
        (b* (((erp left-inner right-inner? requested st)
              (declor-sts-split dirdeclor.inner splitp uid? st))
             (left-dirdeclor (c$::make-dirdeclor-paren :inner left-inner)))
          (retok (if right-inner? t nil)
                 left-dirdeclor
                 (if right-inner?
                     (c$::make-dirdeclor-paren :inner right-inner?)
                   left-dirdeclor)
                 requested
                 st))
        :array
        (b* (((erp dsplitp left-declor right-declor requested st)
              (dirdeclor-sts-split dirdeclor.declor splitp uid? st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirdeclor.qualspecs st))
             ((erp left-size? right-size? st)
              (expr-option-sts-split dirdeclor.size? st))
             ((when right-size?)
              (retmsg$ "Splits are not supported in array sizes.~%~@0"
                       (context-msg-dirdeclor dirdeclor
                                              (sts-split-state->dialect st))))
             ((when (and dsplitp
                         (not (expr-option-purep left-size?))))
              (retmsg$ "Cannot split an array declaration ~
                        whose size expression has side effects.~%~@0"
                       (context-msg-dirdeclor
                         dirdeclor
                         (sts-split-state->dialect st))))
             (left-dirdeclor
               (c$::make-dirdeclor-array :declor left-declor
                                         :qualspecs qualspecs
                                         :size? left-size?)))
          (retok dsplitp
                 left-dirdeclor
                 (if dsplitp
                     (c$::make-dirdeclor-array :declor right-declor
                                               :qualspecs qualspecs
                                               :size? left-size?)
                   left-dirdeclor)
                 requested
                 st))
        :array-static1
        (b* (((erp dsplitp left-declor right-declor requested st)
              (dirdeclor-sts-split dirdeclor.declor splitp uid? st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirdeclor.qualspecs st))
             ((erp left-size right-size? st)
              (expr-sts-split dirdeclor.size st))
             ((when right-size?)
              (retmsg$ "Splits are not supported in array sizes.~%~@0"
                       (context-msg-dirdeclor dirdeclor
                                              (sts-split-state->dialect st))))
             ((when (and dsplitp
                         (not (expr-purep left-size))))
              (retmsg$ "Cannot split an array declaration ~
                        whose size expression has side effects.~%~@0"
                       (context-msg-dirdeclor
                         dirdeclor
                         (sts-split-state->dialect st))))
             (left-dirdeclor
               (c$::make-dirdeclor-array-static1 :declor left-declor
                                                 :qualspecs qualspecs
                                                 :size left-size)))
          (retok dsplitp
                 left-dirdeclor
                 (if dsplitp
                     (c$::make-dirdeclor-array-static1 :declor right-declor
                                                       :qualspecs qualspecs
                                                       :size left-size)
                   left-dirdeclor)
                 requested
                 st))
        :array-static2
        (b* (((erp dsplitp left-declor right-declor requested st)
              (dirdeclor-sts-split dirdeclor.declor splitp uid? st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirdeclor.qualspecs st))
             ((erp left-size right-size? st)
              (expr-sts-split dirdeclor.size st))
             ((when right-size?)
              (retmsg$ "Splits are not supported in array sizes.~%~@0"
                       (context-msg-dirdeclor dirdeclor
                                              (sts-split-state->dialect st))))
             ((when (and dsplitp
                         (not (expr-purep left-size))))
              (retmsg$ "Cannot split an array declaration ~
                        whose size expression has side effects.~%~@0"
                       (context-msg-dirdeclor
                         dirdeclor
                         (sts-split-state->dialect st))))
             (left-dirdeclor
               (c$::make-dirdeclor-array-static2 :declor left-declor
                                                 :qualspecs qualspecs
                                                 :size left-size)))
          (retok dsplitp
                 left-dirdeclor
                 (if dsplitp
                     (c$::make-dirdeclor-array-static2 :declor right-declor
                                                       :qualspecs qualspecs
                                                       :size left-size)
                   left-dirdeclor)
                 requested
                 st))
        :array-star
        (b* (((erp dsplitp left-declor right-declor requested st)
              (dirdeclor-sts-split dirdeclor.declor splitp uid? st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirdeclor.qualspecs st))
             (left-dirdeclor
               (c$::make-dirdeclor-array-star :declor left-declor
                                              :qualspecs qualspecs)))
          (retok dsplitp
                 left-dirdeclor
                 (if dsplitp
                     (c$::make-dirdeclor-array-star :declor right-declor
                                                    :qualspecs qualspecs)
                   left-dirdeclor)
                 requested
                 st))
        :function-params
        (b* (((erp dsplitp left-declor right-declor requested st)
              (dirdeclor-sts-split dirdeclor.declor splitp uid? st))
             ((erp params params-requested st)
              (param-declon-list-sts-split dirdeclor.params st))
             (left-dirdeclor
               (c$::make-dirdeclor-function-params
                 :declor left-declor
                 :params params
                 :ellipsis dirdeclor.ellipsis)))
          (retok dsplitp
                 left-dirdeclor
                 (if dsplitp
                     (c$::make-dirdeclor-function-params
                       :declor right-declor
                       :params params
                       :ellipsis dirdeclor.ellipsis)
                   left-dirdeclor)
                 (or requested params-requested)
                 st))
        :function-names
        (b* (((erp dsplitp left-declor right-declor requested st)
              (dirdeclor-sts-split dirdeclor.declor splitp uid? st))
             (left-dirdeclor
               (c$::make-dirdeclor-function-names :declor left-declor
                                                  :names dirdeclor.names)))
          (retok dsplitp
                 left-dirdeclor
                 (if dsplitp
                     (c$::make-dirdeclor-function-names :declor right-declor
                                                        :names dirdeclor.names)
                   left-dirdeclor)
                 requested
                 st))))
    :measure (dirdeclor-count dirdeclor))

  (define absdeclor-sts-split
    ((absdeclor absdeclorp)
     (splitp booleanp)
     (st sts-split-statep))
    :guard (absdeclor-annop absdeclor)
    :returns (mv (er? maybe-msgp)
                 (left-absdeclor absdeclorp)
                 (right-absdeclor? absdeclor-optionp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an abstract declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (absdeclor-fix absdeclor) nil nil
           st)
         ((absdeclor absdeclor) absdeclor)
         ((erp pointers st)
          (typequal/attribspec-list-list-sts-split absdeclor.pointers st))
         ((erp left-direct? right-direct? requested st)
          (dirabsdeclor-option-sts-split absdeclor.direct? splitp st)))
      (retok (c$::make-absdeclor :pointers pointers
                                 :direct? left-direct?)
             (if right-direct?
                 (c$::make-absdeclor :pointers pointers
                                     :direct? right-direct?)
               nil)
             requested
             st))
    :measure (absdeclor-count absdeclor))

  (define absdeclor-option-sts-split
    ((absdeclor? absdeclor-optionp)
     (splitp booleanp)
     (st sts-split-statep))
    :guard (absdeclor-option-annop absdeclor?)
    :returns (mv (er? maybe-msgp)
                 (left-absdeclor? absdeclor-optionp)
                 (right-absdeclor? absdeclor-optionp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an optional abstract declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil
           st))
      (absdeclor-option-case
        absdeclor?
        :none (retok nil nil nil st)
        :some (absdeclor-sts-split (c$::absdeclor-option-some->val absdeclor?)
                                   splitp
                                   st)))
    :measure (absdeclor-option-count absdeclor?))

  (define dirabsdeclor-sts-split
    ((dirabsdeclor dirabsdeclorp)
     (splitp booleanp)
     (st sts-split-statep))
    :guard (dirabsdeclor-annop dirabsdeclor)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-dirabsdeclor dirabsdeclorp)
                 (right-dirabsdeclor dirabsdeclorp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a direct abstract declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil
          (dirabsdeclor-fix dirabsdeclor)
          (dirabsdeclor-fix dirabsdeclor)
          nil
           st))
      (dirabsdeclor-case
        dirabsdeclor
        :dummy-base
        (retok nil
               (dirabsdeclor-fix dirabsdeclor)
               (dirabsdeclor-fix dirabsdeclor)
               nil
               st)
        :paren
        (b* (((erp left-inner right-inner? requested st)
              (absdeclor-sts-split dirabsdeclor.inner splitp st))
             (left-dirabsdeclor
               (c$::make-dirabsdeclor-paren :inner left-inner)))
          (retok (if right-inner? t nil)
                 left-dirabsdeclor
                 (if right-inner?
                     (c$::make-dirabsdeclor-paren :inner right-inner?)
                   left-dirabsdeclor)
                 requested
                 st))
        :array
        (b* (((erp left-declor? right-declor? requested st)
              (dirabsdeclor-option-sts-split dirabsdeclor.declor? splitp st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirabsdeclor.qualspecs st))
             ((erp left-size? right-size? st)
              (expr-option-sts-split dirabsdeclor.size? st))
             ((when right-size?)
              (retmsg$ "Splits are not supported in array sizes.~%~@0"
                       (context-msg-dirabsdeclor
                         dirabsdeclor
                         (sts-split-state->dialect st))))
             ((when (and right-declor?
                         (not (expr-option-purep left-size?))))
              (retmsg$ "Cannot split an array declaration ~
                        whose size expression has side effects.~%~@0"
                       (context-msg-dirabsdeclor
                         dirabsdeclor
                         (sts-split-state->dialect st))))
             (left-dirabsdeclor
               (c$::make-dirabsdeclor-array :declor? left-declor?
                                            :qualspecs qualspecs
                                            :size? left-size?)))
          (retok (if right-declor? t nil)
                 left-dirabsdeclor
                 (if right-declor?
                     (c$::make-dirabsdeclor-array :declor? right-declor?
                                                  :qualspecs qualspecs
                                                  :size? left-size?)
                   left-dirabsdeclor)
                 requested
                 st))
        :array-static1
        (b* (((erp left-declor? right-declor? requested st)
              (dirabsdeclor-option-sts-split dirabsdeclor.declor? splitp st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirabsdeclor.qualspecs st))
             ((erp left-size right-size? st)
              (expr-sts-split dirabsdeclor.size st))
             ((when right-size?)
              (retmsg$ "Splits are not supported in array sizes.~%~@0"
                       (context-msg-dirabsdeclor
                         dirabsdeclor
                         (sts-split-state->dialect st))))
             ((when (and right-declor?
                         (not (expr-purep left-size))))
              (retmsg$ "Cannot split an array declaration ~
                        whose size expression has side effects.~%~@0"
                       (context-msg-dirabsdeclor
                         dirabsdeclor
                         (sts-split-state->dialect st))))
             (left-dirabsdeclor
               (c$::make-dirabsdeclor-array-static1 :declor? left-declor?
                                                    :qualspecs qualspecs
                                                    :size left-size)))
          (retok (if right-declor? t nil)
                 left-dirabsdeclor
                 (if right-declor?
                     (c$::make-dirabsdeclor-array-static1 :declor? right-declor?
                                                          :qualspecs qualspecs
                                                          :size left-size)
                   left-dirabsdeclor)
                 requested
                 st))
        :array-static2
        (b* (((erp left-declor? right-declor? requested st)
              (dirabsdeclor-option-sts-split dirabsdeclor.declor? splitp st))
             ((erp qualspecs st)
              (typequal/attribspec-list-sts-split dirabsdeclor.qualspecs st))
             ((erp left-size right-size? st)
              (expr-sts-split dirabsdeclor.size st))
             ((when right-size?)
              (retmsg$ "Splits are not supported in array sizes.~%~@0"
                       (context-msg-dirabsdeclor
                         dirabsdeclor
                         (sts-split-state->dialect st))))
             ((when (and right-declor?
                         (not (expr-purep left-size))))
              (retmsg$ "Cannot split an array declaration ~
                        whose size expression has side effects.~%~@0"
                       (context-msg-dirabsdeclor
                         dirabsdeclor
                         (sts-split-state->dialect st))))
             (left-dirabsdeclor
               (c$::make-dirabsdeclor-array-static2 :declor? left-declor?
                                                    :qualspecs qualspecs
                                                    :size left-size)))
          (retok (if right-declor? t nil)
                 left-dirabsdeclor
                 (if right-declor?
                     (c$::make-dirabsdeclor-array-static2
                       :declor? right-declor?
                       :qualspecs qualspecs
                       :size left-size)
                   left-dirabsdeclor)
                 requested
                 st))
        :array-star
        (b* (((erp left-declor? right-declor? requested st)
              (dirabsdeclor-option-sts-split dirabsdeclor.declor? splitp st))
             (left-dirabsdeclor
               (c$::make-dirabsdeclor-array-star :declor? left-declor?)))
          (retok (if right-declor? t nil)
                 left-dirabsdeclor
                 (if right-declor?
                     (c$::make-dirabsdeclor-array-star :declor? right-declor?)
                   left-dirabsdeclor)
                 requested
                 st))
        :function
        (b* (((erp left-declor? right-declor? requested st)
              (dirabsdeclor-option-sts-split dirabsdeclor.declor? splitp st))
             ((erp params params-requested st)
              (param-declon-list-sts-split dirabsdeclor.params st))
             (left-dirabsdeclor
               (c$::make-dirabsdeclor-function
                 :declor? left-declor?
                 :params params
                 :ellipsis dirabsdeclor.ellipsis)))
          (retok (if right-declor? t nil)
                 left-dirabsdeclor
                 (if right-declor?
                     (c$::make-dirabsdeclor-function
                       :declor? right-declor?
                       :params params
                       :ellipsis dirabsdeclor.ellipsis)
                   left-dirabsdeclor)
                 (or requested params-requested)
                 st))))
    :measure (dirabsdeclor-count dirabsdeclor))

  (define dirabsdeclor-option-sts-split
    ((dirabsdeclor? dirabsdeclor-optionp)
     (splitp booleanp)
     (st sts-split-statep))
    :guard (dirabsdeclor-option-annop dirabsdeclor?)
    :returns (mv (er? maybe-msgp)
                 (left-dirabsdeclor? dirabsdeclor-optionp)
                 (right-dirabsdeclor? dirabsdeclor-optionp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an optional direct abstract declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil
           st))
      (dirabsdeclor-option-case
        dirabsdeclor?
        :none (retok nil nil nil st)
        :some
        (b* (((erp out-splitp left-dirabsdeclor right-dirabsdeclor requested st)
              (dirabsdeclor-sts-split
                (c$::dirabsdeclor-option-some->val dirabsdeclor?) splitp st)))
          (retok left-dirabsdeclor
                 (if out-splitp right-dirabsdeclor nil)
                 requested
                 st))))
    :measure (dirabsdeclor-option-count dirabsdeclor?))

  (define param-declon-sts-split
    ((param-declon param-declonp)
     (st sts-split-statep))
    :guard (param-declon-annop param-declon)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-param-declon param-declonp)
                 (right-param-declon param-declonp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a parameter declaration."
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil
          (param-declon-fix param-declon)
          (param-declon-fix param-declon)
          nil
           st)
         ((param-declon param-declon) param-declon)
         (type (sts-param-declon-type param-declon))
         ((mv erp splitp)
          (sts-check-type type st))
         ((when erp)
          (retmsg$ "~@0~%~@1"
                   erp
                   (context-msg-param-declon param-declon
                                             (sts-split-state->dialect st))))
         ((erp - left-specs right-specs requested st)
          (decl-spec-list-sts-split param-declon.specs st))
         ((erp - left-declor right-declor declor-requested st)
          (param-declor-sts-split param-declon.declor splitp st))
         ((erp attribs st)
          (attrib-spec-list-sts-split param-declon.attribs st))
         (left-param-declon
           (c$::make-param-declon :specs left-specs
                                  :declor left-declor
                                  :attribs attribs
                                  :info param-declon.info)))
      (retok splitp
             left-param-declon
             (if splitp
                 (c$::make-param-declon :specs right-specs
                                        :declor right-declor
                                        :attribs attribs
                                        :info param-declon.info)
               left-param-declon)
             (or requested declor-requested)
             st))
    :measure (param-declon-count param-declon))

  (define param-declon-list-sts-split
    ((params param-declon-listp)
     (st sts-split-statep))
    :guard (param-declon-list-annop params)
    :returns (mv (er? maybe-msgp)
                 (params$ param-declon-listp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a parameter declaration list."
    :long
    (xdoc::topstring-p
     "Splits are spliced into the list in-place.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) (param-declon-list-fix params) nil st)
         ((when (endp params))
          (retok nil nil st))
         ((erp splitp left right first-requested st)
          (param-declon-sts-split (car params) st))
         ((erp rest rest-requested st)
          (param-declon-list-sts-split (cdr params) st))
         (requested (or first-requested rest-requested)))
      (if splitp
          (retok (list* left right rest) requested st)
        (retok (cons left rest) requested st)))
    :measure (param-declon-list-count params))

  (define param-declor-sts-split
    ((param-declor param-declorp)
     (splitp booleanp)
     (st sts-split-statep))
    :guard (param-declor-annop param-declor)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-param-declor param-declorp)
                 (right-param-declor param-declorp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a parameter declarator."
    :long
    (xdoc::topstring-p
     "When @('splitp') is @('t')
      but the parameter declarator contains no identifier to split
      (i.e. it is abstract or absent),
      the right parameter declarator mirrors the left,
      so that the caller may use it for the right parameter declaration.")
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil
          (param-declor-fix param-declor)
          (param-declor-fix param-declor)
          nil
          st))
      (param-declor-case
        param-declor
        :nonabstract
        (b* (((type+uid-vinfo info) param-declor.info)
             ((erp left-declor right-declor? requested st)
              (declor-sts-split param-declor.declor
                                splitp
                                (and splitp info.uid)
                                st))
             ((when (xor splitp right-declor?))
              (retmsg$ "INTERNAL ERROR. ~
                        A parameter declarator was split ~
                        contrary to its declared type, or vice versa.~%~@0"
                       (context-msg-param-declor
                         param-declor
                         (sts-split-state->dialect st))))
             (left-param-declor
               (c$::make-param-declor-nonabstract :declor left-declor
                                                  :info param-declor.info)))
          (retok (if right-declor? t nil)
                 left-param-declor
                 (if right-declor?
                     (c$::make-param-declor-nonabstract
                       :declor right-declor?
                       :info param-declor.info)
                   left-param-declor)
                 requested
                 st))
        :abstract
        (b* (((erp left-absdeclor right-absdeclor? requested st)
              (absdeclor-sts-split param-declor.declor splitp st)))
          (retok (if right-absdeclor? t nil)
                 (c$::make-param-declor-abstract
                  :declor left-absdeclor
                  :info param-declor.info)
                 (c$::make-param-declor-abstract
                  :declor (or right-absdeclor? left-absdeclor)
                  :info param-declor.info)
                 requested
                 st))
        :none
        (retok nil
               (param-declor-fix param-declor)
               (param-declor-fix param-declor)
               nil
               st)
        :ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")))
    :measure (param-declor-count param-declor))

  (define tyname-sts-split
    ((tyname tynamep)
     (st sts-split-statep))
    :guard (tyname-annop tyname)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-tyname tynamep)
                 (right-tyname tynamep)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a type name."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil (tyname-fix tyname) (tyname-fix tyname) st)
         ((tyname tyname) tyname)
         ((c$::type-vinfo info) tyname.info)
         ((mv erp splitp)
          (sts-check-type info.type st))
         ((when erp)
          (retmsg$ "~@0~%~@1"
                   erp
                   (context-msg-tyname tyname (sts-split-state->dialect st))))
         ((erp - left-specquals right-specquals specqual-requested st)
          (spec/qual-list-sts-split tyname.specquals nil st))
         ((erp left-declor? right-declor? declor-requested st)
          (absdeclor-option-sts-split tyname.declor? splitp st))
         ;; The target struct type may be referenced within a type name,
         ;; but not defined there:
         ;; a type name in an expression has no enclosing declaration list
         ;; that could receive a declaration of the right struct tag.
         ;; This also rejects a definition within the type name of
         ;; @('_Atomic'), @('typeof'), and @('_Alignas'),
         ;; which do occur within declarations,
         ;; and which could therefore be supported
         ;; by carrying the request through type names as well.
         ((when (or specqual-requested declor-requested))
          (retmsg$ "The split struct type may not be defined ~
                    within a type name.~%~@0"
                   (context-msg-tyname tyname
                                       (sts-split-state->dialect st)))))
      (retok splitp
             (c$::make-tyname :specquals left-specquals
                              :declor? left-declor?
                              :info tyname.info)
             (if splitp
                 (c$::make-tyname :specquals right-specquals
                                  :declor? (or right-declor? left-declor?)
                                  :info tyname.info)
               (tyname-fix tyname))
             st))
    :measure (tyname-count tyname))

  (define struni-spec-sts-split
    ((struni-spec struni-specp)
     (splitp booleanp)
     (forward-neededp booleanp)
     (enclosing-uid? c$::uid-optionp)
     (st sts-split-statep))
    :guard (struni-spec-annop struni-spec)
    :returns (mv (er? maybe-msgp)
                 (left-struni-spec struni-specp)
                 (right-struni-spec struni-specp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a struct or union specifier."
    :long
    (xdoc::topstring-p
     "When @('splitp') is @('t'),
      we are splitting a definition of the target struct type:
      the members are partitioned into
      the left and right struct or union specifiers,
      and the right specifier is named with
      the right struct type name from the state
      (unless the original specifier is anonymous).
      When @('splitp') is @('nil'),
      @('left-struni-spec') holds the result.
      The @('enclosing-uid?') is the unique identifier of this struct type
      when it is a (non-anonymous or anonymous) struct,
      and @('nil') when it is a union;
      it is used to split, in place, any members of splittable type
      (which are unsupported in unions).")
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          (struni-spec-fix struni-spec)
          (struni-spec-fix struni-spec)
          nil
          st)
         ((struni-spec struni-spec) struni-spec)
         ((erp attribs st)
          (attrib-spec-list-sts-split struni-spec.attribs st))
         ;; Blacklist for fresh right member names.
         ;; A split member is registered under, and promoted into,
         ;; the enclosing struct type identified by @('enclosing-uid?'),
         ;; so its fresh right name must avoid that struct type's full
         ;; member namespace (including promoted members).
         ;; We take it from the type completions when available;
         ;; otherwise (e.g. an untagged struct type, not in the completions)
         ;; we collect this specifier's own member names syntactically.
         (member-names
           (or (and enclosing-uid?
                    (sts-host-member-names enclosing-uid? st))
               (struct-declon-list-collect-member-names
                 struni-spec.members nil)))
         ((erp left-members right-members members-requested st)
          (struct-declon-list-sts-split splitp
                                        enclosing-uid?
                                        member-names
                                        struni-spec.members
                                        st))
         (left-struni-spec
           (c$::make-struni-spec :attribs attribs
                                 :name? struni-spec.name?
                                 :members left-members)))
      (retok left-struni-spec
             (if splitp
                 (c$::make-struni-spec
                   :attribs attribs
                   :name? (and struni-spec.name?
                               (sts-split-state->right-name st))
                   :members right-members)
               left-struni-spec)
             ;; When this is the definition of the tagged right struct type,
             ;; request a forward declaration of its tag before the enclosing
             ;; declaration.  A request from a nested struct definition among
             ;; the members is passed along as well.
             (or (and splitp
                      forward-neededp
                      struni-spec.name?
                      (consp struni-spec.members)
                      t)
                 members-requested)
             st))
    :measure (struni-spec-count struni-spec))

  (define struct-declon-sts-split
    ((struct-declon struct-declonp)
     (splitp booleanp)
     (enclosing-uid? c$::uid-optionp)
     (member-names ident-setp)
     (st sts-split-statep))
    :guard (struct-declon-annop struct-declon)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (inplacep booleanp)
                 (left-struct-declon struct-declonp)
                 (right-struct-declon struct-declonp)
                 (member-names$ ident-setp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a struct declaration."
    :long
    (xdoc::topstring
     (xdoc::p
      "When @('splitp') is @('t') and the struct declaration is a member,
       its declarators are routed to the left and right struct declarations
       based on the member names
       (unnamed members always go left;
       see @(tsee struct-declor-sts-rightp));
       a self-referential member of splittable type is instead duplicated,
       with its left and right types, across the two struct types;
       either side may end up with no declarators,
       in which case it should be discarded by the caller,
       except that a member declaration
       with no declarators in the first place
       (i.e. an anonymous struct/union member)
       is kept in the left struct declaration.
       The returned @('splitp') indicates whether such a split occurred.")
     (xdoc::p
      "When @('splitp') is @('nil') and the struct declaration is a member
       of splittable type, the member is split in place:
       the returned @('inplacep') is @('t'),
       and both the left and right struct declarations
       (the latter renaming the declarators and using the right struct type)
       are to be spliced into the single member list by the caller.
       This is only supported within a struct (@('enclosing-uid?') present),
       not within a union.
       The @('member-names') are the names already in use in the struct,
       used to choose fresh names for the right members;
       the returned @('member-names$') extends them with the names chosen."))
    (b* ((member-names (ident-set-fix member-names))
         (st (sts-split-state-fix st))
         ((reterr)
          nil
          nil
          (struct-declon-fix struct-declon)
          (struct-declon-fix struct-declon)
          member-names
          nil
           st))
      (struct-declon-case
        struct-declon
        :member
        (b* ( ;; An anonymous struct/union member (one with no declarators)
             ;; promotes its members into the enclosing struct type;
             ;; split members within it are registered under the enclosing
             ;; struct's unique identifier, not the anonymous struct's own.
             ((erp specquals-splitp left-specquals right-specquals
                   specqual-requested st)
              (spec/qual-list-sts-split
                struct-declon.specquals
                (sts-member-host-override struct-declon.declors enclosing-uid?)
                st))
             ((when specquals-splitp)
              ;; The member has the split struct type (possibly within arrays
              ;; or behind pointers).  In an ordinary containing struct,
              ;; split it in place and freshen the right member name.  In the
              ;; target struct itself, put one copy (with the same member
              ;; name) in each of the two resulting struct types.
              (b* (((unless enclosing-uid?)
                    (retmsg$ "The split struct type may not be ~
                              a member of a union.~%~@0"
                             (context-msg-struct-declon
                               struct-declon
                               (sts-split-state->dialect st))))
                   ((erp left-declors right-declors member-names st)
                    (sts-split-member-declors struct-declon.declors
                                              enclosing-uid?
                                              (not splitp)
                                              member-names
                                              st))
                   ((erp attribs st)
                    (attrib-spec-list-sts-split struct-declon.attribs st)))
                (retok (mbe :logic (and splitp t) :exec splitp)
                       (not splitp)
                       (c$::make-struct-declon-member
                         :extension struct-declon.extension
                         :specquals left-specquals
                         :declors left-declors
                         :attribs attribs)
                       (c$::make-struct-declon-member
                         :extension struct-declon.extension
                         :specquals right-specquals
                         :declors right-declors
                         :attribs attribs)
                       member-names
                       specqual-requested
                       st)))
             ((erp left-declors right-declors declor-requested st)
              (struct-declor-list-sts-split splitp struct-declon.declors st))
             ((erp attribs st)
              (attrib-spec-list-sts-split struct-declon.attribs st))
             (left-struct-declon
               (c$::make-struct-declon-member
                 :extension struct-declon.extension
                 :specquals left-specquals
                 :declors left-declors
                 :attribs attribs)))
          (retok (and splitp t)
                 nil
                 left-struct-declon
                 (if splitp
                     (c$::make-struct-declon-member
                       :extension struct-declon.extension
                       :specquals left-specquals
                       :declors right-declors
                       :attribs attribs)
                   left-struct-declon)
                 member-names
                 (or specqual-requested declor-requested)
                 st))
        :statassert
        (b* (((when splitp)
              (retmsg$ "Static assertions are not supported ~
                        within a split structure type.~%~@0"
                       (context-msg-struct-declon
                         struct-declon
                         (sts-split-state->dialect st))))
             ((erp statassert st)
              (statassert-sts-split struct-declon.statassert st))
             (new-struct-declon
               (c$::make-struct-declon-statassert :statassert statassert)))
          (retok nil nil new-struct-declon new-struct-declon member-names nil st))
        :empty
        (retok nil
               nil
               (struct-declon-fix struct-declon)
               (struct-declon-fix struct-declon)
               member-names
               nil
               st)))
    :measure (struct-declon-count struct-declon))

  (define struct-declon-list-sts-split
    ((splitp booleanp)
     (enclosing-uid? c$::uid-optionp)
     (member-names ident-setp)
     (struct-declons struct-declon-listp)
     (st sts-split-statep))
    :guard (struct-declon-list-annop struct-declons)
    :returns (mv (er? maybe-msgp)
                 (left-struct-declon-list struct-declon-listp)
                 (right-struct-declon-list struct-declon-listp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a struct declaration list."
    :long
    (xdoc::topstring-p
     "When @('splitp') is @('t'),
      member declarations whose declarators
      were all routed to the other side are dropped.
      When a member of splittable type is split in place
      (see @(tsee struct-declon-sts-split)),
      both resulting member declarations are spliced into the (single) result.
      The @('member-names') of the struct are threaded through,
      extended with the right member names as they are chosen.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil
           st)
         ((when (endp struct-declons))
          (retok nil nil nil st))
         ((erp dsplitp inplacep left-struct-declon right-struct-declon
               member-names first-requested st)
          (struct-declon-sts-split (car struct-declons)
                                   splitp enclosing-uid? member-names st))
         ((erp left-rest right-rest rest-requested st)
          (struct-declon-list-sts-split splitp enclosing-uid? member-names
                                        (cdr struct-declons) st))
         (requested (or first-requested rest-requested))
         ((when inplacep)
          (retok (cons left-struct-declon
                       (cons right-struct-declon left-rest))
                 right-rest
                 requested
                 st))
         ((unless dsplitp)
          (retok (cons left-struct-declon left-rest)
                 (cons right-struct-declon right-rest)
                 requested
                 st))
         (orig-emptyp
           (and (struct-declon-case (car struct-declons) :member)
                (atom (c$::struct-declon-member->declors
                        (car struct-declons)))))
         (left-emptyp
           (and (not orig-emptyp)
                (struct-declon-case left-struct-declon :member)
                (atom (c$::struct-declon-member->declors
                        left-struct-declon))))
         (right-emptyp
           (and (struct-declon-case right-struct-declon :member)
                (atom (c$::struct-declon-member->declors
                        right-struct-declon)))))
      (retok (if left-emptyp
                 left-rest
               (cons left-struct-declon left-rest))
             (if right-emptyp
                 right-rest
               (cons right-struct-declon right-rest))
             requested
             st))
    :measure (struct-declon-list-count struct-declons))

  (define struct-declor-sts-split
    ((struct-declor struct-declorp)
     (splitp booleanp)
     (st sts-split-statep))
    :guard (struct-declor-annop struct-declor)
    :returns (mv (er? maybe-msgp)
                 (rightp booleanp)
                 (left-struct-declor struct-declorp)
                 (right-struct-declor struct-declorp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a struct declarator."
    :long
    (xdoc::topstring-p
     "When @('splitp') is @('t'),
      the struct declarator is routed to either @('left-struct-declor') or
      @('right-struct-declor') based on the member name;
      @('rightp') in the return indicates which.
      When @('splitp') is @('nil'), @('left-struct-declor') holds the result.")
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil
          (struct-declor-fix struct-declor)
          (struct-declor-fix struct-declor)
          nil
           st)
         ((struct-declor struct-declor) struct-declor)
         ((erp left-declor? right-declor? requested st)
          (declor-option-sts-split struct-declor.declor? nil nil st))
         ((when right-declor?)
          (retmsg$ "INTERNAL ERROR. ~
                    A structure declarator was unexpectedly split.~%~@0"
                   (context-msg-struct-declor struct-declor
                                              (sts-split-state->dialect st))))
         ((erp left-expr? right-expr? st)
          (const-expr-option-sts-split struct-declor.expr? st))
         ((when right-expr?)
          (retmsg$ "Splits are not supported in bit-field widths.~%~@0"
                   (context-msg-struct-declor struct-declor
                                              (sts-split-state->dialect st))))
         (new-struct-declor (c$::make-struct-declor :declor? left-declor?
                                                    :expr? left-expr?
                                                    :info struct-declor.info))
         ((unless splitp)
          (retok nil new-struct-declor new-struct-declor requested st))
         (rightp (struct-declor-sts-rightp new-struct-declor st)))
      (retok rightp new-struct-declor new-struct-declor requested st))
    :measure (struct-declor-count struct-declor))

  (define struct-declor-list-sts-split
    ((splitp booleanp)
     (struct-declors struct-declor-listp)
     (st sts-split-statep))
    :guard (struct-declor-list-annop struct-declors)
    :returns (mv (er? maybe-msgp)
                 (left-struct-declor-list struct-declor-listp)
                 (right-struct-declor-list struct-declor-listp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a struct declarator list."
    :long
    (xdoc::topstring-p
     "When @('splitp') is @('t'),
      each struct declarator is routed to either the left or right list
      based on the member name.
      When @('splitp') is @('nil'),
      both lists hold the same transformed struct declarators.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil
           st)
         ((when (endp struct-declors))
          (retok nil nil nil st))
         ((erp rightp left-struct-declor right-struct-declor first-requested st)
          (struct-declor-sts-split (car struct-declors) splitp st))
         ((erp left-rest right-rest rest-requested st)
          (struct-declor-list-sts-split splitp (cdr struct-declors) st))
         (requested (or first-requested rest-requested)))
      (cond ((not splitp)
             (retok (cons left-struct-declor left-rest)
                    (cons right-struct-declor right-rest)
                    requested
                    st))
            (rightp
             (retok left-rest
                    (cons right-struct-declor right-rest)
                    requested
                    st))
            (t
             (retok (cons left-struct-declor left-rest)
                    right-rest
                    requested
                    st))))
    :measure (struct-declor-list-count struct-declors))

  (define enum-spec-sts-split
    ((enum-spec enum-specp)
     (st sts-split-statep))
    :guard (enum-spec-annop enum-spec)
    :returns (mv (er? maybe-msgp)
                 (enum-spec$ enum-specp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an enumeration specifier."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (enum-spec-fix enum-spec) st)
         ((enum-spec enum-spec) enum-spec)
         ((erp attribs st)
          (attrib-spec-list-sts-split enum-spec.attribs st))
         ((erp enumers st)
          (enumer-list-sts-split enum-spec.enumers st)))
      (retok (c$::change-enum-spec enum-spec
                                   :attribs attribs
                                   :enumers enumers)
             st))
    :measure (enum-spec-count enum-spec))

  (define enumer-sts-split
    ((enumer enumerp)
     (st sts-split-statep))
    :guard (enumer-annop enumer)
    :returns (mv (er? maybe-msgp)
                 (enumer$ enumerp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an enumerator."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (enumer-fix enumer) st)
         ((enumer enumer) enumer)
         ((erp left-value? right-value? st)
          (const-expr-option-sts-split enumer.value? st))
         ((when right-value?)
          (retmsg$ "Splits are not supported in enumerator values.~%~@0"
                   (context-msg-enumer enumer (sts-split-state->dialect st)))))
      (retok (c$::change-enumer enumer :value? left-value?) st))
    :measure (enumer-count enumer))

  (define enumer-list-sts-split
    ((enumers enumer-listp)
     (st sts-split-statep))
    :guard (enumer-list-annop enumers)
    :returns (mv (er? maybe-msgp)
                 (enumers$ enumer-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an enumerator list."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (enumer-list-fix enumers) st)
         ((when (endp enumers))
          (retok nil st))
         ((erp head st)
          (enumer-sts-split (car enumers) st))
         ((erp rest st)
          (enumer-list-sts-split (cdr enumers) st)))
      (retok (cons head rest) st))
    :measure (enumer-list-count enumers))

  (define statassert-sts-split
    ((statassert statassertp)
     (st sts-split-statep))
    :guard (statassert-annop statassert)
    :returns (mv (er? maybe-msgp)
                 (statassert$ statassertp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a static assertion."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (statassert-fix statassert) st)
         ((statassert statassert) statassert)
         ((erp left-test right-test? st)
          (const-expr-sts-split statassert.test st))
         ((when right-test?)
          (retmsg$ "Splits are not supported in static assertions.~%~@0"
                   (context-msg-statassert statassert
                                           (sts-split-state->dialect st)))))
      (retok (c$::change-statassert statassert :test left-test) st))
    :measure (statassert-count statassert))

  (define attrib-list-sts-split
    ((attribs c$::attrib-listp)
     (st sts-split-statep))
    :guard (c$::attrib-list-annop attribs)
    :returns (mv (er? maybe-msgp)
                 (attribs$ c$::attrib-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a GCC attribute list."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::attrib-list-fix attribs) st)
         ((when (endp attribs))
          (retok nil st))
         ((erp head st)
          (attrib-sts-split (car attribs) st))
         ((erp rest st)
          (attrib-list-sts-split (cdr attribs) st)))
      (retok (cons head rest) st))
    :measure (c$::attrib-list-count attribs))

  (define attrib-spec-sts-split
    ((attrib-spec c$::attrib-specp)
     (st sts-split-statep))
    :guard (c$::attrib-spec-annop attrib-spec)
    :returns (mv (er? maybe-msgp)
                 (attrib-spec$ c$::attrib-specp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a GCC attribute specifier."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::attrib-spec-fix attrib-spec) st)
         ((erp attribs st)
          (attrib-list-sts-split (c$::attrib-spec->attribs attrib-spec) st)))
      (retok (c$::change-attrib-spec attrib-spec :attribs attribs) st))
    :measure (c$::attrib-spec-count attrib-spec))

  (define attrib-spec-list-sts-split
    ((attrib-specs attrib-spec-listp)
     (st sts-split-statep))
    :guard (c$::attrib-spec-list-annop attrib-specs)
    :returns (mv (er? maybe-msgp)
                 (attrib-specs$ attrib-spec-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a GCC attribute specifier list."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::attrib-spec-list-fix attrib-specs) st)
         ((when (endp attrib-specs))
          (retok nil st))
         ((erp head st)
          (attrib-spec-sts-split (car attrib-specs) st))
         ((erp rest st)
          (attrib-spec-list-sts-split (cdr attrib-specs) st)))
      (retok (cons head rest) st))
    :measure (c$::attrib-spec-list-count attrib-specs))

  (define init-declor-sts-split
    ((init-declor init-declorp)
     (st sts-split-statep))
    :guard (init-declor-annop init-declor)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-init-declor init-declorp)
                 (right-init-declor init-declorp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an initializer declarator."
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil
          (init-declor-fix init-declor)
          (init-declor-fix init-declor)
          nil
           st)
         ((init-declor init-declor) init-declor)
         ((c$::init-declor-vinfo info) init-declor.info)
         ((mv erp type-splitp)
          (sts-check-type info.type st))
         ((when erp)
          (retmsg$ "~@0~%~@1"
                   erp
                   (context-msg-init-declor init-declor
                                            (sts-split-state->dialect st))))
         (splitp type-splitp)
         ((when (and splitp init-declor.asm?))
          (retmsg$ "Splits are not supported alongside ~
                    assembler name specifiers.~%~@0"
                   (context-msg-init-declor init-declor
                                            (sts-split-state->dialect st))))
         ((erp left-declor right-declor? requested st)
          (declor-sts-split init-declor.declor
                            splitp
                            (and splitp info.uid)
                            st))
         ((when (xor splitp right-declor?))
          (retmsg$ "INTERNAL ERROR. ~
                    An initializer declarator was split ~
                    contrary to its declared type, or vice versa.~%~@0"
                   (context-msg-init-declor init-declor
                                            (sts-split-state->dialect st))))
         ((erp attribs st)
          (attrib-spec-list-sts-split init-declor.attribs st))
         ((erp left-initer? right-initer? st)
          (initer-option-sts-split init-declor.initer? splitp info.type st))
         ((when (and right-initer? (not splitp)))
          (retmsg$ "INTERNAL ERROR. ~
                    The initializer of an initializer declarator was split ~
                    contrary to its declared type.~%~@0"
                   (context-msg-init-declor init-declor
                                            (sts-split-state->dialect st))))
         ((when (and splitp left-initer? (not right-initer?)))
          (retmsg$ "Failed to split the initializer of ~
                    an initializer declarator of splittable type.~%~@0"
                   (context-msg-init-declor init-declor
                                            (sts-split-state->dialect st))))
         (left-init-declor
           (c$::make-init-declor :declor left-declor
                                 :asm? init-declor.asm?
                                 :attribs attribs
                                 :initer? left-initer?
                                 :info init-declor.info)))
      (retok splitp
             left-init-declor
             (if (and splitp right-declor?)
                 (c$::make-init-declor :declor right-declor?
                                       :asm? nil
                                       :attribs attribs
                                       :initer? right-initer?
                                       :info init-declor.info)
               left-init-declor)
             requested
             st))
    :measure (init-declor-count init-declor))

  (define init-declor-list-sts-split
    ((init-declors init-declor-listp)
     (st sts-split-statep))
    :guard (init-declor-list-annop init-declors)
    :returns (mv (er? maybe-msgp)
                 (left-init-declor-list init-declor-listp)
                 (right-init-declor-list init-declor-listp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform an initializer declarator list."
    :long
    (xdoc::topstring-p
     "The left list holds the transformed initializer declarators;
      the right list holds the right counterparts
      of just those initializer declarators which split.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil nil nil st)
         ((when (endp init-declors))
          (retok nil nil nil st))
         ((erp isplitp left-init-declor right-init-declor first-requested st)
          (init-declor-sts-split (car init-declors) st))
         ((erp left-rest right-rest rest-requested st)
          (init-declor-list-sts-split (cdr init-declors) st)))
      (retok (cons left-init-declor left-rest)
             (if isplitp
                 (cons right-init-declor right-rest)
               right-rest)
             (or first-requested rest-requested)
             st))
    :measure (init-declor-list-count init-declors))

  (define declon-sts-split
    ((declon declonp)
     (st sts-split-statep))
    :guard (declon-annop declon)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-declon declonp)
                 (right-declon declonp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a declaration."
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil (declon-fix declon) (declon-fix declon) nil st))
      (declon-case
        declon
        :declon
        ;; The declarators are processed before the specifiers
        ;; to determine whether the declaration splits.
        ;; The declaration also splits when the specifiers split,
        ;; i.e. when they include a type specifier
        ;; denoting the target struct type,
        ;; even if there are no declarators.
        (b* (((erp left-declors right-declors declors-requested st)
              (init-declor-list-sts-split declon.declors st))
             (declors-splitp (and (consp right-declors) t))
             ((erp specs-splitp left-specs right-specs specs-requested st)
              (decl-spec-list-sts-split declon.specs st))
             (requested (or specs-requested declors-requested))
             (splitp (or declors-splitp specs-splitp))
             (left-declon
               (c$::make-declon-declon :extension declon.extension
                                       :specs left-specs
                                       :declors left-declors)))
          (retok splitp
                 left-declon
                 (if splitp
                     (c$::make-declon-declon :extension declon.extension
                                             :specs right-specs
                                             :declors right-declors)
                   left-declon)
                 requested
                 st))
        :statassert
        (b* (((erp statassert st)
              (statassert-sts-split declon.statassert st))
             (new-declon (c$::make-declon-statassert :statassert statassert)))
          (retok nil new-declon new-declon nil st))))
    :measure (declon-count declon))

  (define label-sts-split
    ((label labelp)
     (st sts-split-statep))
    :guard (label-annop label)
    :returns (mv (er? maybe-msgp)
                 (label$ labelp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a label."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (label-fix label) st))
      (label-case
        label
        :name
        (b* (((erp attribs st)
              (attrib-spec-list-sts-split label.attribs st)))
          (retok (make-label-name :name label.name :attribs attribs) st))
        :casexpr
        (b* (((erp left-expr right-expr? st)
              (const-expr-sts-split label.expr st))
             ((when right-expr?)
              (retmsg$ "Splits are not supported in case labels.~%~@0"
                       (context-msg-label label
                                          (sts-split-state->dialect st))))
             ((erp left-range? right-range? st)
              (const-expr-option-sts-split label.range? st))
             ((when right-range?)
              (retmsg$ "Splits are not supported in case labels.~%~@0"
                       (context-msg-label label
                                          (sts-split-state->dialect st)))))
          (retok (make-label-casexpr :expr left-expr :range? left-range?) st))
        :default (retok (label-fix label) st)))
    :measure (label-count label))

  (define stmt-sts-split
    ((stmt stmtp)
     (st sts-split-statep))
    :guard (stmt-annop stmt)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-stmt stmtp)
                 (right-stmt stmtp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a statement."
    :long
    (xdoc::topstring-p
     "Only expression statements (and labeled statements wrapping them)
      propagate splits upward, to be spliced into
      the surrounding block item list.
      A split branch or body of a selection or iteration statement
      is absorbed into a compound statement.
      Splits in control positions
      (tests, @('goto') label expressions, @('return') expressions,
      and @('for') loop initializers and update expressions)
      are not supported.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) nil (stmt-fix stmt) (stmt-fix stmt) nil st))
      (stmt-case
        stmt
        :labeled
        (b* (((erp label st)
              (label-sts-split stmt.label st))
             ((erp ssplitp left-inner right-inner inner-requested st)
              (stmt-sts-split stmt.stmt st))
             (left-stmt (c$::make-stmt-labeled :label label
                                               :stmt left-inner)))
          (retok ssplitp
                 left-stmt
                 (if ssplitp right-inner left-stmt)
                 inner-requested
                 st))
        :compound
        (b* (((erp comp-stmt st)
              (comp-stmt-sts-split stmt.stmt st))
             (new-stmt (c$::make-stmt-compound :stmt comp-stmt)))
          (retok nil new-stmt new-stmt nil st))
        :expr
        (b* (((erp left-expr? right-expr? st)
              (expr-option-sts-split stmt.expr? st))
             (left-stmt (c$::make-stmt-expr :expr? left-expr?
                                            :info stmt.info)))
          (retok (if right-expr? t nil)
                 left-stmt
                 (if right-expr?
                     (c$::make-stmt-expr :expr? right-expr?
                                         :info stmt.info)
                   left-stmt)
                 nil
                 st))
        :null-attrib
        (b* (((erp attrib st)
              (attrib-spec-sts-split stmt.attrib st))
             (new-stmt (c$::make-stmt-null-attrib :attrib attrib)))
          (retok nil new-stmt new-stmt nil st))
        :if
        (b* (((erp left-test right-test? st)
              (expr-sts-split stmt.test st))
             ((when right-test?)
              (retmsg$ "Splits are not supported in if tests.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp tsplitp left-then right-then then-requested st)
              (stmt-sts-split stmt.then st))
             (then (if tsplitp
                       (stmts-to-compound left-then right-then)
                     left-then))
             (new-stmt (c$::make-stmt-if :test left-test :then then)))
          (retok nil new-stmt new-stmt then-requested st))
        :ifelse
        (b* (((erp left-test right-test? st)
              (expr-sts-split stmt.test st))
             ((when right-test?)
              (retmsg$ "Splits are not supported in if tests.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp tsplitp left-then right-then then-requested st)
              (stmt-sts-split stmt.then st))
             (then (if tsplitp
                       (stmts-to-compound left-then right-then)
                     left-then))
             ((erp esplitp left-else right-else else-requested st)
              (stmt-sts-split stmt.else st))
             (else (if esplitp
                       (stmts-to-compound left-else right-else)
                     left-else))
             (new-stmt (c$::make-stmt-ifelse :test left-test
                                             :then then
                                             :else else)))
          (retok nil new-stmt new-stmt (or then-requested else-requested) st))
        :switch
        (b* (((erp left-target right-target? st)
              (expr-sts-split stmt.target st))
             ((when right-target?)
              (retmsg$ "Splits are not supported in switch targets.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp bsplitp left-body right-body body-requested st)
              (stmt-sts-split stmt.body st))
             (body (if bsplitp
                       (stmts-to-compound left-body right-body)
                     left-body))
             (new-stmt (c$::make-stmt-switch :target left-target
                                             :body body)))
          (retok nil new-stmt new-stmt body-requested st))
        :while
        (b* (((erp left-test right-test? st)
              (expr-sts-split stmt.test st))
             ((when right-test?)
              (retmsg$ "Splits are not supported in loop tests.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp bsplitp left-body right-body body-requested st)
              (stmt-sts-split stmt.body st))
             (body (if bsplitp
                       (stmts-to-compound left-body right-body)
                     left-body))
             (new-stmt (c$::make-stmt-while :test left-test :body body)))
          (retok nil new-stmt new-stmt body-requested st))
        :dowhile
        (b* (((erp bsplitp left-body right-body body-requested st)
              (stmt-sts-split stmt.body st))
             (body (if bsplitp
                       (stmts-to-compound left-body right-body)
                     left-body))
             ((erp left-test right-test? st)
              (expr-sts-split stmt.test st))
             ((when right-test?)
              (retmsg$ "Splits are not supported in loop tests.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             (new-stmt (c$::make-stmt-dowhile :body body :test left-test)))
          (retok nil new-stmt new-stmt body-requested st))
        :for-expr
        (b* (((erp left-init? right-init? st)
              (expr-option-sts-split stmt.init st))
             ((when right-init?)
              (retmsg$ "Splits are not supported in for loop initializers.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp left-test? right-test? st)
              (expr-option-sts-split stmt.test st))
             ((when right-test?)
              (retmsg$ "Splits are not supported in loop tests.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp left-next? right-next? st)
              (expr-option-sts-split stmt.next st))
             ((when right-next?)
              (retmsg$ "Splits are not supported in ~
                        for loop update expressions.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp bsplitp left-body right-body body-requested st)
              (stmt-sts-split stmt.body st))
             (body (if bsplitp
                       (stmts-to-compound left-body right-body)
                     left-body))
             (new-stmt (c$::make-stmt-for-expr :init left-init?
                                               :test left-test?
                                               :next left-next?
                                               :body body)))
          (retok nil new-stmt new-stmt body-requested st))
        :for-declon
        (b* (((erp dsplitp left-init ?right-init requested st)
              (declon-sts-split stmt.init st))
             ((when dsplitp)
              (retmsg$ "Splits are not supported in for loop initializers.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp left-test? right-test? st)
              (expr-option-sts-split stmt.test st))
             ((when right-test?)
              (retmsg$ "Splits are not supported in loop tests.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp left-next? right-next? st)
              (expr-option-sts-split stmt.next st))
             ((when right-next?)
              (retmsg$ "Splits are not supported in ~
                        for loop update expressions.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             ((erp bsplitp left-body right-body body-requested st)
              (stmt-sts-split stmt.body st))
             (body (if bsplitp
                       (stmts-to-compound left-body right-body)
                     left-body))
             (new-stmt (c$::make-stmt-for-declon :init left-init
                                                 :test left-test?
                                                 :next left-next?
                                                 :body body)))
          (retok nil new-stmt new-stmt
                 (or requested body-requested)
                 st))
        :for-ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")
        :goto
        (retok nil (stmt-fix stmt) (stmt-fix stmt) nil st)
        :gotoe
        (b* (((erp left-label right-label? st)
              (expr-sts-split stmt.label st))
             ((when right-label?)
              (retmsg$ "Splits are not supported in ~
                        goto label expressions.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             (new-stmt (c$::make-stmt-gotoe :label left-label)))
          (retok nil new-stmt new-stmt nil st))
        :continue
        (retok nil (stmt-fix stmt) (stmt-fix stmt) nil st)
        :break
        (retok nil (stmt-fix stmt) (stmt-fix stmt) nil st)
        :return
        (b* (((erp left-expr? right-expr? st)
              (expr-option-sts-split stmt.expr? st))
             ((when right-expr?)
              (retmsg$ "Splits are not supported in return statements.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             (new-stmt (c$::make-stmt-return :expr? left-expr?
                                             :info stmt.info)))
          (retok nil new-stmt new-stmt nil st))
        :return-attrib
        (b* (((erp attrib st)
              (attrib-spec-sts-split stmt.attrib st))
             ((erp left-expr right-expr? st)
              (expr-sts-split stmt.expr st))
             ((when right-expr?)
              (retmsg$ "Splits are not supported in return statements.~%~@0"
                       (context-msg-stmt stmt (sts-split-state->dialect st))))
             (new-stmt (c$::make-stmt-return-attrib :attrib attrib
                                                    :expr left-expr)))
          (retok nil new-stmt new-stmt nil st))
        :asm
        (b* ((st (sts-split-state-add-warning
                   (msg$ "Not transforming assembler statement.~%~@0"
                         (context-msg-stmt stmt (sts-split-state->dialect st)))
                   st)))
          (retok nil (stmt-fix stmt) (stmt-fix stmt) nil st))))
    :measure (stmt-count stmt))

  (define comp-stmt-sts-split
    ((comp-stmt comp-stmtp)
     (st sts-split-statep))
    :guard (comp-stmt-annop comp-stmt)
    :returns (mv (er? maybe-msgp)
                 (comp-stmt$ comp-stmtp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a compound statement."
    (b* ((st (sts-split-state-fix st))
         ((reterr) (c$::comp-stmt-fix comp-stmt) st)
         ((erp items st)
          (block-item-list-sts-split (c$::comp-stmt->items comp-stmt) st)))
      (retok (c$::change-comp-stmt comp-stmt :items items) st))
    :measure (comp-stmt-count comp-stmt))

  (define block-item-sts-split
    ((block-item block-itemp)
     (st sts-split-statep))
    :guard (block-item-annop block-item)
    :returns (mv (er? maybe-msgp)
                 (splitp booleanp)
                 (left-block-item block-itemp)
                 (right-block-item block-itemp)
                 (requested booleanp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a block item."
    (b* ((st (sts-split-state-fix st))
         ((reterr)
          nil (block-item-fix block-item) (block-item-fix block-item) nil st))
      (block-item-case
        block-item
        :declon
        (b* (((erp dsplitp left-declon right-declon requested st)
              (declon-sts-split block-item.declon st))
             (left-block-item
               (c$::make-block-item-declon :declon left-declon
                                           :info block-item.info)))
          (retok dsplitp
                 left-block-item
                 (if dsplitp
                     (c$::make-block-item-declon :declon right-declon
                                                 :info block-item.info)
                   left-block-item)
                 requested
                 st))
        :stmt
        (b* (((erp ssplitp left-stmt right-stmt stmt-requested st)
              (stmt-sts-split block-item.stmt st))
             (left-block-item
               (c$::make-block-item-stmt :stmt left-stmt
                                         :info block-item.info)))
          (retok ssplitp
                 left-block-item
                 (if ssplitp
                     (c$::make-block-item-stmt :stmt right-stmt
                                               :info block-item.info)
                   left-block-item)
                 stmt-requested
                 st))
        :ambig
        (retmsg$ "Ambiguous ASTs are unsupported.")))
    :measure (block-item-count block-item))

  (define block-item-list-sts-split
    ((block-items block-item-listp)
     (st sts-split-statep))
    :guard (block-item-list-annop block-items)
    :returns (mv (er? maybe-msgp)
                 (block-items$ block-item-listp)
                 (st$ sts-split-statep))
    :parents (sts-split)
    :short "Transform a block item list."
    :long
    (xdoc::topstring-p
     "Splits within block items are spliced in-place.")
    (b* ((st (sts-split-state-fix st))
         ((reterr) (block-item-list-fix block-items) st)
         ((when (endp block-items))
          (retok nil st))
         ((erp splitp left right requested st)
          (block-item-sts-split (car block-items) st))
         ((erp rest st)
          (block-item-list-sts-split (cdr block-items) st))
         (items (if splitp (list left right) (list left)))
         ;; A request from this item is satisfied here, by declaring the tag
         ;; of the right struct type ahead of the item that mentions it.
         (items (if requested
                    (cons (c$::make-block-item-declon
                            :declon (sts-right-forward-declon
                                      (sts-split-state->right-name st)))
                          items)
                  items)))
      (retok (append items rest) st))
    :measure (block-item-list-count block-items))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable xor))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define fundef-sts-split
  ((fundef fundefp)
   (st sts-split-statep))
  :guard (c$::fundef-annop fundef)
  :returns (mv (er? maybe-msgp)
               (fundef$ fundefp)
               (requested booleanp)
               (st$ sts-split-statep))
  :short "Transform a function definition."
  :long
  (xdoc::topstring-p
   "A definition of the right struct type inside a parameter list
    of the function declarator cannot be preceded by a declaration of
    its tag within the declarator itself,
    so the request is passed to the enclosing translation item.")
  (b* ((st (sts-split-state-fix st))
       ((reterr) (c$::fundef-fix fundef) nil st)
       ((fundef fundef) fundef)
       ((when fundef.declons)
        (retmsg$ "K&R-style function definitions are not supported.~%~@0"
                 (context-msg-fundef fundef (sts-split-state->dialect st))))
       ((erp specs-splitp left-specs - specs-requested st)
        (decl-spec-list-sts-split fundef.specs st))
       ((when specs-splitp)
        (retmsg$ "The split struct type is not supported in ~
                  the return type of a function definition.~%~@0"
                 (context-msg-fundef fundef (sts-split-state->dialect st))))
       ((erp left-declor right-declor? declor-requested st)
        (declor-sts-split fundef.declor nil nil st))
       ((when right-declor?)
        (retmsg$ "INTERNAL ERROR. ~
                  A function declarator was unexpectedly split.~%~@0"
                 (context-msg-fundef fundef (sts-split-state->dialect st))))
       ((erp attribs st)
        (attrib-spec-list-sts-split fundef.attribs st))
       ((erp body st)
        (comp-stmt-sts-split fundef.body st)))
    (retok (c$::make-fundef :extension fundef.extension
                            :specs left-specs
                            :declor left-declor
                            :asm? fundef.asm?
                            :attribs attribs
                            :declons nil
                            :body body
                            :info fundef.info)
           (or specs-requested declor-requested)
           st)))

(define ext-declon-sts-split
  ((ext-declon ext-declonp)
   (st sts-split-statep))
  :guard (c$::ext-declon-annop ext-declon)
  :returns (mv (er? maybe-msgp)
               (splitp booleanp)
               (left-ext-declon ext-declonp)
               (right-ext-declon ext-declonp)
               (requested booleanp)
               (st$ sts-split-statep))
  :short "Transform an external declaration."
  (b* ((st (sts-split-state-fix st))
       ((reterr)
        nil
        (c$::ext-declon-fix ext-declon)
        (c$::ext-declon-fix ext-declon)
        nil
           st))
    (ext-declon-case
      ext-declon
      :fundef
      (b* (((erp fundef requested st)
            (fundef-sts-split ext-declon.fundef st))
           (new-ext-declon (c$::make-ext-declon-fundef :fundef fundef)))
        (retok nil new-ext-declon new-ext-declon requested st))
      :declon
      (b* (((erp dsplitp left-declon right-declon requested st)
            (declon-sts-split ext-declon.declon st))
           (left-ext-declon (c$::make-ext-declon-declon :declon left-declon)))
        (retok dsplitp
               left-ext-declon
               (if dsplitp
                   (c$::make-ext-declon-declon :declon right-declon)
                 left-ext-declon)
               requested
               st))
      :empty
      (retok nil
             (c$::ext-declon-fix ext-declon)
             (c$::ext-declon-fix ext-declon)
             nil
             st)
      :asm
      (b* ((st (sts-split-state-add-warning
                 (msg$ "Not transforming assembler statement.~%~@0"
                       (context-msg-asm-stmt ext-declon.stmt
                                             (sts-split-state->dialect st)))
                 st)))
        (retok nil
               (c$::ext-declon-fix ext-declon)
               (c$::ext-declon-fix ext-declon)
               nil
               st)))))

(define trans-item-sts-split
  ((item trans-itemp)
   (st sts-split-statep))
  :guard (c$::trans-item-annop item)
  :returns (mv (er? maybe-msgp)
               (items trans-item-listp)
               (st$ sts-split-statep))
  :short "Transform a translation item."
  :long
  (xdoc::topstring-p
   "An external declaration which splits
    becomes two translation items.")
  (b* ((st (sts-split-state-fix st))
       ((reterr) nil st))
    (trans-item-case
      item
      :declon
      (b* (((erp splitp left-ext-declon right-ext-declon requested st)
            (ext-declon-sts-split item.declon st))
           (declons (if splitp
                        (list left-ext-declon right-ext-declon)
                      (list left-ext-declon)))
           ;; A request from this item is satisfied here, by declaring the
           ;; tag of the right struct type ahead of the item that mentions it.
           (declons (if requested
                        (cons (c$::make-ext-declon-declon
                                :declon (sts-right-forward-declon
                                          (sts-split-state->right-name st)))
                              declons)
                      declons)))
        (retok (c$::trans-item-list-declon declons)
               st))
      :include (retmsg$ "#include directives are not supported.")
      :define (retmsg$ "#define directives are not supported.")
      :undef (retmsg$ "#undef directives are not supported.")
      :cond (retmsg$ "Conditional directives are not supported.")
      :line-comment (retok (list (trans-item-fix item)) st)))
  ///

  (more-returns
   (items true-listp
          :rule-classes :type-prescription
          :hints (("Goal"
                   :use trans-item-listp-of-trans-item-sts-split.items
                   :in-theory
                   '(c$::true-listp-when-trans-item-listp-compound-recognizer))))))

(define trans-item-list-sts-split
  ((items trans-item-listp)
   (st sts-split-statep))
  :guard (c$::trans-item-list-annop items)
  :returns (mv (er? maybe-msgp)
               (items$ trans-item-listp)
               (st$ sts-split-statep))
  :short "Transform a translation item list."
  (b* ((st (sts-split-state-fix st))
       ((reterr) nil st)
       ((when (endp items))
        (retok nil st))
       ((erp first-items st)
        (trans-item-sts-split (car items) st))
       ((erp rest-items st)
        (trans-item-list-sts-split (cdr items) st)))
    (retok (append first-items rest-items) st)))

(define trans-unit-sts-split
  ((tunit trans-unitp)
   (st sts-split-statep))
  :guard (c$::trans-unit-annop tunit)
  :returns (mv (er? maybe-msgp)
               (tunit$ trans-unitp)
               (st$ sts-split-statep))
  :short "Transform a translation unit."
  (b* ((st (sts-split-state-fix st))
       ((reterr) (c$::irr-trans-unit) st)
       ((trans-unit tunit) tunit)
       ((erp items st)
        (trans-item-list-sts-split tunit.items st)))
    (retok (make-trans-unit :items items :info tunit.info) st)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-find-tag-info-in-valid-table
  ((tag identp)
   (table c$::valid-tablep))
  :returns (mv (er? maybe-msgp)
               (info? c$::valid-tag-info-optionp
                      :hints
                      (("Goal"
                        :in-theory (enable c$::valid-tag-info-optionp)))))
  :short "Find the validation information of a tag
          in the file scope of a validation table."
  :long
  (xdoc::topstring-p
   "We return @('nil') if the tag is not found at file scope.
    This benign case, in which callers may wish to look elsewhere,
    is distinguished from more serious errors,
    namely ill-formed validation tables,
    which are signaled with an error message.")
  (b* (((reterr) nil)
       (scopes (c$::valid-table->scopes table))
       ((when (endp scopes))
        (retmsg$ "Ill-formed validation table: no scope found."))
       ((unless (endp (rest scopes)))
        (retmsg$ "Ill-formed validation table: ~
                  more than one scope found: ~x0"
                 scopes))
       (scope (first scopes))
       (info? (tmap::lookup (c$::ident-fix tag)
                            (c$::valid-scope->tag scope))))
    (retok info?)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-find-struct-type-in-valid-table
  ((tag? ident-optionp)
   (typedef-name? ident-optionp)
   (table c$::valid-tablep))
  :guard (or tag? typedef-name?)
  :returns (mv (er? maybe-msgp)
               (type? c$::type-optionp))
  :short "Find a selected struct type in the file scope of a validation table."
  :long
  (xdoc::topstring-p
   "The selection is by @('tag?') when it is non-@('nil'),
    and by @('typedef-name?') otherwise.
    We return @('nil') when the selected identifier is absent,
    has the wrong identifier kind, or does not denote a struct type.
    This lets callers search other translation units.")
  (b* (((reterr) nil)
       ((when tag?)
        (b* (((erp info?) (sts-find-tag-info-in-valid-table tag? table))
             ((unless (and info?
                           (c$::tag-kind-case
                             (c$::valid-tag-info->kind info?)
                             :struct)))
              (retok nil)))
          (retok
            (c$::make-type-struct
              :uid (c$::valid-tag-info->uid info?)
              :tag/members
              (c$::make-type-struni-tag/members-tagged :tag tag?)))))
       (info?
        (c$::valid-lookup-ord-file-scope
          (c$::ident-fix typedef-name?) table))
       ((unless (and info?
                     (c$::valid-ord-info-case info? :typedef)
                     (c$::type-case (c$::valid-ord-info-typedef->def info?)
                                    :struct)))
        (retok nil)))
    (retok (c$::valid-ord-info-typedef->def info?)))
  ///

  (defret type-structp-of-sts-find-struct-type-in-valid-table.type?
    (implies type?
             (c$::type-case type? :struct))
    :hints (("Goal"
             :in-theory (enable sts-find-struct-type-in-valid-table)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-find-struct-type-search
  ((tag? ident-optionp)
   (typedef-name? ident-optionp)
   (tunits filepath-trans-unit-mapp))
  :guard (and (c$::filepath-trans-unit-map-annop tunits)
              (or tag? typedef-name?))
  :returns (mv (er? maybe-msgp)
               (type c$::typep))
  :short "Search the translation units for the selected struct type."
  (b* (((reterr) (c$::irr-type))
       ((when (omap::emptyp tunits))
        (if tag?
            (retmsg$ "A struct type with tag ~x0 does not exist."
                     tag?)
          (retmsg$ "A typedef name ~x0 denoting a struct type does not exist."
                   (c$::ident-fix typedef-name?))))
       (tunit (omap::head-val tunits))
       ((erp type?)
        (sts-find-struct-type-in-valid-table
          tag?
          typedef-name?
          (c$::trans-unit-vinfo->table-end (c$::trans-unit->info tunit))))
       ((when type?)
        (retok type?)))
    (sts-find-struct-type-search tag? typedef-name? (omap::tail tunits)))
  ///

  (defret type-structp-of-sts-find-struct-type-search.type
    (implies (not er?)
             (c$::type-case type :struct))
    :hints (("Goal"
             :induct t
             :in-theory (enable sts-find-struct-type-search)))))

(define sts-find-struct-type
  ((filepath? c$::filepath-optionp)
   (tag? ident-optionp)
   (typedef-name? ident-optionp)
   (tunits trans-ensemblep))
  :guard (and (c$::trans-ensemble-annop tunits)
              (or tag? typedef-name?))
  :returns (mv (er? maybe-msgp)
               (type c$::typep))
  :short "Find the selected struct type."
  :long
  (xdoc::topstring-p
   "If @('filepath?') is provided, only that translation unit is consulted.
    Otherwise, the translation units are searched in order,
    and the first with a matching struct type at file scope is used.
    The type is selected by @('tag?') when it is non-@('nil'),
    and by @('typedef-name?') otherwise.")
  (b* (((reterr) (c$::irr-type))
       (unwrapped-tunits (trans-ensemble->units tunits))
       ((unless filepath?)
        (sts-find-struct-type-search tag? typedef-name? unwrapped-tunits))
       (lookup (omap::assoc filepath? unwrapped-tunits))
       ((unless lookup)
        (retmsg$ "Provided filepath ~x0 does not exist in the ~
                  translation unit ensemble."
                 filepath?))
       (tunit (cdr lookup))
       (table (c$::trans-unit-vinfo->table-end (c$::trans-unit->info tunit)))
       ((when tag?)
        (b* (((erp info?) (sts-find-tag-info-in-valid-table tag? table))
             ((unless info?)
              (retmsg$ "The struct tag ~x0 was not found at file scope."
                       tag?))
             ((c$::valid-tag-info info) info?)
             ((unless (c$::tag-kind-case info.kind :struct))
              (retmsg$ "The tag ~x0 names a union type, not a struct type."
                       tag?)))
          (retok
            (c$::make-type-struct
              :uid info.uid
              :tag/members
              (c$::make-type-struni-tag/members-tagged :tag tag?)))))
       (info?
        (c$::valid-lookup-ord-file-scope
          (c$::ident-fix typedef-name?) table))
       ((unless info?)
        (retmsg$ "The typedef name ~x0 was not found at file scope."
                 (c$::ident-fix typedef-name?)))
       ((unless (c$::valid-ord-info-case info? :typedef))
        (retmsg$ "The ordinary identifier ~x0 does not name a typedef."
                 (c$::ident-fix typedef-name?)))
       (type (c$::valid-ord-info-typedef->def info?))
       ((unless (c$::type-case type :struct))
        (retmsg$ "The typedef name ~x0 denotes ~x1, not a struct type."
                 (c$::ident-fix typedef-name?)
                 type)))
    (retok type))
  ///

  (defret type-structp-of-sts-find-struct-type.type
    (implies (not er?)
             (c$::type-case type :struct))
    :hints (("Goal"
             :in-theory (enable sts-find-struct-type)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruledl msgp-when-maybe-msgp-and-non-nil
  (implies (and (maybe-msgp x) x)
           (msgp x))
  :enable maybe-msgp)

(define sts-split-trans-units
  ((tag? ident-optionp)
   (typedef-name? ident-optionp)
   (primary-type c$::typep)
   (completions c$::type-completions-p)
   (ienv c$::ienvp)
   (safety-checks booleanp)
   (tunits filepath-trans-unit-mapp)
   (st sts-split-statep))
  :guard (and (c$::filepath-trans-unit-map-annop tunits)
              (or tag? typedef-name?))
  :returns (mv (er? maybe-msgp)
               (tunits$ filepath-trans-unit-mapp)
               (st$ sts-split-statep))
  :short "Split compatible struct types in the translation units."
  :long
  (xdoc::topstring-p
   "For each translation unit,
    we look up the struct type, if any,
    which the selected tag or typedef name denotes at file scope.
    If there is one, and its struct type is compatible
    with the primary struct type,
    the translation unit is transformed
    with respect to that unique identifier;
    otherwise, the translation unit is left unchanged.
    The state is threaded through the passes:
    in particular, its ident map ensures that
    declarations of the same external object
    in different translation units
    (which share a unique identifier)
    receive the same right name.
    Note that we assume that at most one struct type
    per translation unit is subject to the split,
    namely the one denoted by the selected name at file scope.
    In particular, struct types declared in block scopes
    are not considered:
    a block-scope struct type in another translation unit
    may be compatible with the primary struct type,
    but it is not detected or split
    (see the current limitations in @(see struct-type-split)).
    This holds in C17, in which struct types declared in different scopes
    of the same translation unit are never compatible.
    It does not generally hold in C23,
    in which struct types in different scopes
    of the same translation unit may be compatible;
    we do not support that yet,
    and so @(tsee sts-split-code-ensemble) checks that
    the C standard is C17.")
  (b* (((reterr) nil (sts-split-state-fix st))
       ((when (omap::emptyp tunits))
        (retok nil (sts-split-state-fix st)))
       (filepath (c$::filepath-fix (omap::head-key tunits)))
       (tunit (omap::head-val tunits))
       (tunit-vtable
        (c$::trans-unit-vinfo->table-end (c$::trans-unit->info tunit)))
       ((erp current-type?)
        (sts-find-struct-type-in-valid-table tag?
                                             typedef-name?
                                             tunit-vtable))
       (uid (if current-type?
                (c$::type-struct->uid current-type?)
              (c$::irr-uid)))
       ((when (or (not current-type?)
                  (not (4vl::may
                        (c$::type-compatible-4p
                          primary-type
                          current-type?
                          completions
                          ienv)))))
        ;; The selected name does not denote a compatible struct type
        ;; in this translation unit, which is left unchanged.
        (b* (((erp rest st)
              (sts-split-trans-units
                tag? typedef-name? primary-type completions ienv
                safety-checks (omap::tail tunits) st)))
          (retok (omap::update filepath (c$::trans-unit-fix tunit) rest)
                 st)))
       (st (change-sts-split-state st :filepath filepath))
       ((mv incompletep members)
        (c$::type-struni-tag/members->members
          (c$::type-struct->tag/members current-type?) uid completions))
       ;; An incomplete type has no definition here to empty out.
       ((when (and (not incompletep)
                   (consp members)
                   (not (sts-any-left-members-p
                          members uid (sts-split-state->right-set st)))))
        (reterr (sts-error-in-translation-unit
                  (msg$ "Splitting all members from a struct type is unsupported: ~
                         the original struct type would be empty.")
                  st)))
       ((when (and (not incompletep)
                   (not (sts-any-right-members-p
                          members uid (sts-split-state->right-set st)))))
        (reterr (sts-error-in-translation-unit
                  (msg$ "The right struct type would have no members.")
                  st)))
       (msg? (sts-check-completions completions uid))
       ((when msg?)
        (reterr (sts-error-in-translation-unit msg? st)))
       (safep
        (b* (((unless safety-checks) t)
             ((when erp) nil)
             (spec (make-sts-struct-spec :uid uid)))
          (trans-unit-sts-safep tunit spec tunit-vtable completions)))
       ((unless safep)
        (reterr (sts-error-in-translation-unit
                  (msg$ "Safety check failed.")
                  st)))
       ((mv erp tunit st)
        (trans-unit-sts-split tunit
                              (change-sts-split-state st
                                                      :target-struct-uid uid
                                                      :vtable tunit-vtable)))
       ((when erp)
        (reterr (sts-error-in-translation-unit erp st)))
       ((erp rest st)
        (sts-split-trans-units
          tag? typedef-name? primary-type completions ienv
          safety-checks (omap::tail tunits) st)))
    (retok (omap::update filepath tunit rest) st))
  :verify-guards :after-returns
  :guard-hints
  (("Goal" :in-theory (enable c$::filepath-trans-unit-map-annop
                              c$::trans-unit-annop
                              maybe-msgp-of-sts-check-completions
                              maybe-msgp-of-trans-unit-sts-split.er?
                              msgp-when-maybe-msgp-and-non-nil))))

(define sts-split-code-ensemble
  ((right-members ident-listp)
   (tag? ident-optionp)
   (typedef-name? ident-optionp)
   (filepath? c$::filepath-optionp)
   (right-name? ident-optionp)
   (safety-checks booleanp)
   (code code-ensemblep))
  :guard (code-ensemble-annop code)
  :returns (mv (er? maybe-msgp)
               (code$ code-ensemblep)
               (warnings acl2::msg-listp))
  :short "Split a struct type in a code ensemble."
  :long
  (xdoc::topstring-p
   "The primary struct type to split is identified by its tag or typedef name,
    within the translation unit named by @('filepath?') if provided,
    and otherwise within the first translation unit
    defining a struct type with that name.
    Compatible struct types selected by the same kind of name
    in other translation units are also split,
    one translation unit at a time
    (at most one struct type per translation unit may be split;
    see @(tsee sts-split-trans-units)).
    The members in @('right-members') are split off
    into a new right struct type.
    If the original struct type is tagged,
    the right type's tag is a fresh identifier
    based on @('right-name?') if provided
    and on the original tag otherwise.
    If the original struct type is untagged,
    the right type is also untagged.
    The code ensemble must use the C17 standard,
    since the transformation assumes the C17 rules
    for struct type compatibility.
    After transforming, we re-validate the resulting translation units,
    refreshing their validation annotations
    so that they may be used further.
    We also return the accumulated warnings,
    in reverse chronological order.")
  (b* (((reterr) (c$::irr-code-ensemble) nil)
       ((code-ensemble code) code)
       ((when (and tag? typedef-name?))
        (retmsg$ "A struct tag and typedef name cannot both be provided."))
       ((unless (or tag? typedef-name?))
        (retmsg$ "No struct tag or typedef name was provided."))
       ;; The transformation assumes the C17 rules
       ;; for struct type compatibility;
       ;; see sts-split-trans-units.
       ((unless (c::standard-case (c$::ienv->std code.ienv) :c17))
        (retmsg$ "Only the C17 standard is currently supported, ~
                  but the code ensemble uses the standard ~x0."
                 (c$::ienv->std code.ienv)))
       ((erp primary-type)
        (sts-find-struct-type
          filepath? tag? typedef-name? code.trans-units))
       (primary-uid (c$::type-struct->uid primary-type))
       (primary-tag? (c$::type-struct->tag? primary-type))
       (info (c$::trans-ensemble->info code.trans-units))
       (completions (c$::trans-ensemble-vinfo->completions info))
       (right-set (tset::from-list right-members))
       ((mv incompletep primary-members)
        (c$::type-struni-tag/members->members
          (c$::type-struct->tag/members primary-type)
          primary-uid
          completions))
       (invalid-members
         (and (not incompletep)
              (tset::diff
                right-set
                (type-struni-member-list-collect-names primary-members nil))))
       ((unless (tset::emptyp invalid-members))
        (retmsg$ "The names ~x0 in :RIGHT-MEMBERS are not members of the ~
                  selected struct type."
                 (map-ident->unwrap invalid-members)))
       (direct-splittable-members
         (sts-direct-splittable-member-names primary-members primary-uid))
       (selected-splittable-members
         (tset::intersect right-set direct-splittable-members))
       ;; Directly splittable members of the target are forced into both
       ;; output struct types, so they do not participate in ordinary member
       ;; routing even when the user lists them in :right-members.
       (right-set (tset::diff right-set selected-splittable-members))
       (map (trans-ensemble->units code.trans-units))
       (blacklist (filepath-trans-unit-map-collect-idents map))
       (right-name
         (if primary-tag?
             (fresh-ident (or right-name? primary-tag?) blacklist)
           (c$::irr-ident)))
       (st (make-sts-split-state
             :target-struct-uid primary-uid
             :right-set right-set
             :right-name right-name
             :dialect (c$::ienv->dialect code.ienv)
             :ienv code.ienv
             :blacklist (if primary-tag?
                            (tset::insert right-name blacklist)
                          blacklist)
             :ident-map nil
             :warnings nil
             :filepath (c$::irr-filepath)
             :member-map nil
             :completions completions
             ;; Set per translation unit, in sts-split-trans-units.
             :vtable (c$::irr-valid-table)))
       (st (if (tset::emptyp selected-splittable-members)
               st
             (sts-split-state-add-warning
               (msg$ "The splittable self-referential members ~x0 were ~
                      listed in :RIGHT-MEMBERS, but are forced into both ~
                      output struct types."
                     (map-ident->unwrap selected-splittable-members))
               st)))
       ((erp map st)
        (sts-split-trans-units
          tag? typedef-name? primary-type completions code.ienv safety-checks map st))
       (warnings (sts-split-state->warnings st))
       (new-trans-units (c$::change-trans-ensemble code.trans-units
                                                   :units map))
       ;; Re-validate the transformed translation units,
       ;; refreshing their validation annotations for further use.
       ((unless (c$::trans-ensemble-unambp new-trans-units))
        (retmsg$ "Internal error: the transformed code is ambiguous."))
       ((erp new-trans-units)
        (c$::valid-trans-ensemble
          new-trans-units code.ienv code.strict-types nil)))
    (retok (change-code-ensemble code :trans-units new-trans-units)
           warnings))
  ///

  (defret code-ensemble-annop-of-sts-split-code-ensemble.code$
    (implies (not er?)
             (code-ensemble-annop code$)))

  (more-returns
   (warnings true-listp
             :rule-classes :type-prescription
             :hints (("Goal"
                      :use msg-listp-of-sts-split-code-ensemble.warnings
                      :in-theory
                      '(acl2::true-listp-when-msg-listp-compound-recognizer))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::evmac-topic-input-processing struct-type-split)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-split-process-inputs (const-old
                                  const-new
                                  right-members
                                  struct-tag?
                                  typedef-name?
                                  filepath
                                  new-tag
                                  safety-checks
                                  print-warnings
                                  (wrld plist-worldp))
  :returns (mv (er? maybe-msgp)
               (code code-ensemblep)
               (right-members ident-listp)
               (tag? ident-optionp)
               (typedef-name? ident-optionp)
               (filepath? c$::filepath-optionp)
               (new-tag? ident-optionp)
               (safety-checks$ booleanp)
               (print-warnings$ booleanp)
               (const-new$ symbolp))
  :short "Process the inputs."
  (b* (((reterr) (c$::irr-code-ensemble) nil nil nil nil nil nil nil nil)
       ((unless (symbolp const-old))
        (retmsg$ "~x0 must be a symbol." const-old))
       (code (acl2::constant-value const-old wrld))
       ((unless (code-ensemblep code))
        (retmsg$ "~x0 must be a code ensemble." const-old))
       ((unless (code-ensemble-annop code))
        (retmsg$ "~x0 must be annotated with validation information."
                 const-old))
       ((unless (string-listp right-members))
        (retmsg$ "~x0 must be a list of strings." right-members))
       ((unless (consp right-members))
        (retmsg$ "At least one right member must be specified."))
       (right-members (c$::string-list-map-ident right-members))
       ((unless (or (stringp struct-tag?)
                    (not struct-tag?)))
        (retmsg$ "~x0 must be a string or NIL." struct-tag?))
       (tag? (if struct-tag? (c$::ident struct-tag?) nil))
       ((unless (or (stringp typedef-name?)
                    (not typedef-name?)))
        (retmsg$ "~x0 must be a string or NIL." typedef-name?))
       (typedef-name? (if typedef-name? (c$::ident typedef-name?) nil))
       ((when (and tag? typedef-name?))
        (retmsg$ "The :STRUCT-TAG and :TYPEDEF-NAME inputs ~
                  cannot both be provided."))
       ((unless (or tag? typedef-name?))
        (retmsg$ "One of the :STRUCT-TAG and :TYPEDEF-NAME inputs ~
                  must be provided."))
       ((unless (or (not filepath)
                    (stringp filepath)))
        (retmsg$ "~x0 must be nil or a string." filepath))
       (filepath? (and filepath (filepath filepath)))
       ((unless (or (not new-tag)
                    (stringp new-tag)))
        (retmsg$ "~x0 must be nil or a string." new-tag))
       (new-tag? (and new-tag (c$::ident new-tag)))
       ((unless (booleanp safety-checks))
        (retmsg$ "~x0 must be a boolean." safety-checks))
       ((unless (booleanp print-warnings))
        (retmsg$ "~x0 must be a boolean." print-warnings))
       ((unless (symbolp const-new))
        (retmsg$ "~x0 must be a symbol." const-new)))
    (retok code right-members tag? typedef-name? filepath? new-tag?
           safety-checks print-warnings const-new))
  ///

  (defret code-ensemble-annop-of-sts-split-process-inputs.code
    (implies (not er?)
             (code-ensemble-annop code)))

  (defret tag?-or-typedef-name?-of-sts-split-process-inputs
    (implies (not er?)
             (or tag? typedef-name?)))

  (defret not-tag?-and-typedef-name?-of-sts-split-process-inputs
    (implies (not er?)
             (not (and tag? typedef-name?)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::evmac-topic-event-generation struct-type-split)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-print-warnings-loop ((warnings acl2::msg-listp))
  :short "Print warnings in list order."
  (b* (((when (endp warnings)) nil)
       (- (cw "WARNING: ~@0~%" (first warnings))))
    (sts-print-warnings-loop (rest warnings))))

(define sts-print-warnings ((warnings acl2::msg-listp))
  :short "Print a list of warning messages."
  :long
  (xdoc::topstring-p
   "The warnings are expected in reverse chronological order,
    as accumulated in the @('warnings') field of @(tsee sts-split-state);
    they are printed in chronological order.")
  (sts-print-warnings-loop (reverse warnings)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sts-split-gen-everything
  ((code code-ensemblep)
   (right-members ident-listp)
   (tag? ident-optionp)
   (typedef-name? ident-optionp)
   (filepath? c$::filepath-optionp)
   (new-tag? ident-optionp)
   (safety-checks booleanp)
   (print-warnings booleanp)
   (const-new symbolp))
  :guard (code-ensemble-annop code)
  :returns (mv (er? maybe-msgp)
               (event pseudo-event-formp))
  :short "Generate all the events."
  (b* (((reterr) '(_))
       ((erp code warnings)
        (sts-split-code-ensemble
          right-members tag? typedef-name? filepath? new-tag? safety-checks code))
       (- (and print-warnings
               (sts-print-warnings warnings)))
       (defconst-event
         `(defconst ,const-new
            ',code)))
    (retok defconst-event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define struct-type-split-fn (const-old
                              const-new
                              right-members
                              struct-tag
                              typedef-name
                              filepath
                              new-tag
                              safety-checks
                              print-warnings
                              (ctx ctxp)
                              state)
  :returns (mv (erp booleanp :rule-classes :type-prescription)
               (event pseudo-event-formp)
               state)
  :short "Event expansion of @(tsee struct-type-split)."
  (b* (((mv erp code right-members tag? typedef-name? filepath? new-tag?
            safety-checks print-warnings const-new)
        (sts-split-process-inputs const-old
                                  const-new
                                  right-members
                                  struct-tag
                                  typedef-name
                                  filepath
                                  new-tag
                                  safety-checks
                                  print-warnings
                                  (w state)))
       ((when erp)
        (er-soft+ ctx t '(_) "STRUCT-TYPE-SPLIT ERROR: ~@0" erp))
       ((mv erp event)
        (sts-split-gen-everything code
                                  right-members
                                  tag?
                                  typedef-name?
                                  filepath?
                                  new-tag?
                                  safety-checks
                                  print-warnings
                                  const-new))
       ((when erp)
        (er-soft+ ctx t '(_) "STRUCT-TYPE-SPLIT ERROR: ~@0" erp)))
    (value event)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection struct-type-split-macro-definition
  :short "Definition of the @('struct-type-split') macro."
  (defmacro struct-type-split
    (const-old
     const-new
     &key
     right-members
     struct-tag
     typedef-name
     filepath
     new-tag
     (safety-checks 't)
     (print-warnings 't))
    `(make-event (struct-type-split-fn ',const-old
                                       ',const-new
                                       ',right-members
                                       ',struct-tag
                                       ',typedef-name
                                       ',filepath
                                       ',new-tag
                                       ',safety-checks
                                       ',print-warnings
                                       'struct-type-split
                                       state))))
