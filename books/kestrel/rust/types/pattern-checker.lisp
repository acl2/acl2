; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "patterns")
(include-book "type-checker")

(include-book "std/strings/hex" :dir :system)

(local (include-book "kestrel/arithmetic-light/types" :dir :system))
(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ pattern-checker
  :parents (type-system)
  :short "The checker of the patterns of elaborated crates,
          with rustc's usefulness algorithm."
  :long
  (xdoc::topstring
   (xdoc::p
    "The checker follows the judgment of @(see exhaustiveness):
     given an elaborated crate and the typings of its items,
     it checks that the range patterns have values,
     that the patterns of the parameters and of the @('let')s are irrefutable,
     and that the arms of each @('match') without a guard are exhaustive,
     and returns an error otherwise.")
   (xdoc::p
    "Irrefutability and exhaustiveness are decided by
     the algorithm of rustc 1.87.0 and 1.100.0
     (@('rustc_pattern_analysis/src/usefulness.rs'),
     the same for R0 in both versions),
     which looks for a value that no pattern matches,
     a witness of non-exhaustiveness (see @(tsee matrix-witness)).
     The patterns are first lowered to deconstructed patterns
     (see @(tsee dpat)),
     whose alternatives are then expanded,
     so that each row of the matrix of patterns has none.
     The algorithm specializes the matrix by the constructors
     of the type of its first column:
     the variants of an enumeration,
     the single constructor of a tuple, a struct, a reference, or an array,
     whose patterns are viewed through their prefixes and suffixes,
     and the ranges into which the range patterns split
     the values of an integer type or of @('char').
     The constructors that no pattern of the column has
     are handled at once, by the rows whose pattern there is a wildcard,
     with one of them in the witness;
     a constructor without values at a place known to be valid
     needs no pattern there (see @(tsee type-inhabited-p)).
     Unlike rustc, the algorithm expands the alternatives
     before it starts, and does not prune the search by relevancy,
     which only makes rustc's faster;
     neither changes whether a witness exists.")
   (xdoc::p
    "An error has a keyword, a span, and a description,
     as in the type checker (see @(see type-checker)):
     @(':invalid'), since rustc rejects every crate that the judgment does.
     The description of a missing pattern names a witness,
     as rustc's does (see @(tsee pattern-witness-string))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftypes dpats

  (fty::deftagsum dpat
    :short "Fixtype of deconstructed patterns."
    :long
    (xdoc::topstring
     (xdoc::p
      "These are rustc's @('DeconstructedPat'):
       a pattern as a constructor with the patterns of its fields,
       or a wildcard, which bindings without subpatterns also are.
       A range has its lower bound, included,
       and its upper bound, excluded,
       either of which can be absent,
       as in @('5..') and @('..=5');
       a literal is the range of its one value
       (see @(tsee pattern-lower)).
       A tuple, a struct, or an array of fixed length
       has the patterns of all its fields;
       a slice pattern with @('..') has those of its prefix and its suffix."))
    (:wild ())
    (:bool ((value bool)))
    (:range ((lower integer-option)
             (upper integer-option)))
    (:tuple ((fields dpat-list)))
    (:variant ((name string)
               (fields dpat-list)))
    (:ref ((pattern dpat)))
    (:array ((prefix dpat-list)
             (suffix dpat-list)
             (rest bool)))
    (:or ((alternatives dpat-list)))
    :pred dpatp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist dpat-list
    :short "Fixtype of lists of deconstructed patterns."
    :elt-type dpat
    :true-listp t
    :elementp-of-nil nil
    :pred dpat-listp
    :measure (two-nats-measure (acl2-count x) 0)))

(fty::deflist dpat-list-list
  :short "Fixtype of lists of lists of deconstructed patterns,
          such as the rows of a matrix of patterns."
  :elt-type dpat-list
  :true-listp t
  :elementp-of-nil t
  :pred dpat-list-listp)

(fty::defprod column
  :short "Fixtype of the columns of a matrix of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A column is matched against a place:
     it has the type of the place,
     and whether the place is known to hold a valid value
     (see @(tsee value-of-type-p))."))
  ((type type)
   (valid bool))
  :pred columnp)

(fty::deflist column-list
  :short "Fixtype of lists of columns of matrices of patterns."
  :elt-type column
  :true-listp t
  :elementp-of-nil nil
  :pred column-listp)

(fty::deftypes pattern-witnesses

  (fty::deftagsum pattern-witness
    :short "Fixtype of witnesses of non-exhaustiveness."
    :long
    (xdoc::topstring
     (xdoc::p
      "A witness stands for values that no pattern matches,
       of the type of its place:
       @(':any') for any value, of a type that has one there;
       an integer, a boolean, a tuple, a variant, or a reference,
       as the values (see @(tsee match-value));
       an array by its prefix and its suffix,
       with any values between them;
       and the invalid value."))
    (:any ())
    (:integer ((value acl2::int)))
    (:bool ((value bool)))
    (:tuple ((elements pattern-witness-list)))
    (:array ((prefix pattern-witness-list)
             (suffix pattern-witness-list)))
    (:variant ((name string)
               (fields pattern-witness-list)))
    (:reference ((value pattern-witness)))
    (:invalid ())
    :pred pattern-witnessp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist pattern-witness-list
    :short "Fixtype of lists of witnesses of non-exhaustiveness."
    :elt-type pattern-witness
    :true-listp t
    :elementp-of-nil nil
    :pred pattern-witness-listp
    :measure (two-nats-measure (acl2-count x) 0)))

(fty::defprod inhabited-adts
  :short "Fixtype of the structs and enumerations that have values."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the struct and enumeration types
     that have values at places known to be valid,
     and those that have values at other places
     (see @(tsee value-of-type-p) and @(tsee crate-inhabited-adts)).
     A struct and an enumeration may have the same name
     in the signatures (see @(tsee signatures)),
     and they are told apart by their types."))
  ((valid type-list)
   (invalid type-list))
  :pred inhabited-adtsp)

(fty::deftagsum split-ctor
  :short "Fixtype of the constructors by which a matrix is specialized."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are rustc's split constructors
     (@('split_column_ctors') in @('usefulness.rs')):
     those of the type of the first column of a matrix
     that a pattern there has,
     as the patterns there split them,
     and those that no pattern there has, at once
     (rustc's @('Missing')), with the witness of one of them
     (see @(tsee column-split)).
     A boolean; an integer that represents a range of integers
     (see @(tsee type-split-points));
     the constructor of a tuple or a struct, with the types of its fields;
     a variant, with the types of its fields;
     the constructor of a reference, with the type it refers to;
     and the constructor of an array viewed through
     its first and its last elements (see @(tsee rows-array-view))."))
  (:bool ((value bool)))
  (:point ((value acl2::int)))
  (:tuple ((types type-list)))
  (:variant ((name string)
             (types type-list)))
  (:ref ((type type)))
  (:array ((element type)
           (prefix nat)
           (suffix nat)))
  (:missing ((witness pattern-witness)))
  :pred split-ctorp)

(fty::deflist split-ctor-list
  :short "Fixtype of lists of split constructors."
  :elt-type split-ctor
  :true-listp t
  :elementp-of-nil nil
  :pred split-ctor-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

; The values of some functions are integers by rewrite rules,
; which the guards of comparisons need as rationals.
; The sizes of matrices are sums of natural numbers.
(local (in-theory (enable acl2::rationalp-when-integerp fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

(define type-referent ((type typep))
  :returns (referent typep)
  :short "The type that a reference type refers to,
          or the type itself if it is not a reference type."
  (if (type-case type :reference)
      (type-reference->type type)
    (type-fix type)))

(define type-tuple-elements ((type typep))
  :returns (types type-listp)
  :short "The types of the elements of a tuple type, or none."
  (if (type-case type :tuple)
      (type-tuple->elements type)
    nil))

(define type-array-element ((type typep))
  :returns (element typep)
  :short "The type of the elements of an array type,
          or @('()') if it is not an array type."
  (if (type-case type :array)
      (type-array->type type)
    (type-unit)))

(define type-array-length ((type typep))
  :returns (length natp :rule-classes :type-prescription)
  :short "The length of an array type, or @('0') if it is not one."
  (if (type-case type :array)
      (type-array->length type)
    0))

(define type-list-first ((types type-listp))
  :returns (type typep)
  :short "The first of some types, or @('()') if there is none."
  (if (consp types)
      (type-fix (car types))
    (type-unit)))

(define enum-variants ((name stringp) (sigs signaturesp))
  :returns (variants enum-variant-listp)
  :short "The variants of an enumeration, in order, or none."
  (b* ((table (signatures->enums sigs))
       (name (acl2::str-fix name)))
    (if (omap::assoc name table)
        (omap::lookup name table)
      nil)))

(define enum-variant-list-names ((variants enum-variant-listp))
  :returns (names string-listp)
  :short "The names of some variants, in order."
  (if (endp variants)
      nil
    (cons (enum-variant->name (car variants))
          (enum-variant-list-names (cdr variants)))))

(define variant-types ((enum stringp) (variant stringp) (sigs signaturesp))
  :returns (types type-listp)
  :short "The types of the fields of a variant of an enumeration, in order,
          or none if there is no such variant
          (see @(tsee variant-field-types))."
  (b* (((mv & types) (variant-field-types enum variant sigs)))
    types))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types that have values.

(define inhabited-adts-types ((valid booleanp) (inh inhabited-adtsp))
  :returns (types type-listp)
  :short "The struct and enumeration types that have values
          at places known to be valid, or at others."
  (if valid
      (inhabited-adts->valid inh)
    (inhabited-adts->invalid inh)))

(defines type-inhabited
  :short "Check if a type has values, at a place known to be valid or not,
          given the structs and enumerations that do."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows @(tsee value-of-type-p):
     the integer types, @('bool'), and @('char') have values;
     a tuple has values when its elements have,
     an array when its length is @('0') or its elements have,
     a reference when the type it refers to has
     at a place not known to be valid,
     where @('!') has the invalid value;
     a struct or an enumeration has values when @('inh') says so
     (see @(tsee crate-inhabited-adts)).
     This is rustc's inhabitedness (@('Ty::inhabited_predicate')),
     with which it tells the constructors that have values
     from the empty ones, which a valid place needs no pattern for."))
  :flag-local nil

  (define type-inhabited-p ((type typep)
                            (valid booleanp)
                            (inh inhabited-adtsp))
    :returns (yes/no booleanp)
    :measure (type-count type)
    (type-case
     type
     :integer t
     :bool t
     :char t
     :tuple (type-list-inhabited-p type.elements valid inh)
     :array (or (zp type.length)
                (type-inhabited-p type.type valid inh))
     :reference (type-inhabited-p type.type nil inh)
     :struct (and (member-equal (type-fix type)
                                (inhabited-adts-types valid inh))
                  t)
     :enum (and (member-equal (type-fix type)
                              (inhabited-adts-types valid inh))
                t)
     :never (not valid)))

  (define type-list-inhabited-p ((types type-listp)
                                 (valid booleanp)
                                 (inh inhabited-adtsp))
    :returns (yes/no booleanp)
    :measure (type-list-count types)
    (or (endp types)
        (and (type-inhabited-p (car types) valid inh)
             (type-list-inhabited-p (cdr types) valid inh))))

  ///

  (fty::deffixequiv-mutual type-inhabited))

(define variant-names-inhabited-p ((names string-listp)
                                   (enum stringp)
                                   (valid booleanp)
                                   (inh inhabited-adtsp)
                                   (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if one of some variants of an enumeration, by name,
          has values: if the types of its fields all have."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variant is looked up by its name, as for its values
     (see @(tsee value-of-type-p))."))
  (and (consp names)
       (or (type-list-inhabited-p (variant-types enum (car names) sigs)
                                  valid
                                  inh)
           (variant-names-inhabited-p (cdr names) enum valid inh sigs))))

(define adt-inhabited-step-p ((type typep)
                              (valid booleanp)
                              (inh inhabited-adtsp)
                              (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a struct or an enumeration type has values,
          given those that do:
          a struct if the types of its fields have,
          an enumeration if one of its variants has,
          or if it has no constructors
          and the place is not known to be valid."
  (type-case
   type
   :struct (b* (((mv found types) (struct-field-types type.name sigs)))
             (and found
                  (type-list-inhabited-p types valid inh)))
   :enum (or (and (not valid)
                  (type-without-constructors-p type sigs))
             (variant-names-inhabited-p
              (enum-variant-list-names (enum-variants type.name sigs))
              type.name
              valid
              inh
              sigs))
   :otherwise nil))

(define adts-inhabited-step ((types type-listp)
                             (valid booleanp)
                             (inh inhabited-adtsp)
                             (sigs signaturesp))
  :returns (inhabited type-listp)
  :short "The struct and enumeration types among some that have values,
          given those that do."
  (b* (((when (endp types)) nil)
       (rest (adts-inhabited-step (cdr types) valid inh sigs)))
    (if (adt-inhabited-step-p (car types) valid inh sigs)
        (cons (type-fix (car types)) rest)
      rest)))

(define inhabited-adts-with ((valid booleanp)
                             (types type-listp)
                             (inh inhabited-adtsp))
  :returns (new-inh inhabited-adtsp)
  :short "Replace the struct and enumeration types that have values
          at places known to be valid, or at others."
  (if valid
      (change-inhabited-adts inh :valid types)
    (change-inhabited-adts inh :invalid types)))

(define adts-inhabited-loop ((types type-listp)
                             (valid booleanp)
                             (inh inhabited-adtsp)
                             (sigs signaturesp)
                             (fuel true-listp))
  :returns (new-inh inhabited-adtsp)
  :short "Find the struct and enumeration types among some
          that have values, at places known to be valid or at others,
          as a fixpoint."
  :long
  (xdoc::topstring
   (xdoc::p
    "Starting with none, each round finds those that have values
     given those found in the round before,
     until a round finds no more.
     Each round but the last finds one more at least,
     so one more round than there are types is enough:
     @('fuel') counts them."))
  :measure (acl2-count fuel)
  (b* (((when (endp fuel)) (inhabited-adts-fix inh))
       (new (adts-inhabited-step types valid inh sigs))
       ((when (equal new (inhabited-adts-types valid inh)))
        (inhabited-adts-fix inh)))
    (adts-inhabited-loop types
                         valid
                         (inhabited-adts-with valid new inh)
                         sigs
                         (cdr fuel))))

(define struct-table-types ((structs struct-tablep))
  :returns (types type-listp)
  :short "The types of the structs of a table."
  (b* (((when (omap::emptyp (struct-table-fix structs))) nil)
       ((mv name &) (omap::head structs)))
    (cons (make-type-struct :name name)
          (struct-table-types (omap::tail structs))))
  :hooks (:fix))

(define enum-table-types ((enums enum-tablep))
  :returns (types type-listp)
  :short "The types of the enumerations of a table."
  (b* (((when (omap::emptyp (enum-table-fix enums))) nil)
       ((mv name &) (omap::head enums)))
    (cons (make-type-enum :name name)
          (enum-table-types (omap::tail enums))))
  :hooks (:fix))

(define crate-inhabited-adts ((sigs signaturesp))
  :returns (inh inhabited-adtsp)
  :short "The struct and enumeration types of a crate that have values,
          at places known to be valid and at others."
  :long
  (xdoc::topstring
   (xdoc::p
    "The candidates are the types of the structs and the enumerations
     of the signatures.
     Those at places not known to be valid come first:
     the fields of a struct or a variant are at such places too.
     Those at valid places need them for the types that they refer to."))
  (b* ((types (append (struct-table-types (signatures->structs sigs))
                      (enum-table-types (signatures->enums sigs))))
       (fuel (cons nil types))
       (inh (make-inhabited-adts :valid nil :invalid nil))
       (inh (adts-inhabited-loop types nil inh sigs fuel)))
    (adts-inhabited-loop types t inh sigs fuel)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lowering.

(define dpat-wilds ((n natp))
  :returns (dps dpat-listp)
  :hooks nil
  :short "Some wildcards, as many as a number."
  (if (zp n)
      nil
    (cons (dpat-wild) (dpat-wilds (1- n)))))

(define dpat-list-update ((index natp) (dp dpatp) (dps dpat-listp))
  :returns (new-dps dpat-listp)
  :hooks nil
  :short "Replace the pattern of an index in a list of patterns,
          if there is one."
  (cond ((endp dps) nil)
        ((zp index) (cons (dpat-fix dp) (dpat-list-fix (cdr dps))))
        (t (cons (dpat-fix (car dps))
                 (dpat-list-update (1- index) dp (cdr dps))))))

(define dpat-nothing ()
  :returns (dp dpatp)
  :short "A deconstructed pattern that matches no value:
          the range from @('0') to @('0'), excluded."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern of an elaborated crate that has no type,
     such as a literal without a suffix, is lowered to it."))
  (dpat-range 0 0))

(define literal-dpat ((negative booleanp) (literal rust$::literalp))
  :returns (dp dpatp)
  :short "Lower a literal pattern, possibly negated:
          a boolean, or the range of the one value of an integer or a character
          (see @(tsee literal-pattern-value))."
  (b* (((mv okp value) (literal-pattern-value negative literal))
       ((unless okp) (dpat-nothing)))
    (match-value-case
     value
     :integer (dpat-range value.value (1+ value.value))
     :bool (dpat-bool value.value)
     :otherwise (dpat-nothing))))

(define range-dpat ((lower? integer-optionp)
                    (upper? integer-optionp)
                    (inclusive booleanp))
  :returns (dp dpatp)
  :short "Lower a range pattern, given the values of its bounds, if any,
          and whether its upper bound is included."
  (dpat-range lower?
              (if (and inclusive upper?)
                  (1+ (lifix upper?))
                upper?)))

(defines pattern-lower
  :short "Lower patterns to deconstructed patterns, given their types."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern is lowered as rustc's @('lower_pat') does,
     given the type it has (see @(tsee pattern-typing-p)),
     which gives the number of the fields of a tuple
     with @('..') in its pattern,
     and the types of the patterns of the fields.
     A binding with a subpattern is lowered as the subpattern,
     and one without as a wildcard.
     A struct or tuple struct pattern has a pattern for each field,
     a wildcard if it does not name the field;
     a path pattern has none.
     A pattern that has no type, which an elaborated crate does not have,
     is lowered to one that matches no value (see @(tsee dpat-nothing))."))
  :flag-local nil

  (define pattern-lower ((pattern rust$::patternp)
                         (type typep)
                         (env typing-envp))
    :returns (dp dpatp)
    :measure (rust$::pattern-count pattern)
    (b* ((alts (rust$::pattern->alternatives pattern)))
      (if (and (consp alts) (endp (cdr alts)))
          (pattern-no-top-alt-lower (car alts) type env)
        (dpat-or (pattern-no-top-alt-list-lower alts type env)))))

  (define pattern-no-top-alt-list-lower
    ((patterns rust$::pattern-no-top-alt-listp)
     (type typep)
     (env typing-envp))
    :returns (dps dpat-listp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (if (endp patterns)
        nil
      (cons (pattern-no-top-alt-lower (car patterns) type env)
            (pattern-no-top-alt-list-lower (cdr patterns) type env))))

  (define pattern-no-top-alt-lower ((pattern rust$::pattern-no-top-altp)
                                    (type typep)
                                    (env typing-envp))
    :returns (dp dpatp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :literal-pattern (literal-dpat pattern.negative pattern.literal)
     :identifier-pattern (rust$::pattern-no-top-alt-option-case
                          pattern.subpattern
                          :some (pattern-no-top-alt-lower
                                 pattern.subpattern.val type env)
                          :none (dpat-wild))
     :wildcard-pattern (dpat-wild)
     :rest-pattern (dpat-wild)
     :reference-pattern
     (b* ((inner (type-referent type))
          ((unless pattern.and-and)
           (dpat-ref (pattern-no-top-alt-lower pattern.pattern inner env))))
       (dpat-ref (dpat-ref (pattern-no-top-alt-lower pattern.pattern
                                                     (type-referent inner)
                                                     env))))
     :struct-pattern
     (b* (((mv found variantp name fields)
           (pattern-path-constructor pattern.path env))
          ((unless found) (dpat-nothing))
          (dps (struct-pattern-field-list-lower
                pattern.fields
                fields
                (dpat-wilds (len (fields-types fields)))
                env)))
       (if variantp
           (dpat-variant name dps)
         (dpat-tuple dps)))
     :tuple-struct-pattern
     (b* (((mv found variantp name fields)
           (pattern-path-constructor pattern.path env))
          ((unless found) (dpat-nothing))
          (dps (tuple-pattern-list-lower pattern.items
                                         (fields-types fields)
                                         env)))
       (if variantp
           (dpat-variant name dps)
         (dpat-tuple dps)))
     :tuple-pattern
     (dpat-tuple (tuple-pattern-list-lower pattern.items
                                           (type-tuple-elements type)
                                           env))
     :grouped-pattern (pattern-lower pattern.pattern type env)
     :slice-pattern
     (b* (((mv prefix suffix rest)
           (slice-pattern-list-lower pattern.items
                                     (type-array-element type)
                                     env)))
       (dpat-array prefix suffix rest))
     :path-pattern
     (b* (((unless (rust$::path-expression-case pattern.path
                                                :path-in-expression))
           (dpat-nothing))
          ((mv found variantp name &)
           (pattern-path-constructor
            (rust$::path-expression-path-in-expression->path pattern.path)
            env))
          ((unless found) (dpat-nothing)))
       (if variantp
           (dpat-variant name nil)
         (dpat-tuple nil)))
     :macro-invocation (dpat-nothing)
     :range-exclusive-pattern
     (range-dpat (range-pattern-bound-value? pattern.lower)
                 (range-pattern-bound-value? pattern.upper)
                 nil)
     :range-inclusive-pattern
     (range-dpat (range-pattern-bound-value? pattern.lower)
                 (range-pattern-bound-value? pattern.upper)
                 t)
     :range-from-pattern
     (range-dpat (range-pattern-bound-value? pattern.lower) nil t)
     :range-to-exclusive-pattern
     (range-dpat nil (range-pattern-bound-value? pattern.upper) nil)
     :range-to-inclusive-pattern
     (range-dpat nil (range-pattern-bound-value? pattern.upper) t)
     :obsolete-range-pattern (dpat-nothing)))

  (define tuple-pattern-list-lower ((patterns rust$::pattern-listp)
                                    (types type-listp)
                                    (env typing-envp))
    :returns (dps dpat-listp)
    :measure (rust$::pattern-list-count patterns)
    :short "Lower the items of a tuple or tuple struct pattern,
            with at most one @('..'), given the types of the fields."
    (b* (((when (endp patterns)) nil)
         ((when (pattern-rest-p (car patterns)))
          (b* ((after (cdr patterns)))
            (append (dpat-wilds (nfix (- (len types) (len after))))
                    (tuple-pattern-list-lower after
                                              (type-list-last (len after)
                                                              types)
                                              env)))))
      (cons (pattern-lower (car patterns) (type-list-first types) env)
            (tuple-pattern-list-lower (cdr patterns)
                                      (if (consp types) (cdr types) nil)
                                      env))))

  (define slice-pattern-list-lower ((patterns rust$::pattern-listp)
                                    (element typep)
                                    (env typing-envp))
    :returns (mv (prefix dpat-listp)
                 (suffix dpat-listp)
                 (rest booleanp))
    :measure (rust$::pattern-list-count patterns)
    :short "Lower the items of a slice pattern:
            the patterns before its @('..') and after it, if it has one,
            or all of them if it has none."
    (b* (((when (endp patterns)) (mv nil nil nil))
         ((when (or (pattern-rest-p (car patterns))
                    (pattern-rest-binding-p (car patterns))))
          (mv nil (pattern-list-lower (cdr patterns) element env) t))
         (dp (pattern-lower (car patterns) element env))
         ((mv prefix suffix rest)
          (slice-pattern-list-lower (cdr patterns) element env)))
      (mv (cons dp prefix) suffix rest)))

  (define pattern-list-lower ((patterns rust$::pattern-listp)
                              (type typep)
                              (env typing-envp))
    :returns (dps dpat-listp)
    :measure (rust$::pattern-list-count patterns)
    (if (endp patterns)
        nil
      (cons (pattern-lower (car patterns) type env)
            (pattern-list-lower (cdr patterns) type env))))

  (define struct-pattern-field-list-lower
    ((patterns rust$::struct-pattern-field-listp)
     (fields fieldsp)
     (dps dpat-listp)
     (env typing-envp))
    :returns (new-dps dpat-listp)
    :measure (rust$::struct-pattern-field-list-count patterns)
    :short "Put the patterns of the fields of a struct pattern
            in place among those of the fields of the struct or the variant."
    (if (endp patterns)
        (dpat-list-fix dps)
      (struct-pattern-field-list-lower
       (cdr patterns)
       fields
       (struct-pattern-field-lower (car patterns) fields dps env)
       env)))

  (define struct-pattern-field-lower ((field rust$::struct-pattern-fieldp)
                                      (fields fieldsp)
                                      (dps dpat-listp)
                                      (env typing-envp))
    :returns (new-dps dpat-listp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (b* ((index? (tuple-index-value field.index))
          (type? (fields-positional-type index? fields))
          ((unless (and index? type?)) (dpat-list-fix dps)))
       (dpat-list-update index?
                         (pattern-lower field.pattern
                                        (type-option-some->val type?)
                                        env)
                         dps))
     :identifier
     (b* ((name (rust$::identifier->name field.name))
          (index? (fields-named-index name fields))
          (type? (fields-named-type name fields))
          ((unless (and index? type?)) (dpat-list-fix dps)))
       (dpat-list-update index?
                         (pattern-lower field.pattern
                                        (type-option-some->val type?)
                                        env)
                         dps))
     :otherwise (dpat-list-fix dps)))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Alternatives.

(define dpat-list-list-cons-all ((dps dpat-listp) (rows dpat-list-listp))
  :returns (new-rows dpat-list-listp)
  :short "Each of some patterns before each of some lists of patterns."
  (if (endp dps)
      nil
    (append (dpat-list-list-cons-each (car dps) rows)
            (dpat-list-list-cons-all (cdr dps) rows)))
  :prepwork
  ((define dpat-list-list-cons-each ((dp dpatp) (rows dpat-list-listp))
     :returns (new-rows dpat-list-listp)
     (if (endp rows)
         nil
       (cons (cons (dpat-fix dp) (dpat-list-fix (car rows)))
             (dpat-list-list-cons-each dp (cdr rows)))))))

(define dpat-list-list-tuples ((rows dpat-list-listp))
  :returns (dps dpat-listp)
  :short "The tuple patterns of some lists of patterns."
  (if (endp rows)
      nil
    (cons (dpat-tuple (car rows))
          (dpat-list-list-tuples (cdr rows)))))

(define dpat-list-list-variants ((name stringp) (rows dpat-list-listp))
  :returns (dps dpat-listp)
  :short "The patterns of a variant with some lists of patterns."
  (if (endp rows)
      nil
    (cons (dpat-variant name (car rows))
          (dpat-list-list-variants name (cdr rows)))))

(define dpat-list-refs ((dps dpat-listp))
  :returns (new-dps dpat-listp)
  :short "The reference patterns of some patterns."
  (if (endp dps)
      nil
    (cons (dpat-ref (car dps))
          (dpat-list-refs (cdr dps)))))

(define dpat-list-list-arrays ((prefixes dpat-list-listp)
                               (suffixes dpat-list-listp)
                               (rest booleanp))
  :returns (dps dpat-listp)
  :short "The slice patterns of each of some prefixes
          with each of some suffixes."
  (if (endp prefixes)
      nil
    (append (dpat-list-list-arrays-each (car prefixes) suffixes rest)
            (dpat-list-list-arrays (cdr prefixes) suffixes rest)))
  :prepwork
  ((define dpat-list-list-arrays-each ((prefix dpat-listp)
                                       (suffixes dpat-list-listp)
                                       (rest booleanp))
     :returns (dps dpat-listp)
     (if (endp suffixes)
         nil
       (cons (dpat-array prefix (car suffixes) rest)
             (dpat-list-list-arrays-each prefix (cdr suffixes) rest))))))

(defines dpat-expand
  :short "The alternatives of deconstructed patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee dpat-expand) gives the patterns without alternatives
     that together match what a pattern matches:
     the alternatives of an alternative pattern,
     and the combinations of the alternatives of the fields
     of the other patterns, as in rustc's expansion of or-patterns.
     rustc expands them as the algorithm reaches them;
     we expand them before, which may make more rows,
     but does not change whether a witness exists."))
  :flag-local nil

  (define dpat-expand ((dp dpatp))
    :returns (alts dpat-listp)
    :measure (dpat-count dp)
    (dpat-case
     dp
     :tuple (dpat-list-list-tuples (dpat-list-expand dp.fields))
     :variant (dpat-list-list-variants dp.name (dpat-list-expand dp.fields))
     :ref (dpat-list-refs (dpat-expand dp.pattern))
     :array (dpat-list-list-arrays (dpat-list-expand dp.prefix)
                                   (dpat-list-expand dp.suffix)
                                   dp.rest)
     :or (dpat-list-expand-alternatives dp.alternatives)
     :otherwise (list (dpat-fix dp))))

  (define dpat-list-expand-alternatives ((dps dpat-listp))
    :returns (alts dpat-listp)
    :measure (dpat-list-count dps)
    (if (endp dps)
        nil
      (append (dpat-expand (car dps))
              (dpat-list-expand-alternatives (cdr dps)))))

  (define dpat-list-expand ((dps dpat-listp))
    :returns (rows dpat-list-listp)
    :measure (dpat-list-count dps)
    (if (endp dps)
        (list nil)
      (dpat-list-list-cons-all (dpat-expand (car dps))
                               (dpat-list-expand (cdr dps)))))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The size of matrices, which the algorithm decreases.

(defines dpat-size
  :short "The number of the constructors in deconstructed patterns,
          which the wildcards are not."
  :flag-local nil

  (define dpat-size ((dp dpatp))
    :returns (size natp :rule-classes :type-prescription)
    :measure (dpat-count dp)
    (dpat-case
     dp
     :wild 0
     :bool 1
     :range 1
     :tuple (1+ (dpat-list-size dp.fields))
     :variant (1+ (dpat-list-size dp.fields))
     :ref (1+ (dpat-size dp.pattern))
     :array (+ 1 (dpat-list-size dp.prefix) (dpat-list-size dp.suffix))
     :or (1+ (dpat-list-size dp.alternatives))))

  (define dpat-list-size ((dps dpat-listp))
    :returns (size natp :rule-classes :type-prescription)
    :measure (dpat-list-count dps)
    (if (endp dps)
        0
      (+ (dpat-size (car dps))
         (dpat-list-size (cdr dps)))))

  ///

  (fty::deffixequiv-mutual dpat-size))

(define rows-size ((rows dpat-list-listp))
  :returns (size natp :rule-classes :type-prescription)
  :short "The number of the constructors in the rows of a matrix."
  (if (endp rows)
      0
    (+ (dpat-list-size (car rows))
       (rows-size (cdr rows)))))

(defruledl dpat-list-size-of-cons
  (equal (dpat-list-size (cons dp dps))
         (+ (dpat-size dp) (dpat-list-size dps)))
  :expand ((dpat-list-size (cons dp dps))))

(defruledl dpat-list-size-of-append
  (equal (dpat-list-size (append dps1 dps2))
         (+ (dpat-list-size dps1) (dpat-list-size dps2)))
  :induct (len dps1)
  :enable ((:induction len) dpat-list-size dpat-list-size-of-cons fix))

(defruledl dpat-list-size-of-dpat-wilds
  (equal (dpat-list-size (dpat-wilds n))
         0)
  :induct (dpat-wilds n)
  :enable (dpat-wilds dpat-list-size-of-cons dpat-size))

(defruledl dpat-list-size-when-consp
  (implies (consp dps)
           (equal (dpat-list-size dps)
                  (+ (dpat-size (car dps)) (dpat-list-size (cdr dps)))))
  :enable dpat-list-size)

(defruledl rows-size-of-cons
  (equal (rows-size (cons row rows))
         (+ (dpat-list-size row) (rows-size rows)))
  :expand ((rows-size (cons row rows))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Specialization.

(define dpat-list-fit ((dps dpat-listp) (n natp))
  :returns (new-dps dpat-listp)
  :hooks nil
  :short "Some patterns, as many as a number:
          the first ones, and wildcards if there are fewer."
  :long
  (xdoc::topstring
   (xdoc::p
    "The patterns of the fields of a well-typed constructor pattern
     are as many as the fields; this makes them so in any case."))
  (cond ((zp n) nil)
        ((endp dps) (dpat-wilds n))
        (t (cons (dpat-fix (car dps))
                 (dpat-list-fit (cdr dps) (1- n)))))
  ///
  (defret dpat-list-size-of-dpat-list-fit
    (<= (dpat-list-size new-dps) (dpat-list-size dps))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable dpat-list-fit
                                dpat-list-size-of-cons
                                dpat-list-size-of-dpat-wilds
                                dpat-list-size-when-consp)))))

(define dpat-range-contains-p ((dp dpatp) (point integerp))
  :returns (yes/no booleanp)
  :short "Check if a deconstructed pattern is a range with an integer in it."
  (dpat-case
   dp
   :range (and (or (not dp.lower) (<= dp.lower (lifix point)))
               (or (not dp.upper) (< (lifix point) dp.upper)))
   :otherwise nil))

(define rows-wild-tails ((rows dpat-list-listp))
  :returns (new-rows dpat-list-listp)
  :short "Specialize a matrix by the constructors of its first column
          that no pattern there has:
          the rows whose first pattern is a wildcard, without it."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-wild-tails (cdr rows))))
    (if (and (consp row) (dpat-case (car row) :wild))
        (cons (cdr row) rest)
      rest))
  ///
  (defret rows-size-of-rows-wild-tails
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-wild-tails
                                rows-size-of-cons
                                dpat-list-size-when-consp)
             :expand ((rows-size rows))))))

(define rows-specialize-point ((rows dpat-list-listp) (point integerp))
  :returns (new-rows dpat-list-listp)
  :short "Specialize a matrix by an integer in the ranges of its first column:
          the rows whose first pattern is a wildcard or a range with it,
          without that pattern."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-specialize-point (cdr rows) point)))
    (if (and (consp row)
             (or (dpat-case (car row) :wild)
                 (dpat-range-contains-p (car row) point)))
        (cons (cdr row) rest)
      rest))
  ///
  (defret rows-size-of-rows-specialize-point
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-specialize-point
                                rows-size-of-cons
                                dpat-list-size-when-consp)
             :expand ((rows-size rows))))))

(define rows-cover-point-p ((rows dpat-list-listp) (point integerp))
  :returns (yes/no booleanp)
  :short "Check if a range in the first column of a matrix has an integer."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (dpat-range-contains-p (car row) point)))
           (rows-cover-point-p (cdr rows) point)))
  ///
  (defruled rows-size-of-rows-specialize-point-when-covered
    (implies (rows-cover-point-p rows point)
             (< (rows-size (rows-specialize-point rows point))
                (rows-size rows)))
    :rule-classes :linear
    :induct (rows-cover-point-p rows point)
    :enable (rows-cover-point-p
             rows-specialize-point
             rows-size-of-cons
             dpat-list-size-when-consp
             dpat-range-contains-p
             dpat-size)
    :expand ((rows-size rows))))

(define rows-specialize-bool ((rows dpat-list-listp) (value booleanp))
  :returns (new-rows dpat-list-listp)
  :short "Specialize a matrix by a boolean:
          the rows whose first pattern is a wildcard or the boolean,
          without that pattern."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-specialize-bool (cdr rows) value)))
    (if (and (consp row)
             (or (dpat-case (car row) :wild)
                 (equal (car row) (dpat-bool value))))
        (cons (cdr row) rest)
      rest))
  ///
  (defret rows-size-of-rows-specialize-bool
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-specialize-bool
                                rows-size-of-cons
                                dpat-list-size-when-consp)
             :expand ((rows-size rows))))))

(define rows-have-bool-p ((rows dpat-list-listp) (value booleanp))
  :returns (yes/no booleanp)
  :short "Check if the first column of a matrix has a boolean."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (equal (car row) (dpat-bool value))))
           (rows-have-bool-p (cdr rows) value)))
  ///
  (defruled rows-size-of-rows-specialize-bool-when-present
    (implies (rows-have-bool-p rows value)
             (< (rows-size (rows-specialize-bool rows value))
                (rows-size rows)))
    :rule-classes :linear
    :induct (rows-have-bool-p rows value)
    :enable (rows-have-bool-p
             rows-specialize-bool
             rows-size-of-cons
             dpat-list-size-when-consp
             dpat-size)
    :expand ((rows-size rows))))

(define rows-specialize-tuple ((rows dpat-list-listp) (arity natp))
  :returns (new-rows dpat-list-listp)
  :hooks nil
  :short "Specialize a matrix by the constructor of a tuple or a struct:
          the rows whose first pattern is a wildcard or a tuple,
          with the patterns of the fields in place of it."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-specialize-tuple (cdr rows) arity))
       ((unless (consp row)) rest)
       (head (car row)))
    (dpat-case
     head
     :wild (cons (append (dpat-wilds arity) (cdr row)) rest)
     :tuple (cons (append (dpat-list-fit head.fields arity) (cdr row)) rest)
     :otherwise rest))
  ///
  (defret rows-size-of-rows-specialize-tuple
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-specialize-tuple
                                rows-size-of-cons
                                dpat-list-size-when-consp
                                dpat-list-size-of-append
                                dpat-list-size-of-dpat-wilds
                                dpat-size)
             :expand ((rows-size rows))))))

(define rows-have-tuple-p ((rows dpat-list-listp))
  :returns (yes/no booleanp)
  :short "Check if the first column of a matrix has a tuple pattern."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (dpat-case (car row) :tuple)))
           (rows-have-tuple-p (cdr rows))))
  ///
  (defruled rows-size-of-rows-specialize-tuple-when-present
    (implies (rows-have-tuple-p rows)
             (< (rows-size (rows-specialize-tuple rows arity))
                (rows-size rows)))
    :rule-classes :linear
    :induct (rows-have-tuple-p rows)
    :enable (rows-have-tuple-p
             rows-specialize-tuple
             rows-size-of-cons
             dpat-list-size-when-consp
             dpat-list-size-of-append
             dpat-list-size-of-dpat-wilds
             dpat-size)
    :expand ((rows-size rows))))

(define rows-specialize-variant ((rows dpat-list-listp)
                                 (name stringp)
                                 (arity natp))
  :returns (new-rows dpat-list-listp)
  :hooks nil
  :short "Specialize a matrix by a variant:
          the rows whose first pattern is a wildcard or of the variant,
          with the patterns of the fields in place of it."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-specialize-variant (cdr rows) name arity))
       ((unless (consp row)) rest)
       (head (car row)))
    (dpat-case
     head
     :wild (cons (append (dpat-wilds arity) (cdr row)) rest)
     :variant (if (equal head.name (acl2::str-fix name))
                  (cons (append (dpat-list-fit head.fields arity) (cdr row))
                        rest)
                rest)
     :otherwise rest))
  ///
  (defret rows-size-of-rows-specialize-variant
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-specialize-variant
                                rows-size-of-cons
                                dpat-list-size-when-consp
                                dpat-list-size-of-append
                                dpat-list-size-of-dpat-wilds
                                dpat-size)
             :expand ((rows-size rows))))))

(define rows-have-variant-p ((rows dpat-list-listp) (name stringp))
  :returns (yes/no booleanp)
  :short "Check if the first column of a matrix has a pattern of a variant."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (dpat-case (car row) :variant)
                  (equal (dpat-variant->name (car row))
                         (acl2::str-fix name))))
           (rows-have-variant-p (cdr rows) name)))
  ///
  (defruled rows-size-of-rows-specialize-variant-when-present
    (implies (rows-have-variant-p rows name)
             (< (rows-size (rows-specialize-variant rows name arity))
                (rows-size rows)))
    :rule-classes :linear
    :induct (rows-have-variant-p rows name)
    :enable (rows-have-variant-p
             rows-specialize-variant
             rows-size-of-cons
             dpat-list-size-when-consp
             dpat-list-size-of-append
             dpat-list-size-of-dpat-wilds
             dpat-size)
    :expand ((rows-size rows))))

(define rows-specialize-ref ((rows dpat-list-listp))
  :returns (new-rows dpat-list-listp)
  :short "Specialize a matrix by the constructor of a reference:
          the rows whose first pattern is a wildcard or a reference pattern,
          with the pattern it refers to in place of it."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-specialize-ref (cdr rows)))
       ((unless (consp row)) rest)
       (head (car row)))
    (dpat-case
     head
     :wild (cons row rest)
     :ref (cons (cons head.pattern (cdr row)) rest)
     :otherwise rest))
  ///
  (defret rows-size-of-rows-specialize-ref
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-specialize-ref
                                rows-size-of-cons
                                dpat-list-size-when-consp
                                dpat-list-size-of-cons
                                dpat-size)
             :expand ((rows-size rows))))))

(define rows-have-ref-p ((rows dpat-list-listp))
  :returns (yes/no booleanp)
  :short "Check if the first column of a matrix has a reference pattern."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (dpat-case (car row) :ref)))
           (rows-have-ref-p (cdr rows))))
  ///
  (defruled rows-size-of-rows-specialize-ref-when-present
    (implies (rows-have-ref-p rows)
             (< (rows-size (rows-specialize-ref rows))
                (rows-size rows)))
    :rule-classes :linear
    :induct (rows-have-ref-p rows)
    :enable (rows-have-ref-p
             rows-specialize-ref
             rows-size-of-cons
             dpat-list-size-when-consp
             dpat-list-size-of-cons
             dpat-size)
    :expand ((rows-size rows))))

(define array-view ((prefix dpat-listp)
                    (suffix dpat-listp)
                    (arity natp))
  :returns (dps dpat-listp)
  :hooks nil
  :short "The patterns of the elements of an array that a view shows,
          given the prefix and the suffix of a slice pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "A view of an array (see @(tsee rows-array-view))
     shows its first and its last elements, @('arity') in all;
     the prefix of a slice pattern is at most the first ones,
     and its suffix at most the last ones,
     with wildcards between them."))
  (append (dpat-list-fix prefix)
          (dpat-wilds (nfix (- (lnfix arity)
                               (+ (len prefix) (len suffix)))))
          (dpat-list-fix suffix))
  ///
  (defret dpat-list-size-of-array-view
    (equal (dpat-list-size dps)
           (+ (dpat-list-size prefix) (dpat-list-size suffix)))
    :hints (("Goal" :in-theory (enable dpat-list-size-of-append
                                       dpat-list-size-of-dpat-wilds)))))

(define rows-specialize-array ((rows dpat-list-listp) (arity natp))
  :returns (new-rows dpat-list-listp)
  :hooks nil
  :short "Specialize a matrix by a view of an array:
          the rows whose first pattern is a wildcard or a slice pattern,
          with the patterns of the elements of the view in place of it."
  (b* (((when (endp rows)) nil)
       (row (dpat-list-fix (car rows)))
       (rest (rows-specialize-array (cdr rows) arity))
       ((unless (consp row)) rest)
       (head (car row)))
    (dpat-case
     head
     :wild (cons (append (dpat-wilds arity) (cdr row)) rest)
     :array (cons (append (array-view head.prefix head.suffix arity)
                          (cdr row))
                  rest)
     :otherwise rest))
  ///
  (defret rows-size-of-rows-specialize-array
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable rows-specialize-array
                                rows-size-of-cons
                                dpat-list-size-when-consp
                                dpat-list-size-of-append
                                dpat-list-size-of-dpat-wilds
                                dpat-size)
             :expand ((rows-size rows))))))

(define rows-have-array-p ((rows dpat-list-listp))
  :returns (yes/no booleanp)
  :short "Check if the first column of a matrix has a slice pattern."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (dpat-case (car row) :array)))
           (rows-have-array-p (cdr rows))))
  ///
  (defruled rows-size-of-rows-specialize-array-when-present
    (implies (rows-have-array-p rows)
             (< (rows-size (rows-specialize-array rows arity))
                (rows-size rows)))
    :rule-classes :linear
    :induct (rows-have-array-p rows)
    :enable (rows-have-array-p
             rows-specialize-array
             rows-size-of-cons
             dpat-list-size-when-consp
             dpat-list-size-of-append
             dpat-list-size-of-dpat-wilds
             dpat-size)
    :expand ((rows-size rows))))

(define rows-array-view ((rows dpat-list-listp) (length natp))
  :returns (mv (prefix-length natp :rule-classes :type-prescription)
               (suffix-length natp :rule-classes :type-prescription))
  :short "The view of an array of a length
          through which the first column of a matrix is specialized:
          how many of its first and its last elements it shows."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('Slice::split') for an array:
     the longest prefix and the longest suffix of the slice patterns
     with @('..') in the column,
     or all the elements, if a slice pattern without @('..') is there,
     or if they add up to the length or more.
     A view shows one element at least, if the array has one,
     so that an array of positive length of a type without values
     has none (rustc's @('fixed_len_upper_bound'))."))
  (b* ((length (lnfix length))
       ((mv fixed prefix suffix) (rows-slice-lengths rows))
       ((when (or fixed (<= length (+ prefix suffix)))) (mv length 0))
       ((when (= (+ prefix suffix) 0)) (mv 1 0)))
    (mv prefix suffix))
  :prepwork
  ((define rows-slice-lengths ((rows dpat-list-listp))
     :returns (mv (fixed booleanp)
                  (prefix natp :rule-classes :type-prescription)
                  (suffix natp :rule-classes :type-prescription))
     :short "Whether the first column of a matrix has a slice pattern
             without @('..'),
             and the longest prefix and suffix of those with it."
     (b* (((when (endp rows)) (mv nil 0 0))
          ((mv fixed prefix suffix) (rows-slice-lengths (cdr rows)))
          (row (dpat-list-fix (car rows)))
          ((unless (and (consp row) (dpat-case (car row) :array)))
           (mv fixed prefix suffix))
          (head (car row))
          ((unless (dpat-array->rest head)) (mv t prefix suffix)))
       (mv fixed
           (max prefix (len (dpat-array->prefix head)))
           (max suffix (len (dpat-array->suffix head)))))
     :verify-guards :after-returns)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The integers that represent the ranges into which the patterns split a type.

(define rows-range-bounds ((rows dpat-list-listp))
  :returns (bounds integer-listp)
  :short "The bounds of the ranges in the first column of a matrix."
  (b* (((when (endp rows)) nil)
       (rest (rows-range-bounds (cdr rows)))
       (row (dpat-list-fix (car rows)))
       ((unless (and (consp row) (dpat-case (car row) :range))) rest)
       (lower? (dpat-range->lower (car row)))
       (upper? (dpat-range->upper (car row))))
    (append (and lower? (list lower?))
            (and upper? (list upper?))
            rest)))

(define integer-list-min ((ints integer-listp) (min integerp))
  :returns (new-min integerp :rule-classes :type-prescription)
  :short "The least of some integers and another."
  (b* ((min (lifix min))
       ((when (endp ints)) min))
    (integer-list-min (cdr ints) (min min (lifix (car ints))))))

(define integer-list-insert ((x integerp) (ints integer-listp))
  :returns (new-ints integer-listp)
  :short "Insert an integer in an ordered list of integers,
          if it is not there."
  (b* ((x (lifix x))
       ((when (endp ints)) (list x))
       (y (lifix (car ints)))
       ((when (= x y)) (cons y (integer-list-fix-aux (cdr ints))))
       ((when (< x y)) (cons x (cons y (integer-list-fix-aux (cdr ints))))))
    (cons y (integer-list-insert x (cdr ints))))
  :measure (acl2-count ints)
  :prepwork
  ((define integer-list-fix-aux ((ints integer-listp))
     :returns (new-ints integer-listp)
     (if (endp ints)
         nil
       (cons (lifix (car ints)) (integer-list-fix-aux (cdr ints)))))))

(define integer-list-sort ((ints integer-listp))
  :returns (sorted integer-listp)
  :short "Order some integers, without repetitions."
  (if (endp ints)
      nil
    (integer-list-insert (car ints) (integer-list-sort (cdr ints))))
  :verify-guards :after-returns)

(define integer-value-of-type-p ((point integerp) (type typep))
  :returns (yes/no booleanp)
  :short "Check if an integer is a value of an integer type,
          or the code point of a value of @('char')."
  (type-case type
             :integer (integer-type-value-p point type.type)
             :char (char-code-value-p point)
             :otherwise nil))

(define integer-list-values-of-type ((ints integer-listp) (type typep))
  :returns (values integer-listp)
  :short "The integers among some that are values of a type
          (see @(tsee integer-value-of-type-p))."
  (b* (((when (endp ints)) nil)
       (rest (integer-list-values-of-type (cdr ints) type)))
    (if (integer-value-of-type-p (car ints) type)
        (cons (lifix (car ints)) rest)
      rest)))

(define type-split-points ((rows dpat-list-listp) (type typep))
  :returns (points integer-listp)
  :short "The integers that represent the ranges
          into which the first column of a matrix splits
          an integer type or @('char'), in order."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('IntRange::split'), on the bounds of the ranges:
     the values of the type split into ranges between consecutive bounds,
     each of which either is in a range of the column or is not,
     and is represented by its least value,
     which matches the same rows as any other.
     These are the least value of the type, the bounds that are values,
     @('#xE000') for @('char'), after the surrogates,
     and for @('isize'), which has no least value,
     an integer below all the bounds."))
  (b* ((bounds (rows-range-bounds rows))
       (starts (type-case
                type
                :integer (integer-type-case
                          type.type
                          :isize (list (1- (integer-list-min bounds 1)))
                          :otherwise (list (integer-type-min type.type)))
                :char (list 0 #xe000)
                :otherwise nil)))
    (integer-list-sort
     (integer-list-values-of-type (append starts bounds) type))))

(define rows-points-covered ((points integer-listp) (rows dpat-list-listp))
  :returns (mv (covered integer-listp) (uncovered integer-listp))
  :short "Split some integers into those that a range
          in the first column of a matrix has, and the others."
  (b* (((when (endp points)) (mv nil nil))
       ((mv covered uncovered) (rows-points-covered (cdr points) rows))
       (point (lifix (car points))))
    (if (rows-cover-point-p rows point)
        (mv (cons point covered) uncovered)
      (mv covered (cons point uncovered)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Witnesses.

(define pattern-witness-list-anys ((n natp))
  :returns (ws pattern-witness-listp)
  :hooks nil
  :short "Witnesses of any value, as many as a number."
  (if (zp n)
      nil
    (cons (pattern-witness-any) (pattern-witness-list-anys (1- n)))))

(define pattern-witness-list-split ((n natp) (ws pattern-witness-listp))
  :returns (mv (first pattern-witness-listp) (rest pattern-witness-listp))
  :hooks nil
  :short "Split some witnesses into the first ones, as many as a number,
          and the rest; the first ones are witnesses of any value
          where there are too few."
  (b* (((when (zp n)) (mv nil (pattern-witness-list-fix ws)))
       ((mv first rest) (pattern-witness-list-split
                         (1- n)
                         (if (consp ws) (cdr ws) nil))))
    (mv (cons (if (consp ws)
                  (pattern-witness-fix (car ws))
                (pattern-witness-any))
              first)
        rest)))

(define pattern-witness-list-first ((ws pattern-witness-listp))
  :returns (w pattern-witnessp)
  :short "The first of some witnesses, or one of any value."
  (if (consp ws)
      (pattern-witness-fix (car ws))
    (pattern-witness-any)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The algorithm.

(define fields-columns ((types type-listp) (valid booleanp))
  :returns (columns column-listp)
  :short "The columns of the fields of a constructor:
          their types, at places as valid as that of the constructor."
  (if (endp types)
      nil
    (cons (make-column :type (car types) :valid valid)
          (fields-columns (cdr types) valid))))

(define column-repeat ((n natp) (type typep) (valid booleanp))
  :returns (columns column-listp)
  :hooks nil
  :short "Columns of one type, as many as a number."
  (if (zp n)
      nil
    (cons (make-column :type type :valid valid)
          (column-repeat (1- n) type valid))))

(define variant-names-first-missing ((names string-listp)
                                     (enum stringp)
                                     (rows dpat-list-listp)
                                     (valid booleanp)
                                     (inh inhabited-adtsp)
                                     (sigs signaturesp))
  :returns (mv (found booleanp) (name stringp))
  :short "The first of some variants of an enumeration, by name,
          that no pattern in the first column of a matrix has,
          and that has values at a place, if there is one."
  (b* (((when (endp names)) (mv nil ""))
       (name (acl2::str-fix (car names)))
       ((when (and (not (rows-have-variant-p rows name))
                   (type-list-inhabited-p (variant-types enum name sigs)
                                          valid
                                          inh)))
        (mv t name)))
    (variant-names-first-missing (cdr names) enum rows valid inh sigs)))

(define split-ctor-columns ((ctor split-ctorp)
                            (valid booleanp)
                            (rest column-listp))
  :returns (columns column-listp)
  :hooks nil
  :short "The columns of a matrix specialized by a split constructor:
          those of the fields of the constructor,
          at places as valid as that of the column but behind a reference,
          before the other columns."
  (split-ctor-case
   ctor
   :tuple (append (fields-columns ctor.types valid) (column-list-fix rest))
   :variant (append (fields-columns ctor.types valid) (column-list-fix rest))
   :ref (cons (make-column :type ctor.type :valid nil) (column-list-fix rest))
   :array (append (column-repeat (+ ctor.prefix ctor.suffix)
                                 ctor.element
                                 valid)
                  (column-list-fix rest))
   :otherwise (column-list-fix rest)))

(define rows-specialize ((ctor split-ctorp) (rows dpat-list-listp))
  :returns (new-rows dpat-list-listp)
  :hooks nil
  :short "Specialize a matrix by a split constructor."
  (split-ctor-case
   ctor
   :bool (rows-specialize-bool rows ctor.value)
   :point (rows-specialize-point rows ctor.value)
   :tuple (rows-specialize-tuple rows (len ctor.types))
   :variant (rows-specialize-variant rows ctor.name (len ctor.types))
   :ref (rows-specialize-ref rows)
   :array (rows-specialize-array rows (+ ctor.prefix ctor.suffix))
   :missing (rows-wild-tails rows))
  ///
  (defret rows-size-of-rows-specialize
    (<= (rows-size new-rows) (rows-size rows))
    :rule-classes :linear))

(define rows-have-split-ctor-p ((ctor split-ctorp) (rows dpat-list-listp))
  :returns (yes/no booleanp)
  :short "Check if a pattern in the first column of a matrix
          has a split constructor;
          the constructors that no pattern there has count as had."
  :long
  (xdoc::topstring
   (xdoc::p
    "Specializing a matrix by a constructor that a pattern has
     removes a constructor from the matrix,
     and specializing it by those that no pattern has
     removes its first column without adding constructors:
     either way, the algorithm progresses
     (see @(tsee matrix-witness))."))
  (split-ctor-case
   ctor
   :bool (rows-have-bool-p rows ctor.value)
   :point (rows-cover-point-p rows ctor.value)
   :tuple (rows-have-tuple-p rows)
   :variant (rows-have-variant-p rows ctor.name)
   :ref (rows-have-ref-p rows)
   :array (rows-have-array-p rows)
   :missing t)
  ///
  (defruled rows-size-of-rows-specialize-when-had
    (implies (and (rows-have-split-ctor-p ctor rows)
                  (not (split-ctor-case ctor :missing)))
             (< (rows-size (rows-specialize ctor rows))
                (rows-size rows)))
    :rule-classes :linear
    :enable (rows-have-split-ctor-p
             rows-specialize
             rows-size-of-rows-specialize-point-when-covered
             rows-size-of-rows-specialize-bool-when-present
             rows-size-of-rows-specialize-tuple-when-present
             rows-size-of-rows-specialize-variant-when-present
             rows-size-of-rows-specialize-ref-when-present
             rows-size-of-rows-specialize-array-when-present))

  (defruled rows-size-of-rows-specialize-when-missing
    (implies (split-ctor-case ctor :missing)
             (<= (rows-size (rows-specialize ctor rows))
                 (rows-size rows)))
    :rule-classes :linear
    :enable rows-specialize))

(define split-ctor-apply ((ctor split-ctorp) (ws pattern-witness-listp))
  :returns (new-ws pattern-witness-listp)
  :hooks nil
  :short "The witnesses of the columns of a matrix,
          from those of the matrix specialized by a split constructor."
  (split-ctor-case
   ctor
   :bool (cons (pattern-witness-bool ctor.value)
               (pattern-witness-list-fix ws))
   :point (cons (pattern-witness-integer ctor.value)
                (pattern-witness-list-fix ws))
   :tuple (b* (((mv fields ws)
                (pattern-witness-list-split (len ctor.types) ws)))
            (cons (pattern-witness-tuple fields) ws))
   :variant (b* (((mv fields ws)
                  (pattern-witness-list-split (len ctor.types) ws)))
              (cons (pattern-witness-variant ctor.name fields) ws))
   :ref (cons (pattern-witness-reference (pattern-witness-list-first ws))
              (pattern-witness-list-fix (if (consp ws) (cdr ws) nil)))
   :array (b* (((mv prefix ws) (pattern-witness-list-split ctor.prefix ws))
               ((mv suffix ws) (pattern-witness-list-split ctor.suffix ws)))
            (cons (pattern-witness-array prefix suffix) ws))
   :missing (cons ctor.witness (pattern-witness-list-fix ws))))

(define bool-split ((rows dpat-list-listp))
  :returns (ctors split-ctor-listp)
  :short "The split constructors of a column of type @('bool'):
          @('false') and @('true') if a pattern there has them,
          and the missing ones, if any."
  (b* ((false (rows-have-bool-p rows nil))
       (true (rows-have-bool-p rows t)))
    (append (and false (list (split-ctor-bool nil)))
            (and true (list (split-ctor-bool t)))
            (and (not (and false true))
                 (list (split-ctor-missing
                        (cond (false (pattern-witness-bool t))
                              (true (pattern-witness-bool nil))
                              (t (pattern-witness-any)))))))))

(define integer-list-point-ctors ((points integer-listp))
  :returns (ctors split-ctor-listp)
  :short "The split constructors of some integers
          that represent ranges of integers."
  (if (endp points)
      nil
    (cons (split-ctor-point (car points))
          (integer-list-point-ctors (cdr points)))))

(define integer-split ((rows dpat-list-listp) (type typep))
  :returns (ctors split-ctor-listp)
  :short "The split constructors of a column
          of an integer type or of @('char'):
          the ranges into which the ranges of the column split the type
          (see @(tsee type-split-points)),
          those that a range there has, each by an integer of it,
          and the others, if any."
  :long
  (xdoc::topstring
   (xdoc::p
    "The witness of the others is the least integer of the first one,
     or @(':any') if no range of the column has any,
     as rustc reports @('_') for a column without ranges."))
  (b* (((mv covered uncovered)
        (rows-points-covered (type-split-points rows type) rows)))
    (append (integer-list-point-ctors covered)
            (and (consp uncovered)
                 (list (split-ctor-missing
                        (if (consp covered)
                            (pattern-witness-integer (car uncovered))
                          (pattern-witness-any))))))))

(define variant-names-present-ctors ((names string-listp)
                                     (enum stringp)
                                     (rows dpat-list-listp)
                                     (sigs signaturesp))
  :returns (ctors split-ctor-listp)
  :short "The split constructors of the variants of an enumeration,
          among some, by name,
          that a pattern in the first column of a matrix has, in order."
  (b* (((when (endp names)) nil)
       (name (acl2::str-fix (car names)))
       (rest (variant-names-present-ctors (cdr names) enum rows sigs)))
    (if (rows-have-variant-p rows name)
        (cons (split-ctor-variant name (variant-types enum name sigs))
              rest)
      rest)))

(define enum-split ((rows dpat-list-listp)
                    (enum stringp)
                    (valid booleanp)
                    (inh inhabited-adtsp)
                    (sigs signaturesp))
  :returns (ctors split-ctor-listp)
  :short "The split constructors of a column of an enumeration
          with some variants:
          those of the variants that a pattern there has,
          and the others, if one of them has values at the place."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variant is looked up by its name, as for its values
     (see @(tsee value-of-type-p))."))
  (b* ((names (enum-variant-list-names (enum-variants enum sigs)))
       (present (variant-names-present-ctors names enum rows sigs))
       ((mv found name)
        (variant-names-first-missing names enum rows valid inh sigs)))
    (append present
            (and found
                 (list (split-ctor-missing
                        (pattern-witness-variant
                         name
                         (pattern-witness-list-anys
                          (len (variant-types enum name sigs))))))))))

(define column-split ((rows dpat-list-listp)
                      (column columnp)
                      (inh inhabited-adtsp)
                      (sigs signaturesp))
  :returns (ctors split-ctor-listp)
  :short "The split constructors of the first column of a matrix,
          as rustc's @('split_column_ctors') computes them."
  :long
  (xdoc::topstring
   (xdoc::p
    "A type with one constructor, a tuple, a struct, a reference,
     or an array, has it if a pattern of the column has it,
     and otherwise the missing ones, if the type has values at the place.
     A type without constructors has none at a valid place,
     and the invalid value at another,
     which only wildcards match (see @(tsee value-of-type-p)).
     The constructors that have no values at the place,
     which rustc calls empty, are not among the missing ones:
     no value needs a pattern there."))
  (b* ((type (column->type column))
       (valid (column->valid column)))
    (type-case
     type
     :bool (bool-split rows)
     :integer (integer-split rows type)
     :char (integer-split rows type)
     :tuple
     (cond ((rows-have-tuple-p rows) (list (split-ctor-tuple type.elements)))
           ((type-inhabited-p type valid inh)
            (list (split-ctor-missing
                   (pattern-witness-tuple
                    (pattern-witness-list-anys (len type.elements))))))
           (t nil))
     :struct
     (b* (((mv & types) (struct-field-types type.name sigs)))
       (cond ((rows-have-tuple-p rows) (list (split-ctor-tuple types)))
             ((type-inhabited-p type valid inh)
              (list (split-ctor-missing
                     (pattern-witness-tuple
                      (pattern-witness-list-anys (len types))))))
             (t nil)))
     :array
     (cond ((rows-have-array-p rows)
            (b* (((mv prefix suffix) (rows-array-view rows type.length)))
              (list (split-ctor-array type.type prefix suffix))))
           ((type-inhabited-p type valid inh)
            (list (split-ctor-missing (pattern-witness-array nil nil))))
           (t nil))
     :reference
     (cond ((rows-have-ref-p rows) (list (split-ctor-ref type.type)))
           ((type-inhabited-p type valid inh)
            (list (split-ctor-missing
                   (pattern-witness-reference (pattern-witness-any)))))
           (t nil))
     :enum
     (cond ((consp (enum-variants type.name sigs))
            (enum-split rows type.name valid inh sigs))
           ((and (not valid)
                 (type-without-constructors-p type sigs))
            (list (split-ctor-missing (pattern-witness-invalid))))
           (t nil))
     :never (if valid
                nil
              (list (split-ctor-missing (pattern-witness-invalid)))))))

(defines matrix-witness
  :short "rustc's usefulness algorithm,
          which finds a witness of non-exhaustiveness."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee matrix-witness) looks for values of the types of the columns,
     at their places, that no row of a matrix of patterns matches
     (rustc's @('compute_exhaustiveness_and_usefulness'),
     for the wildcard row that it adds).
     It returns whether it finds some, and their witnesses.
     A matrix without columns has one value, the empty tuple,
     which a row matches if there is one.
     Otherwise, as rustc does,
     the algorithm splits the constructors of the type of the first column
     (see @(tsee column-split)),
     and for each split constructor, in order,
     specializes the matrix by it (see @(tsee rows-specialize))
     and looks for values in the specialized matrix,
     whose first columns are the fields of the constructor
     (see @(tsee split-ctor-columns));
     for the constructors that no pattern of the column has,
     the specialized matrix has the rows
     whose pattern there is a wildcard, without the column.
     The witnesses of the matrix are made from
     those of the specialized one (see @(tsee split-ctor-apply)).")
   (xdoc::p
    "Each step removes a constructor from the matrix,
     or removes its first column with no more constructors,
     so the algorithm terminates.
     @('inh') says which structs and enumerations have values
     (see @(tsee crate-inhabited-adts))."))
  :flag-local nil
  :ruler-extenders :all

  (define matrix-witness ((rows dpat-list-listp)
                          (columns column-listp)
                          (inh inhabited-adtsp)
                          (sigs signaturesp))
    :returns (mv (found booleanp)
                 (witnesses pattern-witness-listp))
    :measure (acl2::nat-list-measure (list (rows-size rows)
                                           (len columns)
                                           2
                                           0))
    (b* (((when (endp columns))
          (if (consp rows) (mv nil nil) (mv t nil)))
         (column (car columns)))
      (split-ctors-witness (column-split rows column inh sigs)
                           rows
                           (column->valid column)
                           (cdr columns)
                           inh
                           sigs)))

  (define split-ctors-witness ((ctors split-ctor-listp)
                               (rows dpat-list-listp)
                               (valid booleanp)
                               (rest column-listp)
                               (inh inhabited-adtsp)
                               (sigs signaturesp))
    :returns (mv (found booleanp)
                 (witnesses pattern-witness-listp))
    :measure (acl2::nat-list-measure (list (rows-size rows)
                                           (1+ (len rest))
                                           0
                                           (len ctors)))
    :short "Specialize a matrix by each of some split constructors
            of its first column, whose place is known to be valid or not,
            until a witness is found."
    (b* (((when (endp ctors)) (mv nil nil))
         (ctor (split-ctor-fix (car ctors)))
         ((mv found ws)
          (if (rows-have-split-ctor-p ctor rows)
              (matrix-witness (rows-specialize ctor rows)
                              (split-ctor-columns ctor valid rest)
                              inh
                              sigs)
            (mv nil nil)))
         ((when found) (mv t (split-ctor-apply ctor ws))))
      (split-ctors-witness (cdr ctors) rows valid rest inh sigs)))

  :hints (("Goal" :in-theory (enable
                              acl2::o<-of-nat-list-measure
                              acl2::o-p-of-nat-list-measure
                              len
                              nfix
                              split-ctor-columns
                              rows-size-of-rows-specialize-when-had
                              rows-size-of-rows-specialize-when-missing)))

  :verify-guards :after-returns)

(define dpat-list-rows ((dps dpat-listp))
  :returns (rows dpat-list-listp)
  :short "The rows of a matrix with one column, of some patterns."
  (if (endp dps)
      nil
    (cons (list (dpat-fix (car dps)))
          (dpat-list-rows (cdr dps)))))

(define patterns-witness ((patterns rust$::pattern-listp)
                          (type typep)
                          (valid booleanp)
                          (env typing-envp)
                          (inh inhabited-adtsp))
  :returns (mv (found booleanp) (witness pattern-witnessp))
  :hooks nil
  :short "Look for a value of a type, at a place known to be valid or not,
          that no pattern among some matches,
          and return whether there is one, and its witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "The patterns are lowered and their alternatives expanded,
     and each is a row of a matrix with one column
     (see @(tsee matrix-witness)),
     at the place of the scrutinee,
     with rustc's exception for a type without constructors
     (see @(tsee scrutinee-valid-p))."))
  (b* ((sigs (typing-env->sigs env))
       (valid (scrutinee-valid-p valid type sigs))
       (alts (dpat-list-expand-alternatives
              (pattern-list-lower patterns type env)))
       ((mv found ws)
        (matrix-witness (dpat-list-rows alts)
                        (list (make-column :type type :valid valid))
                        inh
                        sigs)))
    (mv found (pattern-witness-list-first ws))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Printing witnesses.

(define char-code-witness-string ((code integerp))
  :returns (string stringp)
  :short "Write the code point of a character as a character literal:
          the character if it is printable ASCII
          and needs no escape, or a Unicode escape."
  (b* ((code (lifix code)))
    (if (and (<= 32 code)
             (<= code 126)
             (not (= code 39))
             (not (= code 92)))
        (str::cat "'" (coerce (list (code-char code)) 'string) "'")
      (str::cat "'\\u{" (str::nat-to-hex-string (nfix code)) "}'")))
  :guard-hints (("Goal" :in-theory (enable character-listp))))

(define integer-witness-string ((value integerp) (type typep))
  :returns (string stringp)
  :short "Write an integer of a witness, of an integer type or of @('char')."
  :long
  (xdoc::topstring
   (xdoc::p
    "An integer of an integer type is written with the suffix of the type,
     as rustc writes it, as in @('255_u8').
     A value of @('usize') or @('isize') beyond the range of the type
     (see @(tsee integer-type-value-p))
     is written as rustc writes it,
     as @('usize::MAX..'), @('isize::MAX..'), or @('..isize::MIN')."))
  (b* ((value (lifix value)))
    (type-case
     type
     :integer (b* ((itype type.type))
                (cond ((< (integer-type-max itype) value)
                       (str::cat (integer-type-name itype) "::MAX.."))
                      ((< value (integer-type-min itype))
                       (str::cat ".." (integer-type-name itype) "::MIN"))
                      (t (str::cat (str::int-to-dec-string value)
                                   "_"
                                   (integer-type-name itype)))))
     :char (char-code-witness-string value)
     :otherwise (str::int-to-dec-string value))))

(define struct-fields ((name stringp) (sigs signaturesp))
  :returns (fields fieldsp)
  :short "The fields of a struct, or none if there is no struct of a name."
  (b* ((table (signatures->structs sigs))
       (name (acl2::str-fix name)))
    (if (omap::assoc name table)
        (omap::lookup name table)
      (fields-unit))))

(define variant-fields ((enum stringp) (variant stringp) (sigs signaturesp))
  :returns (fields fieldsp)
  :short "The fields of a variant of an enumeration,
          or none if there is no such variant."
  (b* (((mv & fields)
        (enum-variant-list-fields variant (enum-variants enum sigs))))
    fields))

(defines pattern-witness-string
  :short "Write a witness of non-exhaustiveness, of a type, as a pattern,
          as rustc does in the message of its errors E0004 and E0005."
  :flag-local nil

  (define pattern-witness-string ((w pattern-witnessp)
                                  (type typep)
                                  (sigs signaturesp))
    :returns (string stringp)
    :measure (two-nats-measure (pattern-witness-count w) 0)
    (pattern-witness-case
     w
     :any "_"
     :invalid "_"
     :integer (integer-witness-string w.value type)
     :bool (if w.value "true" "false")
     :tuple
     (type-case
      type
      :tuple (str::cat "("
                       (pattern-witness-list-string w.elements
                                                    type.elements
                                                    sigs)
                       (if (= (len w.elements) 1) ",)" ")"))
      :struct (str::cat type.name
                        (fields-witness-string w.elements
                                               (struct-fields type.name sigs)
                                               sigs))
      :otherwise "_")
     :array
     (b* ((element (type-array-element type))
          (prefix (pattern-witness-list-same-string w.prefix element sigs))
          (suffix (pattern-witness-list-same-string w.suffix element sigs))
          ((when (= (+ (len w.prefix) (len w.suffix))
                    (type-array-length type)))
           (str::cat "["
                     prefix
                     (if (and (consp w.prefix) (consp w.suffix)) ", " "")
                     suffix
                     "]")))
       (str::cat "["
                 prefix
                 (if (consp w.prefix) ", " "")
                 ".."
                 (if (consp w.suffix) ", " "")
                 suffix
                 "]"))
     :variant
     (b* (((unless (type-case type :enum)) "_")
          (enum (type-enum->name type)))
       (str::cat enum
                 "::"
                 w.name
                 (fields-witness-string w.fields
                                        (variant-fields enum w.name sigs)
                                        sigs)))
     :reference (str::cat "&"
                          (pattern-witness-string w.value
                                                  (type-referent type)
                                                  sigs))))

  (define pattern-witness-list-string ((ws pattern-witness-listp)
                                       (types type-listp)
                                       (sigs signaturesp))
    :returns (string stringp)
    :measure (two-nats-measure (pattern-witness-list-count ws) 0)
    :short "Write witnesses of some types, separated by commas."
    (b* (((when (endp ws)) "")
         (first (pattern-witness-string (car ws)
                                        (type-list-first types)
                                        sigs))
         ((when (endp (cdr ws))) first))
      (str::cat first
                ", "
                (pattern-witness-list-string (cdr ws)
                                             (if (consp types) (cdr types) nil)
                                             sigs))))

  (define pattern-witness-list-same-string ((ws pattern-witness-listp)
                                            (type typep)
                                            (sigs signaturesp))
    :returns (string stringp)
    :measure (two-nats-measure (pattern-witness-list-count ws) 0)
    :short "Write witnesses of one type, separated by commas."
    (b* (((when (endp ws)) "")
         (first (pattern-witness-string (car ws) type sigs))
         ((when (endp (cdr ws))) first))
      (str::cat first
                ", "
                (pattern-witness-list-same-string (cdr ws) type sigs))))

  (define named-fields-witness-string ((ws pattern-witness-listp)
                                       (fields field-listp)
                                       (sigs signaturesp))
    :returns (string stringp)
    :measure (two-nats-measure (pattern-witness-list-count ws) 0)
    :short "Write witnesses of named fields, with their names,
            separated by commas."
    (b* (((when (or (endp ws) (endp fields))) "")
         (field (car fields))
         (first (str::cat (field->name field)
                          ": "
                          (pattern-witness-string (car ws)
                                                  (field->type field)
                                                  sigs)))
         ((when (or (endp (cdr ws)) (endp (cdr fields)))) first))
      (str::cat first
                ", "
                (named-fields-witness-string (cdr ws) (cdr fields) sigs))))

  (define fields-witness-string ((ws pattern-witness-listp)
                                 (fields fieldsp)
                                 (sigs signaturesp))
    :returns (string stringp)
    :measure (two-nats-measure (pattern-witness-list-count ws) 1)
    :short "Write the witnesses of the fields of a struct or a variant:
            with their names between braces,
            between parentheses, or not at all, as the fields are."
    (fields-case
     fields
     :named (str::cat " { "
                      (named-fields-witness-string ws fields.fields sigs)
                      " }")
     :tuple (str::cat "("
                      (pattern-witness-list-string ws fields.types sigs)
                      ")")
     :unit ""))

  :hints (("Goal" :in-theory (enable nfix)))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Range patterns without values.

(define range-pattern-bound-out-of-range-p
  ((bound rust$::range-pattern-boundp))
  :returns (yes/no booleanp)
  :short "Check if a bound of a range pattern is an integer literal
          outside the range of its type, before it is taken modulo the range."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('error_on_literal_overflow'):
     a literal of a value above the greatest of its type,
     or, negated, above the greatest plus one."))
  (b* (((unless (rust$::range-pattern-bound-case bound :literal)) nil)
       (literal (rust$::range-pattern-bound-literal->literal bound))
       (negative (rust$::range-pattern-bound-literal->negative bound))
       ((unless (rust$::literal-case literal :lit)) nil)
       (lit (rust$::literal-lit->lit literal))
       ((unless (rust$::lit-case lit :int)) nil)
       (int (rust$::lit-int->int lit))
       (itype? (integer-type-from-name (rust$::int-lit->suffix int)))
       ((unless itype?) nil)
       (n (rust$::int-lit-value int))
       (max (integer-type-max itype?)))
    (if negative
        (< (1+ max) n)
      (< max n))))

(define range-pattern-bound-type-name ((bound rust$::range-pattern-boundp))
  :returns (name stringp)
  :short "The name of the type of a bound of a range pattern,
          or the empty string if it has none."
  (b* (((unless (rust$::range-pattern-bound-case bound :literal)) "")
       (type? (literal-type
               (rust$::range-pattern-bound-literal->literal bound)))
       ((unless type?) "")
       (type (type-option-some->val type?)))
    (type-case type
               :integer (integer-type-name type.type)
               :char "char"
               :otherwise "")))

(define range-bound-out-of-range-error ((bound rust$::range-pattern-boundp))
  :returns (description stringp)
  :short "The description of the error of a range pattern without values,
          with a bound outside the range of its type."
  (str::cat "a literal out of range for `"
            (range-pattern-bound-type-name bound)
            "` in a range pattern"))

(define range-pattern-error ((pattern rust$::pattern-no-top-altp))
  :returns (description stringp)
  :short "The description of the error of a range pattern without values,
          as rustc reports it (see @(tsee range-pattern-valid-p)):
          a literal out of range for its type if one of its bounds is,
          the lower bound first, or else error E0030 or E0579."
  (rust$::pattern-no-top-alt-case
   pattern
   :range-exclusive-pattern
   (cond ((range-pattern-bound-out-of-range-p pattern.lower)
          (range-bound-out-of-range-error pattern.lower))
         ((range-pattern-bound-out-of-range-p pattern.upper)
          (range-bound-out-of-range-error pattern.upper))
         (t "a range a..b with a not below b (E0579)"))
   :range-inclusive-pattern
   (cond ((range-pattern-bound-out-of-range-p pattern.lower)
          (range-bound-out-of-range-error pattern.lower))
         ((range-pattern-bound-out-of-range-p pattern.upper)
          (range-bound-out-of-range-error pattern.upper))
         (t "a range a..=b with a above b (E0030)"))
   :range-to-exclusive-pattern
   (if (range-pattern-bound-out-of-range-p pattern.upper)
       (range-bound-out-of-range-error pattern.upper)
     "a range ..b with b the least value of its type (E0579)")
   :otherwise ""))

(define range-pattern-span ((pattern rust$::pattern-no-top-altp))
  :returns (span rust$::spanp)
  :short "The span of a range pattern."
  (rust$::pattern-no-top-alt-case
   pattern
   :range-exclusive-pattern (rust$::node-info->span pattern.info)
   :range-inclusive-pattern (rust$::node-info->span pattern.info)
   :range-from-pattern (rust$::node-info->span pattern.info)
   :range-to-exclusive-pattern (rust$::node-info->span pattern.info)
   :range-to-inclusive-pattern (rust$::node-info->span pattern.info)
   :otherwise (rust$::irr-span)))

(defines pattern-invalid-range
  :short "The first range pattern without values in a pattern, if any
          (see @(tsee pattern-ranges-valid-p))."
  :flag-local nil

  (define pattern-invalid-range ((pattern rust$::patternp))
    :returns (range? rust$::pattern-no-top-alt-optionp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-invalid-range
     (rust$::pattern->alternatives pattern)))

  (define pattern-no-top-alt-list-invalid-range
    ((patterns rust$::pattern-no-top-alt-listp))
    :returns (range? rust$::pattern-no-top-alt-optionp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (if (endp patterns)
        nil
      (or (pattern-no-top-alt-invalid-range (car patterns))
          (pattern-no-top-alt-list-invalid-range (cdr patterns)))))

  (define pattern-no-top-alt-invalid-range
    ((pattern rust$::pattern-no-top-altp))
    :returns (range? rust$::pattern-no-top-alt-optionp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern
     (rust$::pattern-no-top-alt-option-case
      pattern.subpattern
      :some (pattern-no-top-alt-invalid-range pattern.subpattern.val)
      :none nil)
     :reference-pattern (pattern-no-top-alt-invalid-range pattern.pattern)
     :struct-pattern (struct-pattern-field-list-invalid-range pattern.fields)
     :tuple-struct-pattern (pattern-list-invalid-range pattern.items)
     :tuple-pattern (pattern-list-invalid-range pattern.items)
     :grouped-pattern (pattern-invalid-range pattern.pattern)
     :slice-pattern (pattern-list-invalid-range pattern.items)
     :otherwise (if (range-pattern-valid-p pattern)
                    nil
                  (rust$::pattern-no-top-alt-fix pattern))))

  (define pattern-list-invalid-range ((patterns rust$::pattern-listp))
    :returns (range? rust$::pattern-no-top-alt-optionp)
    :measure (rust$::pattern-list-count patterns)
    (if (endp patterns)
        nil
      (or (pattern-invalid-range (car patterns))
          (pattern-list-invalid-range (cdr patterns)))))

  (define struct-pattern-field-list-invalid-range
    ((fields rust$::struct-pattern-field-listp))
    :returns (range? rust$::pattern-no-top-alt-optionp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (b* (((when (endp fields)) nil)
         (field (car fields)))
      (or (rust$::struct-pattern-field-case
           field
           :tuple-index (pattern-invalid-range field.pattern)
           :identifier (pattern-invalid-range field.pattern)
           :otherwise nil)
          (struct-pattern-field-list-invalid-range (cdr fields)))))

  :verify-guards :after-returns)

(define check-pattern-ranges ((pattern rust$::patternp))
  :returns (erp true-listp)
  :hooks nil
  :short "Check that the range patterns in a pattern have values,
          and return an error otherwise, or @('nil')."
  (b* ((range? (pattern-invalid-range pattern))
       ((unless range?) nil))
    (list :invalid
          (range-pattern-span range?)
          (range-pattern-error range?))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The checker of crates.

(define pattern-not-covered ((patterns rust$::pattern-listp)
                             (type typep)
                             (valid booleanp)
                             (env typing-envp)
                             (inh inhabited-adtsp))
  :returns (mv (found booleanp) (witness stringp))
  :hooks nil
  :short "Look for a value that no pattern among some matches,
          and return whether there is one, and its witness, written."
  (b* (((mv found w) (patterns-witness patterns type valid env inh)))
    (mv found
        (pattern-witness-string w type (typing-env->sigs env)))))

(defines check-expression-patterns
  :short "Check the patterns of expressions, blocks, and statements,
          following @(tsee expression-patterns-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each returns an error, or @('nil')."))
  :flag-local nil
  :ruler-extenders :all

  (define check-expression-patterns ((expr rust$::expressionp)
                                     (typing node-typingp)
                                     (env typing-envp)
                                     (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::expression-count expr)
    (b* ((parts (node-typing->parts typing))
         (p0 (part-0 parts))
         (p1 (part-1 parts)))
      (rust$::expression-case
       expr
       :borrow-expression (check-expression-patterns expr.expression p0 env inh)
       :dereference-expression
       (check-expression-patterns expr.expression p0 env inh)
       :negation-expression
       (check-expression-patterns expr.expression p0 env inh)
       :arithmetic-or-logical-expression
       (or (check-expression-patterns expr.left p0 env inh)
           (check-expression-patterns expr.right p1 env inh))
       :comparison-expression
       (or (check-expression-patterns expr.left p0 env inh)
           (check-expression-patterns expr.right p1 env inh))
       :lazy-boolean-expression
       (or (check-expression-patterns expr.left p0 env inh)
           (check-expression-patterns expr.right p1 env inh))
       :type-cast-expression
       (check-expression-patterns expr.expression p0 env inh)
       :assignment-expression
       (or (check-expression-patterns expr.left p0 env inh)
           (check-expression-patterns expr.right p1 env inh))
       :compound-assignment-expression
       (or (check-expression-patterns expr.left p0 env inh)
           (check-expression-patterns expr.right p1 env inh))
       :grouped-expression
       (check-expression-patterns expr.expression p0 env inh)
       :array-expression
       (rust$::array-elements-option-case
        expr.elements
        :none nil
        :some (rust$::array-elements-case
               expr.elements.val
               :list (check-expression-list-patterns
                      (rust$::array-elements-list->elements expr.elements.val)
                      parts
                      env
                      inh)
               :repeat (check-expression-patterns
                        (rust$::array-elements-repeat->repeat-operand
                         expr.elements.val)
                        p0
                        env
                        inh)))
       :index-expression
       (or (check-expression-patterns expr.expression p0 env inh)
           (check-expression-patterns expr.index p1 env inh))
       :tuple-expression
       (check-expression-list-patterns expr.elements parts env inh)
       :tuple-indexing-expression
       (check-expression-patterns expr.expression p0 env inh)
       :struct-expr-struct
       (b* ((field-typings (node-typing-list-prefix expr.fields parts))
            (base-typings (node-typing-list-suffix expr.fields parts)))
         (or (check-struct-expr-field-list-patterns expr.fields
                                                    field-typings
                                                    env
                                                    inh)
             (rust$::expression-option-case
              expr.base
              :some (check-expression-patterns expr.base.val
                                               (part-0 base-typings)
                                               env
                                               inh)
              :none nil)))
       :call-expression
       (check-expression-list-patterns expr.arguments parts env inh)
       :field-expression (check-expression-patterns expr.expression p0 env inh)
       :break-expression
       (rust$::expression-option-case
        expr.expression
        :some (check-expression-patterns expr.expression.val p0 env inh)
        :none nil)
       :return-expression
       (rust$::expression-option-case
        expr.expression
        :some (check-expression-patterns expr.expression.val p0 env inh)
        :none nil)
       :block-expression (check-block-patterns expr.block p0 env inh)
       :infinite-loop-expression (check-block-patterns expr.block p0 env inh)
       :predicate-loop-expression
       (or (check-conditions-patterns expr.conditions p0 env inh)
           (check-block-patterns expr.block p1 env inh))
       :label-block-expression (check-block-patterns expr.block p0 env inh)
       :if-expression
       (or (check-conditions-patterns expr.conditions p0 env inh)
           (check-block-patterns expr.block p1 env inh)
           (rust$::expression-option-case
            expr.else
            :some (check-expression-patterns expr.else.val
                                             (part-0 (cddr parts))
                                             env
                                             inh)
            :none nil))
       :match-expression
       (b* ((erp (or (check-expression-patterns expr.scrutinee p0 env inh)
                     (check-match-arm-list-patterns expr.arms
                                                    (cdr parts)
                                                    env
                                                    inh)))
            ((when erp) erp)
            ((mv found witness)
             (pattern-not-covered
              (match-arm-list-unguarded-patterns expr.arms)
              (node-typing->type p0)
              (expression-valid-place-p expr.scrutinee p0)
              env
              inh))
            ((unless found) nil))
         (list :invalid
               (expression-span expr)
               (str::cat "a match whose arms are not exhaustive (E0004): "
                         "pattern "
                         witness
                         " not covered")))
       :otherwise nil)))

  (define check-expression-list-patterns ((exprs rust$::expression-listp)
                                          (typings node-typing-listp)
                                          (env typing-envp)
                                          (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::expression-list-count exprs)
    (if (endp exprs)
        nil
      (or (check-expression-patterns (car exprs) (part-0 typings) env inh)
          (check-expression-list-patterns (cdr exprs)
                                          (if (consp typings) (cdr typings) nil)
                                          env
                                          inh))))

  (define check-struct-expr-field-patterns ((field rust$::struct-expr-fieldp)
                                            (typing node-typingp)
                                            (env typing-envp)
                                            (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::struct-expr-field-count field)
    (rust$::struct-expr-field-case
     field
     :shorthand nil
     :identifier (check-expression-patterns field.expression typing env inh)
     :tuple-index (check-expression-patterns field.expression typing env inh)))

  (define check-struct-expr-field-list-patterns
    ((fields rust$::struct-expr-field-listp)
     (typings node-typing-listp)
     (env typing-envp)
     (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::struct-expr-field-list-count fields)
    (if (endp fields)
        nil
      (or (check-struct-expr-field-patterns (car fields)
                                            (part-0 typings)
                                            env
                                            inh)
          (check-struct-expr-field-list-patterns (cdr fields)
                                                 (if (consp typings)
                                                     (cdr typings)
                                                   nil)
                                                 env
                                                 inh))))

  (define check-match-arm-patterns ((arm rust$::match-armp)
                                    (typing node-typingp)
                                    (env typing-envp)
                                    (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::match-arm-count arm)
    (b* (((rust$::match-arm arm) arm)
         (parts (node-typing->parts typing)))
      (or (check-pattern-ranges arm.pattern)
          (rust$::conditions-option-case
           arm.guard
           :some (if (rust$::conditions-case arm.guard.val :expression)
                     (or (check-expression-patterns
                          (rust$::conditions-expression->expression
                           arm.guard.val)
                          (part-0 parts)
                          env
                          inh)
                         (check-expression-patterns arm.body
                                                    (part-1 parts)
                                                    env
                                                    inh))
                   (list :invalid
                         (rust$::node-info->span arm.info)
                         "a guard that is a let chain"))
           :none (check-expression-patterns arm.body (part-0 parts) env inh)))))

  (define check-match-arm-list-patterns ((arms rust$::match-arm-listp)
                                         (typings node-typing-listp)
                                         (env typing-envp)
                                         (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::match-arm-list-count arms)
    (if (endp arms)
        nil
      (or (check-match-arm-patterns (car arms) (part-0 typings) env inh)
          (check-match-arm-list-patterns (cdr arms)
                                         (if (consp typings) (cdr typings) nil)
                                         env
                                         inh))))

  (define check-conditions-patterns ((conditions rust$::conditionsp)
                                     (typing node-typingp)
                                     (env typing-envp)
                                     (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::conditions-count conditions)
    (rust$::conditions-case
     conditions
     :expression (check-expression-patterns conditions.expression
                                            typing
                                            env
                                            inh)
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (endp (cdr lets))
                        (rust$::let-chain-condition-case (car lets) :let)))
           (list :invalid (rust$::irr-span) "a let chain"))
          (let-condition (car lets)))
       (or (check-pattern-ranges
            (rust$::let-chain-condition-let->pattern let-condition))
           (check-expression-patterns
            (rust$::let-chain-condition-let->scrutinee let-condition)
            typing
            env
            inh)))))

  (define check-block-patterns ((block rust$::block-expressionp)
                                (typing node-typingp)
                                (env typing-envp)
                                (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::block-expression-count block)
    (b* ((stmts (block-statements block))
         (tail? (block-tail block))
         (parts (node-typing->parts typing)))
      (or (check-statement-list-patterns stmts
                                         (node-typing-list-prefix stmts parts)
                                         env
                                         inh)
          (rust$::expression-option-case
           tail?
           :some (check-expression-patterns
                  (rust$::expression-option-some->val tail?)
                  (part-0 (node-typing-list-suffix stmts parts))
                  env
                  inh)
           :none nil))))

  (define check-statement-list-patterns ((stmts rust$::statement-listp)
                                         (typings node-typing-listp)
                                         (env typing-envp)
                                         (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::statement-list-count stmts)
    (if (endp stmts)
        nil
      (or (check-statement-patterns (car stmts) (part-0 typings) env inh)
          (check-statement-list-patterns (cdr stmts)
                                         (if (consp typings) (cdr typings) nil)
                                         env
                                         inh))))

  (define check-statement-patterns ((stmt rust$::statementp)
                                    (typing node-typingp)
                                    (env typing-envp)
                                    (inh inhabited-adtsp))
    :returns (erp true-listp)
    :measure (rust$::statement-count stmt)
    (b* ((p0 (part-0 (node-typing->parts typing))))
      (rust$::statement-case
       stmt
       :let-statement
       (b* ((span (statement-span stmt))
            ((unless (rust$::type-option-case stmt.type :some))
             (list :invalid span "a let without a type"))
            (type (denoted-type (rust$::type-option-some->val stmt.type)
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type))
             (list :invalid span "a let of a type that does not denote one"))
            (pattern (pattern-of-no-top-alt stmt.pattern))
            (erp (check-pattern-ranges pattern))
            ((when erp) erp)
            (erp (rust$::expression-option-case
                  stmt.expression
                  :some (check-expression-patterns stmt.expression.val
                                                   p0
                                                   env
                                                   inh)
                  :none nil))
            ((when erp) erp)
            (valid (rust$::expression-option-case
                    stmt.expression
                    :some (expression-valid-place-p stmt.expression.val p0)
                    :none t))
            ((mv found witness)
             (pattern-not-covered (list pattern) type valid env inh))
            ((unless found) nil))
         (list :invalid
               span
               (str::cat "a refutable pattern in a local binding (E0005): "
                         "pattern "
                         witness
                         " not covered")))
       :expression-statement
       (check-expression-patterns stmt.expression p0 env inh)
       :otherwise nil)))

  :verify-guards :after-returns)

(define check-function-param-list-patterns
  ((params rust$::function-param-listp)
   (env typing-envp)
   (inh inhabited-adtsp))
  :returns (erp true-listp)
  :hooks nil
  :short "Check the patterns of the parameters of a function,
          following @(tsee function-param-list-patterns-p)."
  (b* (((when (endp params)) nil)
       (param (car params))
       (span (function-param-span param))
       ((unless (rust$::function-param-case param :function-param-pattern))
        (list :invalid span "a parameter without a pattern"))
       (stype? (rust$::function-param-pattern->type param))
       ((unless (rust$::type-option-case stype? :some))
        (list :invalid span "a parameter without a type"))
       (type (denoted-type (rust$::type-option-some->val stype?)
                           (typing-env->structs env)
                           (typing-env->enums env)))
       ((when (fty::reserrp type))
        (list :invalid span "a parameter of a type that does not denote one"))
       (pattern (pattern-of-no-top-alt
                 (rust$::function-param-pattern->pattern param)))
       (erp (check-pattern-ranges pattern))
       ((when erp) erp)
       ((mv found witness)
        (pattern-not-covered (list pattern) type t env inh))
       ((when found)
        (list :invalid
              span
              (str::cat "a refutable pattern in a function argument (E0005): "
                        "pattern "
                        witness
                        " not covered"))))
    (check-function-param-list-patterns (cdr params) env inh)))

(define check-function-patterns ((item rust$::itemp)
                                 (typing node-typingp)
                                 (env typing-envp)
                                 (inh inhabited-adtsp))
  :guard (rust$::item-case item :function)
  :returns (erp true-listp)
  :hooks nil
  :short "Check the patterns of a function, with the typing of its body."
  (b* ((body? (rust$::function->body item)))
    (or (check-function-param-list-patterns (rust$::function->parameters item)
                                            env
                                            inh)
        (rust$::block-expression-option-case
         body?
         :some (check-block-patterns body?.val typing env inh)
         :none nil))))

(define check-item-list-patterns ((items rust$::item-listp)
                                  (typings node-typing-listp)
                                  (env typing-envp)
                                  (inh inhabited-adtsp))
  :returns (erp true-listp)
  :hooks nil
  :short "Check the patterns of the functions among some items,
          with the typings of the items."
  (b* (((when (endp items)) nil)
       (item (car items)))
    (or (and (rust$::item-case item :function)
             (check-function-patterns item (part-0 typings) env inh))
        (check-item-list-patterns (cdr items)
                                  (if (consp typings) (cdr typings) nil)
                                  env
                                  inh))))

(define check-crate-patterns ((crate rust$::cratep)
                              (typings node-typing-listp))
  :returns (erp true-listp)
  :hooks nil
  :short "Check the patterns of an elaborated crate,
          with the typings of its items,
          following @(tsee crate-patterns-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This returns an error, with the keyword @(':invalid'),
     the span of the pattern, the @('let'), the parameter,
     or the @('match'), and a description with rustc's error code,
     or @('nil') if there is none."))
  (b* ((span (rust$::node-info->span (rust$::crate->info crate)))
       (sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) (list :invalid span "a signature"))
       (env (crate-env crate sigs nil))
       (inh (crate-inhabited-adts sigs)))
    (check-item-list-patterns (rust$::crate->items crate) typings env inh)))
