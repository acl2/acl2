; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "typing")

(include-book "std/util/define-sk" :dir :system)

(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (include-book "kestrel/arithmetic-light/expt" :dir :system))
(local (include-book "kestrel/arithmetic-light/types" :dir :system))
(local (include-book "kestrel/typed-lists-light/character-listp" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ exhaustiveness
  :parents (type-system)
  :short "Irrefutable and exhaustive patterns, and the bounds of range patterns,
          in elaborated crates of R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern of a @('let') or of a parameter must be irrefutable,
     and the arms of a @('match') must be exhaustive ["
    (xdoc::ahref "https://doc.rust-lang.org/1.87.0/reference/patterns.html"
                 "Reference: Patterns, Refutability")
    "].
     We define both by values:
     some patterns are exhaustive for a type
     when every value of the type matches one of them
     (see @(tsee patterns-exhaustive-p)),
     and a pattern is irrefutable when it alone is exhaustive.
     The values (see @(tsee match-value)) are those of the types of R0,
     for this purpose only:
     the dynamic semantics will have values of its own.")
   (xdoc::p
    "The values are those of rustc 1.87.0 and 1.100.0
     (@('rustc_pattern_analysis'), the same for R0 in both versions):
     the integer types over their ranges,
     except that @('usize') has no maximum and @('isize') no bounds,
     so that @('0..=18446744073709551615') does not cover a @('usize')
     and @('0..') does;
     the Unicode scalar values for @('char');
     @('true') and @('false');
     the tuples of values of the fields of tuples, structs, and arrays;
     the variants of enumerations, with values of their fields;
     and references to values.
     A type without values, such as @('!'), an enumeration without variants,
     or a tuple with an element of such a type,
     has no values where the matched place is known to hold a valid value,
     but a place behind a reference may hold invalid data:
     there, a type without constructors has a value that is invalid,
     which only wildcards and bindings match
     (see @(tsee value-of-type-p)).
     Which places are known to be valid is rustc's choice
     (see @(tsee expression-valid-place-p)).")
   (xdoc::p
    "A literal in a pattern has its value modulo the range of its type,
     as in an expression (see @(tsee literal-pattern-value)):
     rustc accepts @('0..=256') in a pattern of type @('u8'),
     which is the constant @('0').
     A range pattern must have values (see @(tsee range-pattern-valid-p)):
     rustc reports one without values as
     a literal out of range for its type,
     if one of its literals is outside the range of the type,
     and otherwise as error E0030 (for @('..=')) or E0579 (for @('..')).")
   (xdoc::p
    "The judgment (see @(tsee crate-patterns-p))
     is on an elaborated crate with its typings (see @(see typing)),
     as rustc checks patterns after type checking:
     the patterns of the parameters and of the @('let')s are irrefutable
     (rustc's error E0005),
     the arms of each @('match') without a guard are exhaustive (E0004),
     and the range patterns have values,
     including those of @('if let') and @('while let'),
     whose patterns need not be irrefutable.
     The conflicts of the bindings of an @('@') pattern,
     as in @('ref x @ (ref mut y, _)'),
     which rustc reports in the same pass,
     are a matter of borrow checking, which the judgment leaves out.
     Neither the version of rustc nor the edition matters here:
     the editions differ in the default binding modes,
     which an elaborated crate writes."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftypes match-values

  (fty::deftagsum match-value
    :short "Fixtype of the values that patterns match."
    :long
    (xdoc::topstring
     (xdoc::p
      "These are the values of the types of R0 for patterns
       (see @(see exhaustiveness)):
       an integer, for the integer types and for @('char')
       (its code point);
       a boolean;
       a tuple of values, for tuples, structs (their fields in order),
       and arrays;
       a variant of an enumeration, by its name, with values of its fields;
       a reference to a value;
       and the invalid value,
       which a place behind a reference may hold
       for a type without constructors
       (see @(tsee value-of-type-p))."))
    (:integer ((value acl2::int)))
    (:bool ((value bool)))
    (:tuple ((elements match-value-list)))
    (:variant ((name string)
               (fields match-value-list)))
    (:reference ((value match-value)))
    (:invalid ())
    :pred match-valuep
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist match-value-list
    :short "Fixtype of lists of values that patterns match."
    :elt-type match-value
    :true-listp t
    :elementp-of-nil nil
    :pred match-value-listp
    :measure (two-nats-measure (acl2-count x) 0)))

(fty::defoption integer-option
  acl2::int
  :short "Fixtype of optional integers."
  :pred integer-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error)))

; The values of some functions are integers by rewrite rules,
; which the guards of comparisons need as rationals.
(local (in-theory (enable acl2::rationalp-when-integerp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Integers and characters.

(define integer-type-min ((type integer-typep))
  :returns (min integerp :rule-classes :type-prescription)
  :short "The least value of an integer type."
  (if (integer-type-signedp type)
      (- (expt 2 (1- (integer-type-bits type))))
    0))

(define integer-type-max ((type integer-typep))
  :returns (max integerp :rule-classes :type-prescription)
  :short "The greatest value of an integer type."
  (if (integer-type-signedp type)
      (1- (expt 2 (1- (integer-type-bits type))))
    (1- (expt 2 (integer-type-bits type)))))

(define integer-wrap ((n integerp) (type integer-typep))
  :returns (m integerp :rule-classes :type-prescription)
  :short "The value of an integer modulo the range of an integer type."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the value of the type with the same bits
     as the integer in the width of the type,
     as rustc gives an integer literal too large for its type
     when the lint @('overflowing_literals') is allowed:
     @('256u8') is @('0'), and @('-129i8') is @('127')."))
  (b* ((bits (integer-type-bits type))
       (m (mod (lifix n) (expt 2 bits))))
    (if (and (integer-type-signedp type)
             (<= (expt 2 (1- bits)) m))
        (- m (expt 2 bits))
      m)))

(define integer-type-value-p ((n integerp) (type integer-typep))
  :returns (yes/no booleanp)
  :short "Check if an integer is a value of an integer type, for patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "A value of @('usize') is any natural number,
     and a value of @('isize') any integer:
     rustc checks exhaustiveness as if these types had no bounds,
     so that a @('match') is exhaustive or not
     whatever the width of the pointers of the target
     (rustc's @('IntRange::split')).
     The Reference has the rule only for the integer types of fixed width ["
    (xdoc::ahref "https://doc.rust-lang.org/1.87.0/reference/patterns.html"
                 "Reference: Patterns, Range patterns")
    "].
     A value of another integer type is in its range."))
  (b* ((n (lifix n)))
    (integer-type-case
     type
     :usize (<= 0 n)
     :isize t
     :otherwise (and (<= (integer-type-min type) n)
                     (<= n (integer-type-max type))))))

(define char-code-value-p ((n integerp))
  :returns (yes/no booleanp)
  :short "Check if an integer is the code point of a value of @('char'):
          a Unicode scalar value, which is not a surrogate."
  (b* ((n (lifix n)))
    (or (and (<= 0 n) (<= n #xd7ff))
        (and (<= #xe000 n) (<= n #x10ffff)))))

(define utf-8-chars-code ((chars character-listp))
  :returns (code natp :rule-classes :type-prescription)
  :short "The code point that some characters start with,
          taken as the bytes of UTF-8."
  (b* (((unless (consp chars)) 0)
       (b0 (char-code (car chars)))
       (rest (cdr chars))
       (b1 (if (consp rest) (mod (char-code (car rest)) 64) 0))
       (b2 (if (and (consp rest) (consp (cdr rest)))
               (mod (char-code (cadr rest)) 64)
             0))
       (b3 (if (and (consp rest) (consp (cdr rest)) (consp (cddr rest)))
               (mod (char-code (caddr rest)) 64)
             0)))
    (cond ((< b0 #x80) b0)
          ((< b0 #xe0) (+ (* 64 (mod b0 32)) b1))
          ((< b0 #xf0) (+ (* 4096 (mod b0 16)) (* 64 b1) b2))
          (t (+ (* 262144 (mod b0 8)) (* 4096 b1) (* 64 b2) b3))))
  :guard-hints (("Goal" :in-theory (enable character-listp))))

(define hex-chars-value ((chars character-listp) (value natp))
  :returns (new-value natp :rule-classes :type-prescription)
  :short "The value of the hexadecimal digits among some characters,
          after the digits already read, whose value is @('value')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The other characters, such as @('_') and the braces of
     @('\\u{1F600}'), are ignored."))
  (b* ((value (lnfix value))
       ((when (endp chars)) value)
       (k (char-code (car chars)))
       (digit (cond ((and (<= 48 k) (<= k 57)) (nfix (- k 48)))
                    ((and (<= 65 k) (<= k 70)) (nfix (- k 55)))
                    ((and (<= 97 k) (<= k 102)) (nfix (- k 87)))
                    (t nil))))
    (hex-chars-value (cdr chars)
                     (if digit (+ (* 16 value) digit) value)))
  :guard-hints (("Goal" :in-theory (enable character-listp))))

(define char-lit-code ((lit rust$::char-litp))
  :returns (code natp :rule-classes :type-prescription)
  :short "The code point of a character literal."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the literal is as written, in UTF-8:
     one character, or an escape,
     which is that of a quote or a backslash,
     @('\\n'), @('\\r'), @('\\t'), @('\\0'),
     @('\\x') and two hexadecimal digits,
     or @('\\u{...}') with hexadecimal digits and underscores
     ["
    (xdoc::ahref "https://doc.rust-lang.org/1.87.0/reference/tokens.html"
                 "Reference: Tokens, Character literals")
    "]."))
  (b* ((chars (coerce (rust$::char-lit->text lit) 'list))
       ((unless (and (consp chars) (eql (car chars) #\\)))
        (utf-8-chars-code chars))
       (rest (cdr chars))
       ((unless (consp rest)) 0)
       (e (car rest)))
    (case e
      (#\n 10)
      (#\r 13)
      (#\t 9)
      (#\0 0)
      ((#\x #\u) (hex-chars-value (cdr rest) 0))
      (otherwise (char-code e))))
  :guard-hints (("Goal" :in-theory (enable character-listp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values of the types.

(define type-without-constructors-p ((type typep) (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a type has no constructors:
          @('!'), or an enumeration without variants."
  :long
  (xdoc::topstring
   (xdoc::p
    "An enumeration that the signatures do not have
     is not one without variants:
     it has no values at all, as a struct that they do not have."))
  (type-case type
             :never t
             :enum (b* ((table (signatures->enums sigs)))
                     (and (omap::assoc type.name table)
                          (not (consp (omap::lookup type.name table)))))
             :otherwise nil))

(define struct-field-types ((name stringp) (sigs signaturesp))
  :returns (mv (found booleanp) (types type-listp))
  :short "The types of the fields of a struct, in order, if there is one."
  (b* ((table (signatures->structs sigs))
       (name (acl2::str-fix name)))
    (if (omap::assoc name table)
        (mv t (fields-types (omap::lookup name table)))
      (mv nil nil))))

(define variant-field-types ((enum stringp)
                             (variant stringp)
                             (sigs signaturesp))
  :returns (mv (found booleanp) (types type-listp))
  :short "The types of the fields of a variant of an enumeration, in order,
          if there is one."
  (b* ((table (signatures->enums sigs))
       (enum (acl2::str-fix enum))
       ((unless (omap::assoc enum table)) (mv nil nil))
       ((mv found fields)
        (enum-variant-list-fields variant (omap::lookup enum table))))
    (mv found (fields-types fields))))

(defines value-of-type
  :short "The values of the types,
          at places known to hold valid values or not."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee value-of-type-p) checks if a value is one of a type,
     at a place known to hold a valid value (@('valid')) or not,
     given the signatures of the structs and the enumerations.
     A tuple, a struct, or an array has the tuples of values
     of its elements or fields, in order;
     an enumeration has the variants with values of their fields;
     a reference has references to values of the type it refers to,
     at a place not known to hold a valid value:
     rustc assumes nothing about the data behind a reference
     (@('PlaceValidity::specialize')).
     A type without constructors (@('!'), an enumeration without variants)
     has no values at a valid place,
     and the invalid value at another;
     so at a valid place, a tuple, a struct, a variant, or an array
     of positive length with a field or an element of a type
     that has no values has none either,
     but at another place all the types have values,
     if the signatures have their structs and enumerations
     and none of these contains itself;
     a struct or an enumeration that the signatures do not have
     has no values.
     A @('match') may omit the variants without values,
     which rustc calls empty,
     where the scrutinee is valid,
     but not where it may be invalid, as behind a reference."))
  :flag-local nil

  (define value-of-type-p ((v match-valuep)
                           (type typep)
                           (valid booleanp)
                           (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (match-value-count v)
    (match-value-case
     v
     :integer (type-case type
                         :integer (integer-type-value-p v.value type.type)
                         :char (char-code-value-p v.value)
                         :otherwise nil)
     :bool (type-case type :bool)
     :tuple (type-case
             type
             :tuple (value-list-of-types-p v.elements type.elements valid sigs)
             :array (and (equal (len v.elements) type.length)
                         (value-list-of-type-p v.elements type.type valid sigs))
             :struct (b* (((mv found types)
                           (struct-field-types type.name sigs)))
                       (and found
                            (value-list-of-types-p v.elements
                                                   types
                                                   valid
                                                   sigs)))
             :otherwise nil)
     :variant (type-case
               type
               :enum (b* (((mv found types)
                           (variant-field-types type.name v.name sigs)))
                       (and found
                            (value-list-of-types-p v.fields types valid sigs)))
               :otherwise nil)
     :reference (type-case
                 type
                 :reference (value-of-type-p v.value type.type nil sigs)
                 :otherwise nil)
     :invalid (and (not valid)
                   (type-without-constructors-p type sigs))))

  (define value-list-of-types-p ((vs match-value-listp)
                                 (types type-listp)
                                 (valid booleanp)
                                 (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (match-value-list-count vs)
    (if (endp vs)
        (endp types)
      (and (consp types)
           (value-of-type-p (car vs) (car types) valid sigs)
           (value-list-of-types-p (cdr vs) (cdr types) valid sigs))))

  (define value-list-of-type-p ((vs match-value-listp)
                                (type typep)
                                (valid booleanp)
                                (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (match-value-list-count vs)
    (or (endp vs)
        (and (value-of-type-p (car vs) type valid sigs)
             (value-list-of-type-p (cdr vs) type valid sigs))))

  ///

  (fty::deffixequiv-mutual value-of-type))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Literals and ranges in patterns.

(define literal-pattern-value ((negative booleanp) (literal rust$::literalp))
  :returns (mv (okp booleanp) (value match-valuep))
  :short "The value that a literal pattern matches, possibly negated,
          if it has one."
  :long
  (xdoc::topstring
   (xdoc::p
    "An integer literal with the suffix of an integer type
     has the value of its digits, negated if @('-') is written,
     modulo the range of the type (see @(tsee integer-wrap)),
     as rustc's @('lit_to_const') gives it:
     @('256u8') matches @('0').
     A character literal has its code point,
     and @('true') and @('false') themselves.
     Another literal, such as an integer literal without a suffix,
     which an elaborated crate does not have, has none."))
  (rust$::literal-case
   literal
   :bool (mv t (match-value-bool literal.value))
   :lit (b* ((lit literal.lit))
          (rust$::lit-case
           lit
           :int (b* ((itype? (integer-type-from-name
                              (rust$::int-lit->suffix lit.int)))
                     (n (rust$::int-lit-value lit.int))
                     ((unless (and itype?
                                   (not (literal-value-too-large-p n))))
                      (mv nil (match-value-invalid))))
                  (mv t (match-value-integer
                         (integer-wrap (if negative (- n) n) itype?))))
           :char (mv t (match-value-integer (char-lit-code lit.char)))
           :otherwise (mv nil (match-value-invalid))))))

(define range-pattern-bound-value ((bound rust$::range-pattern-boundp))
  :returns (mv (okp booleanp) (value integerp))
  :short "The value of a bound of a range pattern, if it has one:
          that of its literal, an integer or a character."
  (rust$::range-pattern-bound-case
   bound
   :literal (b* (((mv okp value)
                  (literal-pattern-value bound.negative bound.literal)))
              (if (and okp (match-value-case value :integer))
                  (mv t (match-value-integer->value value))
                (mv nil 0)))
   :path-expression (mv nil 0)))

(define range-pattern-bound-min ((bound rust$::range-pattern-boundp))
  :returns (min integerp :rule-classes :type-prescription)
  :short "The least value of the type of a bound of a range pattern:
          that of its integer type, or @('0') for @('char')."
  (b* (((unless (rust$::range-pattern-bound-case bound :literal)) 0)
       (type? (literal-type
               (rust$::range-pattern-bound-literal->literal bound)))
       ((unless type?) 0)
       (type (type-option-some->val type?)))
    (if (type-case type :integer)
        (integer-type-min (type-integer->type type))
      0)))

(define range-pattern-valid-p ((pattern rust$::pattern-no-top-altp))
  :returns (yes/no booleanp)
  :short "Check if a range pattern has values, as rustc requires;
          a pattern that is not a range pattern does."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows rustc's @('lower_pattern_range'),
     on the values of the bounds (see @(tsee range-pattern-bound-value)):
     @('a..=b') needs @('a <= b') (rustc's error E0030),
     @('a..b') needs @('a < b') (E0579),
     and @('..b') needs @('b') above the least value of its type (E0579);
     @('a..') and @('..=b') always have values.
     rustc reports a range without values as
     a literal out of range for its type,
     if one of its literals is outside the range of the type,
     as in @('251..257') on @('u8')."))
  (rust$::pattern-no-top-alt-case
   pattern
   :range-exclusive-pattern
   (b* (((mv & lower) (range-pattern-bound-value pattern.lower))
        ((mv & upper) (range-pattern-bound-value pattern.upper)))
     (< lower upper))
   :range-inclusive-pattern
   (b* (((mv & lower) (range-pattern-bound-value pattern.lower))
        ((mv & upper) (range-pattern-bound-value pattern.upper)))
     (<= lower upper))
   :range-to-exclusive-pattern
   (b* (((mv & upper) (range-pattern-bound-value pattern.upper)))
     (< (range-pattern-bound-min pattern.upper) upper))
   :otherwise t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ranges of patterns.

(defines pattern-ranges
  :short "Check if the range patterns in a pattern have values
          (see @(tsee range-pattern-valid-p))."
  :flag-local nil

  (define pattern-ranges-valid-p ((pattern rust$::patternp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-ranges-valid-p
     (rust$::pattern->alternatives pattern)))

  (define pattern-no-top-alt-list-ranges-valid-p
    ((patterns rust$::pattern-no-top-alt-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (or (endp patterns)
        (and (pattern-no-top-alt-ranges-valid-p (car patterns))
             (pattern-no-top-alt-list-ranges-valid-p (cdr patterns)))))

  (define pattern-no-top-alt-ranges-valid-p
    ((pattern rust$::pattern-no-top-altp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern (pattern-no-top-alt-option-ranges-valid-p
                          pattern.subpattern)
     :reference-pattern (pattern-no-top-alt-ranges-valid-p pattern.pattern)
     :struct-pattern (struct-pattern-field-list-ranges-valid-p pattern.fields)
     :tuple-struct-pattern (pattern-list-ranges-valid-p pattern.items)
     :tuple-pattern (pattern-list-ranges-valid-p pattern.items)
     :grouped-pattern (pattern-ranges-valid-p pattern.pattern)
     :slice-pattern (pattern-list-ranges-valid-p pattern.items)
     :otherwise (range-pattern-valid-p pattern)))

  (define pattern-no-top-alt-option-ranges-valid-p
    ((pattern? rust$::pattern-no-top-alt-optionp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-option-count pattern?)
    (rust$::pattern-no-top-alt-option-case
     pattern?
     :some (pattern-no-top-alt-ranges-valid-p pattern?.val)
     :none t))

  (define pattern-list-ranges-valid-p ((patterns rust$::pattern-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    (or (endp patterns)
        (and (pattern-ranges-valid-p (car patterns))
             (pattern-list-ranges-valid-p (cdr patterns)))))

  (define struct-pattern-field-ranges-valid-p
    ((field rust$::struct-pattern-fieldp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index (pattern-ranges-valid-p field.pattern)
     :identifier (pattern-ranges-valid-p field.pattern)
     :otherwise t))

  (define struct-pattern-field-list-ranges-valid-p
    ((fields rust$::struct-pattern-field-listp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (or (endp fields)
        (and (struct-pattern-field-ranges-valid-p (car fields))
             (struct-pattern-field-list-ranges-valid-p (cdr fields)))))

  ///

  (fty::deffixequiv-mutual pattern-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matching.

(define pattern-path-constructor ((path rust$::path-in-expressionp)
                                  (env typing-envp))
  :returns (mv (found booleanp)
               (variantp booleanp)
               (name stringp)
               (fields fieldsp))
  :short "The struct or the variant that the path of a pattern names,
          if it names one:
          whether it is a variant, the name of the variant, and the fields."
  (b* (((mv found & fields) (path-in-expression-item path env))
       (names? (path-in-expression-names path))
       ((unless (and found names?)) (mv nil nil "" (fields-unit))))
    (path-names-case
     names?
     :name (mv t nil "" fields)
     :variant (mv t t names?.variant fields))))

(define constructor-value-fields ((variantp booleanp)
                                  (name stringp)
                                  (v match-valuep))
  :returns (mv (okp booleanp) (fields match-value-listp))
  :short "The values of the fields of a value
          of the struct, or of the variant of a name, if it is one."
  (if variantp
      (match-value-case
       v
       :variant (if (equal v.name (acl2::str-fix name))
                    (mv t v.fields)
                  (mv nil nil))
       :otherwise (mv nil nil))
    (match-value-case
     v
     :tuple (mv t v.elements)
     :otherwise (mv nil nil))))

(define field-list-index ((name stringp) (fields field-listp))
  :returns (index? nat-optionp)
  :short "The index of a named field, if there is one."
  (b* (((when (endp fields)) nil)
       ((when (equal (field->name (car fields)) (acl2::str-fix name))) 0)
       (index? (field-list-index name (cdr fields))))
    (and index? (1+ index?))))

(define fields-named-index ((name stringp) (fields fieldsp))
  :returns (index? nat-optionp)
  :short "The index of a named field of a struct or of a variant,
          if there is one."
  (fields-case fields
               :named (field-list-index name fields.fields)
               :otherwise nil))

(define match-value-list-nth ((index natp) (vs match-value-listp))
  :returns (v match-valuep)
  :short "The value of an index in a list, or the invalid value
          if there is none."
  (if (< (lnfix index) (len vs))
      (match-value-fix (nth (lnfix index) vs))
    (match-value-invalid)))

(define match-value-list-last ((m natp) (vs match-value-listp))
  :returns (suffix match-value-listp)
  :short "The last values of a list, as many as a number,
          or all of them if there are fewer."
  (if (or (endp vs) (<= (len vs) (lnfix m)))
      (match-value-list-fix vs)
    (match-value-list-last m (cdr vs)))
  :measure (acl2-count vs))

(define range-match-p ((v match-valuep)
                       (lower? integer-optionp)
                       (upper? integer-optionp)
                       (inclusive booleanp))
  :returns (yes/no booleanp)
  :short "Check if a value is an integer in a range,
          from @('lower?') (if any) to @('upper?') (if any),
          which is included if @('inclusive')."
  (match-value-case
   v
   :integer (and (or (null lower?) (<= (lifix lower?) v.value))
                 (or (null upper?)
                     (if inclusive
                         (<= v.value (lifix upper?))
                       (< v.value (lifix upper?)))))
   :otherwise nil))

(define range-pattern-bound-value? ((bound rust$::range-pattern-boundp))
  :returns (value? integer-optionp)
  :short "The value of a bound of a range pattern, or none if it has none."
  (b* (((mv okp value) (range-pattern-bound-value bound)))
    (and okp value)))

(defines pattern-matches
  :short "The values that patterns match."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pattern of an elaborated crate matches a value
     of the type it has (see @(tsee pattern-typing-p))
     as Rust matches it ["
    (xdoc::ahref "https://doc.rust-lang.org/1.87.0/reference/patterns.html"
                 "Reference: Patterns")
    "]:
     a wildcard, and a binding without a subpattern, match any value;
     a binding with a subpattern, the values that the subpattern matches;
     a literal, its value (see @(tsee literal-pattern-value));
     a range, the integers between its bounds;
     a reference pattern, a reference to a value that its pattern matches;
     a struct, tuple struct, tuple, or slice pattern,
     a value of its struct or variant, or a tuple,
     whose fields or elements its patterns match,
     the unnamed ones and those of a @('..') matching anything;
     a path, the value of its unit struct or variant;
     and alternatives, what one of them matches.
     The invalid value (see @(tsee match-value)) is matched
     only by wildcards and bindings."))
  :flag-local nil

  (define pattern-matches-p ((pattern rust$::patternp)
                             (v match-valuep)
                             (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-matches-some-p
     (rust$::pattern->alternatives pattern) v env))

  (define pattern-no-top-alt-list-matches-some-p
    ((patterns rust$::pattern-no-top-alt-listp)
     (v match-valuep)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (and (consp patterns)
         (or (pattern-no-top-alt-matches-p (car patterns) v env)
             (pattern-no-top-alt-list-matches-some-p (cdr patterns) v env))))

  (define pattern-no-top-alt-matches-p ((pattern rust$::pattern-no-top-altp)
                                        (v match-valuep)
                                        (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :literal-pattern
     (b* (((mv okp value)
           (literal-pattern-value pattern.negative pattern.literal)))
       (and okp (equal value (match-value-fix v))))
     :identifier-pattern
     (rust$::pattern-no-top-alt-option-case
      pattern.subpattern
      :some (pattern-no-top-alt-matches-p pattern.subpattern.val v env)
      :none t)
     :wildcard-pattern t
     :rest-pattern nil
     :reference-pattern
     (match-value-case
      v
      :reference
      (if pattern.and-and
          (match-value-case
           v.value
           :reference (pattern-no-top-alt-matches-p pattern.pattern
                                                    v.value.value
                                                    env)
           :otherwise nil)
        (pattern-no-top-alt-matches-p pattern.pattern v.value env))
      :otherwise nil)
     :struct-pattern
     (b* (((mv found variantp name fields)
           (pattern-path-constructor pattern.path env))
          ((unless found) nil)
          ((mv okp values) (constructor-value-fields variantp name v)))
       (and okp
            (struct-pattern-field-list-matches-p pattern.fields
                                                 values
                                                 fields
                                                 env)))
     :tuple-struct-pattern
     (b* (((mv found variantp name &)
           (pattern-path-constructor pattern.path env))
          ((unless found) nil)
          ((mv okp values) (constructor-value-fields variantp name v)))
       (and okp
            (tuple-pattern-list-matches-p pattern.items values env)))
     :tuple-pattern
     (match-value-case
      v
      :tuple (tuple-pattern-list-matches-p pattern.items v.elements env)
      :otherwise nil)
     :grouped-pattern (pattern-matches-p pattern.pattern v env)
     :slice-pattern
     (match-value-case
      v
      :tuple (slice-pattern-list-matches-p pattern.items v.elements env)
      :otherwise nil)
     :path-pattern
     (b* (((unless (rust$::path-expression-case pattern.path
                                                :path-in-expression))
           nil)
          ((mv found variantp name &)
           (pattern-path-constructor
            (rust$::path-expression-path-in-expression->path pattern.path)
            env))
          ((unless found) nil)
          ((mv okp values) (constructor-value-fields variantp name v)))
       (and okp (atom values)))
     :macro-invocation nil
     :range-exclusive-pattern
     (b* ((lower? (range-pattern-bound-value? pattern.lower))
          (upper? (range-pattern-bound-value? pattern.upper)))
       (and lower? upper? (range-match-p v lower? upper? nil)))
     :range-inclusive-pattern
     (b* ((lower? (range-pattern-bound-value? pattern.lower))
          (upper? (range-pattern-bound-value? pattern.upper)))
       (and lower? upper? (range-match-p v lower? upper? t)))
     :range-from-pattern
     (b* ((lower? (range-pattern-bound-value? pattern.lower)))
       (and lower? (range-match-p v lower? nil t)))
     :range-to-exclusive-pattern
     (b* ((upper? (range-pattern-bound-value? pattern.upper)))
       (and upper? (range-match-p v nil upper? nil)))
     :range-to-inclusive-pattern
     (b* ((upper? (range-pattern-bound-value? pattern.upper)))
       (and upper? (range-match-p v nil upper? t)))
     :obsolete-range-pattern nil))

  (define tuple-pattern-list-matches-p ((patterns rust$::pattern-listp)
                                        (vs match-value-listp)
                                        (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    :short "Check if the items of a tuple or tuple struct pattern,
            with at most one @('..'), match some values."
    (b* (((when (endp patterns)) (endp vs))
         ((when (pattern-rest-p (car patterns)))
          (b* ((after (cdr patterns)))
            (and (<= (len after) (len vs))
                 (tuple-pattern-list-matches-p
                  after
                  (match-value-list-last (len after) vs)
                  env)))))
      (and (consp vs)
           (pattern-matches-p (car patterns) (car vs) env)
           (tuple-pattern-list-matches-p (cdr patterns) (cdr vs) env))))

  (define slice-pattern-list-matches-p ((patterns rust$::pattern-listp)
                                        (vs match-value-listp)
                                        (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    :short "Check if the items of a slice pattern,
            with at most one @('..') or binding of @('..'),
            match the elements of an array."
    (b* (((when (endp patterns)) (endp vs))
         ((when (or (pattern-rest-p (car patterns))
                    (pattern-rest-binding-p (car patterns))))
          (b* ((after (cdr patterns)))
            (and (<= (len after) (len vs))
                 (slice-pattern-list-matches-p
                  after
                  (match-value-list-last (len after) vs)
                  env)))))
      (and (consp vs)
           (pattern-matches-p (car patterns) (car vs) env)
           (slice-pattern-list-matches-p (cdr patterns) (cdr vs) env))))

  (define struct-pattern-field-matches-p ((field rust$::struct-pattern-fieldp)
                                          (vs match-value-listp)
                                          (fields fieldsp)
                                          (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-count field)
    :short "Check if a field of a struct pattern matches
            the values of the fields of a struct or a variant."
    (rust$::struct-pattern-field-case
     field
     :tuple-index
     (b* ((index? (tuple-index-value field.index)))
       (and index?
            (< index? (len vs))
            (pattern-matches-p field.pattern
                               (match-value-list-nth index? vs)
                               env)))
     :identifier
     (b* ((index? (fields-named-index (rust$::identifier->name field.name)
                                      fields)))
       (and index?
            (< index? (len vs))
            (pattern-matches-p field.pattern
                               (match-value-list-nth index? vs)
                               env)))
     :shorthand t
     :tuple-index-shorthand nil))

  (define struct-pattern-field-list-matches-p
    ((patterns rust$::struct-pattern-field-listp)
     (vs match-value-listp)
     (fields fieldsp)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-list-count patterns)
    (or (endp patterns)
        (and (struct-pattern-field-matches-p (car patterns) vs fields env)
             (struct-pattern-field-list-matches-p (cdr patterns)
                                                  vs
                                                  fields
                                                  env))))

  ///

  (fty::deffixequiv-mutual pattern-matches))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Exhaustiveness and irrefutability.

(define pattern-list-matches-some-p ((patterns rust$::pattern-listp)
                                     (v match-valuep)
                                     (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if one of some patterns matches a value."
  (and (consp patterns)
       (or (pattern-matches-p (car patterns) v env)
           (pattern-list-matches-some-p (cdr patterns) v env))))

(define-sk patterns-exhaustive-p ((patterns rust$::pattern-listp)
                                  (type typep)
                                  (valid booleanp)
                                  (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if some patterns are exhaustive for a type,
          at a place known to hold a valid value or not:
          every value of the type there matches one of them."
  (forall (v)
          (implies (and (match-valuep v)
                        (value-of-type-p v type valid (typing-env->sigs env)))
                   (pattern-list-matches-some-p patterns v env))))

(define scrutinee-valid-p ((valid booleanp) (type typep) (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Whether to check patterns as at a place known to hold valid values,
          given whether the place of their scrutinee is."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc makes an exception for a scrutinee
     of a type without constructors
     (see @(tsee type-without-constructors-p)):
     it needs no patterns,
     even behind a reference, as in @('match *r {}') with @('r: &Void')
     (@('is_toplevel_exception') in rustc's @('split_column_ctors')).
     So it is checked as at a valid place, where the type has no values."))
  (or (and valid t)
      (type-without-constructors-p type sigs)))

(define pattern-of-no-top-alt ((pattern rust$::pattern-no-top-altp))
  :returns (new-pattern rust$::patternp)
  :short "The pattern with one alternative,
          that of a @('let') or of a parameter."
  (rust$::make-pattern :info (rust$::irr-node-info)
                       :leading-bar nil
                       :alternatives (list pattern)))

(define pattern-irrefutable-p ((pattern rust$::pattern-no-top-altp)
                               (type typep)
                               (valid booleanp)
                               (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the pattern of a @('let') or of a parameter is irrefutable
          for a type, at a place known to hold a valid value or not."
  (patterns-exhaustive-p (list (pattern-of-no-top-alt pattern))
                         type
                         (scrutinee-valid-p valid type (typing-env->sigs env))
                         env))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Places.

(define expression-valid-place-p ((expr rust$::expressionp)
                                  (typing node-typingp))
  :returns (yes/no booleanp)
  :short "Check if the place of a scrutinee is known to hold a valid value."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows rustc's @('is_known_valid_scrutinee'),
     given the typing of the expression:
     a dereference may hold invalid data,
     and so may a field or an index of one,
     including those of an automatic dereference,
     whose operand has a reference type;
     a field or an index of another place,
     a grouping, and a cast are as their operand;
     any other expression is a value, which is valid."))
  :measure (rust$::expression-count expr)
  (b* ((sub (part-0 (node-typing->parts typing))))
    (rust$::expression-case
     expr
     :dereference-expression nil
     :field-expression
     (and (not (type-case (node-typing->type sub) :reference))
          (expression-valid-place-p expr.expression sub))
     :tuple-indexing-expression
     (and (not (type-case (node-typing->type sub) :reference))
          (expression-valid-place-p expr.expression sub))
     :index-expression
     (and (not (type-case (node-typing->type sub) :reference))
          (expression-valid-place-p expr.expression sub))
     :grouped-expression (expression-valid-place-p expr.expression sub)
     :type-cast-expression (expression-valid-place-p expr.expression sub)
     :otherwise t)))

(define match-arm-list-unguarded-patterns ((arms rust$::match-arm-listp))
  :returns (patterns rust$::pattern-listp)
  :short "The patterns of the arms of a @('match') without a guard,
          which are those that count for exhaustiveness."
  (b* (((when (endp arms)) nil)
       (arm (car arms))
       (rest (match-arm-list-unguarded-patterns (cdr arms))))
    (if (rust$::conditions-option-case (rust$::match-arm->guard arm) :some)
        rest
      (cons (rust$::match-arm->pattern arm) rest))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The judgment on expressions, blocks, and statements.

(defines expression-patterns
  :short "The judgment on the patterns of expressions, blocks, and statements."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each is checked with its typing (see @(tsee expression-typing-p)),
     whose parts are the typings of its subexpressions,
     blocks, statements, match arms, and conditions, in order.
     The range patterns in the patterns have values
     (see @(tsee pattern-ranges-valid-p)),
     the pattern of each @('let') is irrefutable
     for the type of the @('let'),
     at the place of its initializer (see @(tsee expression-valid-place-p)),
     and the patterns of the arms of each @('match') without a guard
     are exhaustive for the type of its scrutinee, at its place."))
  :flag-local nil

  (define expression-patterns-p ((expr rust$::expressionp)
                                 (typing node-typingp)
                                 (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-count expr)
    (b* ((parts (node-typing->parts typing))
         (p0 (part-0 parts))
         (p1 (part-1 parts)))
      (rust$::expression-case
       expr
       :borrow-expression (expression-patterns-p expr.expression p0 env)
       :dereference-expression (expression-patterns-p expr.expression p0 env)
       :negation-expression (expression-patterns-p expr.expression p0 env)
       :arithmetic-or-logical-expression
       (and (expression-patterns-p expr.left p0 env)
            (expression-patterns-p expr.right p1 env))
       :comparison-expression
       (and (expression-patterns-p expr.left p0 env)
            (expression-patterns-p expr.right p1 env))
       :lazy-boolean-expression
       (and (expression-patterns-p expr.left p0 env)
            (expression-patterns-p expr.right p1 env))
       :type-cast-expression (expression-patterns-p expr.expression p0 env)
       :assignment-expression
       (and (expression-patterns-p expr.left p0 env)
            (expression-patterns-p expr.right p1 env))
       :compound-assignment-expression
       (and (expression-patterns-p expr.left p0 env)
            (expression-patterns-p expr.right p1 env))
       :grouped-expression (expression-patterns-p expr.expression p0 env)
       :array-expression
       (rust$::array-elements-option-case
        expr.elements
        :none t
        :some (rust$::array-elements-case
               expr.elements.val
               :list (expression-list-patterns-p
                      (rust$::array-elements-list->elements expr.elements.val)
                      parts
                      env)
               :repeat (expression-patterns-p
                        (rust$::array-elements-repeat->repeat-operand
                         expr.elements.val)
                        p0
                        env)))
       :index-expression
       (and (expression-patterns-p expr.expression p0 env)
            (expression-patterns-p expr.index p1 env))
       :tuple-expression (expression-list-patterns-p expr.elements parts env)
       :tuple-indexing-expression
       (expression-patterns-p expr.expression p0 env)
       :struct-expr-struct
       (b* ((field-typings (node-typing-list-prefix expr.fields parts))
            (base-typings (node-typing-list-suffix expr.fields parts)))
         (and (struct-expr-field-list-patterns-p expr.fields
                                                 field-typings
                                                 env)
              (rust$::expression-option-case
               expr.base
               :some (expression-patterns-p expr.base.val
                                            (part-0 base-typings)
                                            env)
               :none t)))
       :call-expression (expression-list-patterns-p expr.arguments parts env)
       :field-expression (expression-patterns-p expr.expression p0 env)
       :break-expression
       (rust$::expression-option-case
        expr.expression
        :some (expression-patterns-p expr.expression.val p0 env)
        :none t)
       :return-expression
       (rust$::expression-option-case
        expr.expression
        :some (expression-patterns-p expr.expression.val p0 env)
        :none t)
       :block-expression (block-patterns-p expr.block p0 env)
       :infinite-loop-expression (block-patterns-p expr.block p0 env)
       :predicate-loop-expression
       (and (conditions-patterns-p expr.conditions p0 env)
            (block-patterns-p expr.block p1 env))
       :label-block-expression (block-patterns-p expr.block p0 env)
       :if-expression
       (and (conditions-patterns-p expr.conditions p0 env)
            (block-patterns-p expr.block p1 env)
            (rust$::expression-option-case
             expr.else
             :some (expression-patterns-p expr.else.val
                                          (part-0 (cddr parts))
                                          env)
             :none t))
       :match-expression
       (b* ((scrutinee-type (node-typing->type p0))
            (valid (expression-valid-place-p expr.scrutinee p0)))
         (and (expression-patterns-p expr.scrutinee p0 env)
              (match-arm-list-patterns-p expr.arms (cdr parts) env)
              (patterns-exhaustive-p
               (match-arm-list-unguarded-patterns expr.arms)
               scrutinee-type
               (scrutinee-valid-p valid scrutinee-type (typing-env->sigs env))
               env)))
       :otherwise t)))

  (define expression-list-patterns-p ((exprs rust$::expression-listp)
                                      (typings node-typing-listp)
                                      (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::expression-list-count exprs)
    (or (endp exprs)
        (and (expression-patterns-p (car exprs) (part-0 typings) env)
             (expression-list-patterns-p (cdr exprs)
                                         (and (consp typings) (cdr typings))
                                         env))))

  (define struct-expr-field-patterns-p ((field rust$::struct-expr-fieldp)
                                        (typing node-typingp)
                                        (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-expr-field-count field)
    (rust$::struct-expr-field-case
     field
     :shorthand t
     :identifier (expression-patterns-p field.expression typing env)
     :tuple-index (expression-patterns-p field.expression typing env)))

  (define struct-expr-field-list-patterns-p
    ((fields rust$::struct-expr-field-listp)
     (typings node-typing-listp)
     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-expr-field-list-count fields)
    (or (endp fields)
        (and (struct-expr-field-patterns-p (car fields) (part-0 typings) env)
             (struct-expr-field-list-patterns-p (cdr fields)
                                                (and (consp typings)
                                                     (cdr typings))
                                                env))))

  (define match-arm-patterns-p ((arm rust$::match-armp)
                                (typing node-typingp)
                                (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::match-arm-count arm)
    (b* (((rust$::match-arm arm) arm)
         (parts (node-typing->parts typing)))
      (and (pattern-ranges-valid-p arm.pattern)
           (rust$::conditions-option-case
            arm.guard
            :some (and (rust$::conditions-case arm.guard.val :expression)
                       (expression-patterns-p
                        (rust$::conditions-expression->expression
                         arm.guard.val)
                        (part-0 parts)
                        env)
                       (expression-patterns-p arm.body (part-1 parts) env))
            :none (expression-patterns-p arm.body (part-0 parts) env)))))

  (define match-arm-list-patterns-p ((arms rust$::match-arm-listp)
                                     (typings node-typing-listp)
                                     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::match-arm-list-count arms)
    (or (endp arms)
        (and (match-arm-patterns-p (car arms) (part-0 typings) env)
             (match-arm-list-patterns-p (cdr arms)
                                        (and (consp typings) (cdr typings))
                                        env))))

  (define conditions-patterns-p ((conditions rust$::conditionsp)
                                 (typing node-typingp)
                                 (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::conditions-count conditions)
    :short "Check the condition of an @('if') or a @('while'),
            whose typing is that of its expression or of its scrutinee;
            the pattern of an @('if let') or a @('while let')
            need not be irrefutable."
    (rust$::conditions-case
     conditions
     :expression (expression-patterns-p conditions.expression typing env)
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (endp (cdr lets))
                        (rust$::let-chain-condition-case (car lets) :let)))
           nil)
          (let-condition (car lets)))
       (and (pattern-ranges-valid-p
             (rust$::let-chain-condition-let->pattern let-condition))
            (expression-patterns-p
             (rust$::let-chain-condition-let->scrutinee let-condition)
             typing
             env)))))

  (define block-patterns-p ((block rust$::block-expressionp)
                            (typing node-typingp)
                            (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::block-expression-count block)
    (b* ((stmts (block-statements block))
         (tail? (block-tail block))
         (parts (node-typing->parts typing)))
      (and (statement-list-patterns-p stmts
                                      (node-typing-list-prefix stmts parts)
                                      env)
           (rust$::expression-option-case
            tail?
            :some (expression-patterns-p
                   (rust$::expression-option-some->val tail?)
                   (part-0 (node-typing-list-suffix stmts parts))
                   env)
            :none t))))

  (define statement-list-patterns-p ((stmts rust$::statement-listp)
                                     (typings node-typing-listp)
                                     (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::statement-list-count stmts)
    (or (endp stmts)
        (and (statement-patterns-p (car stmts) (part-0 typings) env)
             (statement-list-patterns-p (cdr stmts)
                                        (and (consp typings) (cdr typings))
                                        env))))

  (define statement-patterns-p ((stmt rust$::statementp)
                                (typing node-typingp)
                                (env typing-envp))
    :returns (yes/no booleanp)
    :measure (rust$::statement-count stmt)
    (b* ((p0 (part-0 (node-typing->parts typing))))
      (rust$::statement-case
       stmt
       :let-statement
       (b* (((unless (rust$::type-option-case stmt.type :some)) nil)
            (type (denoted-type (rust$::type-option-some->val stmt.type)
                                (typing-env->structs env)
                                (typing-env->enums env)))
            ((when (fty::reserrp type)) nil)
            (pattern (pattern-of-no-top-alt stmt.pattern)))
         (and (pattern-ranges-valid-p pattern)
              (rust$::expression-option-case
               stmt.expression
               :some (and (expression-patterns-p stmt.expression.val p0 env)
                          (pattern-irrefutable-p
                           stmt.pattern
                           type
                           (expression-valid-place-p stmt.expression.val p0)
                           env))
               :none (pattern-irrefutable-p stmt.pattern type t env))))
       :expression-statement (expression-patterns-p stmt.expression p0 env)
       :otherwise t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions, items, and crates.

(define function-param-list-patterns-p ((params rust$::function-param-listp)
                                        (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check that the patterns of the parameters of a function
          are irrefutable for their types, with ranges that have values."
  :long
  (xdoc::topstring
   (xdoc::p
    "A parameter is a place that holds a valid value."))
  (b* (((when (endp params)) t)
       (param (car params))
       ((unless (rust$::function-param-case param :function-param-pattern))
        nil)
       (stype? (rust$::function-param-pattern->type param))
       ((unless (rust$::type-option-case stype? :some)) nil)
       (type (denoted-type (rust$::type-option-some->val stype?)
                           (typing-env->structs env)
                           (typing-env->enums env)))
       ((when (fty::reserrp type)) nil)
       (pattern (rust$::function-param-pattern->pattern param)))
    (and (pattern-ranges-valid-p (pattern-of-no-top-alt pattern))
         (pattern-irrefutable-p pattern type t env)
         (function-param-list-patterns-p (cdr params) env))))

(define function-patterns-p ((item rust$::itemp)
                             (typing node-typingp)
                             (env typing-envp))
  :guard (rust$::item-case item :function)
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the patterns of a function, with the typing of its body."
  (b* ((body? (rust$::function->body item)))
    (and (function-param-list-patterns-p (rust$::function->parameters item)
                                         env)
         (rust$::block-expression-option-case
          body?
          :some (block-patterns-p body?.val typing env)
          :none t))))

(define item-list-patterns-p ((items rust$::item-listp)
                              (typings node-typing-listp)
                              (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the patterns of the functions among some items,
          with the typings of the items."
  (b* (((when (endp items)) t)
       (item (car items)))
    (and (or (not (rust$::item-case item :function))
             (function-patterns-p item (part-0 typings) env))
         (item-list-patterns-p (cdr items)
                               (and (consp typings) (cdr typings))
                               env))))

(define crate-patterns-p ((crate rust$::cratep) (typings node-typing-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "The judgment on the patterns of an elaborated crate,
          with the typings of its items (see @(tsee crate-typing-p))."
  :long
  (xdoc::topstring
   (xdoc::p
    "The patterns of the parameters and of the @('let')s are irrefutable,
     the arms of each @('match') without a guard are exhaustive,
     and the range patterns have values
     (see @(tsee expression-patterns-p))."))
  (b* ((sigs (crate-signatures crate))
       ((when (fty::reserrp sigs)) nil)
       (env (crate-env crate sigs nil)))
    (item-list-patterns-p (rust$::crate->items crate) typings env)))
