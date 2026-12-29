; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "pattern-checker")

(local (include-book "kestrel/arithmetic-light/expt" :dir :system))
(local (include-book "kestrel/arithmetic-light/ifix" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus-and-minus" :dir :system))
(local (include-book "kestrel/arithmetic-light/types" :dir :system))
(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/lists-light/take" :dir :system))
(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

; The values of some functions are integers by rewrite rules,
; which comparisons need as rationals.
; The lengths of lists are sums of natural numbers.
(local (in-theory (enable acl2::rationalp-when-integerp fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ pattern-checker-correctness
  :parents (type-system)
  :short "The correctness of the checker of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's usefulness algorithm, as the checker of patterns has it
     (see @(tsee matrix-witness)), is sound and complete:
     it finds a witness exactly when some values of the columns of a matrix
     are matched by no row (see @(tsee matrix-exhaustive-p)).
     The matrices here have rows without alternatives,
     whose patterns have the shapes of the types of their columns
     (see @(tsee rows-wf-p)),
     and the algorithm is given the structs and the enumerations
     that have values (see @(tsee inhabited-adts-correct-p)),
     from which @(tsee type-inhabited-p) tells
     the types that have values (see @(tsee type-has-value-p)).
     @(tsee crate-inhabited-adts) finds them from the signatures:
     each round of its fixpoint adds only types with values,
     and when a round adds none, every type with a value is among them.")
   (xdoc::p
    "So the checker finds a value of the type of a scrutinee
     that no pattern among some matches (see @(tsee patterns-witness))
     exactly when the patterns are not exhaustive
     (see @(tsee patterns-exhaustive-p)),
     if the patterns have the type (see @(tsee pattern-list-typing-p)).
     Lowering a pattern of a type gives a deconstructed pattern
     with the shape of the type (see @(tsee dpat-shape-p))
     that matches the same values of the type,
     and expanding its alternatives gives rows of one column,
     without alternatives, that match the same values.
     The checker also reports a range pattern without values
     (see @(tsee check-pattern-ranges))
     exactly when a pattern has one (see @(tsee pattern-ranges-valid-p)),
     and the range that it reports has no values.")
   (xdoc::p
    "So, for a crate with typings (see @(tsee crate-typing-p)),
     the checker of crates (see @(tsee check-crate-patterns))
     reports an error exactly when
     the judgment on its patterns does not hold
     (see @(tsee crate-patterns-p)):
     the typings give the patterns of the arms, the @('let')s,
     and the parameters the types of their scrutinees,
     and the typing of a pattern depends only on the signatures,
     not on the locals around it.")
   (xdoc::p
    "The proof follows the algorithm:
     a matrix is exhaustive exactly when
     the matrices specialized by the constructors
     into which its first column splits are,
     since the values of each constructor match
     the rows of the specialized matrix with the values of their fields,
     and the constructors stand for all the values of the column.
     The integers of a type split into ranges,
     each of which matches the ranges of the column
     that its least value matches."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values that deconstructed patterns match.

(defines dpat-matches
  :short "The values that deconstructed patterns match."
  :long
  (xdoc::topstring
   (xdoc::p
    "A wildcard matches any value;
     a boolean, itself; a range, the integers in it;
     a tuple, a tuple of values that its fields match;
     a variant, a value of the variant whose fields its fields match;
     a reference pattern, a reference to a value that its pattern matches;
     a slice pattern, an array whose first and last elements
     its prefix and its suffix match;
     and an alternative pattern, what one of its alternatives matches."))
  :flag-local nil

  (define dpat-matches-p ((dp dpatp) (v match-valuep))
    :returns (yes/no booleanp)
    :measure (dpat-count dp)
    (dpat-case
     dp
     :wild t
     :bool (match-value-case v
                             :bool (equal v.value dp.value)
                             :otherwise nil)
     :range (match-value-case v
                              :integer (dpat-range-contains-p dp v.value)
                              :otherwise nil)
     :tuple (match-value-case v
                              :tuple (dpat-list-matches-p dp.fields v.elements)
                              :otherwise nil)
     :variant (match-value-case
               v
               :variant (and (equal v.name dp.name)
                             (dpat-list-matches-p dp.fields v.fields))
               :otherwise nil)
     :ref (match-value-case v
                            :reference (dpat-matches-p dp.pattern v.value)
                            :otherwise nil)
     :array
     (match-value-case
      v
      :tuple (b* ((n (len v.elements))
                  (p (len dp.prefix))
                  (s (len dp.suffix)))
               (if dp.rest
                   (and (<= (+ p s) n)
                        (dpat-list-matches-p dp.prefix (take p v.elements))
                        (dpat-list-matches-p dp.suffix
                                             (nthcdr (- n s) v.elements)))
                 (and (endp dp.suffix)
                      (dpat-list-matches-p dp.prefix v.elements))))
      :otherwise nil)
     :or (dpat-list-matches-some-p dp.alternatives v)))

  (define dpat-list-matches-p ((dps dpat-listp) (vs match-value-listp))
    :returns (yes/no booleanp)
    :measure (dpat-list-count dps)
    (if (endp dps)
        (endp vs)
      (and (consp vs)
           (dpat-matches-p (car dps) (car vs))
           (dpat-list-matches-p (cdr dps) (cdr vs)))))

  (define dpat-list-matches-some-p ((dps dpat-listp) (v match-valuep))
    :returns (yes/no booleanp)
    :measure (dpat-list-count dps)
    (and (consp dps)
         (or (dpat-matches-p (car dps) v)
             (dpat-list-matches-some-p (cdr dps) v))))

  :guard-hints (("Goal" :in-theory (enable nfix)))

  ///

  (fty::deffixequiv-mutual dpat-matches))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns with the shapes of their types.

(defines dpat-wf
  :short "Check if deconstructed patterns have the shapes of types,
          without alternatives."
  :long
  (xdoc::topstring
   (xdoc::p
    "A wildcard has the shape of any type;
     a boolean, of @('bool'); a range, of an integer type or @('char');
     a tuple, of a tuple or a struct, with a field for each;
     a variant, of an enumeration with the variant, with a field for each;
     a reference pattern, of a reference type;
     a slice pattern, of an array type:
     with @('..'), a prefix and a suffix no longer than the array,
     and without, a prefix as long as the array and no suffix.
     The patterns that lowering gives to well-typed patterns
     have the shapes of their types,
     and the expansion of their alternatives removes the alternatives."))
  :flag-local nil

  (define dpat-wf-p ((dp dpatp) (type typep) (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (dpat-count dp)
    (dpat-case
     dp
     :wild t
     :bool (type-case type :bool)
     :range (or (type-case type :integer)
                (type-case type :char))
     :tuple (type-case
             type
             :tuple (dpat-list-wf-p dp.fields type.elements sigs)
             :struct (b* (((mv found types)
                           (struct-field-types type.name sigs)))
                       (and found
                            (dpat-list-wf-p dp.fields types sigs)))
             :otherwise nil)
     :variant (type-case
               type
               :enum (b* (((mv found types)
                           (variant-field-types type.name dp.name sigs)))
                       (and found
                            (dpat-list-wf-p dp.fields types sigs)))
               :otherwise nil)
     :ref (type-case type
                     :reference (dpat-wf-p dp.pattern type.type sigs)
                     :otherwise nil)
     :array (type-case
             type
             :array (and (dpat-list-wf-same-p dp.prefix type.type sigs)
                         (dpat-list-wf-same-p dp.suffix type.type sigs)
                         (if dp.rest
                             (<= (+ (len dp.prefix) (len dp.suffix))
                                 type.length)
                           (and (endp dp.suffix)
                                (equal (len dp.prefix) type.length))))
             :otherwise nil)
     :or nil))

  (define dpat-list-wf-p ((dps dpat-listp)
                          (types type-listp)
                          (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (dpat-list-count dps)
    (if (endp dps)
        (endp types)
      (and (consp types)
           (dpat-wf-p (car dps) (car types) sigs)
           (dpat-list-wf-p (cdr dps) (cdr types) sigs))))

  (define dpat-list-wf-same-p ((dps dpat-listp)
                               (type typep)
                               (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (dpat-list-count dps)
    (or (endp dps)
        (and (dpat-wf-p (car dps) type sigs)
             (dpat-list-wf-same-p (cdr dps) type sigs))))

  ///

  (fty::deffixequiv-mutual dpat-wf))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matrices.

(define columns-types ((columns column-listp))
  :returns (types type-listp)
  :short "The types of some columns."
  (if (endp columns)
      nil
    (cons (column->type (car columns))
          (columns-types (cdr columns)))))

(define rows-wf-p ((rows dpat-list-listp)
                   (columns column-listp)
                   (sigs signaturesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the rows of a matrix have the shapes
          of the types of its columns, without alternatives."
  (or (endp rows)
      (and (dpat-list-wf-p (car rows) (columns-types columns) sigs)
           (rows-wf-p (cdr rows) columns sigs)))
  ///
  (fty::deffixequiv rows-wf-p
    :hints (("Goal" :induct (rows-wf-p rows columns sigs)
                    :in-theory (enable rows-wf-p)))))

(define rows-match-some-p ((rows dpat-list-listp) (vs match-value-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if a row of a matrix matches some values, one per column."
  (and (consp rows)
       (or (dpat-list-matches-p (car rows) vs)
           (rows-match-some-p (cdr rows) vs)))
  ///
  (fty::deffixequiv rows-match-some-p
    :hints (("Goal" :induct (rows-match-some-p rows vs)
                    :in-theory (enable rows-match-some-p)))))

(define values-of-columns-p ((vs match-value-listp)
                             (columns column-listp)
                             (sigs signaturesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if some values are values of the types of some columns,
          at their places."
  (if (endp columns)
      (endp vs)
    (and (consp vs)
         (value-of-type-p (car vs)
                          (column->type (car columns))
                          (column->valid (car columns))
                          sigs)
         (values-of-columns-p (cdr vs) (cdr columns) sigs)))
  ///
  (fty::deffixequiv values-of-columns-p
    :hints (("Goal" :induct (values-of-columns-p vs columns sigs)
                    :in-theory (enable values-of-columns-p)))))

(define-sk matrix-exhaustive-p ((rows dpat-list-listp)
                                (columns column-listp)
                                (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the rows of a matrix match all the values of its columns."
  (forall (vs)
          (implies (and (match-value-listp vs)
                        (values-of-columns-p vs columns sigs))
                   (rows-match-some-p rows vs))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values that witnesses stand for.

(define-sk type-has-value-p ((type typep) (valid booleanp) (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a type has a value, at a place known to be valid or not."
  (exists (v)
          (and (match-valuep v)
               (value-of-type-p v type valid sigs))))

(define type-some-value ((type typep) (valid booleanp) (sigs signaturesp))
  :returns (v match-valuep)
  :short "A value of a type, at a place known to be valid or not,
          if it has one."
  (b* ((v (type-has-value-p-witness (type-fix type)
                                     (acl2::bool-fix valid)
                                     (signatures-fix sigs))))
    (if (match-valuep v)
        v
      (match-value-invalid))))

(define tuple-witness-types ((type typep) (sigs signaturesp))
  :returns (types type-listp)
  :short "The types of the fields of a tuple or a struct."
  (type-case type
             :tuple type.elements
             :struct (b* (((mv & types) (struct-field-types type.name sigs)))
                       types)
             :otherwise nil))

(define type-enum-name ((type typep))
  :returns (name stringp)
  :short "The name of an enumeration type, or the empty string."
  (if (type-case type :enum)
      (type-enum->name type)
    ""))

(defines witness-values
  :short "The values that witnesses stand for."
  :long
  (xdoc::topstring
   (xdoc::p
    "A witness of any value stands for a value of its type,
     if there is one (see @(tsee type-some-value));
     an array, for its prefix and its suffix
     with values of the type of its elements between them."))
  :flag-local nil

  (define witness-value ((w pattern-witnessp)
                         (type typep)
                         (valid booleanp)
                         (sigs signaturesp))
    :returns (v match-valuep)
    :measure (two-nats-measure (pattern-witness-count w) 0)
    (pattern-witness-case
     w
     :any (type-some-value type valid sigs)
     :integer (match-value-integer w.value)
     :bool (match-value-bool w.value)
     :tuple (match-value-tuple
             (witness-list-values w.elements
                                  (tuple-witness-types type sigs)
                                  valid
                                  sigs))
     :array
     (b* ((element (type-array-element type))
          (middle (nfix (- (type-array-length type)
                           (+ (len w.prefix) (len w.suffix))))))
       (match-value-tuple
        (append (witness-list-values-same w.prefix element valid sigs)
                (repeat middle (type-some-value element valid sigs))
                (witness-list-values-same w.suffix element valid sigs))))
     :variant (match-value-variant
               w.name
               (witness-list-values w.fields
                                    (variant-types (type-enum-name type)
                                                   w.name
                                                   sigs)
                                    valid
                                    sigs))
     :reference (match-value-reference
                 (witness-value w.value (type-referent type) nil sigs))
     :invalid (match-value-invalid)))

  (define witness-list-values ((ws pattern-witness-listp)
                               (types type-listp)
                               (valid booleanp)
                               (sigs signaturesp))
    :returns (vs match-value-listp)
    :measure (two-nats-measure (pattern-witness-list-count ws) (len types))
    :short "The values that witnesses stand for, one per type,
            any value of a type that has no witness."
    (cond ((endp types) nil)
          ((endp ws) (cons (type-some-value (car types) valid sigs)
                           (witness-list-values nil (cdr types) valid sigs)))
          (t (cons (witness-value (car ws) (car types) valid sigs)
                   (witness-list-values (cdr ws) (cdr types) valid sigs)))))

  (define witness-list-values-same ((ws pattern-witness-listp)
                                    (type typep)
                                    (valid booleanp)
                                    (sigs signaturesp))
    :returns (vs match-value-listp)
    :measure (two-nats-measure (pattern-witness-list-count ws) 0)
    :short "The values that witnesses of one type stand for."
    (if (endp ws)
        nil
      (cons (witness-value (car ws) type valid sigs)
            (witness-list-values-same (cdr ws) type valid sigs))))

  :hints (("Goal" :in-theory (enable nfix)))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual witness-values))

(define witnesses-values ((ws pattern-witness-listp)
                          (columns column-listp)
                          (sigs signaturesp))
  :returns (vs match-value-listp)
  :hooks nil
  :short "The values that witnesses of the columns of a matrix stand for,
          one per column, any value of a column that has no witness."
  (b* (((when (endp columns)) nil)
       (column (car columns))
       (type (column->type column))
       (valid (column->valid column)))
    (cons (if (consp ws)
              (witness-value (car ws) type valid sigs)
            (type-some-value type valid sigs))
          (witnesses-values (if (consp ws) (cdr ws) nil) (cdr columns) sigs)))
  ///
  (fty::deffixequiv witnesses-values
    :hints (("Goal" :induct (witnesses-values ws columns sigs)
                    :in-theory (enable witnesses-values)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of patterns, of types, and of values.

(local
 (defun cdr-cdr-induct (x y)
   (if (or (endp x) (endp y))
       nil
     (cdr-cdr-induct (cdr x) (cdr y)))))

(local
 (defun dec-cdr-induct (n x)
   (if (zp n)
       x
     (dec-cdr-induct (1- n) (cdr x)))))

(defrulel dpat-list-matches-p-of-cons
  (equal (dpat-list-matches-p (cons dp dps) vs)
         (and (consp vs)
              (dpat-matches-p dp (car vs))
              (dpat-list-matches-p dps (cdr vs))))
  :expand ((dpat-list-matches-p (cons dp dps) vs)))

(defrulel dpat-list-matches-p-when-not-consp
  (implies (not (consp dps))
           (equal (dpat-list-matches-p dps vs)
                  (not (consp vs))))
  :expand ((dpat-list-matches-p dps vs)))

(defrulel dpat-list-matches-p-of-cons-values
  (equal (dpat-list-matches-p dps (cons v vs))
         (and (consp dps)
              (dpat-matches-p (car dps) v)
              (dpat-list-matches-p (cdr dps) vs)))
  :expand ((dpat-list-matches-p dps (cons v vs))))

(defrulel dpat-list-matches-p-when-not-consp-values
  (implies (and (consp dps)
                (not (consp vs)))
           (not (dpat-list-matches-p dps vs)))
  :expand ((dpat-list-matches-p dps vs)))

(defrulel dpat-list-wf-p-of-cons-types
  (equal (dpat-list-wf-p dps (cons type types) sigs)
         (and (consp dps)
              (dpat-wf-p (car dps) type sigs)
              (dpat-list-wf-p (cdr dps) types sigs)))
  :expand ((dpat-list-wf-p dps (cons type types) sigs)))

(defrulel not-or-when-dpat-wf-p
  (implies (dpat-wf-p dp type sigs)
           (not (equal (dpat-kind dp) :or)))
  :rule-classes :forward-chaining
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-list-fit-when-len
  (implies (and (natp n)
                (equal (len dps) n))
           (equal (dpat-list-fit dps n)
                  (dpat-list-fix dps)))
  :induct (dec-cdr-induct n dps)
  :enable (dpat-list-fit nfix))

(defrulel len-of-dpat-wilds
  (equal (len (dpat-wilds n))
         (nfix n))
  :induct (dec-cdr-induct n nil)
  :enable (dpat-wilds nfix))

; The patterns with the shape of a type, by the kind of the type.

(defrulel dpat-wf-p-when-wild
  (implies (equal (dpat-kind dp) :wild)
           (dpat-wf-p dp type sigs))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-bool
  (implies (equal (type-kind type) :bool)
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (equal (dpat-kind dp) :bool))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-integer-or-char
  (implies (or (equal (type-kind type) :integer)
               (equal (type-kind type) :char))
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (equal (dpat-kind dp) :range))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-tuple
  (implies (equal (type-kind type) :tuple)
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :tuple)
                           (dpat-list-wf-p (dpat-tuple->fields dp)
                                           (type-tuple->elements type)
                                           sigs)))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-struct
  (implies (equal (type-kind type) :struct)
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :tuple)
                           (mv-nth 0 (struct-field-types
                                      (type-struct->name type)
                                      sigs))
                           (dpat-list-wf-p (dpat-tuple->fields dp)
                                           (mv-nth 1 (struct-field-types
                                                      (type-struct->name type)
                                                      sigs))
                                           sigs)))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-enum
  (implies (equal (type-kind type) :enum)
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :variant)
                           (mv-nth 0 (variant-field-types
                                      (type-enum->name type)
                                      (dpat-variant->name dp)
                                      sigs))
                           (dpat-list-wf-p (dpat-variant->fields dp)
                                           (mv-nth 1 (variant-field-types
                                                      (type-enum->name type)
                                                      (dpat-variant->name dp)
                                                      sigs))
                                           sigs)))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-reference
  (implies (equal (type-kind type) :reference)
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :ref)
                           (dpat-wf-p (dpat-ref->pattern dp)
                                      (type-reference->type type)
                                      sigs)))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-array
  (implies (equal (type-kind type) :array)
           (equal (dpat-wf-p dp type sigs)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :array)
                           (dpat-list-wf-same-p (dpat-array->prefix dp)
                                                (type-array->type type)
                                                sigs)
                           (dpat-list-wf-same-p (dpat-array->suffix dp)
                                                (type-array->type type)
                                                sigs)
                           (if (dpat-array->rest dp)
                               (<= (+ (len (dpat-array->prefix dp))
                                      (len (dpat-array->suffix dp)))
                                   (type-array->length type))
                             (and (not (consp (dpat-array->suffix dp)))
                                  (equal (len (dpat-array->prefix dp))
                                         (type-array->length type))))))))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-wf-p-when-never
  (implies (equal (type-kind type) :never)
           (equal (dpat-wf-p dp type sigs)
                  (equal (dpat-kind dp) :wild)))
  :expand ((dpat-wf-p dp type sigs)))

(defrulel dpat-list-matches-p-of-append
  (implies (equal (len dps1) (len vs1))
           (equal (dpat-list-matches-p (append dps1 dps2) (append vs1 vs2))
                  (and (dpat-list-matches-p dps1 vs1)
                       (dpat-list-matches-p dps2 vs2))))
  :induct (cdr-cdr-induct dps1 vs1))

(defrulel dpat-list-matches-p-of-dpat-wilds
  (equal (dpat-list-matches-p (dpat-wilds n) vs)
         (equal (len vs) (nfix n)))
  :induct (dec-cdr-induct n vs)
  :enable (dpat-wilds dpat-matches-p nfix))

(defrulel len-when-dpat-list-wf-p
  (implies (dpat-list-wf-p dps types sigs)
           (equal (len dps) (len types)))
  :induct (cdr-cdr-induct dps types)
  :expand ((dpat-list-wf-p dps types sigs)))

(defrulel dpat-list-wf-p-of-cons
  (equal (dpat-list-wf-p (cons dp dps) types sigs)
         (and (consp types)
              (dpat-wf-p dp (car types) sigs)
              (dpat-list-wf-p dps (cdr types) sigs)))
  :expand ((dpat-list-wf-p (cons dp dps) types sigs)))

(defrulel dpat-list-wf-p-when-not-consp
  (implies (not (consp dps))
           (equal (dpat-list-wf-p dps types sigs)
                  (not (consp types))))
  :expand ((dpat-list-wf-p dps types sigs)))

(defrulel dpat-list-wf-p-of-append
  (implies (equal (len dps1) (len types1))
           (equal (dpat-list-wf-p (append dps1 dps2)
                                  (append types1 types2)
                                  sigs)
                  (and (dpat-list-wf-p dps1 types1 sigs)
                       (dpat-list-wf-p dps2 types2 sigs))))
  :induct (cdr-cdr-induct dps1 types1))

(defrulel dpat-list-wf-p-of-dpat-wilds
  (equal (dpat-list-wf-p (dpat-wilds n) types sigs)
         (equal (len types) (nfix n)))
  :induct (dec-cdr-induct n types)
  :enable (dpat-wilds dpat-wf-p nfix))

(defrulel rows-wf-p-when-consp
  (implies (consp rows)
           (equal (rows-wf-p rows columns sigs)
                  (and (dpat-list-wf-p (car rows) (columns-types columns) sigs)
                       (rows-wf-p (cdr rows) columns sigs))))
  :enable rows-wf-p)

(defrulel rows-wf-p-when-not-consp
  (implies (not (consp rows))
           (rows-wf-p rows columns sigs))
  :enable rows-wf-p)

(defrulel rows-match-some-p-when-consp
  (implies (consp rows)
           (equal (rows-match-some-p rows vs)
                  (or (dpat-list-matches-p (car rows) vs)
                      (rows-match-some-p (cdr rows) vs))))
  :enable rows-match-some-p)

(defrulel rows-match-some-p-when-not-consp
  (implies (not (consp rows))
           (not (rows-match-some-p rows vs)))
  :enable rows-match-some-p)

(defrulel columns-types-of-cons
  (equal (columns-types (cons column columns))
         (cons (column->type column) (columns-types columns)))
  :enable columns-types)

(defrulel columns-types-of-append
  (equal (columns-types (append columns1 columns2))
         (append (columns-types columns1) (columns-types columns2)))
  :induct (len columns1)
  :enable (columns-types (:induction len)))

(defrulel len-of-columns-types
  (equal (len (columns-types columns))
         (len columns))
  :induct (len columns)
  :enable (columns-types (:induction len)))

(defrulel columns-types-of-fields-columns
  (equal (columns-types (fields-columns types valid))
         (type-list-fix types))
  :induct (len types)
  :enable (columns-types fields-columns (:induction len)))

(defrulel len-of-fields-columns
  (equal (len (fields-columns types valid))
         (len types))
  :induct (len types)
  :enable (fields-columns (:induction len)))

(defrulel columns-types-of-column-repeat
  (equal (columns-types (column-repeat n type valid))
         (repeat n (type-fix type)))
  :induct (dec-cdr-induct n nil)
  :enable (columns-types column-repeat repeat))

(defrulel len-of-column-repeat
  (equal (len (column-repeat n type valid))
         (nfix n))
  :induct (dec-cdr-induct n nil)
  :enable (column-repeat nfix))

(defrulel column-repeat-when-zp
  (implies (zp n)
           (equal (column-repeat n type valid) nil))
  :enable column-repeat)

(defrulel consp-of-column-repeat
  (equal (consp (column-repeat n type valid))
         (not (zp n)))
  :expand ((column-repeat n type valid)))

(defrulel values-of-columns-p-of-cons
  (equal (values-of-columns-p vs (cons column columns) sigs)
         (and (consp vs)
              (value-of-type-p (car vs)
                               (column->type column)
                               (column->valid column)
                               sigs)
              (values-of-columns-p (cdr vs) columns sigs)))
  :enable values-of-columns-p)

(defrulel values-of-columns-p-when-not-consp
  (implies (not (consp columns))
           (equal (values-of-columns-p vs columns sigs)
                  (not (consp vs))))
  :enable values-of-columns-p)

(defrulel values-of-columns-p-when-not-consp-values
  (implies (and (not (consp vs))
                (consp columns))
           (not (values-of-columns-p vs columns sigs)))
  :enable values-of-columns-p)

(defrulel len-when-values-of-columns-p
  (implies (values-of-columns-p vs columns sigs)
           (equal (len vs) (len columns)))
  :induct (cdr-cdr-induct vs columns)
  :expand ((values-of-columns-p vs columns sigs)))

(defrulel values-of-columns-p-of-append
  (implies (equal (len vs1) (len columns1))
           (equal (values-of-columns-p (append vs1 vs2)
                                       (append columns1 columns2)
                                       sigs)
                  (and (values-of-columns-p vs1 columns1 sigs)
                       (values-of-columns-p vs2 columns2 sigs))))
  :induct (cdr-cdr-induct vs1 columns1))

(defrulel values-of-columns-p-of-fields-columns
  (equal (values-of-columns-p vs (fields-columns types valid) sigs)
         (value-list-of-types-p vs types valid sigs))
  :induct (cdr-cdr-induct vs types)
  :enable fields-columns
  :expand ((value-list-of-types-p vs types valid sigs)))

(defrulel values-of-columns-p-of-column-repeat
  (equal (values-of-columns-p vs (column-repeat n type valid) sigs)
         (and (equal (len vs) (nfix n))
              (value-list-of-type-p vs type valid sigs)))
  :induct (dec-cdr-induct n vs)
  :enable (column-repeat nfix)
  :expand ((value-list-of-type-p vs type valid sigs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values of split constructors.

(define rows-head-matches-p ((rows dpat-list-listp) (v match-valuep))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if a pattern in the first column of a matrix,
          other than a wildcard, matches a value."
  (and (consp rows)
       (or (b* ((row (dpat-list-fix (car rows))))
             (and (consp row)
                  (not (dpat-case (car row) :wild))
                  (dpat-matches-p (car row) v)))
           (rows-head-matches-p (cdr rows) v)))
  ///
  (fty::deffixequiv rows-head-matches-p
    :hints (("Goal" :induct (rows-head-matches-p rows v)
                    :in-theory (enable rows-head-matches-p)))))

(define rows-same-ranges-p ((rows dpat-list-listp)
                            (n integerp)
                            (point integerp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the ranges in the first column of a matrix
          have an integer exactly when they have another."
  (or (endp rows)
      (and (b* ((row (dpat-list-fix (car rows))))
             (or (not (consp row))
                 (equal (dpat-range-contains-p (car row) n)
                        (dpat-range-contains-p (car row) point))))
           (rows-same-ranges-p (cdr rows) n point)))
  ///
  (fty::deffixequiv rows-same-ranges-p
    :hints (("Goal" :induct (rows-same-ranges-p rows n point)
                    :in-theory (enable rows-same-ranges-p)))))

(define array-view-values ((vs match-value-listp)
                           (prefix natp)
                           (suffix natp))
  :returns (view match-value-listp
                 :hints (("Goal" :in-theory (enable array-view-values nfix))))
  :short "The first and the last elements of an array, as many as a view shows,
          or none if the array is too short."
  (b* ((vs (match-value-list-fix vs))
       (prefix (lnfix prefix))
       (suffix (lnfix suffix))
       (n (len vs))
       ((unless (<= (+ prefix suffix) n)) nil))
    (append (take prefix vs) (nthcdr (- n suffix) vs)))
  :guard-hints (("Goal" :in-theory (enable nfix))))

(define split-ctor-fields ((ctor split-ctorp) (v match-valuep))
  :returns (vs match-value-listp)
  :short "The values of the fields of a value of a split constructor:
          the elements of a tuple, of a struct,
          or of the view of an array,
          the fields of a variant, and the value that a reference refers to."
  (split-ctor-case
   ctor
   :tuple (match-value-case v :tuple v.elements :otherwise nil)
   :variant (match-value-case v :variant v.fields :otherwise nil)
   :ref (match-value-case v :reference (list v.value) :otherwise nil)
   :array (match-value-case v
                            :tuple (array-view-values v.elements
                                                      ctor.prefix
                                                      ctor.suffix)
                            :otherwise nil)
   :otherwise nil))

(define split-ctor-covers-p ((ctor split-ctorp)
                             (v match-valuep)
                             (rows dpat-list-listp))
  :returns (yes/no booleanp)
  :short "Check if a value is one of those that a split constructor
          of the first column of a matrix stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "An integer is one that a point stands for
     if the ranges of the column have it exactly when they have the point;
     a value is one of those that no pattern of the column has
     if only wildcards match it."))
  (split-ctor-case
   ctor
   :bool (match-value-case v
                           :bool (equal v.value ctor.value)
                           :otherwise nil)
   :point (match-value-case v
                            :integer (rows-same-ranges-p rows
                                                         v.value
                                                         ctor.value)
                            :otherwise nil)
   :tuple (match-value-case v :tuple)
   :variant (match-value-case v
                              :variant (equal v.name ctor.name)
                              :otherwise nil)
   :ref (match-value-case v :reference)
   :array (match-value-case v :tuple)
   :missing (not (rows-head-matches-p rows v))))

(define split-ctor-of-column-p ((ctor split-ctorp)
                                (column columnp)
                                (rows dpat-list-listp)
                                (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if a split constructor is one of the type
          of the first column of a matrix."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its fields have the types of the fields of the type;
     the view of an array is the one of the column
     (see @(tsee rows-array-view));
     and the witness of the constructors that no pattern of the column has
     stands for a value of the type that only wildcards match."))
  (b* ((type (column->type column))
       (valid (column->valid column)))
    (split-ctor-case
     ctor
     :bool (type-case type :bool)
     :point (integer-value-of-type-p ctor.value type)
     :tuple (type-case
             type
             :tuple (equal ctor.types type.elements)
             :struct (b* (((mv found types)
                           (struct-field-types type.name sigs)))
                       (and found
                            (equal ctor.types types)))
             :otherwise nil)
     :variant (type-case
               type
               :enum (b* (((mv found types)
                           (variant-field-types type.name ctor.name sigs)))
                       (and found
                            (equal ctor.types types)))
               :otherwise nil)
     :ref (type-case type
                     :reference (equal ctor.type type.type)
                     :otherwise nil)
     :array (type-case
             type
             :array (b* (((mv prefix suffix)
                          (rows-array-view rows type.length)))
                      (and (equal ctor.element type.type)
                           (equal ctor.prefix prefix)
                           (equal ctor.suffix suffix)))
             :otherwise nil)
     :missing (b* ((v (witness-value ctor.witness type valid sigs)))
                (and (value-of-type-p v type valid sigs)
                     (not (rows-head-matches-p rows v)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The patterns without alternatives that match the values of a constructor.

(defrulel dpat-matches-p-when-wild
  (implies (equal (dpat-kind dp) :wild)
           (dpat-matches-p dp v))
  :expand ((dpat-matches-p dp v)))

(defrulel dpat-matches-p-when-bool-value
  (implies (and (equal (match-value-kind v) :bool)
                (not (equal (dpat-kind dp) :or)))
           (equal (dpat-matches-p dp v)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :bool)
                           (equal (dpat-bool->value dp)
                                  (match-value-bool->value v))))))
  :expand ((dpat-matches-p dp v)))

(defrulel dpat-matches-p-when-integer-value
  (implies (and (equal (match-value-kind v) :integer)
                (not (equal (dpat-kind dp) :or)))
           (equal (dpat-matches-p dp v)
                  (or (equal (dpat-kind dp) :wild)
                      (dpat-range-contains-p dp
                                             (match-value-integer->value v)))))
  :expand ((dpat-matches-p dp v))
  :enable dpat-range-contains-p)

(defrulel dpat-matches-p-when-reference-value
  (implies (and (equal (match-value-kind v) :reference)
                (not (equal (dpat-kind dp) :or)))
           (equal (dpat-matches-p dp v)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :ref)
                           (dpat-matches-p (dpat-ref->pattern dp)
                                           (match-value-reference->value v))))))
  :expand ((dpat-matches-p dp v)))

(defrulel dpat-matches-p-when-variant-value
  (implies (and (equal (match-value-kind v) :variant)
                (not (equal (dpat-kind dp) :or)))
           (equal (dpat-matches-p dp v)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :variant)
                           (equal (dpat-variant->name dp)
                                  (match-value-variant->name v))
                           (dpat-list-matches-p
                            (dpat-variant->fields dp)
                            (match-value-variant->fields v))))))
  :expand ((dpat-matches-p dp v)))

(defrulel dpat-matches-p-when-tuple-value-and-not-array
  (implies (and (equal (match-value-kind v) :tuple)
                (not (equal (dpat-kind dp) :or))
                (not (equal (dpat-kind dp) :array)))
           (equal (dpat-matches-p dp v)
                  (or (equal (dpat-kind dp) :wild)
                      (and (equal (dpat-kind dp) :tuple)
                           (dpat-list-matches-p
                            (dpat-tuple->fields dp)
                            (match-value-tuple->elements v))))))
  :expand ((dpat-matches-p dp v)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Specializing a matrix by a split constructor
; keeps the rows that match the values of the constructor,
; with the patterns of their fields in place of the first pattern.

(defruledl rows-match-some-p-of-cons-bool
  (implies (and (rows-wf-p rows columns sigs)
                (equal (match-value-kind v) :bool))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p (rows-specialize-bool
                                      rows
                                      (match-value-bool->value v))
                                     vs)))
  :induct (rows-specialize-bool rows (match-value-bool->value v))
  :enable rows-specialize-bool)

(defruledl rows-match-some-p-of-cons-integer
  (implies (and (rows-wf-p rows columns sigs)
                (equal (match-value-kind v) :integer))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p (rows-specialize-point
                                      rows
                                      (match-value-integer->value v))
                                     vs)))
  :induct (rows-specialize-point rows (match-value-integer->value v))
  :enable rows-specialize-point)

(defruledl rows-specialize-point-when-same-ranges
  (implies (rows-same-ranges-p rows n point)
           (equal (rows-specialize-point rows n)
                  (rows-specialize-point rows point)))
  :induct (rows-specialize-point rows n)
  :enable (rows-specialize-point rows-same-ranges-p))

(defruledl rows-match-some-p-of-cons-missing
  (implies (not (rows-head-matches-p rows v))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p (rows-wild-tails rows) vs)))
  :induct (rows-wild-tails rows)
  :enable (rows-wild-tails rows-head-matches-p))

(defruledl rows-match-some-p-of-cons-reference
  (implies (and (rows-wf-p rows columns sigs)
                (equal (match-value-kind v) :reference))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p (rows-specialize-ref rows)
                                     (cons (match-value-reference->value v)
                                           vs))))
  :induct (rows-specialize-ref rows)
  :enable rows-specialize-ref)

(defruledl rows-match-some-p-of-cons-tuple
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (or (equal (type-kind (column->type column)) :tuple)
                    (equal (type-kind (column->type column)) :struct))
                (equal types (tuple-witness-types (column->type column) sigs))
                (equal (match-value-kind v) :tuple)
                (equal (len (match-value-tuple->elements v)) (len types)))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p (rows-specialize-tuple rows (len types))
                                     (append (match-value-tuple->elements v)
                                             vs))))
  :induct (rows-specialize-tuple rows (len types))
  :enable (rows-specialize-tuple tuple-witness-types))

(defruledl rows-match-some-p-of-cons-variant
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :enum)
                (equal (match-value-kind v) :variant)
                (equal types (variant-types
                              (type-enum->name (column->type column))
                              (match-value-variant->name v)
                              sigs))
                (equal (len (match-value-variant->fields v)) (len types)))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p (rows-specialize-variant
                                      rows
                                      (match-value-variant->name v)
                                      (len types))
                                     (append (match-value-variant->fields v)
                                             vs))))
  :induct (rows-specialize-variant rows
                                   (match-value-variant->name v)
                                   (len types))
  :enable (rows-specialize-variant variant-types))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Specializing a matrix by a split constructor of its first column
; gives rows with the shapes of the types of the columns of the fields.

(defruledl rows-wf-p-of-rows-specialize-bool
  (implies (rows-wf-p rows (cons column rest) sigs)
           (rows-wf-p (rows-specialize-bool rows b) rest sigs))
  :induct (rows-specialize-bool rows b)
  :enable rows-specialize-bool)

(defruledl rows-wf-p-of-rows-specialize-point
  (implies (rows-wf-p rows (cons column rest) sigs)
           (rows-wf-p (rows-specialize-point rows n) rest sigs))
  :induct (rows-specialize-point rows n)
  :enable rows-specialize-point)

(defruledl rows-wf-p-of-rows-wild-tails
  (implies (rows-wf-p rows (cons column rest) sigs)
           (rows-wf-p (rows-wild-tails rows) rest sigs))
  :induct (rows-wild-tails rows)
  :enable rows-wild-tails)

(defruledl rows-wf-p-of-rows-specialize-ref
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :reference))
           (rows-wf-p (rows-specialize-ref rows)
                      (cons (make-column
                             :type (type-reference->type (column->type column))
                             :valid nil)
                            rest)
                      sigs))
  :induct (rows-specialize-ref rows)
  :enable rows-specialize-ref)

(defruledl rows-wf-p-of-rows-specialize-tuple
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (or (equal (type-kind (column->type column)) :tuple)
                    (equal (type-kind (column->type column)) :struct))
                (equal types (tuple-witness-types (column->type column) sigs)))
           (rows-wf-p (rows-specialize-tuple rows (len types))
                      (append (fields-columns types valid) rest)
                      sigs))
  :induct (rows-specialize-tuple rows (len types))
  :enable (rows-specialize-tuple tuple-witness-types))

(defruledl rows-wf-p-of-rows-specialize-variant
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :enum)
                (equal types (variant-types
                              (type-enum->name (column->type column))
                              name
                              sigs)))
           (rows-wf-p (rows-specialize-variant rows name (len types))
                      (append (fields-columns types valid) rest)
                      sigs))
  :induct (rows-specialize-variant rows name (len types))
  :enable (rows-specialize-variant variant-types))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Arrays, through the views of their first and last elements.

(define rows-fit-array-view-p ((rows dpat-list-listp)
                               (prefix natp)
                               (suffix natp)
                               (length natp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the slice patterns in the first column of a matrix
          match only elements of an array of a length
          that a view of its first and its last elements shows."
  :long
  (xdoc::topstring
   (xdoc::p
    "A view of all the elements shows those of any slice pattern;
     another, those of the slice patterns with @('..')
     whose prefixes and suffixes are no longer than its own."))
  (or (endp rows)
      (and (b* ((row (dpat-list-fix (car rows))))
             (or (not (consp row))
                 (not (dpat-case (car row) :array))
                 (equal (+ (lnfix prefix) (lnfix suffix)) (lnfix length))
                 (and (dpat-array->rest (car row))
                      (<= (len (dpat-array->prefix (car row))) (lnfix prefix))
                      (<= (len (dpat-array->suffix (car row)))
                          (lnfix suffix)))))
           (rows-fit-array-view-p (cdr rows) prefix suffix length))))

(defruledl dpat-list-matches-p-of-append-split
  (equal (dpat-list-matches-p (append dps1 dps2) vs)
         (and (<= (len dps1) (len vs))
              (dpat-list-matches-p dps1 (take (len dps1) vs))
              (dpat-list-matches-p dps2 (nthcdr (len dps1) vs))))
  :induct (cdr-cdr-induct dps1 vs)
  :expand ((dpat-list-matches-p dps1 vs)))

(defrulel dpat-matches-p-when-tuple-value-and-array
  (implies (and (equal (match-value-kind v) :tuple)
                (equal (dpat-kind dp) :array))
           (equal (dpat-matches-p dp v)
                  (b* ((elems (match-value-tuple->elements v))
                       (n (len elems))
                       (prefix (dpat-array->prefix dp))
                       (suffix (dpat-array->suffix dp)))
                    (if (dpat-array->rest dp)
                        (and (<= (+ (len prefix) (len suffix)) n)
                             (dpat-list-matches-p prefix
                                                  (take (len prefix) elems))
                             (dpat-list-matches-p suffix
                                                  (nthcdr (- n (len suffix))
                                                          elems)))
                      (and (not (consp suffix))
                           (dpat-list-matches-p prefix elems))))))
  :expand ((dpat-matches-p dp v)))

(defrulel len-of-array-view
  (equal (len (array-view prefix suffix arity))
         (+ (len prefix)
            (nfix (- (nfix arity) (+ (len prefix) (len suffix))))
            (len suffix)))
  :enable array-view)

(defruledl dpat-list-matches-p-of-array-view-same-length
  (implies (and (natp arity)
                (equal (len vs) arity)
                (<= (+ (len prefix) (len suffix)) arity))
           (equal (dpat-list-matches-p (array-view prefix suffix arity) vs)
                  (and (dpat-list-matches-p prefix (take (len prefix) vs))
                       (dpat-list-matches-p suffix
                                            (nthcdr (- arity (len suffix))
                                                    vs)))))
  :enable (array-view dpat-list-matches-p-of-append-split nfix))

(defrulel len-of-array-view-values
  (equal (len (array-view-values vs prefix suffix))
         (if (<= (+ (nfix prefix) (nfix suffix)) (len vs))
             (+ (nfix prefix) (nfix suffix))
           0))
  :enable (array-view-values nfix))

(defruledl array-view-values-when-full
  (implies (equal (+ (nfix prefix) (nfix suffix)) (len vs))
           (equal (array-view-values vs prefix suffix)
                  (match-value-list-fix vs)))
  :enable (array-view-values nfix))

(defruledl take-of-array-view-values
  (implies (and (natp n)
                (<= n (nfix prefix))
                (<= (+ (nfix prefix) (nfix suffix)) (len vs)))
           (equal (take n (array-view-values vs prefix suffix))
                  (take n (match-value-list-fix vs))))
  :enable (array-view-values nfix))

(defruledl nthcdr-of-array-view-values
  (implies (and (integerp n)
                (<= (nfix prefix) n)
                (<= (+ (nfix prefix) (nfix suffix)) (len vs)))
           (equal (nthcdr n (array-view-values vs prefix suffix))
                  (nthcdr (+ n (- (len vs) (+ (nfix prefix) (nfix suffix))))
                          (match-value-list-fix vs))))
  :enable (array-view-values nfix))

(defruledl dpat-list-matches-p-of-array-view
  (implies (and (match-value-listp elems)
                (natp p)
                (natp s)
                (equal arity (+ p s))
                (<= arity (len elems))
                (<= (+ (len prefix) (len suffix)) arity)
                (or (equal arity (len elems))
                    (and (<= (len prefix) p)
                         (<= (len suffix) s))))
           (equal (dpat-list-matches-p (array-view prefix suffix arity)
                                       (array-view-values elems p s))
                  (and (dpat-list-matches-p prefix
                                            (take (len prefix) elems))
                       (dpat-list-matches-p suffix
                                            (nthcdr (- (len elems)
                                                       (len suffix))
                                                    elems)))))
  :enable (dpat-list-matches-p-of-array-view-same-length
           array-view-values-when-full
           take-of-array-view-values
           nthcdr-of-array-view-values))

(defrulel not-consp-of-nthcdr-of-len
  (not (consp (nthcdr (len x) x))))

(defruledl rows-match-some-p-of-cons-array
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :array)
                (equal (match-value-kind v) :tuple)
                (equal (len (match-value-tuple->elements v))
                       (type-array->length (column->type column)))
                (natp p)
                (natp s)
                (<= (+ p s) (type-array->length (column->type column)))
                (rows-fit-array-view-p rows
                                       p
                                       s
                                       (type-array->length
                                        (column->type column))))
           (equal (rows-match-some-p rows (cons v vs))
                  (rows-match-some-p
                   (rows-specialize-array rows (+ p s))
                   (append (array-view-values (match-value-tuple->elements v)
                                              p
                                              s)
                           vs))))
  :induct (rows-specialize-array rows (+ p s))
  :enable (rows-specialize-array
           rows-fit-array-view-p
           dpat-list-matches-p-of-array-view
           nfix))

(defrulel dpat-list-wf-same-p-when-consp
  (implies (consp dps)
           (equal (dpat-list-wf-same-p dps type sigs)
                  (and (dpat-wf-p (car dps) type sigs)
                       (dpat-list-wf-same-p (cdr dps) type sigs))))
  :expand ((dpat-list-wf-same-p dps type sigs)))

(defrulel dpat-list-wf-same-p-when-not-consp
  (implies (not (consp dps))
           (dpat-list-wf-same-p dps type sigs))
  :expand ((dpat-list-wf-same-p dps type sigs)))

(defrulel dpat-list-wf-same-p-of-append
  (equal (dpat-list-wf-same-p (append dps1 dps2) type sigs)
         (and (dpat-list-wf-same-p dps1 type sigs)
              (dpat-list-wf-same-p dps2 type sigs)))
  :induct (len dps1)
  :enable ((:induction len)))

(defrulel dpat-list-wf-same-p-of-dpat-wilds
  (dpat-list-wf-same-p (dpat-wilds n) type sigs)
  :induct (dec-cdr-induct n nil)
  :enable dpat-wilds)

(defrulel dpat-list-wf-p-of-repeat
  (equal (dpat-list-wf-p dps (repeat n type) sigs)
         (and (equal (len dps) (nfix n))
              (dpat-list-wf-same-p dps type sigs)))
  :induct (dec-cdr-induct n dps)
  :enable (repeat nfix)
  :expand ((dpat-list-wf-p dps nil sigs)))

(defrulel dpat-list-wf-same-p-of-array-view
  (equal (dpat-list-wf-same-p (array-view prefix suffix arity) type sigs)
         (and (dpat-list-wf-same-p prefix type sigs)
              (dpat-list-wf-same-p suffix type sigs)))
  :enable array-view)

(defruledl rows-wf-p-of-rows-specialize-array
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :array)
                (natp p)
                (natp s)
                (rows-fit-array-view-p rows
                                       p
                                       s
                                       (type-array->length
                                        (column->type column))))
           (rows-wf-p (rows-specialize-array rows (+ p s))
                      (append (column-repeat
                               (+ p s)
                               (type-array->type (column->type column))
                               valid)
                              rest)
                      sigs))
  :induct (rows-specialize-array rows (+ p s))
  :enable (rows-specialize-array
           rows-fit-array-view-p
           nfix))

(defruledl rows-fit-array-view-p-when-all
  (implies (equal (+ (nfix prefix) (nfix suffix)) (nfix length))
           (rows-fit-array-view-p rows prefix suffix length))
  :induct (len rows)
  :enable (rows-fit-array-view-p (:induction len)))

(defruledl rows-fit-array-view-p-when-slice-lengths
  (b* (((mv fixed prefix0 suffix0) (rows-slice-lengths rows)))
    (implies (and (not fixed)
                  (<= prefix0 (nfix prefix))
                  (<= suffix0 (nfix suffix)))
             (rows-fit-array-view-p rows prefix suffix length)))
  :induct (rows-slice-lengths rows)
  :enable (rows-slice-lengths rows-fit-array-view-p max))

(defruledl rows-array-view-fits
  (b* (((mv prefix suffix) (rows-array-view rows length)))
    (and (rows-fit-array-view-p rows prefix suffix length)
         (<= (+ prefix suffix) (nfix length))
         (implies (equal (+ prefix suffix) 0)
                  (equal (nfix length) 0))))
  :enable (rows-array-view
           rows-fit-array-view-p-when-all
           rows-fit-array-view-p-when-slice-lengths
           nfix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values of a type, by the kind of the type.

(defrulel value-of-type-p-when-bool-type
  (implies (equal (type-kind type) :bool)
           (equal (value-of-type-p v type valid sigs)
                  (equal (match-value-kind v) :bool)))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-integer-type
  (implies (equal (type-kind type) :integer)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :integer)
                       (integer-type-value-p (match-value-integer->value v)
                                             (type-integer->type type)))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-char-type
  (implies (equal (type-kind type) :char)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :integer)
                       (char-code-value-p (match-value-integer->value v)))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-tuple-type
  (implies (equal (type-kind type) :tuple)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :tuple)
                       (value-list-of-types-p (match-value-tuple->elements v)
                                              (type-tuple->elements type)
                                              valid
                                              sigs))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-array-type
  (implies (equal (type-kind type) :array)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :tuple)
                       (equal (len (match-value-tuple->elements v))
                              (type-array->length type))
                       (value-list-of-type-p (match-value-tuple->elements v)
                                             (type-array->type type)
                                             valid
                                             sigs))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-struct-type
  (implies (equal (type-kind type) :struct)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :tuple)
                       (mv-nth 0 (struct-field-types (type-struct->name type)
                                                     sigs))
                       (value-list-of-types-p
                        (match-value-tuple->elements v)
                        (mv-nth 1 (struct-field-types (type-struct->name type)
                                                      sigs))
                        valid
                        sigs))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-enum-type
  (implies (equal (type-kind type) :enum)
           (equal (value-of-type-p v type valid sigs)
                  (if (equal (match-value-kind v) :invalid)
                      (and (not valid)
                           (type-without-constructors-p type sigs))
                    (and (equal (match-value-kind v) :variant)
                         (mv-nth 0 (variant-field-types
                                    (type-enum->name type)
                                    (match-value-variant->name v)
                                    sigs))
                         (value-list-of-types-p
                          (match-value-variant->fields v)
                          (mv-nth 1 (variant-field-types
                                     (type-enum->name type)
                                     (match-value-variant->name v)
                                     sigs))
                          valid
                          sigs)))))
  :expand ((value-of-type-p v type valid sigs)))

(defrulel value-of-type-p-when-reference-type
  (implies (equal (type-kind type) :reference)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :reference)
                       (value-of-type-p (match-value-reference->value v)
                                        (type-reference->type type)
                                        nil
                                        sigs))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-of-type-p-when-never-type
  (implies (equal (type-kind type) :never)
           (equal (value-of-type-p v type valid sigs)
                  (and (equal (match-value-kind v) :invalid)
                       (not valid))))
  :expand ((value-of-type-p v type valid sigs))
  :enable type-without-constructors-p)

(defrulel value-list-of-types-p-when-consp
  (implies (consp vs)
           (equal (value-list-of-types-p vs types valid sigs)
                  (and (consp types)
                       (value-of-type-p (car vs) (car types) valid sigs)
                       (value-list-of-types-p (cdr vs)
                                              (cdr types)
                                              valid
                                              sigs))))
  :expand ((value-list-of-types-p vs types valid sigs)))

(defrulel value-list-of-types-p-when-not-consp
  (implies (not (consp vs))
           (equal (value-list-of-types-p vs types valid sigs)
                  (not (consp types))))
  :expand ((value-list-of-types-p vs types valid sigs)))

(defrulel len-when-value-list-of-types-p
  (implies (value-list-of-types-p vs types valid sigs)
           (equal (len vs) (len types)))
  :induct (cdr-cdr-induct vs types))

(defrulel value-list-of-type-p-when-consp
  (implies (consp vs)
           (equal (value-list-of-type-p vs type valid sigs)
                  (and (value-of-type-p (car vs) type valid sigs)
                       (value-list-of-type-p (cdr vs) type valid sigs))))
  :expand ((value-list-of-type-p vs type valid sigs)))

(defrulel value-list-of-type-p-when-not-consp
  (implies (not (consp vs))
           (value-list-of-type-p vs type valid sigs))
  :expand ((value-list-of-type-p vs type valid sigs)))

(defrulel value-list-of-type-p-of-append
  (equal (value-list-of-type-p (append vs1 vs2) type valid sigs)
         (and (value-list-of-type-p vs1 type valid sigs)
              (value-list-of-type-p vs2 type valid sigs)))
  :induct (len vs1)
  :enable ((:induction len)))

(defrulel value-list-of-type-p-of-take
  (implies (and (value-list-of-type-p vs type valid sigs)
                (<= (nfix n) (len vs)))
           (value-list-of-type-p (take n vs) type valid sigs))
  :induct (dec-cdr-induct n vs)
  :enable (take nfix))

(defrulel value-list-of-type-p-of-nthcdr
  (implies (value-list-of-type-p vs type valid sigs)
           (value-list-of-type-p (nthcdr n vs) type valid sigs))
  :induct (dec-cdr-induct n vs)
  :enable nthcdr)

(defrulel value-list-of-type-p-of-repeat
  (equal (value-list-of-type-p (repeat n v) type valid sigs)
         (or (zp n)
             (value-of-type-p v type valid sigs)))
  :induct (dec-cdr-induct n nil)
  :enable repeat)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types that have values.

(defruledl type-has-value-p-of-fixes
  (equal (type-has-value-p (type-fix type)
                           (acl2::bool-fix valid)
                           (signatures-fix sigs))
         (type-has-value-p type valid sigs))
  :use ((:instance type-has-value-p-suff
         (v (type-has-value-p-witness type valid sigs))
         (type (type-fix type))
         (valid (acl2::bool-fix valid))
         (sigs (signatures-fix sigs)))
        (:instance type-has-value-p-suff
         (v (type-has-value-p-witness (type-fix type)
                                      (acl2::bool-fix valid)
                                      (signatures-fix sigs)))))
  :enable type-has-value-p)

(defrulel value-of-type-p-of-type-some-value
  (implies (type-has-value-p type valid sigs)
           (value-of-type-p (type-some-value type valid sigs)
                            type
                            valid
                            sigs))
  :use type-has-value-p-of-fixes
  :enable (type-some-value type-has-value-p))

(defrulel integer-type-value-p-of-0
  (integer-type-value-p 0 type)
  :enable (integer-type-value-p integer-type-min integer-type-max))

(define type-list-has-values-p ((types type-listp)
                                (valid booleanp)
                                (sigs signaturesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if some types all have values,
          at places known to be valid or not."
  (or (endp types)
      (and (type-has-value-p (car types) valid sigs)
           (type-list-has-values-p (cdr types) valid sigs))))

(define type-list-some-values ((types type-listp)
                               (valid booleanp)
                               (sigs signaturesp))
  :returns (vs match-value-listp)
  :short "Values of some types, if they have some."
  (if (endp types)
      nil
    (cons (type-some-value (car types) valid sigs)
          (type-list-some-values (cdr types) valid sigs))))

(defruledl value-list-of-types-p-of-type-list-some-values
  (implies (type-list-has-values-p types valid sigs)
           (value-list-of-types-p (type-list-some-values types valid sigs)
                                  types
                                  valid
                                  sigs))
  :induct (len types)
  :enable (type-list-has-values-p type-list-some-values (:induction len)))

(defruledl type-list-has-values-p-when-value-list-of-types-p
  (implies (and (match-value-listp vs)
                (value-list-of-types-p vs types valid sigs))
           (type-list-has-values-p types valid sigs))
  :induct (cdr-cdr-induct vs types)
  :enable (type-list-has-values-p type-has-value-p-suff))

(define-sk inhabited-adts-correct-p ((inh inhabited-adtsp)
                                     (sigs signaturesp))
  :returns (yes/no booleanp)
  :short "Check if the structs and the enumerations that have values,
          at places known to be valid and at others,
          are the ones that @('inh') says."
  (forall (type valid)
          (implies (and (typep type)
                        (booleanp valid)
                        (or (type-case type :struct)
                            (type-case type :enum)))
                   (equal (type-inhabited-p type valid inh)
                          (type-has-value-p type valid sigs)))))

(defruledl type-has-value-p-of-type-fix-and-bool-fix
  (equal (type-has-value-p (type-fix type) (acl2::bool-fix valid) sigs)
         (type-has-value-p type valid sigs))
  :use ((:instance type-has-value-p-suff
         (v (type-has-value-p-witness type valid sigs))
         (type (type-fix type))
         (valid (acl2::bool-fix valid)))
        (:instance type-has-value-p-suff
         (v (type-has-value-p-witness (type-fix type)
                                      (acl2::bool-fix valid)
                                      sigs))))
  :enable type-has-value-p)

(defruledl type-has-value-p-when-scalar
  (implies (or (equal (type-kind type) :integer)
               (equal (type-kind type) :bool)
               (equal (type-kind type) :char))
           (type-has-value-p type valid sigs))
  :use ((:instance type-has-value-p-suff (v (match-value-integer 0)))
        (:instance type-has-value-p-suff (v (match-value-bool nil))))
  :enable char-code-value-p)

(defruledl type-has-value-p-when-tuple
  (implies (equal (type-kind type) :tuple)
           (equal (type-has-value-p type valid sigs)
                  (type-list-has-values-p (type-tuple->elements type)
                                          valid
                                          sigs)))
  :use ((:instance type-has-value-p-suff
         (v (match-value-tuple (type-list-some-values
                                (type-tuple->elements type)
                                valid
                                sigs))))
        (:instance type-list-has-values-p-when-value-list-of-types-p
         (vs (match-value-tuple->elements
              (type-has-value-p-witness type valid sigs)))
         (types (type-tuple->elements type))))
  :enable (type-has-value-p value-list-of-types-p-of-type-list-some-values))

(defruledl type-has-value-p-when-array
  (implies (equal (type-kind type) :array)
           (equal (type-has-value-p type valid sigs)
                  (or (zp (type-array->length type))
                      (type-has-value-p (type-array->type type) valid sigs))))
  :use ((:instance type-has-value-p-suff
         (v (match-value-tuple (repeat (type-array->length type)
                                       (type-some-value
                                        (type-array->type type)
                                        valid
                                        sigs)))))
        (:instance type-has-value-p-suff
         (v (car (match-value-tuple->elements
                  (type-has-value-p-witness type valid sigs))))
         (type (type-array->type type))))
  :enable type-has-value-p)

(defruledl type-has-value-p-when-reference
  (implies (equal (type-kind type) :reference)
           (equal (type-has-value-p type valid sigs)
                  (type-has-value-p (type-reference->type type) nil sigs)))
  :use ((:instance type-has-value-p-suff
         (v (match-value-reference (type-some-value
                                    (type-reference->type type)
                                    nil
                                    sigs))))
        (:instance type-has-value-p-suff
         (v (match-value-reference->value
             (type-has-value-p-witness type valid sigs)))
         (type (type-reference->type type))
         (valid nil)))
  :enable type-has-value-p)

(defruledl type-has-value-p-when-never
  (implies (equal (type-kind type) :never)
           (equal (type-has-value-p type valid sigs)
                  (not valid)))
  :use (:instance type-has-value-p-suff (v (match-value-invalid)))
  :enable type-has-value-p)

(defthm-type-inhabited-flag
  (defthm type-inhabited-p-when-inhabited-adts-correct
    (implies (inhabited-adts-correct-p inh sigs)
             (equal (type-inhabited-p type valid inh)
                    (type-has-value-p type valid sigs)))
    :flag type-inhabited-p)
  (defthm type-list-inhabited-p-when-inhabited-adts-correct
    (implies (inhabited-adts-correct-p inh sigs)
             (equal (type-list-inhabited-p types valid inh)
                    (type-list-has-values-p types valid sigs)))
    :flag type-list-inhabited-p)
  :hints (("Goal"
           :in-theory (enable type-inhabited-p
                              type-list-inhabited-p
                              type-list-has-values-p
                              type-has-value-p-when-scalar
                              type-has-value-p-when-tuple
                              type-has-value-p-when-array
                              type-has-value-p-when-reference
                              type-has-value-p-when-never
                              type-has-value-p-of-type-fix-and-bool-fix))
          (and stable-under-simplificationp
               '(:use (:instance inhabited-adts-correct-p-necc
                       (type (type-fix type))
                       (valid (acl2::bool-fix valid)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The integers that represent the ranges into which the patterns split a type:
; each value of the type matches the ranges that one of them matches,
; the greatest one not above it, or the least one.

(define integer-list-floor ((n integerp) (ints integer-listp))
  :returns (mv (found booleanp) (floor integerp))
  :short "The greatest of some integers that is not above an integer,
          if there is one."
  (b* (((when (endp ints)) (mv nil 0))
       ((mv found floor) (integer-list-floor n (cdr ints)))
       (i (lifix (car ints))))
    (cond ((< (lifix n) i) (mv found floor))
          ((not found) (mv t i))
          (t (mv t (max i floor)))))
  :verify-guards :after-returns)

(define integer-list-representative ((n integerp) (ints integer-listp))
  :returns (rep integerp)
  :short "The integer among some that represents another:
          the greatest one not above it, or the least one."
  (b* (((mv found floor) (integer-list-floor n ints)))
    (if found
        floor
      (integer-list-min ints (if (consp ints) (lifix (car ints)) 0)))))

(define bounds-agree-p ((bounds integer-listp) (n integerp) (rep integerp))
  :returns (yes/no booleanp)
  :short "Check if some bounds are not above an integer
          exactly when they are not above another."
  (or (endp bounds)
      (and (equal (<= (lifix (car bounds)) (lifix n))
                  (<= (lifix (car bounds)) (lifix rep)))
           (bounds-agree-p (cdr bounds) n rep))))

(defrulel integer-list-fix-aux-when-integer-listp
  (implies (integer-listp ints)
           (equal (integer-list-fix-aux ints) ints))
  :induct (len ints)
  :enable (integer-list-fix-aux (:induction len)))

(defrulel member-of-integer-list-insert
  (implies (integer-listp ints)
           (iff (member-equal x (integer-list-insert y ints))
                (or (equal x (ifix y))
                    (member-equal x ints))))
  :induct (integer-list-insert y ints)
  :enable integer-list-insert)

(defrulel member-of-integer-list-sort
  (implies (integer-listp ints)
           (iff (member-equal x (integer-list-sort ints))
                (member-equal x ints)))
  :induct (len ints)
  :enable (integer-list-sort (:induction len)))

(defrulel member-of-integer-list-values-of-type
  (implies (integer-listp ints)
           (iff (member-equal x (integer-list-values-of-type ints type))
                (and (member-equal x ints)
                     (integer-value-of-type-p x type))))
  :induct (len ints)
  :enable (integer-list-values-of-type (:induction len)))

(defruledl integer-list-floor-properties
  (b* (((mv found floor) (integer-list-floor n ints)))
    (implies (integer-listp ints)
             (and (implies found
                           (and (member-equal floor ints)
                                (<= floor (ifix n))))
                  (implies (and found
                                (member-equal x ints)
                                (<= x (ifix n)))
                           (<= x floor))
                  (implies (and (not found)
                                (member-equal x ints))
                           (< (ifix n) x)))))
  :induct (integer-list-floor n ints)
  :enable (integer-list-floor max))

(defruledl integer-list-min-properties
  (implies (and (integer-listp ints)
                (integerp min))
           (and (or (equal (integer-list-min ints min) min)
                    (member-equal (integer-list-min ints min) ints))
                (<= (integer-list-min ints min) min)
                (implies (member-equal x ints)
                         (<= (integer-list-min ints min) x))))
  :induct (integer-list-min ints min)
  :enable (integer-list-min min))

(define type-starts ((type typep) (bounds integer-listp))
  :returns (starts integer-listp)
  :short "The integers that start the ranges into which bounds split
          an integer type or @('char'), besides the bounds themselves
          (see @(tsee type-split-points))."
  (type-case type
             :integer (integer-type-case
                       type.type
                       :isize (list (1- (integer-list-min bounds 1)))
                       :otherwise (list (integer-type-min type.type)))
             :char (list 0 #xe000)
             :otherwise nil))

(define type-least-start ((type typep) (bounds integer-listp))
  :returns (start integerp)
  :short "The least of the integers that start the ranges
          into which bounds split an integer type or @('char')."
  (type-case type
             :integer (integer-type-case
                       type.type
                       :isize (1- (integer-list-min bounds 1))
                       :otherwise (integer-type-min type.type))
             :otherwise 0))

(define type-start-above ((b integerp) (type typep) (bounds integer-listp))
  :returns (start integerp)
  :short "An integer that starts a range into which bounds split
          an integer type or @('char'), above an integer
          that is not a value of the type."
  (type-case type
             :char (if (< (lifix b) 0) 0 #xe000)
             :otherwise (type-least-start type bounds)))

(defruledl member-of-type-split-points
  (implies (integerp x)
           (iff (member-equal x (type-split-points rows type))
                (and (integer-value-of-type-p x type)
                     (or (member-equal x (rows-range-bounds rows))
                         (member-equal x (type-starts
                                          type
                                          (rows-range-bounds rows)))))))
  :enable (type-split-points type-starts))

(defruledl type-least-start-properties
  (b* ((start (type-least-start type bounds)))
    (implies (and (integer-value-of-type-p n type)
                  (integer-listp bounds))
             (and (member-equal start (type-starts type bounds))
                  (integer-value-of-type-p start type)
                  (if (and (type-case type :integer)
                           (integer-type-case (type-integer->type type)
                                              :isize))
                      (implies (member-equal b bounds)
                               (< start b))
                      (<= start (ifix n))))))
  :use (:instance integer-list-min-properties (ints bounds) (min 1) (x b))
  :enable (type-least-start
           type-starts
           integer-value-of-type-p
           integer-type-value-p
           integer-type-min
           integer-type-max
           integer-type-signedp
           char-code-value-p))

(defruledl type-start-above-properties
  (b* ((start (type-start-above b type bounds)))
    (implies (and (integer-value-of-type-p n type)
                  (integerp n)
                  (integerp b)
                  (not (integer-value-of-type-p b type))
                  (<= b n)
                  (integer-listp bounds))
             (and (member-equal start (type-starts type bounds))
                  (integer-value-of-type-p start type)
                  (< b start)
                  (<= start n))))
  :enable (type-start-above
           type-least-start
           type-starts
           integer-value-of-type-p
           integer-type-value-p
           integer-type-min
           integer-type-max
           integer-type-signedp
           char-code-value-p))

(defruledl bound-agrees-with-floor
  (b* ((points (type-split-points rows type))
       ((mv found floor) (integer-list-floor n points)))
    (implies (and found
                  (integerp n)
                  (integer-value-of-type-p n type)
                  (integerp b)
                  (member-equal b (rows-range-bounds rows)))
             (equal (<= b n) (<= b floor))))
  :use ((:instance integer-list-floor-properties
         (ints (type-split-points rows type))
         (x b))
        (:instance integer-list-floor-properties
         (ints (type-split-points rows type))
         (x (type-start-above b type (rows-range-bounds rows))))
        (:instance member-of-type-split-points (x b))
        (:instance member-of-type-split-points
         (x (type-start-above b type (rows-range-bounds rows))))
        (:instance type-start-above-properties
         (bounds (rows-range-bounds rows)))))

(defruledl bound-agrees-with-least-point
  (b* ((points (type-split-points rows type))
       ((mv found &) (integer-list-floor n points)))
    (implies (and (not found)
                  (integerp n)
                  (integer-value-of-type-p n type)
                  (integerp b)
                  (member-equal b (rows-range-bounds rows)))
             (and (not (<= b n))
                  (not (<= b (integer-list-min points (car points)))))))
  :use ((:instance integer-list-floor-properties
         (ints (type-split-points rows type))
         (x (type-least-start type (rows-range-bounds rows))))
        (:instance integer-list-min-properties
         (ints (type-split-points rows type))
         (min (car (type-split-points rows type)))
         (x (type-least-start type (rows-range-bounds rows))))
        (:instance member-of-type-split-points
         (x (type-least-start type (rows-range-bounds rows))))
        (:instance type-least-start-properties
         (bounds (rows-range-bounds rows)))))

(defruledl bound-agrees-with-representative
  (b* ((points (type-split-points rows type))
       (rep (integer-list-representative n points)))
    (implies (and (integerp n)
                  (integer-value-of-type-p n type)
                  (integerp b)
                  (member-equal b (rows-range-bounds rows)))
             (equal (< rep b) (< n b))))
  :use (bound-agrees-with-floor bound-agrees-with-least-point)
  :enable integer-list-representative
  :cases ((< n b)))

(defruledl bounds-agree-p-of-representative
  (implies (and (integerp n)
                (integer-value-of-type-p n type)
                (integer-listp bounds)
                (subsetp-equal bounds (rows-range-bounds rows)))
           (bounds-agree-p bounds
                           n
                           (integer-list-representative
                            n
                            (type-split-points rows type))))
  :induct (len bounds)
  :enable (bounds-agree-p bound-agrees-with-representative (:induction len)))

(defrulel bounds-agree-p-of-append
  (equal (bounds-agree-p (append bounds1 bounds2) n rep)
         (and (bounds-agree-p bounds1 n rep)
              (bounds-agree-p bounds2 n rep)))
  :induct (len bounds1)
  :enable (bounds-agree-p (:induction len)))

(defruledl rows-same-ranges-p-when-bounds-agree
  (implies (and (integerp n)
                (integerp rep)
                (bounds-agree-p (rows-range-bounds rows) n rep))
           (rows-same-ranges-p rows n rep))
  :induct (rows-same-ranges-p rows n rep)
  :enable (rows-same-ranges-p
           rows-range-bounds
           bounds-agree-p
           dpat-range-contains-p))

(defruledl rows-same-ranges-p-of-representative
  (implies (and (integerp n)
                (integer-value-of-type-p n type))
           (rows-same-ranges-p rows
                               n
                               (integer-list-representative
                                n
                                (type-split-points rows type))))
  :use ((:instance bounds-agree-p-of-representative
         (bounds (rows-range-bounds rows)))
        (:instance rows-same-ranges-p-when-bounds-agree
         (rep (integer-list-representative n
                                           (type-split-points rows type))))))

(defruledl member-of-representative
  (implies (and (integer-listp ints)
                (consp ints))
           (member-equal (integer-list-representative n ints) ints))
  :use ((:instance integer-list-floor-properties (x nil))
        (:instance integer-list-min-properties (min (car ints)) (x nil)))
  :enable integer-list-representative)

(defruledl representative-in-type-split-points
  (implies (and (integerp n)
                (integer-value-of-type-p n type))
           (b* ((points (type-split-points rows type))
                (rep (integer-list-representative n points)))
             (and (member-equal rep points)
                  (integer-value-of-type-p rep type))))
  :use ((:instance member-of-representative
         (ints (type-split-points rows type)))
        (:instance member-of-type-split-points
         (x (type-least-start type (rows-range-bounds rows))))
        (:instance member-of-type-split-points
         (x (integer-list-representative n (type-split-points rows type))))
        (:instance type-least-start-properties
         (bounds (rows-range-bounds rows))
         (b nil))))

(defruledl not-rows-head-matches-p-when-uncovered
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (or (equal (type-kind (column->type column)) :integer)
                    (equal (type-kind (column->type column)) :char))
                (equal (match-value-kind v) :integer)
                (rows-same-ranges-p rows
                                    (match-value-integer->value v)
                                    point)
                (not (rows-cover-point-p rows point)))
           (not (rows-head-matches-p rows v)))
  :induct (rows-head-matches-p rows v)
  :enable (rows-head-matches-p rows-same-ranges-p rows-cover-point-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Specializing a matrix by a split constructor of its first column,
; for any split constructor.

(defruledl rows-wf-p-of-rows-specialize
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (split-ctor-of-column-p ctor column rows sigs))
           (rows-wf-p (rows-specialize ctor rows)
                      (split-ctor-columns ctor (column->valid column) rest)
                      sigs))
  :use ((:instance rows-wf-p-of-rows-specialize-bool
         (b (split-ctor-bool->value ctor)))
        (:instance rows-wf-p-of-rows-specialize-point
         (n (split-ctor-point->value ctor)))
        (:instance rows-wf-p-of-rows-wild-tails)
        (:instance rows-wf-p-of-rows-specialize-ref)
        (:instance rows-wf-p-of-rows-specialize-tuple
         (types (split-ctor-tuple->types ctor))
         (valid (column->valid column)))
        (:instance rows-wf-p-of-rows-specialize-variant
         (name (split-ctor-variant->name ctor))
         (types (split-ctor-variant->types ctor))
         (valid (column->valid column)))
        (:instance rows-wf-p-of-rows-specialize-array
         (p (split-ctor-array->prefix ctor))
         (s (split-ctor-array->suffix ctor))
         (valid (column->valid column)))
        (:instance rows-array-view-fits
         (length (type-array->length (column->type column)))))
  :enable (rows-specialize
           split-ctor-columns
           split-ctor-of-column-p
           tuple-witness-types
           variant-types))

(local
 (defmacro rows-match-some-p-of-cons-when-covered-hyps ()
   '(and (rows-wf-p rows (cons column rest) sigs)
         (split-ctor-of-column-p ctor column rows sigs)
         (split-ctor-covers-p ctor v rows)
         (value-of-type-p v
                          (column->type column)
                          (column->valid column)
                          sigs))))

(local
 (defmacro rows-match-some-p-of-cons-when-covered-formula ()
   '(equal (rows-match-some-p rows (cons v vs))
           (rows-match-some-p (rows-specialize ctor rows)
                              (append (split-ctor-fields ctor v) vs)))))

(defruledl rows-match-some-p-of-cons-when-covered-and-scalar
  (implies (and (member-equal (split-ctor-kind ctor)
                              '(:bool :point :missing :ref))
                (rows-match-some-p-of-cons-when-covered-hyps))
           (rows-match-some-p-of-cons-when-covered-formula))
  :use ((:instance rows-match-some-p-of-cons-bool
         (columns (cons column rest)))
        (:instance rows-match-some-p-of-cons-integer
         (columns (cons column rest)))
        (:instance rows-specialize-point-when-same-ranges
         (n (match-value-integer->value v))
         (point (split-ctor-point->value ctor)))
        (:instance rows-match-some-p-of-cons-missing)
        (:instance rows-match-some-p-of-cons-reference
         (columns (cons column rest))))
  :enable (rows-specialize
           split-ctor-fields
           split-ctor-covers-p))

(defruledl rows-match-some-p-of-cons-when-covered-and-tuple
  (implies (and (equal (split-ctor-kind ctor) :tuple)
                (rows-match-some-p-of-cons-when-covered-hyps))
           (rows-match-some-p-of-cons-when-covered-formula))
  :use (:instance rows-match-some-p-of-cons-tuple
        (types (split-ctor-tuple->types ctor)))
  :enable (rows-specialize
           split-ctor-fields
           split-ctor-of-column-p
           split-ctor-covers-p
           tuple-witness-types))

(defruledl rows-match-some-p-of-cons-when-covered-and-variant
  (implies (and (equal (split-ctor-kind ctor) :variant)
                (rows-match-some-p-of-cons-when-covered-hyps))
           (rows-match-some-p-of-cons-when-covered-formula))
  :use (:instance rows-match-some-p-of-cons-variant
        (types (split-ctor-variant->types ctor)))
  :enable (rows-specialize
           split-ctor-fields
           split-ctor-of-column-p
           split-ctor-covers-p
           variant-types))

(defruledl rows-match-some-p-of-cons-when-covered-and-array
  (implies (and (equal (split-ctor-kind ctor) :array)
                (rows-match-some-p-of-cons-when-covered-hyps))
           (rows-match-some-p-of-cons-when-covered-formula))
  :use ((:instance rows-match-some-p-of-cons-array
         (p (split-ctor-array->prefix ctor))
         (s (split-ctor-array->suffix ctor)))
        (:instance rows-array-view-fits
         (length (type-array->length (column->type column)))))
  :enable (rows-specialize
           split-ctor-fields
           split-ctor-of-column-p
           split-ctor-covers-p))

(defruledl rows-match-some-p-of-cons-when-covered
  (implies (rows-match-some-p-of-cons-when-covered-hyps)
           (rows-match-some-p-of-cons-when-covered-formula))
  :use (rows-match-some-p-of-cons-when-covered-and-scalar
        rows-match-some-p-of-cons-when-covered-and-tuple
        rows-match-some-p-of-cons-when-covered-and-variant
        rows-match-some-p-of-cons-when-covered-and-array))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The values of the fields of the values of a split constructor
; are values of the columns of the specialized matrix,
; and from those values, the value of the constructor can be rebuilt.

(defrulel value-list-of-type-p-of-array-view-values
  (implies (value-list-of-type-p vs type valid sigs)
           (value-list-of-type-p (array-view-values vs prefix suffix)
                                 type
                                 valid
                                 sigs))
  :enable (array-view-values nfix))

(defruledl values-of-columns-p-of-split-ctor-fields
  (implies (and (split-ctor-of-column-p ctor column rows sigs)
                (split-ctor-covers-p ctor v rows)
                (value-of-type-p v
                                 (column->type column)
                                 (column->valid column)
                                 sigs)
                (values-of-columns-p vs rest sigs))
           (values-of-columns-p (append (split-ctor-fields ctor v) vs)
                                (split-ctor-columns ctor
                                                    (column->valid column)
                                                    rest)
                                sigs))
  :use (:instance rows-array-view-fits
        (length (type-array->length (column->type column))))
  :enable (split-ctor-fields
           split-ctor-columns
           split-ctor-of-column-p
           split-ctor-covers-p))

(define split-ctor-arity ((ctor split-ctorp))
  :returns (arity natp :rule-classes :type-prescription)
  :short "The number of fields of a split constructor."
  (split-ctor-case ctor
                   :tuple (len ctor.types)
                   :variant (len ctor.types)
                   :ref 1
                   :array (+ ctor.prefix ctor.suffix)
                   :otherwise 0))

(define split-ctor-head-value ((ctor split-ctorp)
                               (column columnp)
                               (vals match-value-listp)
                               (sigs signaturesp))
  :guard (<= (split-ctor-arity ctor) (len vals))
  :returns (v match-valuep)
  :short "The value of a split constructor of the first column of a matrix,
          from the values of its fields, which some values start with."
  :long
  (xdoc::topstring
   (xdoc::p
    "An array has the values of the elements of its view,
     with values of the type of its elements between them;
     the constructors that no pattern of the column has
     have the value of their witness."))
  (b* ((type (column->type column))
       (valid (column->valid column)))
    (split-ctor-case
     ctor
     :bool (match-value-bool ctor.value)
     :point (match-value-integer ctor.value)
     :tuple (match-value-tuple (take (len ctor.types) vals))
     :variant (match-value-variant ctor.name (take (len ctor.types) vals))
     :ref (match-value-reference (car vals))
     :array (match-value-tuple
             (append (take ctor.prefix vals)
                     (repeat (nfix (- (type-array-length type)
                                      (+ ctor.prefix ctor.suffix)))
                             (type-some-value ctor.element valid sigs))
                     (take ctor.suffix (nthcdr ctor.prefix vals))))
     :missing (witness-value ctor.witness type valid sigs)))
  :guard-hints (("Goal" :in-theory (enable split-ctor-arity nfix natp))))

(defruledl values-of-columns-p-of-append-columns
  (equal (values-of-columns-p vs (append columns1 columns2) sigs)
         (and (<= (len columns1) (len vs))
              (values-of-columns-p (take (len columns1) vs) columns1 sigs)
              (values-of-columns-p (nthcdr (len columns1) vs)
                                   columns2
                                   sigs)))
  :induct (cdr-cdr-induct columns1 vs)
  :expand ((values-of-columns-p vs columns1 sigs)))

(defrulel len-of-split-ctor-columns
  (equal (len (split-ctor-columns ctor valid rest))
         (+ (split-ctor-arity ctor) (len rest)))
  :enable (split-ctor-columns split-ctor-arity))

(defrulel rows-same-ranges-p-of-same
  (rows-same-ranges-p rows n n)
  :induct (len rows)
  :enable (rows-same-ranges-p (:induction len)))

(defrulel append-of-take-and-take-of-nthcdr-and-nthcdr
  (implies (and (natp p)
                (natp s)
                (<= (+ p s) (len x))
                (true-listp x))
           (equal (append (take p x)
                          (take s (nthcdr p x))
                          (nthcdr (+ p s) x))
                  x))
  :use (:instance acl2::append-of-take-and-nthcdr-2
        (n s)
        (l (nthcdr p x))))

(local
 (defmacro split-ctor-head-value-correct-formula ()
   '(b* ((v (split-ctor-head-value ctor column vals sigs))
         (arity (split-ctor-arity ctor)))
      (and (value-of-type-p v
                            (column->type column)
                            (column->valid column)
                            sigs)
           (split-ctor-covers-p ctor v rows)
           (equal (append (split-ctor-fields ctor v)
                          (nthcdr arity vals))
                  vals)
           (values-of-columns-p (nthcdr arity vals) rest sigs)))))

(local
 (defmacro split-ctor-head-value-correct-hyps ()
   '(and (split-ctor-of-column-p ctor column rows sigs)
         (match-value-listp vals)
         (values-of-columns-p vals
                              (split-ctor-columns ctor
                                                  (column->valid column)
                                                  rest)
                              sigs))))

(defruledl split-ctor-head-value-correct-when-scalar
  (implies (and (member-equal (split-ctor-kind ctor) '(:bool :point :missing))
                (split-ctor-head-value-correct-hyps))
           (split-ctor-head-value-correct-formula))
  :enable (split-ctor-head-value
           split-ctor-arity
           split-ctor-fields
           split-ctor-columns
           split-ctor-of-column-p
           split-ctor-covers-p
           integer-value-of-type-p))

(defruledl split-ctor-head-value-correct-when-tuple
  (implies (and (equal (split-ctor-kind ctor) :tuple)
                (split-ctor-head-value-correct-hyps))
           (split-ctor-head-value-correct-formula))
  :use (:instance values-of-columns-p-of-append-columns
        (vs vals)
        (columns1 (fields-columns (split-ctor-tuple->types ctor)
                                  (column->valid column)))
        (columns2 rest))
  :enable (split-ctor-head-value
           split-ctor-arity
           split-ctor-fields
           split-ctor-columns
           split-ctor-of-column-p
           split-ctor-covers-p))

(defruledl split-ctor-head-value-correct-when-variant
  (implies (and (equal (split-ctor-kind ctor) :variant)
                (split-ctor-head-value-correct-hyps))
           (split-ctor-head-value-correct-formula))
  :use (:instance values-of-columns-p-of-append-columns
        (vs vals)
        (columns1 (fields-columns (split-ctor-variant->types ctor)
                                  (column->valid column)))
        (columns2 rest))
  :enable (split-ctor-head-value
           split-ctor-arity
           split-ctor-fields
           split-ctor-columns
           split-ctor-of-column-p
           split-ctor-covers-p))

(defruledl split-ctor-head-value-correct-when-ref
  (implies (and (equal (split-ctor-kind ctor) :ref)
                (split-ctor-head-value-correct-hyps))
           (split-ctor-head-value-correct-formula))
  :enable (split-ctor-head-value
           split-ctor-arity
           split-ctor-fields
           split-ctor-columns
           split-ctor-of-column-p
           split-ctor-covers-p))

(defruledl split-ctor-head-value-correct-when-array
  (implies (and (equal (split-ctor-kind ctor) :array)
                (split-ctor-head-value-correct-hyps))
           (split-ctor-head-value-correct-formula))
  :use ((:instance values-of-columns-p-of-append-columns
         (vs vals)
         (columns1 (column-repeat (+ (split-ctor-array->prefix ctor)
                                     (split-ctor-array->suffix ctor))
                                  (split-ctor-array->element ctor)
                                  (column->valid column)))
         (columns2 rest))
        (:instance rows-array-view-fits
         (length (type-array->length (column->type column))))
        (:instance type-has-value-p-suff
         (v (car vals))
         (type (split-ctor-array->element ctor))
         (valid (column->valid column)))
        (:instance value-list-of-type-p-of-take
         (vs (take (+ (split-ctor-array->prefix ctor)
                      (split-ctor-array->suffix ctor))
                   vals))
         (n (split-ctor-array->prefix ctor))
         (type (split-ctor-array->element ctor))
         (valid (column->valid column)))
        (:instance value-list-of-type-p-of-nthcdr
         (vs (take (+ (split-ctor-array->prefix ctor)
                      (split-ctor-array->suffix ctor))
                   vals))
         (n (split-ctor-array->prefix ctor))
         (type (split-ctor-array->element ctor))
         (valid (column->valid column)))
        (:instance value-list-of-type-p-when-consp
         (vs (take (+ (split-ctor-array->prefix ctor)
                      (split-ctor-array->suffix ctor))
                   vals))
         (type (split-ctor-array->element ctor))
         (valid (column->valid column))))
  :enable (split-ctor-head-value
           split-ctor-arity
           split-ctor-fields
           split-ctor-columns
           split-ctor-of-column-p
           split-ctor-covers-p
           array-view-values
           type-array-length
           nfix)
  :disable value-list-of-type-p-when-consp)

(defruledl split-ctor-head-value-correct
  (implies (split-ctor-head-value-correct-hyps)
           (split-ctor-head-value-correct-formula))
  :use (split-ctor-head-value-correct-when-scalar
        split-ctor-head-value-correct-when-tuple
        split-ctor-head-value-correct-when-variant
        split-ctor-head-value-correct-when-ref
        split-ctor-head-value-correct-when-array))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of split constructors.

(defrulel rows-specialize-of-split-ctor-fix
  (equal (rows-specialize (split-ctor-fix ctor) rows)
         (rows-specialize ctor rows))
  :enable rows-specialize)

(defrulel split-ctor-columns-of-split-ctor-fix
  (equal (split-ctor-columns (split-ctor-fix ctor) valid rest)
         (split-ctor-columns ctor valid rest))
  :enable split-ctor-columns)

(define split-ctor-list-of-column-p ((ctors split-ctor-listp)
                                     (column columnp)
                                     (rows dpat-list-listp)
                                     (sigs signaturesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if some split constructors are ones of the type
          of the first column of a matrix."
  (or (endp ctors)
      (and (split-ctor-of-column-p (car ctors) column rows sigs)
           (split-ctor-list-of-column-p (cdr ctors) column rows sigs))))

(define split-ctor-list-covers-p ((ctors split-ctor-listp)
                                  (v match-valuep)
                                  (rows dpat-list-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if a value is one of those that one of some split constructors
          stands for, which a pattern in the first column of a matrix has."
  (and (consp ctors)
       (or (and (rows-have-split-ctor-p (car ctors) rows)
                (split-ctor-covers-p (car ctors) v rows))
           (split-ctor-list-covers-p (cdr ctors) v rows))))

(define split-ctor-list-cover ((ctors split-ctor-listp)
                               (v match-valuep)
                               (rows dpat-list-listp))
  :returns (ctor split-ctorp)
  :hooks nil
  :short "The first of some split constructors
          that stands for a value
          and that a pattern in the first column of a matrix has."
  (cond ((endp ctors) (split-ctor-missing (pattern-witness-any)))
        ((and (rows-have-split-ctor-p (car ctors) rows)
              (split-ctor-covers-p (car ctors) v rows))
         (split-ctor-fix (car ctors)))
        (t (split-ctor-list-cover (cdr ctors) v rows))))

(define split-ctors-exhaustive-p ((ctors split-ctor-listp)
                                  (rows dpat-list-listp)
                                  (valid booleanp)
                                  (rest column-listp)
                                  (sigs signaturesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the matrices specialized by some split constructors
          that the first column of a matrix has are exhaustive."
  (or (endp ctors)
      (and (or (not (rows-have-split-ctor-p (car ctors) rows))
               (matrix-exhaustive-p (rows-specialize (car ctors) rows)
                                    (split-ctor-columns (car ctors)
                                                        valid
                                                        rest)
                                    sigs))
           (split-ctors-exhaustive-p (cdr ctors) rows valid rest sigs))))

(define split-ctors-wf-p ((ctors split-ctor-listp)
                          (rows dpat-list-listp)
                          (valid booleanp)
                          (rest column-listp)
                          (sigs signaturesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the matrices specialized by some split constructors
          that the first column of a matrix has
          have rows with the shapes of the types of their columns."
  (or (endp ctors)
      (and (or (not (rows-have-split-ctor-p (car ctors) rows))
               (rows-wf-p (rows-specialize (car ctors) rows)
                          (split-ctor-columns (car ctors) valid rest)
                          sigs))
           (split-ctors-wf-p (cdr ctors) rows valid rest sigs))))

(defruledl split-ctors-wf-p-when-of-column
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (split-ctor-list-of-column-p ctors column rows sigs))
           (split-ctors-wf-p ctors rows (column->valid column) rest sigs))
  :induct (len ctors)
  :enable (split-ctors-wf-p
           split-ctor-list-of-column-p
           rows-wf-p-of-rows-specialize
           (:induction len)))

(defruledl split-ctor-of-column-p-of-split-ctor-list-cover
  (implies (and (split-ctor-list-of-column-p ctors column rows sigs)
                (split-ctor-list-covers-p ctors v rows))
           (b* ((ctor (split-ctor-list-cover ctors v rows)))
             (and (split-ctor-of-column-p ctor column rows sigs)
                  (rows-have-split-ctor-p ctor rows)
                  (split-ctor-covers-p ctor v rows))))
  :induct (len ctors)
  :enable (split-ctor-list-of-column-p
           split-ctor-list-covers-p
           split-ctor-list-cover
           (:induction len)))

(defruledl matrix-exhaustive-p-of-split-ctor-list-cover
  (implies (and (split-ctors-exhaustive-p ctors rows valid rest sigs)
                (split-ctor-list-covers-p ctors v rows))
           (b* ((ctor (split-ctor-list-cover ctors v rows)))
             (matrix-exhaustive-p (rows-specialize ctor rows)
                                  (split-ctor-columns ctor valid rest)
                                  sigs)))
  :induct (len ctors)
  :enable (split-ctors-exhaustive-p
           split-ctor-list-covers-p
           split-ctor-list-cover
           (:induction len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The split constructors of a column are ones of its type,
; and they stand for all the values of the column.

(defrulel split-ctor-list-of-column-p-of-cons
  (equal (split-ctor-list-of-column-p (cons ctor ctors) column rows sigs)
         (and (split-ctor-of-column-p ctor column rows sigs)
              (split-ctor-list-of-column-p ctors column rows sigs)))
  :enable split-ctor-list-of-column-p)

(defrulel split-ctor-list-of-column-p-when-not-consp
  (implies (not (consp ctors))
           (split-ctor-list-of-column-p ctors column rows sigs))
  :enable split-ctor-list-of-column-p)

(defrulel split-ctor-list-of-column-p-of-append
  (equal (split-ctor-list-of-column-p (append ctors1 ctors2)
                                      column
                                      rows
                                      sigs)
         (and (split-ctor-list-of-column-p ctors1 column rows sigs)
              (split-ctor-list-of-column-p ctors2 column rows sigs)))
  :induct (len ctors1)
  :enable (split-ctor-list-of-column-p (:induction len)))

(defruledl split-ctor-list-covers-p-when-member
  (implies (and (member-equal ctor ctors)
                (rows-have-split-ctor-p ctor rows)
                (split-ctor-covers-p ctor v rows))
           (split-ctor-list-covers-p ctors v rows))
  :induct (len ctors)
  :enable (split-ctor-list-covers-p (:induction len)))

(define rows-heads-wild-p ((rows dpat-list-listp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if the patterns in the first column of a matrix
          are all wildcards."
  (or (endp rows)
      (and (b* ((row (dpat-list-fix (car rows))))
             (or (not (consp row))
                 (dpat-case (car row) :wild)))
           (rows-heads-wild-p (cdr rows)))))

(defruledl not-rows-head-matches-p-when-heads-wild
  (implies (rows-heads-wild-p rows)
           (not (rows-head-matches-p rows v)))
  :induct (len rows)
  :enable (rows-heads-wild-p rows-head-matches-p (:induction len)))

(defruledl rows-heads-wild-p-when-no-tuple
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (or (equal (type-kind (column->type column)) :tuple)
                    (equal (type-kind (column->type column)) :struct))
                (not (rows-have-tuple-p rows)))
           (rows-heads-wild-p rows))
  :induct (len rows)
  :enable (rows-heads-wild-p rows-have-tuple-p (:induction len)))

(defruledl rows-heads-wild-p-when-no-array
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :array)
                (not (rows-have-array-p rows)))
           (rows-heads-wild-p rows))
  :induct (len rows)
  :enable (rows-heads-wild-p rows-have-array-p (:induction len)))

(defruledl rows-heads-wild-p-when-no-ref
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :reference)
                (not (rows-have-ref-p rows)))
           (rows-heads-wild-p rows))
  :induct (len rows)
  :enable (rows-heads-wild-p rows-have-ref-p (:induction len)))

(defrulel variant-field-types-when-no-variants
  (implies (not (consp (enum-variants enum sigs)))
           (not (mv-nth 0 (variant-field-types enum variant sigs))))
  :enable (variant-field-types enum-variants enum-variant-list-fields))

(defruledl rows-heads-wild-p-when-no-variants
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :enum)
                (not (consp (enum-variants (type-enum->name
                                            (column->type column))
                                           sigs))))
           (rows-heads-wild-p rows))
  :induct (len rows)
  :enable (rows-heads-wild-p (:induction len)))

(defruledl rows-heads-wild-p-when-never
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :never))
           (rows-heads-wild-p rows))
  :induct (len rows)
  :enable (rows-heads-wild-p (:induction len)))

(defruledl not-rows-head-matches-p-of-bool
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :bool)
                (equal (match-value-kind v) :bool)
                (not (rows-have-bool-p rows (match-value-bool->value v))))
           (not (rows-head-matches-p rows v)))
  :induct (len rows)
  :enable (rows-head-matches-p rows-have-bool-p (:induction len)))

(defruledl not-rows-head-matches-p-of-variant
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :enum)
                (equal (match-value-kind v) :variant)
                (not (rows-have-variant-p rows
                                          (match-value-variant->name v))))
           (not (rows-head-matches-p rows v)))
  :induct (len rows)
  :enable (rows-head-matches-p rows-have-variant-p (:induction len)))

(defrulel witness-value-when-any
  (implies (equal (pattern-witness-kind w) :any)
           (equal (witness-value w type valid sigs)
                  (type-some-value type valid sigs)))
  :expand ((witness-value w type valid sigs)))

(defrulel witness-list-values-same-when-not-consp
  (implies (not (consp ws))
           (equal (witness-list-values-same ws type valid sigs)
                  nil))
  :expand ((witness-list-values-same ws type valid sigs)))

(local
 (defun dec-cdr-cdr-induct (n x)
   (if (endp x)
       n
     (dec-cdr-cdr-induct (1- n) (cdr x)))))

(defrulel witness-list-values-of-anys
  (equal (witness-list-values (pattern-witness-list-anys n) types valid sigs)
         (type-list-some-values types valid sigs))
  :induct (dec-cdr-cdr-induct n types)
  :enable (pattern-witness-list-anys type-list-some-values)
  :expand ((:free (ws) (witness-list-values ws types valid sigs))))

(defruledl type-has-value-p-when-struct
  (implies (equal (type-kind type) :struct)
           (equal (type-has-value-p type valid sigs)
                  (b* (((mv found types)
                        (struct-field-types (type-struct->name type) sigs)))
                    (and found
                         (type-list-has-values-p types valid sigs)))))
  :use ((:instance type-has-value-p-suff
         (v (match-value-tuple
             (type-list-some-values
              (mv-nth 1 (struct-field-types (type-struct->name type) sigs))
              valid
              sigs))))
        (:instance type-list-has-values-p-when-value-list-of-types-p
         (vs (match-value-tuple->elements
              (type-has-value-p-witness type valid sigs)))
         (types (mv-nth 1 (struct-field-types (type-struct->name type)
                                              sigs)))))
  :enable (type-has-value-p value-list-of-types-p-of-type-list-some-values))

(defrulel enum-variant-list-fields-found-iff-member
  (iff (mv-nth 0 (enum-variant-list-fields name variants))
       (member-equal (acl2::str-fix name)
                     (enum-variant-list-names variants)))
  :induct (len variants)
  :enable (enum-variant-list-fields
           enum-variant-list-names
           (:induction len)))

(defruledl variant-field-types-found-iff-member
  (iff (mv-nth 0 (variant-field-types enum variant sigs))
       (member-equal (acl2::str-fix variant)
                     (enum-variant-list-names (enum-variants enum sigs))))
  :enable (variant-field-types enum-variants enum-variant-list-names))

(defruledl type-without-constructors-p-when-enum
  (implies (equal (type-kind type) :enum)
           (equal (type-without-constructors-p type sigs)
                  (and (omap::assoc (type-enum->name type)
                                    (signatures->enums sigs))
                       (not (consp (enum-variants (type-enum->name type)
                                                  sigs))))))
  :enable (type-without-constructors-p enum-variants))

;;;;;;;;;;;;;;;;;;;;

; The split constructors of a column are ones of its type.

(defruledl rows-have-bool-p-by-cases
  (implies (and (booleanp b)
                (syntaxp (not (quotep b))))
           (equal (rows-have-bool-p rows b)
                  (if b
                      (rows-have-bool-p rows t)
                    (rows-have-bool-p rows nil)))))

(defruledl split-ctor-list-of-column-p-of-bool-split
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :bool))
           (split-ctor-list-of-column-p (bool-split rows) column rows sigs))
  :use ((:instance not-rows-head-matches-p-of-bool
         (v (match-value-bool t)))
        (:instance not-rows-head-matches-p-of-bool
         (v (match-value-bool nil)))
        (:instance not-rows-head-matches-p-of-bool
         (v (type-some-value (column->type column)
                             (column->valid column)
                             sigs)))
        (:instance type-has-value-p-when-scalar
         (type (column->type column))
         (valid (column->valid column)))
        (:instance value-of-type-p-of-type-some-value
         (type (column->type column))
         (valid (column->valid column))))
  :enable (bool-split split-ctor-of-column-p rows-have-bool-p-by-cases)
  :disable value-of-type-p-of-type-some-value
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl subsetp-of-rows-points-covered
  (b* (((mv covered uncovered) (rows-points-covered points rows)))
    (implies (integer-listp points)
             (and (subsetp-equal covered points)
                  (subsetp-equal uncovered points))))
  :induct (len points)
  :enable (rows-points-covered (:induction len)))

(defruledl member-of-rows-points-covered
  (b* (((mv covered uncovered) (rows-points-covered points rows)))
    (implies (and (integer-listp points)
                  (member-equal x points))
             (and (implies (rows-cover-point-p rows x)
                           (member-equal x covered))
                  (implies (not (rows-cover-point-p rows x))
                           (member-equal x uncovered)))))
  :induct (len points)
  :enable (rows-points-covered (:induction len)))

(defruledl not-rows-cover-point-p-when-uncovered
  (b* (((mv & uncovered) (rows-points-covered points rows)))
    (implies (and (integer-listp points)
                  (member-equal x uncovered))
             (not (rows-cover-point-p rows x))))
  :induct (len points)
  :enable (rows-points-covered (:induction len)))

(defruledl split-ctor-list-of-column-p-of-integer-list-point-ctors
  (implies (and (subsetp-equal points
                               (type-split-points rows (column->type column)))
                (integer-listp points))
           (split-ctor-list-of-column-p (integer-list-point-ctors points)
                                        column
                                        rows
                                        sigs))
  :induct (len points)
  :enable (integer-list-point-ctors
           split-ctor-of-column-p
           member-of-type-split-points
           (:induction len)))

(defruledl split-ctor-list-of-column-p-of-integer-split
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (or (equal (type-kind (column->type column)) :integer)
                    (equal (type-kind (column->type column)) :char)))
           (split-ctor-list-of-column-p (integer-split rows
                                                       (column->type column))
                                        column
                                        rows
                                        sigs))
  :use ((:instance split-ctor-list-of-column-p-of-integer-list-point-ctors
         (points (mv-nth 0 (rows-points-covered
                            (type-split-points rows (column->type column))
                            rows))))
        (:instance subsetp-of-rows-points-covered
         (points (type-split-points rows (column->type column))))
        (:instance member-of-type-split-points
         (type (column->type column))
         (x (car (mv-nth 1 (rows-points-covered
                            (type-split-points rows (column->type column))
                            rows)))))
        (:instance not-rows-cover-point-p-when-uncovered
         (points (type-split-points rows (column->type column)))
         (x (car (mv-nth 1 (rows-points-covered
                            (type-split-points rows (column->type column))
                            rows)))))
        (:instance not-rows-head-matches-p-when-uncovered
         (v (match-value-integer
             (car (mv-nth 1 (rows-points-covered
                             (type-split-points rows (column->type column))
                             rows)))))
         (point (car (mv-nth 1 (rows-points-covered
                                (type-split-points rows (column->type column))
                                rows)))))
        (:instance type-has-value-p-when-scalar
         (type (column->type column))
         (valid (column->valid column)))
        (:instance value-of-type-p-of-type-some-value
         (type (column->type column))
         (valid (column->valid column)))
        (:instance representative-in-type-split-points
         (type (column->type column))
         (n (match-value-integer->value
             (type-some-value (column->type column)
                              (column->valid column)
                              sigs))))
        (:instance rows-same-ranges-p-of-representative
         (type (column->type column))
         (n (match-value-integer->value
             (type-some-value (column->type column)
                              (column->valid column)
                              sigs))))
        (:instance member-of-rows-points-covered
         (points (type-split-points rows (column->type column)))
         (x (integer-list-representative
             (match-value-integer->value
              (type-some-value (column->type column)
                               (column->valid column)
                               sigs))
             (type-split-points rows (column->type column)))))
        (:instance not-rows-head-matches-p-when-uncovered
         (v (type-some-value (column->type column)
                             (column->valid column)
                             sigs))
         (point (integer-list-representative
                 (match-value-integer->value
                  (type-some-value (column->type column)
                                   (column->valid column)
                                   sigs))
                 (type-split-points rows (column->type column))))))
  :enable (integer-split split-ctor-of-column-p integer-value-of-type-p)
  :disable value-of-type-p-of-type-some-value
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl split-ctor-list-of-column-p-of-column-split-when-tuple
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs)
                (equal (type-kind (column->type column)) :tuple))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use ((:instance rows-heads-wild-p-when-no-tuple)
        (:instance not-rows-head-matches-p-when-heads-wild
         (v (match-value-tuple
             (type-list-some-values (type-tuple->elements
                                     (column->type column))
                                    (column->valid column)
                                    sigs))))
        (:instance type-has-value-p-when-tuple
         (type (column->type column))
         (valid (column->valid column)))
        (:instance value-list-of-types-p-of-type-list-some-values
         (types (type-tuple->elements (column->type column)))
         (valid (column->valid column))))
  :enable (column-split split-ctor-of-column-p tuple-witness-types)
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl struct-found-when-rows-have-tuple-p
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :struct)
                (rows-have-tuple-p rows))
           (mv-nth 0 (struct-field-types (type-struct->name
                                          (column->type column))
                                         sigs)))
  :induct (len rows)
  :enable (rows-have-tuple-p (:induction len)))

(defruledl split-ctor-list-of-column-p-of-column-split-when-struct
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs)
                (equal (type-kind (column->type column)) :struct))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use ((:instance rows-heads-wild-p-when-no-tuple)
        (:instance struct-found-when-rows-have-tuple-p)
        (:instance not-rows-head-matches-p-when-heads-wild
         (v (match-value-tuple
             (type-list-some-values
              (mv-nth 1 (struct-field-types (type-struct->name
                                             (column->type column))
                                            sigs))
              (column->valid column)
              sigs))))
        (:instance type-has-value-p-when-struct
         (type (column->type column))
         (valid (column->valid column)))
        (:instance value-list-of-types-p-of-type-list-some-values
         (types (mv-nth 1 (struct-field-types (type-struct->name
                                               (column->type column))
                                              sigs)))
         (valid (column->valid column))))
  :enable (column-split split-ctor-of-column-p tuple-witness-types)
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl split-ctor-list-of-column-p-of-column-split-when-array
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs)
                (equal (type-kind (column->type column)) :array))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use ((:instance rows-heads-wild-p-when-no-array)
        (:instance not-rows-head-matches-p-when-heads-wild
         (v (match-value-tuple
             (repeat (type-array->length (column->type column))
                     (type-some-value (type-array->type
                                       (column->type column))
                                      (column->valid column)
                                      sigs)))))
        (:instance type-has-value-p-when-array
         (type (column->type column))
         (valid (column->valid column)))
        (:instance value-of-type-p-of-type-some-value
         (type (type-array->type (column->type column)))
         (valid (column->valid column))))
  :enable (column-split
           split-ctor-of-column-p
           type-array-element
           type-array-length)
  :disable value-of-type-p-of-type-some-value
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl split-ctor-list-of-column-p-of-column-split-when-reference
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs)
                (equal (type-kind (column->type column)) :reference))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use ((:instance rows-heads-wild-p-when-no-ref)
        (:instance not-rows-head-matches-p-when-heads-wild
         (v (match-value-reference
             (type-some-value (type-reference->type (column->type column))
                              nil
                              sigs))))
        (:instance type-has-value-p-when-reference
         (type (column->type column))
         (valid (column->valid column)))
        (:instance value-of-type-p-of-type-some-value
         (type (type-reference->type (column->type column)))
         (valid nil)))
  :enable (column-split split-ctor-of-column-p type-referent)
  :disable value-of-type-p-of-type-some-value
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl split-ctor-list-of-column-p-of-variant-names-present-ctors
  (implies (and (equal (type-kind (column->type column)) :enum)
                (equal enum (type-enum->name (column->type column)))
                (subsetp-equal names
                               (enum-variant-list-names
                                (enum-variants enum sigs)))
                (string-listp names))
           (split-ctor-list-of-column-p (variant-names-present-ctors names
                                                                     enum
                                                                     rows
                                                                     sigs)
                                        column
                                        rows
                                        sigs))
  :induct (len names)
  :enable (variant-names-present-ctors
           split-ctor-of-column-p
           variant-types
           variant-field-types-found-iff-member
           (:induction len)))

(defruledl variant-names-first-missing-properties
  (b* (((mv found name)
        (variant-names-first-missing names enum rows valid inh sigs)))
    (implies (and found
                  (string-listp names))
             (and (member-equal name names)
                  (not (rows-have-variant-p rows name))
                  (type-list-inhabited-p (variant-types enum name sigs)
                                         valid
                                         inh))))
  :induct (len names)
  :enable (variant-names-first-missing (:induction len)))

(local
 (defmacro column-enum ()
   '(type-enum->name (column->type column))))

(local
 (defmacro column-variant-names ()
   '(enum-variant-list-names (enum-variants (column-enum) sigs))))

(local
 (defmacro first-missing-name ()
   '(mv-nth 1 (variant-names-first-missing (column-variant-names)
                                           (column-enum)
                                           rows
                                           (column->valid column)
                                           inh
                                           sigs))))

(local
 (defmacro first-missing-types ()
   '(variant-types (column-enum) (first-missing-name) sigs)))

(defruledl split-ctor-list-of-column-p-of-column-split-when-enum
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs)
                (equal (type-kind (column->type column)) :enum))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use ((:instance split-ctor-list-of-column-p-of-variant-names-present-ctors
         (enum (column-enum))
         (names (column-variant-names)))
        (:instance variant-names-first-missing-properties
         (enum (column-enum))
         (names (column-variant-names))
         (valid (column->valid column)))
        (:instance variant-field-types-found-iff-member
         (enum (column-enum))
         (variant (first-missing-name)))
        (:instance not-rows-head-matches-p-of-variant
         (v (match-value-variant
             (first-missing-name)
             (type-list-some-values (first-missing-types)
                                    (column->valid column)
                                    sigs))))
        (:instance value-list-of-types-p-of-type-list-some-values
         (types (first-missing-types))
         (valid (column->valid column)))
        (:instance rows-heads-wild-p-when-no-variants)
        (:instance not-rows-head-matches-p-when-heads-wild
         (v (match-value-invalid)))
        (:instance type-without-constructors-p-when-enum
         (type (column->type column))))
  :enable (column-split
           enum-split
           split-ctor-of-column-p
           type-enum-name
           variant-types)
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl split-ctor-list-of-column-p-of-column-split-when-never
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (equal (type-kind (column->type column)) :never))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use ((:instance rows-heads-wild-p-when-never)
        (:instance not-rows-head-matches-p-when-heads-wild
         (v (match-value-invalid))))
  :enable (column-split split-ctor-of-column-p)
  :expand ((:free (w type valid) (witness-value w type valid sigs))))

(defruledl split-ctor-list-of-column-p-of-column-split
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs))
           (split-ctor-list-of-column-p (column-split rows column inh sigs)
                                        column
                                        rows
                                        sigs))
  :use (split-ctor-list-of-column-p-of-bool-split
        split-ctor-list-of-column-p-of-integer-split
        split-ctor-list-of-column-p-of-column-split-when-tuple
        split-ctor-list-of-column-p-of-column-split-when-struct
        split-ctor-list-of-column-p-of-column-split-when-array
        split-ctor-list-of-column-p-of-column-split-when-reference
        split-ctor-list-of-column-p-of-column-split-when-enum
        split-ctor-list-of-column-p-of-column-split-when-never)
  :enable column-split)

;;;;;;;;;;;;;;;;;;;;

; The split constructors of a column stand for all its values.

(defrulel split-ctor-list-covers-p-of-cons
  (equal (split-ctor-list-covers-p (cons ctor ctors) v rows)
         (or (and (rows-have-split-ctor-p ctor rows)
                  (split-ctor-covers-p ctor v rows))
             (split-ctor-list-covers-p ctors v rows)))
  :enable split-ctor-list-covers-p)

(defrulel split-ctor-list-covers-p-when-not-consp
  (implies (not (consp ctors))
           (not (split-ctor-list-covers-p ctors v rows)))
  :enable split-ctor-list-covers-p)

(defrulel split-ctor-list-covers-p-of-append
  (equal (split-ctor-list-covers-p (append ctors1 ctors2) v rows)
         (or (split-ctor-list-covers-p ctors1 v rows)
             (split-ctor-list-covers-p ctors2 v rows)))
  :induct (len ctors1)
  :enable (split-ctor-list-covers-p (:induction len)))

(local
 (defmacro split-ctor-list-covers-p-of-column-split-hyps ()
   '(and (rows-wf-p rows (cons column rest) sigs)
         (inhabited-adts-correct-p inh sigs)
         (match-valuep v)
         (value-of-type-p v
                          (column->type column)
                          (column->valid column)
                          sigs))))

(defruledl split-ctor-list-covers-p-of-column-split-when-bool
  (implies (and (equal (type-kind (column->type column)) :bool)
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use not-rows-head-matches-p-of-bool
  :enable (column-split
           bool-split
           split-ctor-covers-p
           rows-have-split-ctor-p
           rows-have-bool-p-by-cases))

(defruledl member-of-integer-list-point-ctors
  (implies (and (member-equal point points)
                (integer-listp points))
           (member-equal (split-ctor-point point)
                         (integer-list-point-ctors points)))
  :induct (len points)
  :enable (integer-list-point-ctors (:induction len)))

(local
 (defmacro value-representative ()
   '(integer-list-representative (match-value-integer->value v)
                                 (type-split-points rows
                                                    (column->type column)))))

(defruledl split-ctor-list-covers-p-of-column-split-when-integer
  (implies (and (or (equal (type-kind (column->type column)) :integer)
                    (equal (type-kind (column->type column)) :char))
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use ((:instance representative-in-type-split-points
         (type (column->type column))
         (n (match-value-integer->value v)))
        (:instance rows-same-ranges-p-of-representative
         (type (column->type column))
         (n (match-value-integer->value v)))
        (:instance member-of-rows-points-covered
         (points (type-split-points rows (column->type column)))
         (x (value-representative)))
        (:instance member-of-integer-list-point-ctors
         (point (value-representative))
         (points (mv-nth 0 (rows-points-covered
                            (type-split-points rows (column->type column))
                            rows))))
        (:instance split-ctor-list-covers-p-when-member
         (ctor (split-ctor-point (value-representative)))
         (ctors (integer-list-point-ctors
                 (mv-nth 0 (rows-points-covered
                            (type-split-points rows (column->type column))
                            rows)))))
        (:instance not-rows-head-matches-p-when-uncovered
         (point (value-representative))))
  :enable (column-split
           integer-split
           split-ctor-covers-p
           rows-have-split-ctor-p
           integer-value-of-type-p))

(defruledl split-ctor-list-covers-p-of-column-split-when-tuple
  (implies (and (or (equal (type-kind (column->type column)) :tuple)
                    (equal (type-kind (column->type column)) :struct))
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use ((:instance rows-heads-wild-p-when-no-tuple)
        (:instance not-rows-head-matches-p-when-heads-wild)
        (:instance type-has-value-p-suff
         (type (column->type column))
         (valid (column->valid column))))
  :enable (column-split split-ctor-covers-p rows-have-split-ctor-p))

(defruledl split-ctor-list-covers-p-of-column-split-when-array
  (implies (and (equal (type-kind (column->type column)) :array)
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use ((:instance rows-heads-wild-p-when-no-array)
        (:instance not-rows-head-matches-p-when-heads-wild)
        (:instance type-has-value-p-suff
         (type (column->type column))
         (valid (column->valid column))))
  :enable (column-split split-ctor-covers-p rows-have-split-ctor-p))

(defruledl split-ctor-list-covers-p-of-column-split-when-reference
  (implies (and (equal (type-kind (column->type column)) :reference)
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use ((:instance rows-heads-wild-p-when-no-ref)
        (:instance not-rows-head-matches-p-when-heads-wild)
        (:instance type-has-value-p-suff
         (type (column->type column))
         (valid (column->valid column))))
  :enable (column-split split-ctor-covers-p rows-have-split-ctor-p))

(defruledl member-of-variant-names-present-ctors
  (implies (and (member-equal name names)
                (string-listp names)
                (rows-have-variant-p rows name))
           (member-equal (split-ctor-variant name
                                             (variant-types enum name sigs))
                         (variant-names-present-ctors names enum rows sigs)))
  :induct (len names)
  :enable (variant-names-present-ctors (:induction len)))

(defruledl variant-names-first-missing-found
  (implies (and (member-equal name names)
                (string-listp names)
                (not (rows-have-variant-p rows name))
                (type-list-inhabited-p (variant-types enum name sigs)
                                       valid
                                       inh))
           (mv-nth 0 (variant-names-first-missing names
                                                  enum
                                                  rows
                                                  valid
                                                  inh
                                                  sigs)))
  :induct (len names)
  :enable (variant-names-first-missing (:induction len)))

(defruledl split-ctor-list-covers-p-of-column-split-when-enum
  (implies (and (equal (type-kind (column->type column)) :enum)
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use ((:instance variant-field-types-found-iff-member
         (enum (column-enum))
         (variant (match-value-variant->name v)))
        (:instance member-of-variant-names-present-ctors
         (name (match-value-variant->name v))
         (names (column-variant-names))
         (enum (column-enum)))
        (:instance split-ctor-list-covers-p-when-member
         (ctor (split-ctor-variant (match-value-variant->name v)
                                   (variant-types (column-enum)
                                                  (match-value-variant->name v)
                                                  sigs)))
         (ctors (variant-names-present-ctors (column-variant-names)
                                             (column-enum)
                                             rows
                                             sigs)))
        (:instance variant-names-first-missing-found
         (name (match-value-variant->name v))
         (names (column-variant-names))
         (enum (column-enum))
         (valid (column->valid column)))
        (:instance type-list-has-values-p-when-value-list-of-types-p
         (vs (match-value-variant->fields v))
         (types (variant-types (column-enum)
                               (match-value-variant->name v)
                               sigs))
         (valid (column->valid column)))
        (:instance not-rows-head-matches-p-of-variant)
        (:instance rows-heads-wild-p-when-no-variants)
        (:instance not-rows-head-matches-p-when-heads-wild)
        (:instance type-without-constructors-p-when-enum
         (type (column->type column))))
  :enable (column-split
           enum-split
           split-ctor-covers-p
           rows-have-split-ctor-p
           variant-types))

(defruledl split-ctor-list-covers-p-of-column-split-when-never
  (implies (and (equal (type-kind (column->type column)) :never)
                (split-ctor-list-covers-p-of-column-split-hyps))
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use ((:instance rows-heads-wild-p-when-never)
        (:instance not-rows-head-matches-p-when-heads-wild))
  :enable (column-split split-ctor-covers-p rows-have-split-ctor-p))

(defruledl split-ctor-list-covers-p-of-column-split
  (implies (split-ctor-list-covers-p-of-column-split-hyps)
           (split-ctor-list-covers-p (column-split rows column inh sigs)
                                     v
                                     rows))
  :use (split-ctor-list-covers-p-of-column-split-when-bool
        split-ctor-list-covers-p-of-column-split-when-integer
        split-ctor-list-covers-p-of-column-split-when-tuple
        split-ctor-list-covers-p-of-column-split-when-array
        split-ctor-list-covers-p-of-column-split-when-reference
        split-ctor-list-covers-p-of-column-split-when-enum
        split-ctor-list-covers-p-of-column-split-when-never)
  :disable (value-of-type-p-when-bool-type
            value-of-type-p-when-integer-type
            value-of-type-p-when-char-type
            value-of-type-p-when-tuple-type
            value-of-type-p-when-array-type
            value-of-type-p-when-struct-type
            value-of-type-p-when-enum-type
            value-of-type-p-when-reference-type
            value-of-type-p-when-never-type))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A matrix is exhaustive exactly when
; the matrices specialized by the split constructors of its first column are.

(defruledl matrix-exhaustive-p-of-rows-specialize
  (implies (and (matrix-exhaustive-p rows (cons column rest) sigs)
                (rows-wf-p rows (cons column rest) sigs)
                (split-ctor-of-column-p ctor column rows sigs))
           (matrix-exhaustive-p (rows-specialize ctor rows)
                                (split-ctor-columns ctor
                                                    (column->valid column)
                                                    rest)
                                sigs))
  :expand ((matrix-exhaustive-p (rows-specialize ctor rows)
                                (split-ctor-columns ctor
                                                    (column->valid column)
                                                    rest)
                                sigs))
  :use ((:instance matrix-exhaustive-p-necc
         (columns (cons column rest))
         (vs (b* ((vals (matrix-exhaustive-p-witness
                         (rows-specialize ctor rows)
                         (split-ctor-columns ctor
                                             (column->valid column)
                                             rest)
                         sigs)))
               (cons (split-ctor-head-value ctor column vals sigs)
                     (nthcdr (split-ctor-arity ctor) vals)))))
        (:instance split-ctor-head-value-correct
         (vals (matrix-exhaustive-p-witness
                (rows-specialize ctor rows)
                (split-ctor-columns ctor (column->valid column) rest)
                sigs)))
        (:instance rows-match-some-p-of-cons-when-covered
         (v (split-ctor-head-value
             ctor
             column
             (matrix-exhaustive-p-witness
              (rows-specialize ctor rows)
              (split-ctor-columns ctor (column->valid column) rest)
              sigs)
             sigs))
         (vs (nthcdr (split-ctor-arity ctor)
                     (matrix-exhaustive-p-witness
                      (rows-specialize ctor rows)
                      (split-ctor-columns ctor (column->valid column) rest)
                      sigs))))))

(defruledl split-ctors-exhaustive-p-when-matrix-exhaustive-p
  (implies (and (matrix-exhaustive-p rows (cons column rest) sigs)
                (rows-wf-p rows (cons column rest) sigs)
                (split-ctor-list-of-column-p ctors column rows sigs))
           (split-ctors-exhaustive-p ctors
                                     rows
                                     (column->valid column)
                                     rest
                                     sigs))
  :induct (len ctors)
  :enable (split-ctors-exhaustive-p
           split-ctor-list-of-column-p
           matrix-exhaustive-p-of-rows-specialize
           (:induction len)))

(local
 (defmacro unmatched-values ()
   '(matrix-exhaustive-p-witness rows (cons column rest) sigs)))

(local
 (defmacro covering-ctor ()
   '(split-ctor-list-cover (column-split rows column inh sigs)
                           (car (unmatched-values))
                           rows)))

(defruledl matrix-exhaustive-p-when-split-ctors-exhaustive-p
  (implies (and (split-ctors-exhaustive-p (column-split rows column inh sigs)
                                          rows
                                          (column->valid column)
                                          rest
                                          sigs)
                (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs))
           (matrix-exhaustive-p rows (cons column rest) sigs))
  :expand ((matrix-exhaustive-p rows (cons column rest) sigs))
  :use ((:instance split-ctor-list-covers-p-of-column-split
         (v (car (unmatched-values))))
        (:instance split-ctor-list-of-column-p-of-column-split)
        (:instance split-ctor-of-column-p-of-split-ctor-list-cover
         (ctors (column-split rows column inh sigs))
         (v (car (unmatched-values))))
        (:instance matrix-exhaustive-p-of-split-ctor-list-cover
         (ctors (column-split rows column inh sigs))
         (v (car (unmatched-values)))
         (valid (column->valid column)))
        (:instance matrix-exhaustive-p-necc
         (rows (rows-specialize (covering-ctor) rows))
         (columns (split-ctor-columns (covering-ctor)
                                      (column->valid column)
                                      rest))
         (vs (append (split-ctor-fields (covering-ctor)
                                        (car (unmatched-values)))
                     (cdr (unmatched-values)))))
        (:instance values-of-columns-p-of-split-ctor-fields
         (ctor (covering-ctor))
         (v (car (unmatched-values)))
         (vs (cdr (unmatched-values))))
        (:instance rows-match-some-p-of-cons-when-covered
         (ctor (covering-ctor))
         (v (car (unmatched-values)))
         (vs (cdr (unmatched-values))))))

(defruledl matrix-exhaustive-p-of-column-split
  (implies (and (rows-wf-p rows (cons column rest) sigs)
                (inhabited-adts-correct-p inh sigs))
           (equal (split-ctors-exhaustive-p (column-split rows column inh sigs)
                                            rows
                                            (column->valid column)
                                            rest
                                            sigs)
                  (matrix-exhaustive-p rows (cons column rest) sigs)))
  :use (matrix-exhaustive-p-when-split-ctors-exhaustive-p
        (:instance split-ctors-exhaustive-p-when-matrix-exhaustive-p
         (ctors (column-split rows column inh sigs)))
        split-ctor-list-of-column-p-of-column-split))

(defruledl rows-match-some-p-when-no-columns
  (implies (and (rows-wf-p rows columns sigs)
                (not (consp columns))
                (not (consp vs)))
           (equal (rows-match-some-p rows vs)
                  (consp rows)))
  :cases ((consp rows))
  :expand ((dpat-list-wf-p (car rows) nil sigs))
  :enable columns-types)

(defruledl matrix-exhaustive-p-when-no-columns
  (implies (and (not (consp columns))
                (rows-wf-p rows columns sigs))
           (equal (matrix-exhaustive-p rows columns sigs)
                  (consp rows)))
  :use ((:instance matrix-exhaustive-p-necc (vs nil))
        (:instance rows-match-some-p-when-no-columns (vs nil))
        (:instance rows-match-some-p-when-no-columns
         (vs (matrix-exhaustive-p-witness rows columns sigs))))
  :expand ((matrix-exhaustive-p rows columns sigs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The algorithm finds a witness exactly when the matrix is not exhaustive.

(defthm-matrix-witness-flag
  (defthm matrix-witness-found-iff-not-exhaustive
    (implies (and (rows-wf-p rows columns sigs)
                  (inhabited-adts-correct-p inh sigs))
             (equal (mv-nth 0 (matrix-witness rows columns inh sigs))
                    (not (matrix-exhaustive-p rows columns sigs))))
    :flag matrix-witness)
  (defthm split-ctors-witness-found-iff-not-exhaustive
    (implies (and (split-ctors-wf-p ctors rows valid rest sigs)
                  (inhabited-adts-correct-p inh sigs))
             (equal (mv-nth 0 (split-ctors-witness ctors
                                                   rows
                                                   valid
                                                   rest
                                                   inh
                                                   sigs))
                    (not (split-ctors-exhaustive-p ctors
                                                   rows
                                                   valid
                                                   rest
                                                   sigs))))
    :flag split-ctors-witness)
  :hints (("Goal"
           :in-theory (enable matrix-witness
                              split-ctors-witness
                              split-ctors-wf-p
                              split-ctors-exhaustive-p
                              matrix-exhaustive-p-when-no-columns))
          (and stable-under-simplificationp
               '(:use ((:instance matrix-exhaustive-p-of-column-split
                        (column (car columns))
                        (rest (cdr columns)))
                       (:instance split-ctors-wf-p-when-of-column
                        (ctors (column-split rows (car columns) inh sigs))
                        (column (car columns))
                        (rest (cdr columns)))
                       (:instance split-ctor-list-of-column-p-of-column-split
                        (column (car columns))
                        (rest (cdr columns))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The expansion of alternatives.

(defines dpat-shape
  :short "Check if deconstructed patterns have the shapes of types,
          with alternatives of the same shapes."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee dpat-wf-p) with alternatives:
     an alternative pattern has the shape of a type
     if its alternatives have it.
     Expanding the alternatives of such a pattern (see @(tsee dpat-expand))
     gives patterns with the shape of the type and without alternatives."))
  :flag-local nil

  (define dpat-shape-p ((dp dpatp) (type typep) (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (dpat-count dp)
    (dpat-case
     dp
     :wild t
     :bool (type-case type :bool)
     :range (or (type-case type :integer)
                (type-case type :char))
     :tuple (type-case
             type
             :tuple (dpat-list-shape-p dp.fields type.elements sigs)
             :struct (b* (((mv found types)
                           (struct-field-types type.name sigs)))
                       (and found
                            (dpat-list-shape-p dp.fields types sigs)))
             :otherwise nil)
     :variant (type-case
               type
               :enum (b* (((mv found types)
                           (variant-field-types type.name dp.name sigs)))
                       (and found
                            (dpat-list-shape-p dp.fields types sigs)))
               :otherwise nil)
     :ref (type-case type
                     :reference (dpat-shape-p dp.pattern type.type sigs)
                     :otherwise nil)
     :array (type-case
             type
             :array (and (dpat-list-shape-same-p dp.prefix type.type sigs)
                         (dpat-list-shape-same-p dp.suffix type.type sigs)
                         (if dp.rest
                             (<= (+ (len dp.prefix) (len dp.suffix))
                                 type.length)
                           (and (endp dp.suffix)
                                (equal (len dp.prefix) type.length))))
             :otherwise nil)
     :or (dpat-list-shape-same-p dp.alternatives type sigs)))

  (define dpat-list-shape-p ((dps dpat-listp)
                             (types type-listp)
                             (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (dpat-list-count dps)
    (if (endp dps)
        (endp types)
      (and (consp types)
           (dpat-shape-p (car dps) (car types) sigs)
           (dpat-list-shape-p (cdr dps) (cdr types) sigs))))

  (define dpat-list-shape-same-p ((dps dpat-listp)
                                  (type typep)
                                  (sigs signaturesp))
    :returns (yes/no booleanp)
    :measure (dpat-list-count dps)
    (or (endp dps)
        (and (dpat-shape-p (car dps) type sigs)
             (dpat-list-shape-same-p (cdr dps) type sigs))))

  ///

  (fty::deffixequiv-mutual dpat-shape))

(local
 (define rows-wf-types-p ((rows dpat-list-listp)
                          (types type-listp)
                          (sigs signaturesp))
   :returns (yes/no booleanp)
   :hooks nil
   :short "Check if some lists of patterns have the shapes of some types,
           without alternatives."
   (or (endp rows)
       (and (dpat-list-wf-p (car rows) types sigs)
            (rows-wf-types-p (cdr rows) types sigs)))))

(local
 (define rows-len-p ((rows dpat-list-listp) (n natp))
   :returns (yes/no booleanp)
   :hooks nil
   :short "Check if some lists of patterns have a length."
   (or (endp rows)
       (and (equal (len (car rows)) n)
            (rows-len-p (cdr rows) n)))))

(defrulel rows-len-p-when-not-consp
  (implies (not (consp rows))
           (rows-len-p rows n))
  :enable rows-len-p)

; The values that the patterns of each kind match.

(defrulel dpat-matches-p-of-dpat-tuple
  (equal (dpat-matches-p (dpat-tuple fields) v)
         (and (equal (match-value-kind v) :tuple)
              (dpat-list-matches-p fields (match-value-tuple->elements v))))
  :expand ((dpat-matches-p (dpat-tuple fields) v)))

(defrulel dpat-matches-p-of-dpat-variant
  (equal (dpat-matches-p (dpat-variant name fields) v)
         (and (equal (match-value-kind v) :variant)
              (equal (match-value-variant->name v) (acl2::str-fix name))
              (dpat-list-matches-p fields (match-value-variant->fields v))))
  :expand ((dpat-matches-p (dpat-variant name fields) v)))

(defrulel dpat-matches-p-of-dpat-ref
  (equal (dpat-matches-p (dpat-ref pattern) v)
         (and (equal (match-value-kind v) :reference)
              (dpat-matches-p pattern (match-value-reference->value v))))
  :expand ((dpat-matches-p (dpat-ref pattern) v)))

(defrulel dpat-matches-p-of-dpat-array
  (equal (dpat-matches-p (dpat-array prefix suffix rest) v)
         (and (equal (match-value-kind v) :tuple)
              (b* ((elems (match-value-tuple->elements v))
                   (n (len elems)))
                (if rest
                    (and (<= (+ (len prefix) (len suffix)) n)
                         (dpat-list-matches-p prefix
                                              (take (len prefix) elems))
                         (dpat-list-matches-p suffix
                                              (nthcdr (- n (len suffix))
                                                      elems)))
                  (and (not (consp suffix))
                       (dpat-list-matches-p prefix elems))))))
  :expand ((dpat-matches-p (dpat-array prefix suffix rest) v)))

(defrulel dpat-matches-p-of-dpat-or
  (equal (dpat-matches-p (dpat-or alternatives) v)
         (dpat-list-matches-some-p alternatives v))
  :expand ((dpat-matches-p (dpat-or alternatives) v)))

(defrulel dpat-list-matches-some-p-of-cons
  (equal (dpat-list-matches-some-p (cons dp dps) v)
         (or (dpat-matches-p dp v)
             (dpat-list-matches-some-p dps v)))
  :expand ((dpat-list-matches-some-p (cons dp dps) v)))

(defrulel dpat-list-matches-some-p-when-not-consp
  (implies (not (consp dps))
           (not (dpat-list-matches-some-p dps v)))
  :expand ((dpat-list-matches-some-p dps v)))

(defrulel dpat-list-matches-some-p-of-append
  (equal (dpat-list-matches-some-p (append dps1 dps2) v)
         (or (dpat-list-matches-some-p dps1 v)
             (dpat-list-matches-some-p dps2 v)))
  :induct (len dps1)
  :enable ((:induction len)))

(defrulel rows-match-some-p-of-append
  (equal (rows-match-some-p (append rows1 rows2) vs)
         (or (rows-match-some-p rows1 vs)
             (rows-match-some-p rows2 vs)))
  :induct (len rows1)
  :enable ((:induction len)))

; The values that the combinations of alternatives match.

(defrulel rows-match-some-p-of-dpat-list-list-cons-each
  (equal (rows-match-some-p (dpat-list-list-cons-each dp rows) vs)
         (and (consp vs)
              (dpat-matches-p dp (car vs))
              (rows-match-some-p rows (cdr vs))))
  :induct (len rows)
  :enable (dpat-list-list-cons-each (:induction len)))

(defrulel rows-match-some-p-of-dpat-list-list-cons-all
  (equal (rows-match-some-p (dpat-list-list-cons-all dps rows) vs)
         (and (consp vs)
              (dpat-list-matches-some-p dps (car vs))
              (rows-match-some-p rows (cdr vs))))
  :induct (len dps)
  :enable (dpat-list-list-cons-all (:induction len)))

(defrulel dpat-list-matches-some-p-of-dpat-list-list-tuples
  (equal (dpat-list-matches-some-p (dpat-list-list-tuples rows) v)
         (and (equal (match-value-kind v) :tuple)
              (rows-match-some-p rows (match-value-tuple->elements v))))
  :induct (len rows)
  :enable (dpat-list-list-tuples (:induction len)))

(defrulel dpat-list-matches-some-p-of-dpat-list-list-variants
  (equal (dpat-list-matches-some-p (dpat-list-list-variants name rows) v)
         (and (equal (match-value-kind v) :variant)
              (equal (match-value-variant->name v) (acl2::str-fix name))
              (rows-match-some-p rows (match-value-variant->fields v))))
  :induct (len rows)
  :enable (dpat-list-list-variants (:induction len)))

(defrulel dpat-list-matches-some-p-of-dpat-list-refs
  (equal (dpat-list-matches-some-p (dpat-list-refs dps) v)
         (and (equal (match-value-kind v) :reference)
              (dpat-list-matches-some-p dps
                                        (match-value-reference->value v))))
  :induct (len dps)
  :enable (dpat-list-refs (:induction len)))

(defrulel dpat-list-list-arrays-each-when-not-consp
  (implies (not (consp suffixes))
           (equal (dpat-list-list-arrays-each prefix suffixes rest)
                  nil))
  :enable dpat-list-list-arrays-each)

(defrulel dpat-list-matches-some-p-of-dpat-list-list-arrays-each
  (implies (rows-len-p suffixes s)
           (equal (dpat-list-matches-some-p
                   (dpat-list-list-arrays-each prefix suffixes rest)
                   v)
                  (and (equal (match-value-kind v) :tuple)
                       (b* ((elems (match-value-tuple->elements v))
                            (n (len elems))
                            (p (len prefix)))
                         (if rest
                             (and (<= (+ p s) n)
                                  (dpat-list-matches-p prefix (take p elems))
                                  (rows-match-some-p suffixes
                                                     (nthcdr (- n s) elems)))
                           (and (consp suffixes)
                                (zp s)
                                (dpat-list-matches-p prefix elems)))))))
  :induct (len suffixes)
  :enable (dpat-list-list-arrays-each rows-len-p (:induction len)))

(defrulel dpat-list-matches-some-p-of-dpat-list-list-arrays
  (implies (and (rows-len-p prefixes p)
                (rows-len-p suffixes s))
           (equal (dpat-list-matches-some-p
                   (dpat-list-list-arrays prefixes suffixes rest)
                   v)
                  (and (equal (match-value-kind v) :tuple)
                       (b* ((elems (match-value-tuple->elements v))
                            (n (len elems)))
                         (if rest
                             (and (<= (+ p s) n)
                                  (rows-match-some-p prefixes (take p elems))
                                  (rows-match-some-p suffixes
                                                     (nthcdr (- n s) elems)))
                           (and (consp suffixes)
                                (zp s)
                                (rows-match-some-p prefixes elems)))))))
  :induct (len prefixes)
  :enable (dpat-list-list-arrays rows-len-p (:induction len)))

(defrulel rows-len-p-of-dpat-list-list-cons-each
  (implies (rows-len-p rows n)
           (rows-len-p (dpat-list-list-cons-each dp rows) (1+ n)))
  :induct (len rows)
  :enable (dpat-list-list-cons-each rows-len-p (:induction len)))

(defrulel rows-len-p-of-append
  (equal (rows-len-p (append rows1 rows2) n)
         (and (rows-len-p rows1 n)
              (rows-len-p rows2 n)))
  :induct (len rows1)
  :enable (rows-len-p (:induction len)))

(defrulel rows-len-p-of-dpat-list-list-cons-all
  (implies (rows-len-p rows n)
           (rows-len-p (dpat-list-list-cons-all dps rows) (1+ n)))
  :induct (len dps)
  :enable (dpat-list-list-cons-all (:induction len)))

(defrulel rows-len-p-of-dpat-list-expand
  (rows-len-p (dpat-list-expand dps) (len dps))
  :induct (len dps)
  :enable ((:induction len))
  :expand ((dpat-list-expand dps)
           (:free (n) (rows-len-p (list nil) n))))


;;;;;;;;;;;;;;;;;;;;

; Expanding the alternatives of patterns keeps the values that they match.

(local
 (defthm-dpat-matches-flag
   (defthm dpat-list-matches-some-p-of-dpat-expand
     (equal (dpat-list-matches-some-p (dpat-expand dp) v)
            (dpat-matches-p dp v))
     :flag dpat-matches-p)
   (defthm rows-match-some-p-of-dpat-list-expand
     (equal (rows-match-some-p (dpat-list-expand dps) vs)
            (dpat-list-matches-p dps vs))
     :flag dpat-list-matches-p)
   (defthm dpat-list-matches-some-p-of-dpat-list-expand-alternatives
     (equal (dpat-list-matches-some-p (dpat-list-expand-alternatives dps) v)
            (dpat-list-matches-some-p dps v))
     :flag dpat-list-matches-some-p)
   :hints (("Goal"
            :in-theory (enable dpat-matches-p
                               dpat-list-matches-p
                               dpat-list-matches-some-p)
            :expand ((dpat-expand dp)
                     (dpat-list-expand dps)
                     (dpat-list-expand-alternatives dps)))
           (and stable-under-simplificationp
                '(:use (:instance
                        dpat-list-matches-some-p-of-dpat-list-list-arrays
                        (prefixes (dpat-list-expand (dpat-array->prefix dp)))
                        (suffixes (dpat-list-expand (dpat-array->suffix dp)))
                        (rest (dpat-array->rest dp))
                        (p (len (dpat-array->prefix dp)))
                        (s (len (dpat-array->suffix dp)))))))))

;;;;;;;;;;;;;;;;;;;;

; Expanding the alternatives of patterns with the shapes of types
; gives patterns with those shapes and without alternatives.

(defrulel rows-wf-types-p-when-not-consp
  (implies (not (consp rows))
           (rows-wf-types-p rows types sigs))
  :enable rows-wf-types-p)

(defrulel rows-wf-types-p-when-consp
  (implies (consp rows)
           (equal (rows-wf-types-p rows types sigs)
                  (and (dpat-list-wf-p (car rows) types sigs)
                       (rows-wf-types-p (cdr rows) types sigs))))
  :enable rows-wf-types-p)

(defrulel dpat-list-wf-p-when-not-consp-types
  (implies (not (consp types))
           (equal (dpat-list-wf-p dps types sigs)
                  (not (consp dps))))
  :expand ((dpat-list-wf-p dps types sigs)))

(defrulel rows-wf-types-p-of-append
  (equal (rows-wf-types-p (append rows1 rows2) types sigs)
         (and (rows-wf-types-p rows1 types sigs)
              (rows-wf-types-p rows2 types sigs)))
  :induct (len rows1)
  :enable ((:induction len)))

(defrulel repeat-of-plus-1
  (implies (natp n)
           (equal (repeat (+ 1 n) x)
                  (cons x (repeat n x))))
  :enable repeat)

(defrulel rows-wf-types-p-of-dpat-list-list-cons-each
  (implies (and (dpat-wf-p dp type sigs)
                (rows-wf-types-p rows types sigs))
           (rows-wf-types-p (dpat-list-list-cons-each dp rows)
                            (cons type types)
                            sigs))
  :induct (len rows)
  :enable (dpat-list-list-cons-each (:induction len)))

(defrulel rows-wf-types-p-of-dpat-list-list-cons-all
  (implies (and (dpat-list-wf-same-p dps type sigs)
                (rows-wf-types-p rows types sigs))
           (rows-wf-types-p (dpat-list-list-cons-all dps rows)
                            (cons type types)
                            sigs))
  :induct (len dps)
  :enable (dpat-list-list-cons-all (:induction len)))

(defrulel dpat-list-wf-same-p-of-dpat-list-list-tuples
  (implies (and (or (equal (type-kind type) :tuple)
                    (and (equal (type-kind type) :struct)
                         (mv-nth 0 (struct-field-types
                                    (type-struct->name type)
                                    sigs))))
                (rows-wf-types-p rows (tuple-witness-types type sigs) sigs))
           (dpat-list-wf-same-p (dpat-list-list-tuples rows) type sigs))
  :induct (len rows)
  :enable (dpat-list-list-tuples tuple-witness-types (:induction len)))

(defrulel dpat-list-wf-same-p-of-dpat-list-list-variants
  (implies (and (equal (type-kind type) :enum)
                (mv-nth 0 (variant-field-types (type-enum->name type)
                                               name
                                               sigs))
                (rows-wf-types-p rows
                                 (mv-nth 1 (variant-field-types
                                            (type-enum->name type)
                                            name
                                            sigs))
                                 sigs))
           (dpat-list-wf-same-p (dpat-list-list-variants name rows)
                                type
                                sigs))
  :induct (len rows)
  :enable (dpat-list-list-variants (:induction len)))

(defrulel dpat-list-wf-same-p-of-dpat-list-refs
  (implies (and (equal (type-kind type) :reference)
                (dpat-list-wf-same-p dps (type-reference->type type) sigs))
           (dpat-list-wf-same-p (dpat-list-refs dps) type sigs))
  :induct (len dps)
  :enable (dpat-list-refs (:induction len)))

(defruledl dpat-list-wf-same-p-of-dpat-list-list-arrays-each
  (implies (and (equal (type-kind type) :array)
                (natp s)
                (dpat-list-wf-same-p prefix (type-array->type type) sigs)
                (rows-wf-types-p suffixes
                                 (repeat s (type-array->type type))
                                 sigs)
                (if rest
                    (<= (+ (len prefix) s) (type-array->length type))
                  (and (equal s 0)
                       (equal (len prefix) (type-array->length type)))))
           (dpat-list-wf-same-p (dpat-list-list-arrays-each prefix
                                                            suffixes
                                                            rest)
                                type
                                sigs))
  :induct (len suffixes)
  :enable (dpat-list-list-arrays-each (:induction len)))

(defruledl dpat-list-wf-same-p-of-dpat-list-list-arrays
  (implies (and (equal (type-kind type) :array)
                (natp p)
                (natp s)
                (rows-wf-types-p prefixes
                                 (repeat p (type-array->type type))
                                 sigs)
                (rows-wf-types-p suffixes
                                 (repeat s (type-array->type type))
                                 sigs)
                (if rest
                    (<= (+ p s) (type-array->length type))
                  (and (equal s 0)
                       (equal p (type-array->length type)))))
           (dpat-list-wf-same-p (dpat-list-list-arrays prefixes
                                                       suffixes
                                                       rest)
                                type
                                sigs))
  :induct (len prefixes)
  :enable (dpat-list-list-arrays (:induction len))
  :hints ((and stable-under-simplificationp
               '(:use ((:instance
                        dpat-list-wf-same-p-of-dpat-list-list-arrays-each
                        (prefix (car prefixes))
                        (rest t))
                       (:instance
                        dpat-list-wf-same-p-of-dpat-list-list-arrays-each
                        (prefix (car prefixes))
                        (rest nil)
                        (s 0)))))))

(local
 (defthm-dpat-shape-flag
   (defthm dpat-list-wf-same-p-of-dpat-expand
     (implies (dpat-shape-p dp type sigs)
              (dpat-list-wf-same-p (dpat-expand dp) type sigs))
     :flag dpat-shape-p)
   (defthm rows-wf-types-p-of-dpat-list-expand
     (implies (dpat-list-shape-p dps types sigs)
              (rows-wf-types-p (dpat-list-expand dps) types sigs))
     :flag dpat-list-shape-p)
   (defthm dpat-list-wf-same-p-of-dpat-list-expand-alternatives
     (implies (dpat-list-shape-same-p dps type sigs)
              (and (dpat-list-wf-same-p (dpat-list-expand-alternatives dps)
                                        type
                                        sigs)
                   (rows-wf-types-p (dpat-list-expand dps)
                                    (repeat (len dps) type)
                                    sigs)))
     :flag dpat-list-shape-same-p)
   :hints (("Goal"
            :in-theory (enable dpat-shape-p
                               dpat-list-shape-p
                               dpat-list-shape-same-p
                               tuple-witness-types)
            :expand ((dpat-expand dp)
                     (dpat-list-expand dps)
                     (dpat-list-expand-alternatives dps)))
           (and stable-under-simplificationp
                '(:use (:instance
                        dpat-list-wf-same-p-of-dpat-list-list-arrays
                        (prefixes (dpat-list-expand (dpat-array->prefix dp)))
                        (suffixes (dpat-list-expand (dpat-array->suffix dp)))
                        (rest (dpat-array->rest dp))
                        (p (len (dpat-array->prefix dp)))
                        (s (len (dpat-array->suffix dp)))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lowering a well-typed pattern gives one with the shape of its type.

; The patterns with the shape of a type, by the kind of the pattern.

(defrulel dpat-shape-p-when-wild
  (implies (equal (dpat-kind dp) :wild)
           (dpat-shape-p dp type sigs))
  :expand ((dpat-shape-p dp type sigs)))

(defrulel dpat-shape-p-of-dpat-range
  (equal (dpat-shape-p (dpat-range lower upper) type sigs)
         (or (equal (type-kind type) :integer)
             (equal (type-kind type) :char)))
  :expand ((dpat-shape-p (dpat-range lower upper) type sigs)))

(defrulel dpat-shape-p-of-dpat-bool
  (equal (dpat-shape-p (dpat-bool value) type sigs)
         (equal (type-kind type) :bool))
  :expand ((dpat-shape-p (dpat-bool value) type sigs)))

(defrulel dpat-shape-p-of-dpat-tuple
  (equal (dpat-shape-p (dpat-tuple fields) type sigs)
         (type-case
          type
          :tuple (dpat-list-shape-p fields type.elements sigs)
          :struct (b* (((mv found types) (struct-field-types type.name sigs)))
                    (and found
                         (dpat-list-shape-p fields types sigs)))
          :otherwise nil))
  :expand ((dpat-shape-p (dpat-tuple fields) type sigs)))

(defrulel dpat-shape-p-of-dpat-variant
  (equal (dpat-shape-p (dpat-variant name fields) type sigs)
         (type-case
          type
          :enum (b* (((mv found types)
                      (variant-field-types type.name name sigs)))
                  (and found
                       (dpat-list-shape-p fields types sigs)))
          :otherwise nil))
  :expand ((dpat-shape-p (dpat-variant name fields) type sigs)))

(defrulel dpat-shape-p-of-dpat-ref
  (equal (dpat-shape-p (dpat-ref pattern) type sigs)
         (type-case type
                    :reference (dpat-shape-p pattern type.type sigs)
                    :otherwise nil))
  :expand ((dpat-shape-p (dpat-ref pattern) type sigs)))

(defrulel dpat-shape-p-of-dpat-array
  (equal (dpat-shape-p (dpat-array prefix suffix rest) type sigs)
         (type-case
          type
          :array (and (dpat-list-shape-same-p prefix type.type sigs)
                      (dpat-list-shape-same-p suffix type.type sigs)
                      (if rest
                          (<= (+ (len prefix) (len suffix)) type.length)
                        (and (not (consp suffix))
                             (equal (len prefix) type.length))))
          :otherwise nil))
  :expand ((dpat-shape-p (dpat-array prefix suffix rest) type sigs)))

(defrulel dpat-shape-p-of-dpat-or
  (equal (dpat-shape-p (dpat-or alternatives) type sigs)
         (dpat-list-shape-same-p alternatives type sigs))
  :expand ((dpat-shape-p (dpat-or alternatives) type sigs)))

; Lists of patterns with the shapes of types.

(defrulel dpat-list-shape-p-of-cons
  (equal (dpat-list-shape-p (cons dp dps) types sigs)
         (and (consp types)
              (dpat-shape-p dp (car types) sigs)
              (dpat-list-shape-p dps (cdr types) sigs)))
  :expand ((dpat-list-shape-p (cons dp dps) types sigs)))

(defrulel dpat-list-shape-p-when-not-consp
  (implies (not (consp dps))
           (equal (dpat-list-shape-p dps types sigs)
                  (not (consp types))))
  :expand ((dpat-list-shape-p dps types sigs)))

(defrulel dpat-list-shape-p-when-not-consp-types
  (implies (not (consp types))
           (equal (dpat-list-shape-p dps types sigs)
                  (not (consp dps))))
  :expand ((dpat-list-shape-p dps types sigs)))

(defrulel dpat-list-shape-same-p-of-cons
  (equal (dpat-list-shape-same-p (cons dp dps) type sigs)
         (and (dpat-shape-p dp type sigs)
              (dpat-list-shape-same-p dps type sigs)))
  :expand ((dpat-list-shape-same-p (cons dp dps) type sigs)))

(defrulel dpat-list-shape-same-p-when-not-consp
  (implies (not (consp dps))
           (dpat-list-shape-same-p dps type sigs))
  :expand ((dpat-list-shape-same-p dps type sigs)))

(defrulel dpat-list-shape-p-of-dpat-wilds
  (equal (dpat-list-shape-p (dpat-wilds n) types sigs)
         (equal (len types) (nfix n)))
  :induct (dec-cdr-induct n types)
  :enable (dpat-wilds nfix)
  :expand ((dpat-list-shape-p nil types sigs)))

(defruledl dpat-list-shape-p-of-append
  (equal (dpat-list-shape-p (append dps1 dps2) types sigs)
         (and (<= (len dps1) (len types))
              (dpat-list-shape-p dps1 (take (len dps1) types) sigs)
              (dpat-list-shape-p dps2 (nthcdr (len dps1) types) sigs)))
  :induct (cdr-cdr-induct dps1 types)
  :expand ((dpat-list-shape-p dps1 types sigs)))

(defrulel len-when-dpat-list-shape-p
  (implies (dpat-list-shape-p dps types sigs)
           (equal (len dps) (len types)))
  :induct (cdr-cdr-induct dps types)
  :expand ((dpat-list-shape-p dps types sigs)))

(local
 (defun dec-cdr-cdr-induct2 (n x y)
   (declare (xargs :measure (acl2-count x)))
   (if (or (endp x) (zp n))
       (list n x y)
     (dec-cdr-cdr-induct2 (1- n) (cdr x) (cdr y)))))

(defrulel dpat-list-shape-p-of-dpat-list-update
  (implies (and (dpat-list-shape-p dps types sigs)
                (natp index)
                (< index (len dps))
                (dpat-shape-p dp (nth index types) sigs))
           (dpat-list-shape-p (dpat-list-update index dp dps) types sigs))
  :induct (dec-cdr-cdr-induct2 index dps types)
  :enable (dpat-list-update nth)
  :expand ((dpat-list-shape-p dps types sigs)))

(defrulel len-of-dpat-list-update
  (equal (len (dpat-list-update index dp dps))
         (len dps))
  :induct (dpat-list-update index dp dps)
  :enable dpat-list-update)

(defruledl type-list-last-when-not-too-many
  (implies (<= (nfix m) (len types))
           (equal (type-list-last m types)
                  (type-list-fix (nthcdr (- (len types) (nfix m)) types))))
  :induct (type-list-last m types)
  :enable (type-list-last nfix))

; The types of the fields that struct patterns name.

(defruledl field-list-type-iff-index
  (iff (field-list-type name fields)
       (field-list-index name fields))
  :induct (len fields)
  :enable (field-list-type field-list-index (:induction len)))

(defruledl field-list-index-bound
  (implies (field-list-index name fields)
           (< (field-list-index name fields) (len fields)))
  :rule-classes :linear
  :induct (len fields)
  :enable (field-list-index (:induction len)))

(defruledl nth-of-field-list-index
  (implies (field-list-index name fields)
           (equal (nth (field-list-index name fields)
                       (field-list-types fields))
                  (type-option-some->val (field-list-type name fields))))
  :induct (len fields)
  :enable (field-list-index field-list-type field-list-types nth
                            type-option-some->val (:induction len)))

(local
 (define struct-pattern-field-index ((field rust$::struct-pattern-fieldp)
                                     (fields fieldsp))
   :returns (index? nat-optionp)
   :short "The index of the field of a struct or a variant
           that a field of a struct pattern names, if it names one."
   (rust$::struct-pattern-field-case
    field
    :tuple-index (and (fields-positional-type (tuple-index-value field.index)
                                              fields)
                      (tuple-index-value field.index))
    :identifier (fields-named-index (rust$::identifier->name field.name)
                                    fields)
    :shorthand (fields-named-index (rust$::identifier->name field.name)
                                   fields)
    :tuple-index-shorthand nil)))

(defrulel len-of-field-list-types
  (equal (len (field-list-types fields))
         (len fields))
  :induct (len fields)
  :enable (field-list-types (:induction len)))

(defruledl struct-pattern-field-index-when-typed
  (implies (struct-pattern-field-typing-p field fields env)
           (b* ((index? (struct-pattern-field-index field fields)))
             (and index?
                  (< index? (len (fields-types fields))))))
  :enable (struct-pattern-field-index
           fields-positional-type
           fields-named-type
           fields-named-index
           fields-types
           field-list-type-iff-index
           field-list-index-bound)
  :expand ((struct-pattern-field-typing-p field fields env)))

; Literals and ranges in patterns.

(defruledl dpat-shape-p-of-literal-dpat
  (implies (literal-pattern-typing-p negative literal type)
           (dpat-shape-p (literal-dpat negative literal) type sigs))
  :enable (literal-dpat
           literal-pattern-typing-p
           literal-type
           int-lit-type
           literal-pattern-value
           dpat-nothing))

(defrulel dpat-shape-p-of-range-dpat
  (equal (dpat-shape-p (range-dpat lower upper inclusive) type sigs)
         (or (equal (type-kind type) :integer)
             (equal (type-kind type) :char)))
  :enable range-dpat)

; The fields of structs and variants, as the environment has them.

(defrulel struct-field-types-of-typing-env->sigs
  (and (equal (mv-nth 0 (struct-field-types name (typing-env->sigs env)))
              (mv-nth 0 (env-struct name env)))
       (equal (mv-nth 1 (struct-field-types name (typing-env->sigs env)))
              (fields-types (mv-nth 1 (env-struct name env)))))
  :enable (struct-field-types env-struct fields-types))

(defrulel variant-field-types-of-typing-env->sigs
  (and (equal (mv-nth 0 (variant-field-types enum
                                             variant
                                             (typing-env->sigs env)))
              (mv-nth 0 (env-variant enum variant env)))
       (equal (mv-nth 1 (variant-field-types enum
                                             variant
                                             (typing-env->sigs env)))
              (fields-types (mv-nth 1 (env-variant enum variant env)))))
  :enable (variant-field-types env-variant fields-types))

(defrulel fields-types-when-tuple
  (implies (equal (fields-kind fields) :tuple)
           (equal (fields-types fields)
                  (fields-tuple->types fields)))
  :enable fields-types)

(defrulel fields-types-when-unit
  (implies (equal (fields-kind fields) :unit)
           (equal (fields-types fields) nil))
  :enable fields-types)

(defrulel nth-of-fields-types-when-fields-positional-type
  (implies (and (nat-optionp index)
                (fields-positional-type index fields))
           (equal (nth index (fields-types fields))
                  (type-option-some->val
                   (fields-positional-type index fields))))
  :enable (fields-positional-type
           fields-types
           type-option-some->val
           acl2::nat-option-fix))

(defrulel index-bound-when-fields-positional-type
  (implies (and (nat-optionp index)
                (fields-positional-type index fields))
           (and (natp index)
                (< index (len (fields-types fields)))))
  :rule-classes ((:rewrite)
                 (:linear :corollary
                  (implies (and (nat-optionp index)
                                (fields-positional-type index fields))
                           (< index (len (fields-types fields))))))
  :enable (fields-positional-type fields-types acl2::nat-option-fix))

(defrulel nth-of-fields-types-when-fields-named-type
  (implies (fields-named-type name fields)
           (equal (nth (fields-named-index name fields) (fields-types fields))
                  (type-option-some->val (fields-named-type name fields))))
  :enable (fields-named-type
           fields-named-index
           fields-types
           field-list-type-iff-index
           nth-of-field-list-index))

(defrulel fields-named-index-when-fields-named-type
  (implies (fields-named-type name fields)
           (and (natp (fields-named-index name fields))
                (< (fields-named-index name fields)
                   (len (fields-types fields)))))
  :rule-classes ((:rewrite)
                 (:linear :corollary
                  (implies (fields-named-type name fields)
                           (< (fields-named-index name fields)
                              (len (fields-types fields))))))
  :enable (fields-named-type
           fields-named-index
           fields-types
           field-list-type-iff-index
           field-list-index-bound))

; The rest patterns of slices, which match any elements.

(defrulel pattern-lower-when-pattern-rest-p
  (implies (pattern-rest-p pattern)
           (equal (pattern-lower pattern type env)
                  (dpat-wild)))
  :enable pattern-rest-p
  :expand ((pattern-lower pattern type env)
           (pattern-no-top-alt-lower
            (car (rust$::pattern->alternatives pattern))
            type
            env)))

(defrulel pattern-lower-when-pattern-rest-binding-p
  (implies (pattern-rest-binding-p pattern)
           (equal (pattern-lower pattern type env)
                  (dpat-wild)))
  :enable (pattern-rest-binding-p pattern-rest-binding)
  :expand ((pattern-lower pattern type env)
           (pattern-no-top-alt-lower
            (car (rust$::pattern->alternatives pattern))
            type
            env)
           (pattern-no-top-alt-lower
            (rust$::pattern-no-top-alt-option-some->val
             (rust$::identifier-pattern->subpattern
              (car (rust$::pattern->alternatives pattern))))
            type
            env)))

(defrulel pattern-typing-p-when-pattern-rest-p
  (implies (pattern-rest-p pattern)
           (not (pattern-typing-p pattern type env)))
  :enable pattern-rest-p
  :expand ((pattern-typing-p pattern type env)
           (pattern-no-top-alt-list-typing-p
            (rust$::pattern->alternatives pattern)
            type
            env)
           (pattern-no-top-alt-typing-p
            (car (rust$::pattern->alternatives pattern))
            type
            env)))

(defrulel pattern-typing-p-when-pattern-rest-binding-p
  (implies (pattern-rest-binding-p pattern)
           (not (pattern-typing-p pattern type env)))
  :enable (pattern-rest-binding-p pattern-rest-binding)
  :expand ((pattern-typing-p pattern type env)
           (pattern-no-top-alt-list-typing-p
            (rust$::pattern->alternatives pattern)
            type
            env)
           (pattern-no-top-alt-typing-p
            (car (rust$::pattern->alternatives pattern))
            type
            env)
           (pattern-no-top-alt-option-typing-p
            (rust$::identifier-pattern->subpattern
             (car (rust$::pattern->alternatives pattern)))
            type
            env)
           (pattern-no-top-alt-typing-p
            (rust$::pattern-no-top-alt-option-some->val
             (rust$::identifier-pattern->subpattern
              (car (rust$::pattern->alternatives pattern))))
            type
            env)))

(defrulel len-of-pattern-list-lower
  (equal (len (pattern-list-lower patterns type env))
         (len patterns))
  :induct (len patterns)
  :enable ((:induction len))
  :expand ((pattern-list-lower patterns type env)))

(defrulel mv-nth-2-of-slice-pattern-list-lower
  (equal (mv-nth 2 (slice-pattern-list-lower patterns element env))
         (< 0 (pattern-list-rest-count patterns)))
  :induct (len patterns)
  :enable ((:induction len) pattern-list-rest-count)
  :expand ((slice-pattern-list-lower patterns element env)))

(defrulel mv-nth-1-of-slice-pattern-list-lower-when-no-rest
  (implies (equal (pattern-list-rest-count patterns) 0)
           (equal (mv-nth 1 (slice-pattern-list-lower patterns element env))
                  nil))
  :induct (len patterns)
  :enable ((:induction len) pattern-list-rest-count)
  :expand ((slice-pattern-list-lower patterns element env)))

(defrulel len-of-mv-nth-0-of-slice-pattern-list-lower
  (equal (len (mv-nth 0 (slice-pattern-list-lower patterns element env)))
         (if (equal (pattern-list-rest-count patterns) 0)
             (len patterns)
           (- (len patterns)
              (+ 1 (len (mv-nth 1 (slice-pattern-list-lower patterns
                                                             element
                                                             env)))))))
  :induct (len patterns)
  :enable ((:induction len) pattern-list-rest-count)
  :expand ((slice-pattern-list-lower patterns element env)))

;;;;;;;;;;;;;;;;;;;;

; The theorem.

(local
 (defthm-pattern-lower-flag
   (defthm dpat-shape-p-of-pattern-lower
     (implies (pattern-typing-p pattern type env)
              (dpat-shape-p (pattern-lower pattern type env)
                            type
                            (typing-env->sigs env)))
     :flag pattern-lower)
   (defthm dpat-list-shape-same-p-of-pattern-no-top-alt-list-lower
     (implies (pattern-no-top-alt-list-typing-p patterns type env)
              (dpat-list-shape-same-p
               (pattern-no-top-alt-list-lower patterns type env)
               type
               (typing-env->sigs env)))
     :flag pattern-no-top-alt-list-lower)
   (defthm dpat-shape-p-of-pattern-no-top-alt-lower
     (implies (pattern-no-top-alt-typing-p pattern type env)
              (dpat-shape-p (pattern-no-top-alt-lower pattern type env)
                            type
                            (typing-env->sigs env)))
     :flag pattern-no-top-alt-lower)
   (defthm dpat-list-shape-p-of-tuple-pattern-list-lower
     (implies (tuple-pattern-list-typing-p patterns types env)
              (dpat-list-shape-p (tuple-pattern-list-lower patterns types env)
                                 types
                                 (typing-env->sigs env)))
     :flag tuple-pattern-list-lower)
   (defthm dpat-list-shape-same-p-of-slice-pattern-list-lower
     (implies (slice-pattern-list-typing-p patterns element env)
              (b* (((mv prefix suffix &)
                    (slice-pattern-list-lower patterns element env)))
                (and (dpat-list-shape-same-p prefix
                                             element
                                             (typing-env->sigs env))
                     (dpat-list-shape-same-p suffix
                                             element
                                             (typing-env->sigs env)))))
     :flag slice-pattern-list-lower)
   (defthm dpat-list-shape-same-p-of-pattern-list-lower
     (implies (slice-pattern-list-typing-p patterns type env)
              (dpat-list-shape-same-p (pattern-list-lower patterns type env)
                                      type
                                      (typing-env->sigs env)))
     :flag pattern-list-lower)
   (defthm dpat-list-shape-p-of-struct-pattern-field-list-lower
     (implies (and (struct-pattern-field-list-typing-p patterns fields env)
                   (dpat-list-shape-p dps
                                      (fields-types fields)
                                      (typing-env->sigs env)))
              (dpat-list-shape-p (struct-pattern-field-list-lower patterns
                                                                  fields
                                                                  dps
                                                                  env)
                                 (fields-types fields)
                                 (typing-env->sigs env)))
     :flag struct-pattern-field-list-lower)
   (defthm dpat-list-shape-p-of-struct-pattern-field-lower
     (implies (and (struct-pattern-field-typing-p field fields env)
                   (dpat-list-shape-p dps
                                      (fields-types fields)
                                      (typing-env->sigs env)))
              (dpat-list-shape-p (struct-pattern-field-lower field
                                                             fields
                                                             dps
                                                             env)
                                 (fields-types fields)
                                 (typing-env->sigs env)))
     :flag struct-pattern-field-lower)
   :hints (("Goal"
            :in-theory (e/d (pattern-typing-p
                             pattern-no-top-alt-typing-p
                             pattern-no-top-alt-option-typing-p
                             pattern-no-top-alt-list-typing-p
                             tuple-pattern-list-typing-p
                             slice-pattern-list-typing-p
                             struct-pattern-field-typing-p
                             struct-pattern-field-list-typing-p
                             path-in-expression-item
                             pattern-path-constructor
                             type-referent
                             type-tuple-elements
                             type-array-element
                             type-list-first
                             range-pattern-type-p
                             dpat-shape-p-of-literal-dpat
                             dpat-list-shape-p-of-append
                             type-list-last-when-not-too-many
                             nfix)
                            ((:e dpat-tuple)))
            :expand ((pattern-lower pattern type env)
                     (pattern-no-top-alt-list-lower patterns type env)
                     (pattern-no-top-alt-lower pattern type env)
                     (tuple-pattern-list-lower patterns types env)
                     (slice-pattern-list-lower patterns element env)
                     (pattern-list-lower patterns type env)
                     (struct-pattern-field-list-lower patterns fields dps env)
                     (struct-pattern-field-lower field fields dps env)
                     (pattern-typing-p pattern type env)
                     (pattern-no-top-alt-list-typing-p patterns type env)
                     (pattern-no-top-alt-typing-p pattern type env)
                     (tuple-pattern-list-typing-p patterns types env)
                     (slice-pattern-list-typing-p patterns element env)
                     (slice-pattern-list-typing-p patterns type env)
                     (struct-pattern-field-list-typing-p patterns
                                                         fields
                                                         env)
                     (struct-pattern-field-typing-p field fields env))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lowering a well-typed pattern keeps the values of its type that it matches.

; The values that slice patterns match, given the values of the elements.

(local
 (define dpat-array-matches-p ((prefix dpat-listp)
                               (suffix dpat-listp)
                               (rest booleanp)
                               (vs match-value-listp))
   :returns (yes/no booleanp)
   (b* ((n (len vs))
        (p (len prefix))
        (s (len suffix)))
     (if rest
         (and (<= (+ p s) n)
              (dpat-list-matches-p prefix (take p vs))
              (dpat-list-matches-p suffix (nthcdr (- n s) vs)))
       (and (endp suffix)
            (dpat-list-matches-p prefix vs))))))

(defruledl dpat-matches-p-of-dpat-array-via-elements
  (equal (dpat-matches-p (dpat-array prefix suffix rest) v)
         (and (equal (match-value-kind v) :tuple)
              (dpat-array-matches-p prefix
                                    suffix
                                    rest
                                    (match-value-tuple->elements v))))
  :enable dpat-array-matches-p)

(defrulel dpat-array-matches-p-of-cons
  (equal (dpat-array-matches-p (cons dp prefix) suffix rest vs)
         (and (consp vs)
              (dpat-matches-p dp (car vs))
              (dpat-array-matches-p prefix suffix rest (cdr vs))))
  :enable dpat-array-matches-p
  :expand ((take (+ 1 (len prefix)) vs)
           (nthcdr (+ (len vs) (- (len suffix))) vs)))

(defrulel dpat-array-matches-p-when-not-consp-prefix
  (implies (not (consp prefix))
           (equal (dpat-array-matches-p prefix suffix rest vs)
                  (if rest
                      (and (<= (len suffix) (len vs))
                           (dpat-list-matches-p
                            suffix
                            (nthcdr (- (len vs) (len suffix)) vs)))
                    (and (not (consp suffix))
                         (not (consp vs))))))
  :enable dpat-array-matches-p)

; Lists of values.

(defrulel match-value-list-last-when-not-too-many
  (implies (<= (nfix m) (len vs))
           (equal (match-value-list-last m vs)
                  (match-value-list-fix (nthcdr (- (len vs) (nfix m)) vs))))
  :induct (match-value-list-last m vs)
  :enable (match-value-list-last nfix))

(defrulel value-list-of-types-p-of-nthcdr-and-nthcdr
  (implies (value-list-of-types-p vs types valid sigs)
           (value-list-of-types-p (nthcdr n vs) (nthcdr n types) valid sigs))
  :induct (dec-cdr-cdr-induct2 n vs types)
  :enable nthcdr)

(defruledl value-of-type-p-of-match-value-list-nth
  (implies (and (value-list-of-types-p vs types valid sigs)
                (natp index)
                (< index (len types)))
           (value-of-type-p (match-value-list-nth index vs)
                            (nth index types)
                            valid
                            sigs))
  :induct (dec-cdr-cdr-induct2 index vs types)
  :enable (match-value-list-nth nth))

(defrulel value-of-type-p-of-match-value-list-nth-when-fields-positional-type
  (implies (and (nat-optionp index)
                (fields-positional-type index fields)
                (value-list-of-types-p vs (fields-types fields) valid sigs))
           (value-of-type-p (match-value-list-nth index vs)
                            (type-option-some->val
                             (fields-positional-type index fields))
                            valid
                            sigs))
  :use (:instance value-of-type-p-of-match-value-list-nth
        (types (fields-types fields))))

(defrulel value-of-type-p-of-match-value-list-nth-when-fields-named-type
  (implies (and (fields-named-type name fields)
                (value-list-of-types-p vs (fields-types fields) valid sigs))
           (value-of-type-p (match-value-list-nth (fields-named-index name
                                                                      fields)
                                                  vs)
                            (type-option-some->val
                             (fields-named-type name fields))
                            valid
                            sigs))
  :use (:instance value-of-type-p-of-match-value-list-nth
        (types (fields-types fields))
        (index (fields-named-index name fields))))

; Literals and ranges.

(defrulel dpat-matches-p-of-literal-dpat
  (equal (dpat-matches-p (literal-dpat negative literal) v)
         (b* (((mv okp value) (literal-pattern-value negative literal)))
           (and okp
                (equal value (match-value-fix v)))))
  :enable (literal-dpat
           literal-pattern-value
           dpat-nothing
           dpat-range-contains-p)
  :expand ((:free (lower upper) (dpat-matches-p (dpat-range lower upper) v))
           (:free (b) (dpat-matches-p (dpat-bool b) v))
           (dpat-matches-p '(:range 0 0) v)))

(defrulel dpat-matches-p-of-range-dpat
  (implies (and (integer-optionp lower)
                (integer-optionp upper))
           (equal (dpat-matches-p (range-dpat lower upper inclusive) v)
                  (range-match-p v lower upper inclusive)))
  :enable (range-dpat range-match-p dpat-range-contains-p)
  :expand ((:free (lower upper) (dpat-matches-p (dpat-range lower upper) v)))
  :cases ((integerp upper)))

(defrulel range-pattern-bound-value?-when-typed
  (implies (and (range-pattern-bound-typing-p bound type)
                (range-pattern-type-p type))
           (range-pattern-bound-value? bound))
  :enable (range-pattern-bound-typing-p
           literal-pattern-typing-p
           literal-type
           int-lit-type
           range-pattern-bound-value?
           range-pattern-bound-value
           literal-pattern-value
           range-pattern-type-p))

; The fields of struct patterns.

(defrulel dpat-list-matches-p-of-dpat-list-update
  (implies (and (natp index)
                (< index (len dps))
                (equal (dpat-kind (nth index dps)) :wild))
           (equal (dpat-list-matches-p (dpat-list-update index dp dps) vs)
                  (and (dpat-list-matches-p dps vs)
                       (dpat-matches-p dp (match-value-list-nth index vs)))))
  :induct (dec-cdr-cdr-induct2 index dps vs)
  :enable (dpat-list-update match-value-list-nth nth))

(local
 (defun dec-dec-induct (i n)
   (if (zp n)
       (list i n)
     (dec-dec-induct (1- i) (1- n)))))

(defrulel nth-of-dpat-wilds
  (implies (< (nfix i) (nfix n))
           (equal (nth i (dpat-wilds n))
                  (dpat-wild)))
  :induct (dec-dec-induct i n)
  :enable (dpat-wilds nth nfix))

(local
 (defun dec-dec-cdr-induct (i j x)
   (if (endp x)
       (list i j x)
     (dec-dec-cdr-induct (1- i) (1- j) (cdr x)))))

(defrulel dpat-kind-of-nth-of-dpat-list-update
  (implies (and (not (equal (nfix i) (nfix j)))
                (< (nfix j) (len dps)))
           (equal (dpat-kind (nth j (dpat-list-update i dp dps)))
                  (dpat-kind (nth j dps))))
  :induct (dec-dec-cdr-induct i j dps)
  :enable (dpat-list-update nth nfix))

(defrulel len-of-struct-pattern-field-lower
  (equal (len (struct-pattern-field-lower field fields dps env))
         (len dps))
  :expand ((struct-pattern-field-lower field fields dps env)))

(local
 (define fields-key ((index natp) (fields fieldsp))
   :returns (key? (or (stringp key?) (natp key?) (null key?))
                  :rule-classes :type-prescription)
   :short "The key of the field of an index, if there is one."
   (fields-case fields
                :named (and (< (lnfix index) (len fields.fields))
                            (field->name (nth (lnfix index) fields.fields)))
                :tuple (lnfix index)
                :unit nil)))

(defruledl field->name-of-nth-of-field-list-index
  (implies (field-list-index name fields)
           (equal (field->name (nth (field-list-index name fields) fields))
                  (acl2::str-fix name)))
  :induct (len fields)
  :enable (field-list-index nth (:induction len)))

(defruledl struct-pattern-field-key-when-typed
  (implies (struct-pattern-field-typing-p field fields env)
           (equal (struct-pattern-field-key field)
                  (fields-key (struct-pattern-field-index field fields)
                              fields)))
  :enable (fields-key
           struct-pattern-field-index
           struct-pattern-field-key
           fields-named-index
           fields-named-type
           fields-positional-type
           field-list-type-iff-index
           field-list-index-bound
           field->name-of-nth-of-field-list-index
           acl2::nat-option-fix)
  :expand ((struct-pattern-field-typing-p field fields env)))

(defruledl struct-pattern-field-key-when-same-index
  (implies (and (struct-pattern-field-typing-p field1 fields env)
                (struct-pattern-field-typing-p field2 fields env)
                (equal (struct-pattern-field-index field1 fields)
                       (struct-pattern-field-index field2 fields)))
           (equal (struct-pattern-field-key field1)
                  (struct-pattern-field-key field2)))
  :use ((:instance struct-pattern-field-key-when-typed (field field1))
        (:instance struct-pattern-field-key-when-typed (field field2))))

(local
 (define struct-pattern-field-wild-p ((field rust$::struct-pattern-fieldp)
                                      (fields fieldsp)
                                      (dps dpat-listp))
   :returns (yes/no booleanp)
   :short "Check if a field of a struct pattern names a field
           whose pattern among some is a wildcard."
   (b* ((index? (struct-pattern-field-index field fields)))
     (and index?
          (< index? (len dps))
          (equal (dpat-kind (nth index? dps)) :wild)))))

(local
 (define struct-pattern-field-list-wild-p
   ((patterns rust$::struct-pattern-field-listp)
    (fields fieldsp)
    (dps dpat-listp))
   :returns (yes/no booleanp)
   :hooks nil
   :short "Lift @(tsee struct-pattern-field-wild-p) to lists."
   (or (endp patterns)
       (and (struct-pattern-field-wild-p (car patterns) fields dps)
            (struct-pattern-field-list-wild-p (cdr patterns) fields dps)))))

(defrulel struct-pattern-field-list-wild-p-of-dpat-wilds
  (implies (struct-pattern-field-list-typing-p patterns fields env)
           (struct-pattern-field-list-wild-p
            patterns
            fields
            (dpat-wilds (len (fields-types fields)))))
  :induct (len patterns)
  :enable (struct-pattern-field-list-wild-p
           struct-pattern-field-wild-p
           struct-pattern-field-index-when-typed
           (:induction len))
  :expand ((struct-pattern-field-list-typing-p patterns fields env)))

(defrulel struct-pattern-field-wild-p-of-struct-pattern-field-lower
  (implies (and (struct-pattern-field-typing-p field fields env)
                (struct-pattern-field-typing-p field1 fields env)
                (not (equal (struct-pattern-field-key field)
                            (struct-pattern-field-key field1)))
                (struct-pattern-field-wild-p field1 fields dps))
           (struct-pattern-field-wild-p
            field1
            fields
            (struct-pattern-field-lower field fields dps env)))
  :use (:instance struct-pattern-field-key-when-same-index
        (field1 field)
        (field2 field1))
  :enable (struct-pattern-field-wild-p struct-pattern-field-index)
  :expand ((struct-pattern-field-lower field fields dps env)))

(defrulel struct-pattern-field-list-wild-p-of-struct-pattern-field-lower
  (implies (and (struct-pattern-field-typing-p field fields env)
                (struct-pattern-field-list-typing-p patterns fields env)
                (not (member-equal (struct-pattern-field-key field)
                                   (struct-pattern-field-list-keys patterns)))
                (struct-pattern-field-list-wild-p patterns fields dps))
           (struct-pattern-field-list-wild-p
            patterns
            fields
            (struct-pattern-field-lower field fields dps env)))
  :induct (len patterns)
  :enable (struct-pattern-field-list-wild-p
           struct-pattern-field-list-keys
           (:induction len))
  :expand ((struct-pattern-field-list-typing-p patterns fields env)))

;;;;;;;;;;;;;;;;;;;;

; The theorem, by induction on the lowering and on the values together.

(local
 (defines pattern-lower-ind
   :short "Induction on the lowering of patterns
           and on the values that they match."
   :flag-local nil

   (define pattern-lower-ind ((pattern rust$::patternp)
                              (type typep)
                              (valid booleanp)
                              (env typing-envp)
                              (v match-valuep))
     :measure (rust$::pattern-count pattern)
     (b* ((alts (rust$::pattern->alternatives pattern)))
       (if (and (consp alts) (endp (cdr alts)))
           (pattern-no-top-alt-lower-ind (car alts) type valid env v)
         (pattern-no-top-alt-list-lower-ind alts type valid env v))))

   (define pattern-no-top-alt-list-lower-ind
     ((patterns rust$::pattern-no-top-alt-listp)
      (type typep)
      (valid booleanp)
      (env typing-envp)
      (v match-valuep))
     :measure (rust$::pattern-no-top-alt-list-count patterns)
     (if (endp patterns)
         nil
       (list (pattern-no-top-alt-lower-ind (car patterns) type valid env v)
             (pattern-no-top-alt-list-lower-ind (cdr patterns)
                                                type
                                                valid
                                                env
                                                v))))

   (define pattern-no-top-alt-lower-ind ((pattern rust$::pattern-no-top-altp)
                                         (type typep)
                                         (valid booleanp)
                                         (env typing-envp)
                                         (v match-valuep))
     :measure (rust$::pattern-no-top-alt-count pattern)
     (rust$::pattern-no-top-alt-case
      pattern
      :identifier-pattern (rust$::pattern-no-top-alt-option-case
                           pattern.subpattern
                           :some (pattern-no-top-alt-lower-ind
                                  pattern.subpattern.val type valid env v)
                           :none nil)
      :reference-pattern
      (b* ((inner (type-referent type)))
        (match-value-case
         v
         :reference
         (if pattern.and-and
             (match-value-case
              v.value
              :reference (pattern-no-top-alt-lower-ind pattern.pattern
                                                       (type-referent inner)
                                                       nil
                                                       env
                                                       v.value.value)
              :otherwise nil)
           (pattern-no-top-alt-lower-ind pattern.pattern inner nil env v.value))
         :otherwise nil))
      :struct-pattern
      (b* (((mv found variantp name fields)
            (pattern-path-constructor pattern.path env))
           ((unless found) nil)
           ((mv & vs) (constructor-value-fields variantp name v)))
        (struct-pattern-field-list-lower-ind
         pattern.fields
         fields
         (dpat-wilds (len (fields-types fields)))
         valid
         env
         vs))
      :tuple-struct-pattern
      (b* (((mv found variantp name fields)
            (pattern-path-constructor pattern.path env))
           ((unless found) nil)
           ((mv & vs) (constructor-value-fields variantp name v)))
        (tuple-pattern-list-lower-ind pattern.items
                                      (fields-types fields)
                                      valid
                                      env
                                      vs))
      :tuple-pattern
      (tuple-pattern-list-lower-ind pattern.items
                                    (type-tuple-elements type)
                                    valid
                                    env
                                    (match-value-case v
                                                      :tuple v.elements
                                                      :otherwise nil))
      :grouped-pattern (pattern-lower-ind pattern.pattern type valid env v)
      :slice-pattern
      (slice-pattern-list-lower-ind pattern.items
                                    (type-array-element type)
                                    valid
                                    env
                                    (match-value-case v
                                                      :tuple v.elements
                                                      :otherwise nil))
      :otherwise nil))

   (define tuple-pattern-list-lower-ind ((patterns rust$::pattern-listp)
                                         (types type-listp)
                                         (valid booleanp)
                                         (env typing-envp)
                                         (vs match-value-listp))
     :measure (rust$::pattern-list-count patterns)
     (b* (((when (endp patterns)) nil)
          ((when (pattern-rest-p (car patterns)))
           (b* ((after (cdr patterns)))
             (tuple-pattern-list-lower-ind after
                                           (type-list-last (len after) types)
                                           valid
                                           env
                                           (match-value-list-last (len after)
                                                                  vs))))
          ((unless (consp vs)) nil))
       (list (pattern-lower-ind (car patterns)
                                (type-list-first types)
                                valid
                                env
                                (car vs))
             (tuple-pattern-list-lower-ind (cdr patterns)
                                           (if (consp types) (cdr types) nil)
                                           valid
                                           env
                                           (cdr vs)))))

   (define slice-pattern-list-lower-ind ((patterns rust$::pattern-listp)
                                         (element typep)
                                         (valid booleanp)
                                         (env typing-envp)
                                         (vs match-value-listp))
     :measure (rust$::pattern-list-count patterns)
     (b* (((when (endp patterns)) nil)
          ((when (or (pattern-rest-p (car patterns))
                     (pattern-rest-binding-p (car patterns))))
           (b* ((after (cdr patterns)))
             (pattern-list-lower-ind after
                                     element
                                     valid
                                     env
                                     (match-value-list-last (len after) vs))))
          ((unless (consp vs)) nil))
       (list (pattern-lower-ind (car patterns) element valid env (car vs))
             (slice-pattern-list-lower-ind (cdr patterns)
                                           element
                                           valid
                                           env
                                           (cdr vs)))))

   (define pattern-list-lower-ind ((patterns rust$::pattern-listp)
                                   (type typep)
                                   (valid booleanp)
                                   (env typing-envp)
                                   (vs match-value-listp))
     :measure (rust$::pattern-list-count patterns)
     (b* (((when (endp patterns)) nil)
          ((unless (consp vs)) nil))
       (list (pattern-lower-ind (car patterns) type valid env (car vs))
             (pattern-list-lower-ind (cdr patterns) type valid env (cdr vs)))))

   (define struct-pattern-field-list-lower-ind
     ((patterns rust$::struct-pattern-field-listp)
      (fields fieldsp)
      (dps dpat-listp)
      (valid booleanp)
      (env typing-envp)
      (vs match-value-listp))
     :measure (rust$::struct-pattern-field-list-count patterns)
     (if (endp patterns)
         nil
       (list (struct-pattern-field-lower-ind (car patterns)
                                             fields
                                             dps
                                             valid
                                             env
                                             vs)
             (struct-pattern-field-list-lower-ind
              (cdr patterns)
              fields
              (struct-pattern-field-lower (car patterns) fields dps env)
              valid
              env
              vs))))

   (define struct-pattern-field-lower-ind
     ((field rust$::struct-pattern-fieldp)
      (fields fieldsp)
      (dps dpat-listp)
      (valid booleanp)
      (env typing-envp)
      (vs match-value-listp))
     :measure (rust$::struct-pattern-field-count field)
     (declare (ignore dps))
     (rust$::struct-pattern-field-case
      field
      :tuple-index
      (b* ((index? (tuple-index-value field.index))
           (type? (fields-positional-type index? fields))
           ((unless (and index? type?)) nil))
        (pattern-lower-ind field.pattern
                           (type-option-some->val type?)
                           valid
                           env
                           (match-value-list-nth index? vs)))
      :identifier
      (b* ((name (rust$::identifier->name field.name))
           (index? (fields-named-index name fields))
           (type? (fields-named-type name fields))
           ((unless (and index? type?)) nil))
        (pattern-lower-ind field.pattern
                           (type-option-some->val type?)
                           valid
                           env
                           (match-value-list-nth index? vs)))
      :otherwise nil))))

(local
 (defthm-pattern-lower-ind-flag
   (defthm dpat-matches-p-of-pattern-lower
     (implies (and (pattern-typing-p pattern type env)
                   (value-of-type-p v type valid (typing-env->sigs env)))
              (equal (dpat-matches-p (pattern-lower pattern type env) v)
                     (pattern-matches-p pattern v env)))
     :flag pattern-lower-ind)
   (defthm dpat-list-matches-some-p-of-pattern-no-top-alt-list-lower
     (implies (and (pattern-no-top-alt-list-typing-p patterns type env)
                   (value-of-type-p v type valid (typing-env->sigs env)))
              (equal (dpat-list-matches-some-p
                      (pattern-no-top-alt-list-lower patterns type env)
                      v)
                     (pattern-no-top-alt-list-matches-some-p patterns v env)))
     :flag pattern-no-top-alt-list-lower-ind)
   (defthm dpat-matches-p-of-pattern-no-top-alt-lower
     (implies (and (pattern-no-top-alt-typing-p pattern type env)
                   (value-of-type-p v type valid (typing-env->sigs env)))
              (equal (dpat-matches-p (pattern-no-top-alt-lower pattern type env)
                                     v)
                     (pattern-no-top-alt-matches-p pattern v env)))
     :flag pattern-no-top-alt-lower-ind)
   (defthm dpat-list-matches-p-of-tuple-pattern-list-lower
     (implies (and (tuple-pattern-list-typing-p patterns types env)
                   (value-list-of-types-p vs
                                          types
                                          valid
                                          (typing-env->sigs env)))
              (equal (dpat-list-matches-p
                      (tuple-pattern-list-lower patterns types env)
                      vs)
                     (tuple-pattern-list-matches-p patterns vs env)))
     :flag tuple-pattern-list-lower-ind)
   (defthm dpat-array-matches-p-of-slice-pattern-list-lower
     (implies (and (slice-pattern-list-typing-p patterns element env)
                   (<= (pattern-list-rest-count patterns) 1)
                   (value-list-of-type-p vs
                                         element
                                         valid
                                         (typing-env->sigs env)))
              (equal (b* (((mv prefix suffix rest)
                           (slice-pattern-list-lower patterns element env)))
                       (dpat-array-matches-p prefix suffix rest vs))
                     (slice-pattern-list-matches-p patterns vs env)))
     :flag slice-pattern-list-lower-ind)
   (defthm dpat-list-matches-p-of-pattern-list-lower
     (implies (and (slice-pattern-list-typing-p patterns type env)
                   (equal (pattern-list-rest-count patterns) 0)
                   (value-list-of-type-p vs type valid (typing-env->sigs env)))
              (equal (dpat-list-matches-p (pattern-list-lower patterns type env)
                                          vs)
                     (slice-pattern-list-matches-p patterns vs env)))
     :flag pattern-list-lower-ind)
   (defthm dpat-list-matches-p-of-struct-pattern-field-list-lower
     (implies (and (struct-pattern-field-list-typing-p patterns fields env)
                   (no-duplicatesp-equal
                    (struct-pattern-field-list-keys patterns))
                   (struct-pattern-field-list-wild-p patterns fields dps)
                   (equal (len dps) (len vs))
                   (value-list-of-types-p vs
                                          (fields-types fields)
                                          valid
                                          (typing-env->sigs env)))
              (equal (dpat-list-matches-p (struct-pattern-field-list-lower
                                           patterns
                                           fields
                                           dps
                                           env)
                                          vs)
                     (and (dpat-list-matches-p dps vs)
                          (struct-pattern-field-list-matches-p patterns
                                                               vs
                                                               fields
                                                               env))))
     :flag struct-pattern-field-list-lower-ind)
   (defthm dpat-list-matches-p-of-struct-pattern-field-lower
     (implies (and (struct-pattern-field-typing-p field fields env)
                   (struct-pattern-field-wild-p field fields dps)
                   (equal (len dps) (len vs))
                   (value-list-of-types-p vs
                                          (fields-types fields)
                                          valid
                                          (typing-env->sigs env)))
              (equal (dpat-list-matches-p (struct-pattern-field-lower field
                                                                      fields
                                                                      dps
                                                                      env)
                                          vs)
                     (and (dpat-list-matches-p dps vs)
                          (struct-pattern-field-matches-p field
                                                          vs
                                                          fields
                                                          env))))
     :flag struct-pattern-field-lower-ind)
   :hints (("Goal"
            :in-theory (e/d (pattern-typing-p
                             pattern-no-top-alt-typing-p
                             pattern-no-top-alt-option-typing-p
                             pattern-no-top-alt-list-typing-p
                             tuple-pattern-list-typing-p
                             slice-pattern-list-typing-p
                             struct-pattern-field-typing-p
                             struct-pattern-field-list-typing-p
                             path-in-expression-item
                             pattern-path-constructor
                             constructor-value-fields
                             type-referent
                             type-tuple-elements
                             type-array-element
                             type-list-first
                             range-pattern-type-p
                             struct-pattern-field-list-wild-p
                             struct-pattern-field-wild-p
                             struct-pattern-field-index
                             struct-pattern-field-list-keys
                             no-duplicatesp-equal
                             dpat-matches-p-of-dpat-array-via-elements
                             dpat-list-matches-p-of-append-split
                             type-list-last-when-not-too-many
                             nfix)
                            (dpat-matches-p-of-dpat-array
                             dpat-matches-p-when-tuple-value-and-array
                             (:e dpat-tuple)))
            :expand ((pattern-lower pattern type env)
                     (pattern-no-top-alt-list-lower patterns type env)
                     (pattern-no-top-alt-lower pattern type env)
                     (tuple-pattern-list-lower patterns types env)
                     (slice-pattern-list-lower patterns element env)
                     (pattern-list-lower patterns type env)
                     (struct-pattern-field-list-lower patterns fields dps env)
                     (struct-pattern-field-lower field fields dps env)
                     (pattern-typing-p pattern type env)
                     (pattern-no-top-alt-list-typing-p patterns type env)
                     (pattern-no-top-alt-typing-p pattern type env)
                     (tuple-pattern-list-typing-p patterns types env)
                     (slice-pattern-list-typing-p patterns element env)
                     (slice-pattern-list-typing-p patterns type env)
                     (struct-pattern-field-list-typing-p patterns
                                                         fields
                                                         env)
                     (struct-pattern-field-typing-p field fields env)
                     (pattern-matches-p pattern v env)
                     (pattern-no-top-alt-list-matches-some-p
                      (rust$::pattern->alternatives pattern)
                      v
                      env)
                     (pattern-no-top-alt-list-matches-some-p
                      (cdr (rust$::pattern->alternatives pattern))
                      v
                      env)
                     (pattern-no-top-alt-list-matches-some-p patterns v env)
                     (pattern-no-top-alt-matches-p pattern v env)
                     (tuple-pattern-list-matches-p patterns vs env)
                     (slice-pattern-list-matches-p patterns vs env)
                     (struct-pattern-field-list-matches-p patterns
                                                          vs
                                                          fields
                                                          env)
                     (struct-pattern-field-matches-p field vs fields env)
                     (pattern-list-rest-count patterns))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The witnesses of patterns.

(define pattern-list-typing-p ((patterns rust$::pattern-listp)
                               (type typep)
                               (env typing-envp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check if some patterns have a type,
          as the patterns of the arms of a @('match')
          have the type of its scrutinee."
  (or (endp patterns)
      (and (pattern-typing-p (car patterns) type env)
           (pattern-list-typing-p (cdr patterns) type env)))
  ///
  (fty::deffixequiv pattern-list-typing-p
    :hints (("Goal" :induct (pattern-list-typing-p patterns type env)
                    :in-theory (enable pattern-list-typing-p)))))

(defrulel slice-pattern-list-typing-p-when-pattern-list-typing-p
  (implies (pattern-list-typing-p patterns type env)
           (slice-pattern-list-typing-p patterns type env))
  :induct (len patterns)
  :enable (pattern-list-typing-p (:induction len))
  :expand ((slice-pattern-list-typing-p patterns type env)))

(defrulel dpat-list-matches-some-p-of-pattern-list-lower
  (implies (and (pattern-list-typing-p patterns type env)
                (value-of-type-p v type valid (typing-env->sigs env)))
           (equal (dpat-list-matches-some-p (pattern-list-lower patterns
                                                                type
                                                                env)
                                            v)
                  (pattern-list-matches-some-p patterns v env)))
  :induct (len patterns)
  :enable (pattern-list-typing-p pattern-list-matches-some-p (:induction len))
  :expand ((pattern-list-lower patterns type env)))

(defrulel rows-match-some-p-of-dpat-list-rows
  (equal (rows-match-some-p (dpat-list-rows dps) vs)
         (and (consp vs)
              (not (consp (cdr vs)))
              (dpat-list-matches-some-p dps (car vs))))
  :induct (len dps)
  :enable (dpat-list-rows rows-match-some-p (:induction len)))

(defrulel rows-wf-p-of-dpat-list-rows
  (implies (dpat-list-wf-same-p dps (column->type column) sigs)
           (rows-wf-p (dpat-list-rows dps) (list column) sigs))
  :induct (len dps)
  :enable (dpat-list-rows rows-wf-p columns-types (:induction len))
  :expand ((dpat-list-wf-same-p dps (column->type column) sigs)))

(defrulel values-of-columns-p-of-one-column
  (equal (values-of-columns-p vs (list column) sigs)
         (and (consp vs)
              (not (consp (cdr vs)))
              (value-of-type-p (car vs)
                               (column->type column)
                               (column->valid column)
                               sigs)))
  :expand ((values-of-columns-p vs (list column) sigs)
           (values-of-columns-p (cdr vs) nil sigs)))

(defruledl matrix-exhaustive-p-of-patterns
  (b* ((sigs (typing-env->sigs env))
       (rows (dpat-list-rows (dpat-list-expand-alternatives
                              (pattern-list-lower patterns type env))))
       (columns (list (make-column :type type :valid valid))))
    (implies (and (pattern-list-typing-p patterns type env)
                  (booleanp valid))
             (equal (matrix-exhaustive-p rows columns sigs)
                    (patterns-exhaustive-p patterns type valid env))))
  :use ((:instance matrix-exhaustive-p-necc
         (rows (dpat-list-rows (dpat-list-expand-alternatives
                                (pattern-list-lower patterns type env))))
         (columns (list (make-column :type type :valid valid)))
         (sigs (typing-env->sigs env))
         (vs (list (patterns-exhaustive-p-witness patterns type valid env))))
        (:instance patterns-exhaustive-p-necc
         (v (car (matrix-exhaustive-p-witness
                  (dpat-list-rows (dpat-list-expand-alternatives
                                   (pattern-list-lower patterns type env)))
                  (list (make-column :type type :valid valid))
                  (typing-env->sigs env))))))
  :enable (matrix-exhaustive-p patterns-exhaustive-p))

(defrule patterns-witness-found-iff-not-exhaustive
  :short "The witness search of the checker of patterns
          finds a value of the type of the patterns that no pattern matches
          exactly when the patterns are not exhaustive."
  (b* ((sigs (typing-env->sigs env)))
    (implies (and (pattern-list-typing-p patterns type env)
                  (inhabited-adts-correct-p inh sigs))
             (equal (mv-nth 0 (patterns-witness patterns type valid env inh))
                    (not (patterns-exhaustive-p
                          patterns
                          type
                          (scrutinee-valid-p valid type sigs)
                          env)))))
  :enable (patterns-witness matrix-exhaustive-p-of-patterns))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The structs and enumerations of a crate that have values.

; The types of the structs and the enumerations of the signatures.

(defrulel member-of-struct-table-types
  (implies (and (struct-tablep structs)
                (omap::assoc name structs))
           (member-equal (type-struct name) (struct-table-types structs)))
  :induct (struct-table-types structs)
  :enable struct-table-types)

(defrulel member-of-enum-table-types
  (implies (and (enum-tablep enums)
                (omap::assoc name enums))
           (member-equal (type-enum name) (enum-table-types enums)))
  :induct (enum-table-types enums)
  :enable enum-table-types)

; More inhabited structs and enumerations make more types inhabited.

(local
 (defthm-type-inhabited-flag
   (defthm type-inhabited-p-when-subtables
     (implies (and (type-inhabited-p type valid inh)
                   (subsetp-equal (inhabited-adts->invalid inh)
                                  (inhabited-adts->invalid inh2))
                   (or (not valid)
                       (subsetp-equal (inhabited-adts->valid inh)
                                      (inhabited-adts->valid inh2))))
              (type-inhabited-p type valid inh2))
     :flag type-inhabited-p)
   (defthm type-list-inhabited-p-when-subtables
     (implies (and (type-list-inhabited-p types valid inh)
                   (subsetp-equal (inhabited-adts->invalid inh)
                                  (inhabited-adts->invalid inh2))
                   (or (not valid)
                       (subsetp-equal (inhabited-adts->valid inh)
                                      (inhabited-adts->valid inh2))))
              (type-list-inhabited-p types valid inh2))
     :flag type-list-inhabited-p)
   :hints (("Goal" :in-theory (enable type-inhabited-p
                                      type-list-inhabited-p
                                      inhabited-adts-types)))))

; Tables whose types all have values make only types with values inhabited.

(local
 (define inhabited-adts-sound-p ((inh inhabited-adtsp) (sigs signaturesp))
   :returns (yes/no booleanp)
   :hooks nil
   :short "Check if the struct and enumeration types
           that some tables say have values do have them."
   (and (type-list-has-values-p (inhabited-adts->valid inh) t sigs)
        (type-list-has-values-p (inhabited-adts->invalid inh) nil sigs))))

(defruledl type-has-value-p-when-member
  (implies (and (type-list-has-values-p types valid sigs)
                (member-equal type types))
           (type-has-value-p type valid sigs))
  :induct (len types)
  :enable (type-list-has-values-p (:induction len)))

(defruledl type-has-value-p-of-type-fix
  (equal (type-has-value-p (type-fix type) valid sigs)
         (type-has-value-p type valid sigs))
  :use (type-has-value-p-of-type-fix-and-bool-fix
        (:instance type-has-value-p-of-type-fix-and-bool-fix
         (type (type-fix type)))))

(local
 (defthm-type-inhabited-flag
   (defthm type-has-value-p-when-type-inhabited-p
     (implies (and (inhabited-adts-sound-p inh sigs)
                   (booleanp valid)
                   (type-inhabited-p type valid inh))
              (type-has-value-p type valid sigs))
     :flag type-inhabited-p)
   (defthm type-list-has-values-p-when-type-list-inhabited-p
     (implies (and (inhabited-adts-sound-p inh sigs)
                   (booleanp valid)
                   (type-list-inhabited-p types valid inh))
              (type-list-has-values-p types valid sigs))
     :flag type-list-inhabited-p)
   :hints (("Goal"
            :in-theory (enable type-inhabited-p
                               type-list-inhabited-p
                               type-list-has-values-p
                               inhabited-adts-sound-p
                               inhabited-adts-types
                               type-has-value-p-when-scalar
                               type-has-value-p-when-tuple
                               type-has-value-p-when-array
                               type-has-value-p-when-reference
                               type-has-value-p-when-never
                               type-has-value-p-of-type-fix))
           (and stable-under-simplificationp
                '(:use ((:instance type-has-value-p-when-member
                         (type (type-fix type))
                         (types (inhabited-adts->valid inh))
                         (valid t))
                        (:instance type-has-value-p-when-member
                         (type (type-fix type))
                         (types (inhabited-adts->invalid inh))
                         (valid nil))))))))

; The types that a round finds have values.

(defruledl type-has-value-p-when-struct
  (implies (equal (type-kind type) :struct)
           (equal (type-has-value-p type valid sigs)
                  (b* (((mv found types)
                        (struct-field-types (type-struct->name type) sigs)))
                    (and found
                         (type-list-has-values-p types valid sigs)))))
  :use ((:instance type-has-value-p-suff
         (v (match-value-tuple
             (type-list-some-values
              (mv-nth 1 (struct-field-types (type-struct->name type) sigs))
              valid
              sigs))))
        (:instance type-list-has-values-p-when-value-list-of-types-p
         (vs (match-value-tuple->elements
              (type-has-value-p-witness type valid sigs)))
         (types (mv-nth 1 (struct-field-types (type-struct->name type)
                                              sigs)))))
  :enable (type-has-value-p value-list-of-types-p-of-type-list-some-values))

(defruledl type-has-value-p-when-variant
  (implies (and (equal (type-kind type) :enum)
                (mv-nth 0 (variant-field-types (type-enum->name type)
                                               name
                                               sigs))
                (type-list-has-values-p
                 (mv-nth 1 (variant-field-types (type-enum->name type)
                                                name
                                                sigs))
                 valid
                 sigs))
           (type-has-value-p type valid sigs))
  :use (:instance type-has-value-p-suff
        (v (match-value-variant
            name
            (type-list-some-values
             (mv-nth 1 (variant-field-types (type-enum->name type) name sigs))
             valid
             sigs))))
  :enable value-list-of-types-p-of-type-list-some-values)

(defruledl type-has-value-p-when-without-constructors
  (implies (and (not valid)
                (type-without-constructors-p type sigs))
           (type-has-value-p type valid sigs))
  :use (:instance type-has-value-p-suff (v (match-value-invalid)))
  :expand ((value-of-type-p '(:invalid) type nil sigs)))

(defruledl type-has-value-p-when-variant-names-inhabited-p
  (implies (and (inhabited-adts-sound-p inh sigs)
                (booleanp valid)
                (equal (type-kind type) :enum)
                (string-listp names)
                (subsetp-equal names
                               (enum-variant-list-names
                                (enum-variants (type-enum->name type) sigs)))
                (variant-names-inhabited-p names
                                           (type-enum->name type)
                                           valid
                                           inh
                                           sigs))
           (type-has-value-p type valid sigs))
  :induct (len names)
  :enable (variant-names-inhabited-p
           variant-types
           variant-field-types-found-iff-member
           (:induction len))
  :hints ((and stable-under-simplificationp
               '(:use (:instance type-has-value-p-when-variant
                       (name (car names)))))))

(defruledl type-has-value-p-when-adt-inhabited-step-p
  (implies (and (inhabited-adts-sound-p inh sigs)
                (booleanp valid)
                (adt-inhabited-step-p type valid inh sigs))
           (type-has-value-p type valid sigs))
  :use (:instance type-has-value-p-when-variant-names-inhabited-p
        (names (enum-variant-list-names
                (enum-variants (type-enum->name type) sigs))))
  :enable (adt-inhabited-step-p
           type-has-value-p-when-struct
           type-has-value-p-when-without-constructors))

(defruledl type-list-has-values-p-of-adts-inhabited-step
  (implies (and (inhabited-adts-sound-p inh sigs)
                (booleanp valid))
           (type-list-has-values-p (adts-inhabited-step types valid inh sigs)
                                   valid
                                   sigs))
  :induct (len types)
  :enable (adts-inhabited-step
           type-list-has-values-p
           type-has-value-p-when-adt-inhabited-step-p
           (:induction len)))

; Tables closed under rounds make all the types with values inhabited.

(local
 (defmacro adt-candidates ()
   '(append (struct-table-types (signatures->structs sigs))
            (enum-table-types (signatures->enums sigs)))))

(local
 (define adts-closed-p ((types type-listp)
                        (valid booleanp)
                        (inh inhabited-adtsp)
                        (sigs signaturesp))
   :returns (yes/no booleanp)
   :hooks nil
   :short "Check if some tables have each of some types
           that a round finds to have values."
   (or (endp types)
       (and (implies (adt-inhabited-step-p (car types) valid inh sigs)
                     (member-equal (type-fix (car types))
                                   (inhabited-adts-types valid inh)))
            (adts-closed-p (cdr types) valid inh sigs)))))

(defruledl member-when-adts-closed-p
  (implies (and (adts-closed-p types valid inh sigs)
                (member-equal type types)
                (adt-inhabited-step-p type valid inh sigs))
           (member-equal (type-fix type) (inhabited-adts-types valid inh)))
  :induct (len types)
  :enable (adts-closed-p (:induction len)))

(defrulel consp-when-variant-names-inhabited-p
  (implies (variant-names-inhabited-p names enum valid inh sigs)
           (consp names))
  :rule-classes :forward-chaining
  :enable variant-names-inhabited-p)

(defruledl member-of-adt-candidates-when-adt-inhabited-step-p
  (implies (adt-inhabited-step-p type valid inh sigs)
           (member-equal (type-fix type) (adt-candidates)))
  :use ((:instance member-of-struct-table-types
         (name (type-struct->name type))
         (structs (signatures->structs sigs)))
        (:instance member-of-enum-table-types
         (name (type-enum->name type))
         (enums (signatures->enums sigs))))
  :enable (adt-inhabited-step-p
           struct-field-types
           type-without-constructors-p
           enum-variants))

(defruledl member-of-inhabited-adts-types-when-adt-inhabited-step-p
  (implies (and (adts-closed-p (adt-candidates) valid inh sigs)
                (adt-inhabited-step-p type valid inh sigs))
           (member-equal (type-fix type) (inhabited-adts-types valid inh)))
  :use ((:instance member-when-adts-closed-p
         (type (type-fix type))
         (types (adt-candidates)))
        member-of-adt-candidates-when-adt-inhabited-step-p))

(defruledl member-of-inhabited-adts-types-when-closed
  (implies (and (adts-closed-p (adt-candidates) t inh sigs)
                (adts-closed-p (adt-candidates) nil inh sigs)
                (booleanp valid)
                (adt-inhabited-step-p type valid inh sigs))
           (member-equal (type-fix type) (inhabited-adts-types valid inh)))
  :cases ((equal valid t))
  :enable member-of-inhabited-adts-types-when-adt-inhabited-step-p)

(defruledl variant-names-inhabited-p-when-member
  (implies (and (member-equal name names)
                (type-list-inhabited-p (variant-types enum name sigs)
                                       valid
                                       inh))
           (variant-names-inhabited-p names enum valid inh sigs))
  :induct (len names)
  :enable (variant-names-inhabited-p (:induction len)))

(defruledl member-of-inhabited-adts-types-when-struct-value
  (b* (((mv found types) (struct-field-types (type-struct->name type) sigs)))
    (implies (and (adts-closed-p (adt-candidates) t inh sigs)
                  (adts-closed-p (adt-candidates) nil inh sigs)
                  (booleanp valid)
                  (equal (type-kind type) :struct)
                  found
                  (type-list-inhabited-p types valid inh))
             (member-equal (type-fix type)
                           (inhabited-adts-types valid inh))))
  :use member-of-inhabited-adts-types-when-closed
  :enable adt-inhabited-step-p)

(defruledl member-of-inhabited-adts-types-when-variant-value
  (b* (((mv found types)
        (variant-field-types (type-enum->name type) name sigs)))
    (implies (and (adts-closed-p (adt-candidates) t inh sigs)
                  (adts-closed-p (adt-candidates) nil inh sigs)
                  (booleanp valid)
                  (equal (type-kind type) :enum)
                  found
                  (type-list-inhabited-p types valid inh))
             (member-equal (type-fix type)
                           (inhabited-adts-types valid inh))))
  :use (member-of-inhabited-adts-types-when-closed
        (:instance variant-names-inhabited-p-when-member
         (name (acl2::str-fix name))
         (names (enum-variant-list-names
                 (enum-variants (type-enum->name type) sigs)))
         (enum (type-enum->name type))))
  :enable (adt-inhabited-step-p
           variant-types
           variant-field-types-found-iff-member))

(defrulel type-kind-when-type-without-constructors-p
  (implies (type-without-constructors-p type sigs)
           (or (equal (type-kind type) :never)
               (equal (type-kind type) :enum)))
  :rule-classes :forward-chaining
  :enable type-without-constructors-p)

(defruledl member-of-inhabited-adts-types-when-invalid-value
  (implies (and (adts-closed-p (adt-candidates) nil inh sigs)
                (equal (type-kind type) :enum)
                (type-without-constructors-p type sigs))
           (member-equal (type-fix type)
                         (inhabited-adts-types nil inh)))
  :use (:instance member-of-inhabited-adts-types-when-adt-inhabited-step-p
        (valid nil))
  :enable adt-inhabited-step-p)

(local
 (defthm-value-of-type-flag
   (defthm type-inhabited-p-when-value-of-type-p
     (implies (and (adts-closed-p (adt-candidates) t inh sigs)
                   (adts-closed-p (adt-candidates) nil inh sigs)
                   (booleanp valid)
                   (value-of-type-p v type valid sigs))
              (type-inhabited-p type valid inh))
     :flag value-of-type-p)
   (defthm type-list-inhabited-p-when-value-list-of-types-p
     (implies (and (adts-closed-p (adt-candidates) t inh sigs)
                   (adts-closed-p (adt-candidates) nil inh sigs)
                   (booleanp valid)
                   (value-list-of-types-p vs types valid sigs))
              (type-list-inhabited-p types valid inh))
     :flag value-list-of-types-p)
   (defthm type-inhabited-p-when-value-list-of-type-p
     (implies (and (adts-closed-p (adt-candidates) t inh sigs)
                   (adts-closed-p (adt-candidates) nil inh sigs)
                   (booleanp valid)
                   (value-list-of-type-p vs type valid sigs)
                   (consp vs))
              (type-inhabited-p type valid inh))
     :flag value-list-of-type-p)
   :hints (("Goal"
            :in-theory (enable type-list-inhabited-p)
            :expand ((:free (valid) (value-of-type-p v type valid sigs))
                     (:free (valid) (value-list-of-types-p vs types valid sigs))
                     (:free (valid) (value-list-of-type-p vs type valid sigs))
                     (:free (valid) (type-inhabited-p type valid inh))))
           (and stable-under-simplificationp
                '(:use (member-of-inhabited-adts-types-when-struct-value
                        (:instance
                         member-of-inhabited-adts-types-when-variant-value
                         (name (match-value-variant->name v)))
                        member-of-inhabited-adts-types-when-invalid-value))))))

; Sound tables closed under rounds are correct.

(defruledl inhabited-adts-correct-p-when-sound-and-closed
  (implies (and (inhabited-adts-sound-p inh sigs)
                (adts-closed-p (adt-candidates) t inh sigs)
                (adts-closed-p (adt-candidates) nil inh sigs))
           (inhabited-adts-correct-p inh sigs))
  :use ((:instance type-has-value-p-when-type-inhabited-p
         (type (mv-nth 0 (inhabited-adts-correct-p-witness inh sigs)))
         (valid (mv-nth 1 (inhabited-adts-correct-p-witness inh sigs))))
        (:instance type-inhabited-p-when-value-of-type-p
         (v (type-has-value-p-witness
             (mv-nth 0 (inhabited-adts-correct-p-witness inh sigs))
             (mv-nth 1 (inhabited-adts-correct-p-witness inh sigs))
             sigs))
         (type (mv-nth 0 (inhabited-adts-correct-p-witness inh sigs)))
         (valid (mv-nth 1 (inhabited-adts-correct-p-witness inh sigs)))))
  :enable (inhabited-adts-correct-p type-has-value-p))

; Each round finds the types that the one before found, and more,
; until it finds no more.

(defruledl variant-names-inhabited-p-when-subtables
  (implies (and (variant-names-inhabited-p names enum valid inh sigs)
                (subsetp-equal (inhabited-adts->invalid inh)
                               (inhabited-adts->invalid inh2))
                (or (not valid)
                    (subsetp-equal (inhabited-adts->valid inh)
                                   (inhabited-adts->valid inh2))))
           (variant-names-inhabited-p names enum valid inh2 sigs))
  :induct (len names)
  :enable (variant-names-inhabited-p (:induction len)))

(defruledl adt-inhabited-step-p-when-subtables
  (implies (and (adt-inhabited-step-p type valid inh sigs)
                (subsetp-equal (inhabited-adts->invalid inh)
                               (inhabited-adts->invalid inh2))
                (or (not valid)
                    (subsetp-equal (inhabited-adts->valid inh)
                                   (inhabited-adts->valid inh2))))
           (adt-inhabited-step-p type valid inh2 sigs))
  :enable (adt-inhabited-step-p variant-names-inhabited-p-when-subtables))

(defruledl adts-inhabited-step-when-subtables
  (implies (and (subsetp-equal (inhabited-adts->valid inh)
                               (inhabited-adts->valid inh2))
                (subsetp-equal (inhabited-adts->invalid inh)
                               (inhabited-adts->invalid inh2)))
           (b* ((step (adts-inhabited-step types valid inh sigs))
                (step2 (adts-inhabited-step types valid inh2 sigs)))
             (and (subsetp-equal step step2)
                  (<= (len step) (len step2))
                  (implies (equal (len step) (len step2))
                           (equal step step2)))))
  :induct (len types)
  :enable (adts-inhabited-step
           adt-inhabited-step-p-when-subtables
           (:induction len)))

(defrulel len-of-adts-inhabited-step-bound
  (<= (len (adts-inhabited-step types valid inh sigs))
      (len types))
  :rule-classes :linear
  :induct (len types)
  :enable (adts-inhabited-step (:induction len)))

(defruledl adts-closed-p-when-step-in-tables
  (implies (subsetp-equal (adts-inhabited-step types valid inh sigs)
                          (inhabited-adts-types valid inh))
           (adts-closed-p types valid inh sigs))
  :induct (len types)
  :enable (adts-closed-p adts-inhabited-step (:induction len)))

(defrulel inhabited-adts-types-of-inhabited-adts-with
  (equal (inhabited-adts-types valid1 (inhabited-adts-with valid types inh))
         (if (iff valid1 valid)
             (type-list-fix types)
           (inhabited-adts-types valid1 inh)))
  :enable (inhabited-adts-types inhabited-adts-with))

(defrulel inhabited-adts-accessors-of-inhabited-adts-with
  (and (equal (inhabited-adts->valid (inhabited-adts-with valid types inh))
              (if valid
                  (type-list-fix types)
                (inhabited-adts->valid inh)))
       (equal (inhabited-adts->invalid (inhabited-adts-with valid types inh))
              (if valid
                  (inhabited-adts->invalid inh)
                (type-list-fix types))))
  :enable inhabited-adts-with)

(local
 (define adts-loop-invariant-p ((types type-listp)
                                (valid booleanp)
                                (inh inhabited-adtsp)
                                (sigs signaturesp)
                                (fuel true-listp))
   :returns (yes/no booleanp)
   :hooks nil
   :short "The invariant of @(tsee adts-inhabited-loop):
           the tables are sound,
           the next round finds at least the types they have,
           more of them unless it finds the same,
           and the fuel is enough for the types that it may add."
   (b* ((x (inhabited-adts-types valid inh))
        (step (adts-inhabited-step types valid inh sigs)))
     (and (inhabited-adts-sound-p inh sigs)
          (subsetp-equal x step)
          (<= (len x) (len step))
          (implies (equal (len x) (len step))
                   (equal x step))
          (<= (len x) (len types))
          (< (- (len types) (len x)) (len fuel))))))

(defrulel consp-when-adts-loop-invariant-p
  (implies (adts-loop-invariant-p types valid inh sigs fuel)
           (consp fuel))
  :rule-classes :forward-chaining
  :enable adts-loop-invariant-p)

(defrulel inhabited-adts-sound-p-when-adts-loop-invariant-p
  (implies (adts-loop-invariant-p types valid inh sigs fuel)
           (inhabited-adts-sound-p inh sigs))
  :enable adts-loop-invariant-p)

(defrulel inhabited-adts-sound-p-of-inhabited-adts-fix
  (equal (inhabited-adts-sound-p (inhabited-adts-fix inh) sigs)
         (inhabited-adts-sound-p inh sigs))
  :enable inhabited-adts-sound-p)

(defruledl adts-loop-invariant-p-of-inhabited-adts-with
  (b* ((step (adts-inhabited-step types valid inh sigs)))
    (implies (and (booleanp valid)
                  (adts-loop-invariant-p types valid inh sigs fuel)
                  (not (equal step (inhabited-adts-types valid inh))))
             (adts-loop-invariant-p types
                                    valid
                                    (inhabited-adts-with valid step inh)
                                    sigs
                                    (cdr fuel))))
  :use (:instance adts-inhabited-step-when-subtables
        (inh2 (inhabited-adts-with valid
                                   (adts-inhabited-step types valid inh sigs)
                                   inh)))
  :enable (adts-loop-invariant-p
           inhabited-adts-sound-p
           type-list-has-values-p-of-adts-inhabited-step
           inhabited-adts-types))

(defruledl adts-inhabited-loop-sound-and-closed
  (b* ((new-inh (adts-inhabited-loop types valid inh sigs fuel)))
    (implies (and (booleanp valid)
                  (adts-loop-invariant-p types valid inh sigs fuel))
             (and (inhabited-adts-sound-p new-inh sigs)
                  (adts-closed-p types valid new-inh sigs)
                  (equal (inhabited-adts-types (not valid) new-inh)
                         (inhabited-adts-types (not valid) inh)))))
  :induct (adts-inhabited-loop types valid inh sigs fuel)
  :enable (adts-inhabited-loop
           adts-loop-invariant-p-of-inhabited-adts-with)
  :hints ((and stable-under-simplificationp
               '(:use (:instance adts-closed-p-when-step-in-tables
                       (inh (inhabited-adts-fix inh)))))))

(defruledl adts-loop-invariant-p-when-none
  (implies (and (inhabited-adts-sound-p inh sigs)
                (not (consp (inhabited-adts-types valid inh))))
           (adts-loop-invariant-p types valid inh sigs (cons nil types)))
  :enable adts-loop-invariant-p)

; Where the place is not known to be valid,
; the types with values at valid places do not matter.

(defruledl adts-closed-p-when-same-invalid
  (implies (and (adts-closed-p types nil inh sigs)
                (equal (inhabited-adts->invalid inh2)
                       (inhabited-adts->invalid inh)))
           (adts-closed-p types nil inh2 sigs))
  :induct (len types)
  :enable (adts-closed-p inhabited-adts-types (:induction len))
  :hints ((and stable-under-simplificationp
               '(:use (:instance adt-inhabited-step-p-when-subtables
                       (type (car types))
                       (valid nil)
                       (inh inh2)
                       (inh2 inh))))))

;;;;;;;;;;;;;;;;;;;;

; The theorem.

(local
 (defmacro first-tables ()
   '(adts-inhabited-loop (adt-candidates)
                         nil
                         (make-inhabited-adts :valid nil :invalid nil)
                         sigs
                         (cons nil (adt-candidates)))))

(local
 (defmacro final-tables ()
   '(adts-inhabited-loop (adt-candidates)
                         t
                         (first-tables)
                         sigs
                         (cons nil (adt-candidates)))))

(defruledl first-tables-sound-and-closed
  (and (inhabited-adts-sound-p (first-tables) sigs)
       (adts-closed-p (adt-candidates) nil (first-tables) sigs)
       (equal (inhabited-adts->valid (first-tables)) nil))
  :use ((:instance adts-loop-invariant-p-when-none
         (types (adt-candidates))
         (valid nil)
         (inh (make-inhabited-adts :valid nil :invalid nil)))
        (:instance adts-inhabited-loop-sound-and-closed
         (types (adt-candidates))
         (valid nil)
         (inh (make-inhabited-adts :valid nil :invalid nil))
         (fuel (cons nil (adt-candidates)))))
  :enable inhabited-adts-types
  :expand ((inhabited-adts-sound-p '((valid) (invalid)) sigs)
           (type-list-has-values-p nil t sigs)
           (type-list-has-values-p nil nil sigs)))

(defruledl final-tables-sound-and-closed
  (and (inhabited-adts-sound-p (final-tables) sigs)
       (adts-closed-p (adt-candidates) t (final-tables) sigs)
       (adts-closed-p (adt-candidates) nil (final-tables) sigs))
  :use (first-tables-sound-and-closed
        (:instance adts-loop-invariant-p-when-none
         (types (adt-candidates))
         (valid t)
         (inh (first-tables)))
        (:instance adts-inhabited-loop-sound-and-closed
         (types (adt-candidates))
         (valid t)
         (inh (first-tables))
         (fuel (cons nil (adt-candidates))))
        (:instance adts-closed-p-when-same-invalid
         (types (adt-candidates))
         (inh (first-tables))
         (inh2 (final-tables))))
  :enable inhabited-adts-types)

(defrule inhabited-adts-correct-p-of-crate-inhabited-adts
  :short "The checker of patterns finds the struct and enumeration types
          that have values, at places known to be valid and at others."
  (inhabited-adts-correct-p (crate-inhabited-adts sigs) sigs)
  :use (final-tables-sound-and-closed
        (:instance inhabited-adts-correct-p-when-sound-and-closed
         (inh (final-tables))))
  :enable crate-inhabited-adts)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The checks of the range patterns.

(local
 (defthm-pattern-invalid-range-flag
   (defthm pattern-ranges-valid-p-iff-no-invalid-range
     (equal (pattern-ranges-valid-p pattern)
            (not (pattern-invalid-range pattern)))
     :flag pattern-invalid-range)
   (defthm pattern-no-top-alt-list-ranges-valid-p-iff-no-invalid-range
     (equal (pattern-no-top-alt-list-ranges-valid-p patterns)
            (not (pattern-no-top-alt-list-invalid-range patterns)))
     :flag pattern-no-top-alt-list-invalid-range)
   (defthm pattern-no-top-alt-ranges-valid-p-iff-no-invalid-range
     (equal (pattern-no-top-alt-ranges-valid-p pattern)
            (not (pattern-no-top-alt-invalid-range pattern)))
     :flag pattern-no-top-alt-invalid-range)
   (defthm pattern-list-ranges-valid-p-iff-no-invalid-range
     (equal (pattern-list-ranges-valid-p patterns)
            (not (pattern-list-invalid-range patterns)))
     :flag pattern-list-invalid-range)
   (defthm struct-pattern-field-list-ranges-valid-p-iff-no-invalid-range
     (equal (struct-pattern-field-list-ranges-valid-p fields)
            (not (struct-pattern-field-list-invalid-range fields)))
     :flag struct-pattern-field-list-invalid-range)
   :hints (("Goal"
            :expand ((pattern-ranges-valid-p pattern)
                     (pattern-invalid-range pattern)
                     (pattern-no-top-alt-list-ranges-valid-p patterns)
                     (pattern-no-top-alt-list-invalid-range patterns)
                     (pattern-no-top-alt-ranges-valid-p pattern)
                     (pattern-no-top-alt-invalid-range pattern)
                     (pattern-no-top-alt-option-ranges-valid-p
                      (rust$::identifier-pattern->subpattern pattern))
                     (pattern-list-ranges-valid-p patterns)
                     (pattern-list-invalid-range patterns)
                     (struct-pattern-field-list-ranges-valid-p fields)
                     (struct-pattern-field-list-invalid-range fields)
                     (struct-pattern-field-ranges-valid-p (car fields)))))))

(defthm-pattern-invalid-range-flag
  (defthm range-pattern-valid-p-of-pattern-invalid-range
    (implies (pattern-invalid-range pattern)
             (not (range-pattern-valid-p (pattern-invalid-range pattern))))
    :flag pattern-invalid-range)
  (defthm range-pattern-valid-p-of-pattern-no-top-alt-list-invalid-range
    (implies (pattern-no-top-alt-list-invalid-range patterns)
             (not (range-pattern-valid-p
                   (pattern-no-top-alt-list-invalid-range patterns))))
    :flag pattern-no-top-alt-list-invalid-range)
  (defthm range-pattern-valid-p-of-pattern-no-top-alt-invalid-range
    (implies (pattern-no-top-alt-invalid-range pattern)
             (not (range-pattern-valid-p
                   (pattern-no-top-alt-invalid-range pattern))))
    :flag pattern-no-top-alt-invalid-range)
  (defthm range-pattern-valid-p-of-pattern-list-invalid-range
    (implies (pattern-list-invalid-range patterns)
             (not (range-pattern-valid-p
                   (pattern-list-invalid-range patterns))))
    :flag pattern-list-invalid-range)
  (defthm range-pattern-valid-p-of-struct-pattern-field-list-invalid-range
    (implies (struct-pattern-field-list-invalid-range fields)
             (not (range-pattern-valid-p
                   (struct-pattern-field-list-invalid-range fields))))
    :flag struct-pattern-field-list-invalid-range)
  :hints (("Goal"
           :expand ((pattern-invalid-range pattern)
                    (pattern-no-top-alt-list-invalid-range patterns)
                    (pattern-no-top-alt-invalid-range pattern)
                    (pattern-list-invalid-range patterns)
                    (struct-pattern-field-list-invalid-range fields)))))

(defrule check-pattern-ranges-iff-not-ranges-valid
  :short "The checker of patterns reports a range pattern without values
          exactly when a pattern has one."
  (iff (check-pattern-ranges pattern)
       (not (pattern-ranges-valid-p pattern)))
  :enable check-pattern-ranges)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The checks of crates.

; The environments of typing keep the items of the crate:
; they add locals, loops, and the return type of the function.

(defrulel typing-env-items-of-env-add-locals
  (and (equal (typing-env->sigs (env-add-locals locals env))
              (typing-env->sigs env))
       (equal (typing-env->structs (env-add-locals locals env))
              (typing-env->structs env))
       (equal (typing-env->enums (env-add-locals locals env))
              (typing-env->enums env)))
  :induct (len locals)
  :enable (env-add-locals (:induction len)))

(defrulel typing-env-items-of-env-enter-breakable
  (and (equal (typing-env->sigs (env-enter-breakable label kind expected env))
              (typing-env->sigs env))
       (equal (typing-env->structs
               (env-enter-breakable label kind expected env))
              (typing-env->structs env))
       (equal (typing-env->enums (env-enter-breakable label kind expected env))
              (typing-env->enums env)))
  :enable env-enter-breakable)

(defrulel typing-env-items-of-conditions-env
  (and (equal (typing-env->sigs (conditions-env conditions typing env))
              (typing-env->sigs env))
       (equal (typing-env->structs (conditions-env conditions typing env))
              (typing-env->structs env))
       (equal (typing-env->enums (conditions-env conditions typing env))
              (typing-env->enums env)))
  :enable conditions-env)

(defrulel typing-env-items-of-statement-list-env
  (and (equal (typing-env->sigs (statement-list-env stmts env))
              (typing-env->sigs env))
       (equal (typing-env->structs (statement-list-env stmts env))
              (typing-env->structs env))
       (equal (typing-env->enums (statement-list-env stmts env))
              (typing-env->enums env)))
  :induct (statement-list-env stmts env)
  :enable statement-list-env)

(defrulel typing-env-items-of-function-param-list-env
  (b* (((mv & new-env) (function-param-list-env params env)))
    (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
         (equal (typing-env->structs new-env) (typing-env->structs env))
         (equal (typing-env->enums new-env) (typing-env->enums env))))
  :induct (function-param-list-env params env)
  :enable function-param-list-env)

; The typing of patterns depends only on the signatures of the environment:
; it is the same in the environment with those signatures and nothing else.

(local
 (define sigs-env ((sigs signaturesp))
   :returns (env typing-envp)
   :short "An environment with some signatures and nothing else."
   (make-typing-env :sigs sigs
                    :structs nil
                    :enums nil
                    :locals nil
                    :return-type (type-unit)
                    :breakables nil
                    :beyond-r0 nil)))

(defrulel typing-env->sigs-of-sigs-env
  (equal (typing-env->sigs (sigs-env sigs))
         (signatures-fix sigs))
  :enable sigs-env)

(defrulel path-in-expression-item-of-sigs-env
  (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
           (equal (path-in-expression-item path env)
                  (path-in-expression-item path
                                           (sigs-env (typing-env->sigs env)))))
  :enable (path-in-expression-item env-struct env-variant))

(local
 (defthm-pattern-binding-types-flag
   (defthm pattern-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-binding-types pattern type env)
                     (pattern-binding-types pattern
                                            type
                                            (sigs-env (typing-env->sigs env)))))
     :flag pattern-binding-types)
   (defthm pattern-no-top-alt-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-binding-types pattern type env)
                     (pattern-no-top-alt-binding-types
                      pattern
                      type
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-binding-types)
   (defthm pattern-no-top-alt-option-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-option-binding-types pattern? type env)
                     (pattern-no-top-alt-option-binding-types
                      pattern?
                      type
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-option-binding-types)
   (defthm tuple-pattern-list-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (tuple-pattern-list-binding-types patterns types env)
                     (tuple-pattern-list-binding-types
                      patterns
                      types
                      (sigs-env (typing-env->sigs env)))))
     :flag tuple-pattern-list-binding-types)
   (defthm slice-pattern-list-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (slice-pattern-list-binding-types patterns
                                                       elem
                                                       rest-type
                                                       env)
                     (slice-pattern-list-binding-types
                      patterns
                      elem
                      rest-type
                      (sigs-env (typing-env->sigs env)))))
     :flag slice-pattern-list-binding-types)
   (defthm struct-pattern-field-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (struct-pattern-field-binding-types field fields env)
                     (struct-pattern-field-binding-types
                      field
                      fields
                      (sigs-env (typing-env->sigs env)))))
     :flag struct-pattern-field-binding-types)
   (defthm struct-pattern-field-list-binding-types-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (struct-pattern-field-list-binding-types fields
                                                              item-fields
                                                              env)
                     (struct-pattern-field-list-binding-types
                      fields
                      item-fields
                      (sigs-env (typing-env->sigs env)))))
     :flag struct-pattern-field-list-binding-types)
   :hints (("Goal"
            :in-theory (enable pattern-binding-types
                               pattern-no-top-alt-binding-types
                               pattern-no-top-alt-option-binding-types
                               tuple-pattern-list-binding-types
                               slice-pattern-list-binding-types
                               struct-pattern-field-binding-types
                               struct-pattern-field-list-binding-types)))))

(defrulel pattern-no-top-alt-list-same-binding-types-p-of-sigs-env
  (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
           (equal (pattern-no-top-alt-list-same-binding-types-p patterns
                                                                locals
                                                                type
                                                                env)
                  (pattern-no-top-alt-list-same-binding-types-p
                   patterns
                   locals
                   type
                   (sigs-env (typing-env->sigs env)))))
  :induct (len patterns)
  :enable (pattern-no-top-alt-list-same-binding-types-p (:induction len)))

(local
 (defthm-pattern-typing-flag
   (defthm pattern-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-typing-p pattern type env)
                     (pattern-typing-p pattern
                                       type
                                       (sigs-env (typing-env->sigs env)))))
     :flag pattern-typing-p)
   (defthm pattern-no-top-alt-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-typing-p pattern type env)
                     (pattern-no-top-alt-typing-p
                      pattern
                      type
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-typing-p)
   (defthm pattern-no-top-alt-option-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-option-typing-p pattern? type env)
                     (pattern-no-top-alt-option-typing-p
                      pattern?
                      type
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-option-typing-p)
   (defthm pattern-no-top-alt-list-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-list-typing-p patterns type env)
                     (pattern-no-top-alt-list-typing-p
                      patterns
                      type
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-list-typing-p)
   (defthm tuple-pattern-list-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (tuple-pattern-list-typing-p patterns types env)
                     (tuple-pattern-list-typing-p
                      patterns
                      types
                      (sigs-env (typing-env->sigs env)))))
     :flag tuple-pattern-list-typing-p)
   (defthm slice-pattern-list-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (slice-pattern-list-typing-p patterns elem env)
                     (slice-pattern-list-typing-p
                      patterns
                      elem
                      (sigs-env (typing-env->sigs env)))))
     :flag slice-pattern-list-typing-p)
   (defthm struct-pattern-field-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (struct-pattern-field-typing-p field fields env)
                     (struct-pattern-field-typing-p
                      field
                      fields
                      (sigs-env (typing-env->sigs env)))))
     :flag struct-pattern-field-typing-p)
   (defthm struct-pattern-field-list-typing-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (struct-pattern-field-list-typing-p fields
                                                         item-fields
                                                         env)
                     (struct-pattern-field-list-typing-p
                      fields
                      item-fields
                      (sigs-env (typing-env->sigs env)))))
     :flag struct-pattern-field-list-typing-p)
   :hints (("Goal"
            :in-theory (enable pattern-typing-p
                               pattern-no-top-alt-typing-p
                               pattern-no-top-alt-option-typing-p
                               pattern-no-top-alt-list-typing-p
                               tuple-pattern-list-typing-p
                               slice-pattern-list-typing-p
                               struct-pattern-field-typing-p
                               struct-pattern-field-list-typing-p)))))

; So do the locals that patterns bind, and the values that they match.

(defrule pattern-typing-p-when-same-sigs
  :short "The typing of a pattern
          depends only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (pattern-typing-p pattern type env1)
                  (pattern-typing-p pattern type env2)))
  :rule-classes nil)

(defrule pattern-no-top-alt-typing-p-when-same-sigs
  :short "The typing of the pattern of a @('let') or of a parameter
          depends only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (pattern-no-top-alt-typing-p pattern type env1)
                  (pattern-no-top-alt-typing-p pattern type env2)))
  :rule-classes nil)

(defrule pattern-binding-types-when-same-sigs
  :short "The locals of a pattern
          depend only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (pattern-binding-types pattern type env1)
                  (pattern-binding-types pattern type env2)))
  :rule-classes nil)

(defrule pattern-no-top-alt-binding-types-when-same-sigs
  :short "The locals of the pattern of a @('let') or of a parameter
          depend only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (pattern-no-top-alt-binding-types pattern type env1)
                  (pattern-no-top-alt-binding-types pattern type env2)))
  :rule-classes nil)

(defrulel pattern-path-constructor-of-sigs-env
  (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
           (equal (pattern-path-constructor path env)
                  (pattern-path-constructor
                   path
                   (sigs-env (typing-env->sigs env)))))
  :enable pattern-path-constructor)

(local
 (defthm-pattern-matches-flag
   (defthm pattern-matches-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-matches-p pattern v env)
                     (pattern-matches-p pattern
                                        v
                                        (sigs-env (typing-env->sigs env)))))
     :flag pattern-matches-p)
   (defthm pattern-no-top-alt-list-matches-some-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-list-matches-some-p patterns v env)
                     (pattern-no-top-alt-list-matches-some-p
                      patterns
                      v
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-list-matches-some-p)
   (defthm pattern-no-top-alt-matches-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (pattern-no-top-alt-matches-p pattern v env)
                     (pattern-no-top-alt-matches-p
                      pattern
                      v
                      (sigs-env (typing-env->sigs env)))))
     :flag pattern-no-top-alt-matches-p)
   (defthm tuple-pattern-list-matches-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (tuple-pattern-list-matches-p patterns vs env)
                     (tuple-pattern-list-matches-p
                      patterns
                      vs
                      (sigs-env (typing-env->sigs env)))))
     :flag tuple-pattern-list-matches-p)
   (defthm slice-pattern-list-matches-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (slice-pattern-list-matches-p patterns vs env)
                     (slice-pattern-list-matches-p
                      patterns
                      vs
                      (sigs-env (typing-env->sigs env)))))
     :flag slice-pattern-list-matches-p)
   (defthm struct-pattern-field-matches-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (struct-pattern-field-matches-p field vs fields env)
                     (struct-pattern-field-matches-p
                      field
                      vs
                      fields
                      (sigs-env (typing-env->sigs env)))))
     :flag struct-pattern-field-matches-p)
   (defthm struct-pattern-field-list-matches-p-of-sigs-env
     (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
              (equal (struct-pattern-field-list-matches-p patterns
                                                          vs
                                                          fields
                                                          env)
                     (struct-pattern-field-list-matches-p
                      patterns
                      vs
                      fields
                      (sigs-env (typing-env->sigs env)))))
     :flag struct-pattern-field-list-matches-p)
   :hints (("Goal"
            :in-theory (enable pattern-matches-p
                               pattern-no-top-alt-list-matches-some-p
                               pattern-no-top-alt-matches-p
                               tuple-pattern-list-matches-p
                               slice-pattern-list-matches-p
                               struct-pattern-field-matches-p
                               struct-pattern-field-list-matches-p)))))

(defrulel pattern-list-matches-some-p-of-sigs-env
  (implies (syntaxp (not (and (consp env) (eq (car env) 'sigs-env))))
           (equal (pattern-list-matches-some-p patterns v env)
                  (pattern-list-matches-some-p
                   patterns
                   v
                   (sigs-env (typing-env->sigs env)))))
  :induct (len patterns)
  :enable (pattern-list-matches-some-p (:induction len)))

; A value of a type at a place known to be valid
; is also one at another place,
; so patterns that are exhaustive at any place are so at a valid one.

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
                                     value-list-of-type-p))))

(defrule patterns-exhaustive-p-at-valid-place
  :short "Patterns that are exhaustive at a place of either kind
          are exhaustive at a place known to hold a valid value."
  (implies (and (patterns-exhaustive-p patterns type valid env)
                (booleanp valid))
           (patterns-exhaustive-p patterns type t env))
  :use (:instance patterns-exhaustive-p-necc
                  (v (patterns-exhaustive-p-witness patterns type t env)))
  :cases (valid)
  :expand (patterns-exhaustive-p patterns type t env))

(defrule patterns-exhaustive-p-when-same-sigs
  :short "Whether patterns are exhaustive
          depends only on the signatures of the environment."
  (implies (equal (typing-env->sigs env1)
                  (typing-env->sigs env2))
           (equal (patterns-exhaustive-p patterns type valid env1)
                  (patterns-exhaustive-p patterns type valid env2)))
  :rule-classes nil
  :use ((:instance patterns-exhaustive-p-necc
                   (env env1)
                   (v (patterns-exhaustive-p-witness patterns
                                                     type
                                                     valid
                                                     env2)))
        (:instance patterns-exhaustive-p-necc
                   (env env2)
                   (v (patterns-exhaustive-p-witness patterns
                                                     type
                                                     valid
                                                     env1))))
  :enable patterns-exhaustive-p)

; The patterns that the typing of a crate gives types to.

(defrule pattern-list-typing-p-of-match-arm-list-unguarded-patterns
  :short "The patterns of the arms of a well-typed @('match')
          have the type of its scrutinee."
  (implies (and (match-arm-list-typing-p arms typings env type expected)
                (equal (typing-env->sigs env) (typing-env->sigs env2)))
           (pattern-list-typing-p (match-arm-list-unguarded-patterns arms)
                                  type
                                  env2))
  :induct (cdr-cdr-induct arms typings)
  :enable (match-arm-list-unguarded-patterns pattern-list-typing-p)
  :expand ((match-arm-list-typing-p arms typings env type expected)
           (match-arm-typing-p (car arms) (car typings) env type expected)))

(defrule pattern-list-typing-p-of-pattern-of-no-top-alt
  :short "The pattern of a @('let') or of a parameter has its type
          as a pattern with one alternative."
  (implies (and (pattern-no-top-alt-typing-p pattern type env)
                (equal (typing-env->sigs env) (typing-env->sigs env2)))
           (pattern-list-typing-p (list (pattern-of-no-top-alt pattern))
                                  type
                                  env2))
  :enable (pattern-list-typing-p pattern-of-no-top-alt)
  :expand ((:free (env) (pattern-typing-p (rust$::pattern (rust$::irr-node-info)
                                                          nil
                                                          (list pattern))
                                          type
                                          env))
           (:free (env) (pattern-no-top-alt-list-typing-p (list pattern)
                                                          type
                                                          env))
           (:free (env) (pattern-no-top-alt-list-typing-p nil type env))
           (:free (locals env) (pattern-no-top-alt-list-same-binding-types-p
                                nil
                                locals
                                type
                                env))))

; The checks of expressions, blocks, and statements, given their typings.

(local
 (define same-items-env-p ((env1 typing-envp) (env2 typing-envp))
   :returns (yes/no booleanp)
   :short "Check if two environments have the same items of the crate."
   (and (equal (typing-env->sigs env1) (typing-env->sigs env2))
        (equal (typing-env->structs env1) (typing-env->structs env2))
        (equal (typing-env->enums env1) (typing-env->enums env2)))))

(local
 (defthm-expression-typing-flag
   (defthm check-expression-patterns-iff-not-expression-patterns-p
     (implies (and (expression-typing-p expr typing env expected)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-expression-patterns expr
                                              (node-typing-fix typing)
                                              env2
                                              inh)
                   (not (expression-patterns-p expr
                                               (node-typing-fix typing)
                                               env2))))
     :flag expression-typing-p)
   (defthm check-expression-list-patterns-iff-not-expression-list-patterns-p
     (implies (and (expression-list-typing-p exprs typings env expecteds)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-expression-list-patterns exprs typings env2 inh)
                   (not (expression-list-patterns-p exprs typings env2))))
     :flag expression-list-typing-p)
   (defthm check-expression-list-patterns-when-array-elements
     (implies (and (array-element-list-typing-p exprs typings env expected hint)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-expression-list-patterns exprs typings env2 inh)
                   (not (expression-list-patterns-p exprs typings env2))))
     :flag array-element-list-typing-p)
   (defthm check-struct-expr-field-patterns-iff-not-patterns-p
     (implies (and (struct-expr-field-typing-p field typing env fields)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-struct-expr-field-patterns field
                                                     (node-typing-fix typing)
                                                     env2
                                                     inh)
                   (not (struct-expr-field-patterns-p field
                                                      (node-typing-fix typing)
                                                      env2))))
     :flag struct-expr-field-typing-p)
   (defthm check-struct-expr-field-list-patterns-iff-not-patterns-p
     (implies (and (struct-expr-field-list-typing-p fields
                                                    typings
                                                    env
                                                    item-fields)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-struct-expr-field-list-patterns fields
                                                          typings
                                                          env2
                                                          inh)
                   (not (struct-expr-field-list-patterns-p fields
                                                           typings
                                                           env2))))
     :flag struct-expr-field-list-typing-p)
   (defthm check-match-arm-patterns-iff-not-match-arm-patterns-p
     (implies (and (match-arm-typing-p arm typing env scrutinee-type expected)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-match-arm-patterns arm
                                             (node-typing-fix typing)
                                             env2
                                             inh)
                   (not (match-arm-patterns-p arm
                                              (node-typing-fix typing)
                                              env2))))
     :flag match-arm-typing-p)
   (defthm check-match-arm-list-patterns-iff-not-patterns-p
     (implies (and (match-arm-list-typing-p arms
                                            typings
                                            env
                                            scrutinee-type
                                            expected)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-match-arm-list-patterns arms typings env2 inh)
                   (not (match-arm-list-patterns-p arms typings env2))))
     :flag match-arm-list-typing-p)
   (defthm check-conditions-patterns-iff-not-conditions-patterns-p
     (implies (and (conditions-typing-p conditions typing env)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-conditions-patterns conditions
                                              (node-typing-fix typing)
                                              env2
                                              inh)
                   (not (conditions-patterns-p conditions
                                               (node-typing-fix typing)
                                               env2))))
     :flag conditions-typing-p)
   (defthm check-block-patterns-iff-not-block-patterns-p
     (implies (and (block-expression-typing-p block typing env expected label)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-block-patterns block
                                         (node-typing-fix typing)
                                         env2
                                         inh)
                   (not (block-patterns-p block
                                          (node-typing-fix typing)
                                          env2))))
     :flag block-expression-typing-p)
   (defthm check-statement-list-patterns-iff-not-patterns-p
     (implies (and (statement-list-typing-p stmts typings env)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-statement-list-patterns stmts typings env2 inh)
                   (not (statement-list-patterns-p stmts typings env2))))
     :flag statement-list-typing-p)
   (defthm check-statement-patterns-iff-not-statement-patterns-p
     (implies (and (statement-typing-p stmt typing env)
                   (same-items-env-p env env2)
                   (inhabited-adts-correct-p inh (typing-env->sigs env2)))
              (iff (check-statement-patterns stmt
                                             (node-typing-fix typing)
                                             env2
                                             inh)
                   (not (statement-patterns-p stmt
                                              (node-typing-fix typing)
                                              env2))))
     :flag statement-typing-p)
   :hints (("Goal"
            :in-theory (enable expression-typing-p
                               expression-list-typing-p
                               array-element-list-typing-p
                               struct-expr-field-typing-p
                               struct-expr-field-list-typing-p
                               match-arm-typing-p
                               match-arm-list-typing-p
                               conditions-typing-p
                               block-expression-typing-p
                               statement-list-typing-p
                               statement-typing-p
                               check-expression-patterns
                               check-expression-list-patterns
                               check-struct-expr-field-patterns
                               check-struct-expr-field-list-patterns
                               check-match-arm-patterns
                               check-match-arm-list-patterns
                               check-conditions-patterns
                               check-block-patterns
                               check-statement-list-patterns
                               check-statement-patterns
                               expression-patterns-p
                               expression-list-patterns-p
                               struct-expr-field-patterns-p
                               struct-expr-field-list-patterns-p
                               match-arm-patterns-p
                               match-arm-list-patterns-p
                               conditions-patterns-p
                               block-patterns-p
                               statement-list-patterns-p
                               statement-patterns-p
                               pattern-not-covered
                               pattern-irrefutable-p
                               same-items-env-p
                               part-0
                               part-1))
           (and stable-under-simplificationp
                '(:expand ((expression-typing-p expr typing env expected)))))))

; The checks of functions, items, and crates.

(defruledl check-function-param-list-patterns-iff-not-patterns-p
  (implies (and (mv-nth 0 (function-param-list-env params env))
                (same-items-env-p env env2)
                (inhabited-adts-correct-p inh (typing-env->sigs env2)))
           (iff (check-function-param-list-patterns params env2 inh)
                (not (function-param-list-patterns-p params env2))))
  :induct (function-param-list-env params env)
  :enable (function-param-list-env
           check-function-param-list-patterns
           function-param-list-patterns-p
           pattern-not-covered
           pattern-irrefutable-p
           same-items-env-p))

(defrule check-function-param-list-patterns-correct
  :short "The checker of patterns reports an error
          for the parameters of a function whose patterns have their types
          exactly when the judgment on these patterns does not hold."
  (implies (mv-nth 0 (function-param-list-env params env))
           (iff (check-function-param-list-patterns
                 params
                 env
                 (crate-inhabited-adts (typing-env->sigs env)))
                (not (function-param-list-patterns-p params env))))
  :use (:instance check-function-param-list-patterns-iff-not-patterns-p
                  (env2 env)
                  (inh (crate-inhabited-adts (typing-env->sigs env))))
  :enable same-items-env-p)

(defruledl check-function-patterns-iff-not-function-patterns-p
  (implies (and (function-typing-p item typing env)
                (same-items-env-p env env2)
                (inhabited-adts-correct-p inh (typing-env->sigs env2)))
           (iff (check-function-patterns item
                                         (node-typing-fix typing)
                                         env2
                                         inh)
                (not (function-patterns-p item
                                          (node-typing-fix typing)
                                          env2))))
  :use (:instance check-function-param-list-patterns-iff-not-patterns-p
        (params (rust$::function->parameters item)))
  :enable (function-typing-p
           check-function-patterns
           function-patterns-p
           same-items-env-p))

(defruledl check-item-list-patterns-iff-not-item-list-patterns-p
  (implies (and (item-list-typing-p items typings env)
                (same-items-env-p env env2)
                (inhabited-adts-correct-p inh (typing-env->sigs env2)))
           (iff (check-item-list-patterns items typings env2 inh)
                (not (item-list-patterns-p items typings env2))))
  :induct (cdr-cdr-induct items typings)
  :enable (item-list-typing-p
           item-typing-p
           check-item-list-patterns
           item-list-patterns-p
           part-0
           check-function-patterns-iff-not-function-patterns-p))

(defrule check-crate-patterns-iff-not-crate-patterns-p
  :short "The checker of patterns reports an error for a crate with typings
          exactly when the judgment on its patterns does not hold."
  (implies (crate-typing-p crate typings)
           (iff (check-crate-patterns crate typings)
                (not (crate-patterns-p crate typings))))
  :enable (crate-typing-p
           crate-typing-mode-p
           check-crate-patterns
           crate-patterns-p
           crate-env
           same-items-env-p
           signaturesp-when-result-not-error
           check-item-list-patterns-iff-not-item-list-patterns-p))
