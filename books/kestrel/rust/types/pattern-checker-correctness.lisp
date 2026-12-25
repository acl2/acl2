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
     the types that have values (see @(tsee type-has-value-p)).")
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
  :cases ((equal (+ p s) (len elems)))
  :hints (("Subgoal 2"
           :use (:instance dpat-list-matches-p-of-array-view-same-length
                 (arity (+ p s))
                 (vs (append (take p elems)
                             (nthcdr (- (len elems) s) elems))))
           :in-theory (enable array-view-values nfix))
          ("Subgoal 1"
           :use (:instance dpat-list-matches-p-of-array-view-same-length
                 (arity (+ p s))
                 (vs elems))
           :in-theory (enable array-view-values))))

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
             (equal (<= b n) (<= b rep))))
  :use (bound-agrees-with-floor bound-agrees-with-least-point)
  :enable integer-list-representative)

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
  :enable (bounds-agree-p (:induction len))
  :hints (("Subgoal *1/1"
           :use (:instance bound-agrees-with-representative
                 (b (car bounds))))))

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

(defruledl type-without-constructors-p-when-no-variants
  (implies (equal (type-kind type) :enum)
           (equal (type-without-constructors-p type sigs)
                  (not (consp (enum-variants (type-enum->name type) sigs)))))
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
        (:instance type-without-constructors-p-when-no-variants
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
        (:instance type-without-constructors-p-when-no-variants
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
