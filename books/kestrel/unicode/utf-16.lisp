; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-points")

(include-book "kestrel/bv/bvcat-def" :dir :system)
(include-book "kestrel/bv/slice-def" :dir :system)
(include-book "kestrel/fty/ubyte16-list" :dir :system)
(include-book "std/lists/prefixp" :dir :system)
(include-book "std/util/define-sk" :dir :system)

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ utf-16
  :parents (unicode)
  :short "The UTF-16 encoding form."
  :long
  (xdoc::topstring
   (xdoc::p
    "UTF-16 is the encoding form of the Unicode Standard
     that represents each scalar value
     by one or two 16-bit code units [Unicode, D91];
     UTF is short for Unicode Transformation Format.
     A scalar value up to @('#xFFFF')
     is one code unit with the same value.
     A scalar value from @('#x10000') to @('#x10FFFF')
     is a surrogate pair [Unicode, D75]:
     a high-surrogate code unit,
     from @('#xD800') to @('#xDBFF') [Unicode, D72],
     followed by a low-surrogate code unit,
     from @('#xDC00') to @('#xDFFF') [Unicode, D74].")
   (xdoc::p
    "A code unit [Unicode, D77] of UTF-16 is a value of 16 bits,
     that is, a value of the fixtype @(tsee acl2::ubyte16);
     a code unit sequence [Unicode, D78]
     is a value of the fixtype @(tsee acl2::ubyte16-list).
     A code unit sequence need not be well-formed:
     a Unicode 16-bit string [Unicode, D82]
     is any sequence of 16-bit code units.")
   (xdoc::p
    "The encoding of a scalar value,
     @(tsee utf-16-encode-scalar-value),
     follows Table 3-5 of [Unicode],
     which gives the bits of the code units
     in terms of the bits of the scalar value.
     Its executable code computes the same code units
     in the way that most implementations do;
     the guard proof shows that the two computations are equal.
     @(tsee utf-16-encode) encodes a list of scalar values.")
   (xdoc::p
    "A code unit sequence is well-formed [Unicode, D85, D87]
     if it follows the specification of UTF-16,
     that is, if it is the encoding of a list of scalar values.
     @(tsee utf-16-encoded-p) says this with a quantifier;
     @(tsee utf-16-well-formed-p) checks it
     by going through the code units once;
     a theorem in @(tsee utf-16-encoded-p) says that they are the same.")
   (xdoc::p
    "@(tsee utf-16-decode) turns code units into scalar values.
     On a well-formed sequence,
     it is the inverse of @(tsee utf-16-encode):
     decoding undoes encoding and encoding undoes decoding
     (see @(see utf-16-round-trips)).
     This also shows that the encoding is one-to-one,
     as [Unicode, D79] requires of every encoding form.
     The encoding is not onto [Unicode, D79]:
     an isolated surrogate code unit,
     that is, one that is not part of a surrogate pair,
     is ill-formed [Unicode, D91].
     @(tsee utf-16-decode) replaces each isolated surrogate code unit
     by U+FFFD REPLACEMENT CHARACTER.
     This is the practice of U+FFFD Substitution of Maximal Subparts
     of [Unicode, Section 3.9.6]:
     see @(see utf-16-substitution).")
   (xdoc::p
    "Facts about how the decoder and the encoder
     go with concatenation are in @(see utf-16-concatenation);
     examples from [Unicode, Section 3.9] are in
     @(see utf-16-examples)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about 16-bit values and surrogates.

(defrulel natp-when-ubyte16p
  (implies (acl2::ubyte16p x)
           (natp x))
  :rule-classes :compound-recognizer
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel ubyte16p-upper-bound
  (implies (acl2::ubyte16p x)
           (< x #x10000))
  :rule-classes :forward-chaining
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel ubyte16p-when-natp-and-below
  (implies (and (natp x)
                (< x #x10000))
           (acl2::ubyte16p x))
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel scalar-value-p-when-ubyte16p-and-not-surrogate
  (implies (and (acl2::ubyte16p x)
                (not (high-surrogatep x))
                (not (low-surrogatep x)))
           (scalar-value-p x))
  :enable (scalar-value-p-alt-def high-surrogatep low-surrogatep)
  :disable scalar-value-p)

(defrulel not-surrogate-when-scalar-value-p-and-below
  (implies (and (scalar-value-p x)
                (< x #x10000))
           (and (not (high-surrogatep x))
                (not (low-surrogatep x))))
  :enable (scalar-value-p-alt-def high-surrogatep low-surrogatep)
  :disable scalar-value-p)

(defrulel scalar-value-fix-upper-bound
  (<= (scalar-value-fix sv) #x10FFFF)
  :rule-classes :linear
  :enable (scalar-value-fix scalar-value-p code-point-p))

(defrulel ubyte16p-when-high-surrogatep
  (implies (and (natp x)
                (high-surrogatep x))
           (acl2::ubyte16p x))
  :enable high-surrogatep)

(defrulel ubyte16p-when-low-surrogatep
  (implies (and (natp x)
                (low-surrogatep x))
           (acl2::ubyte16p x))
  :enable low-surrogatep)

(defrulel not-low-surrogatep-when-high-surrogatep
  (implies (high-surrogatep x)
           (not (low-surrogatep x)))
  :enable (high-surrogatep low-surrogatep))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-high-surrogate ((sv scalar-value-p))
  :guard (<= #x10000 sv)
  :returns (unit natp :rule-classes :type-prescription)
  :short "The high-surrogate code unit
          of the UTF-16 encoding of a scalar value
          from @('#x10000') to @('#x10FFFF')
          [Unicode, Table 3-5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Table 3-5 of [Unicode] writes
     the 21 bits of such a scalar value as
     @('000uuuuuxxxxxxxxxxxxxxxx'),
     and the high-surrogate code unit as
     @('110110wwwwxxxxxx'),
     where @('wwww') is @('uuuuu') minus 1
     and @('xxxxxx') are the bits 15 to 10 of the scalar value.
     The function @('acl2::slice') of @('[books]/kestrel/bv')
     takes a range of bits,
     and the function @('acl2::bvcat') of the same library
     puts bits side by side."))
  (b* ((sv (scalar-value-fix sv))
       (uuuuu (acl2::slice 20 16 sv))
       (wwww (- uuuuu 1))
       (xxxxxx (acl2::slice 15 10 sv)))
    (acl2::bvcat 6 #b110110
                 10 (acl2::bvcat 4 wwww 6 xxxxxx)))
  :guard-hints (("Goal" :in-theory (enable natp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-low-surrogate ((sv scalar-value-p))
  :guard (<= #x10000 sv)
  :returns (unit natp :rule-classes :type-prescription)
  :short "The low-surrogate code unit
          of the UTF-16 encoding of a scalar value
          from @('#x10000') to @('#x10FFFF')
          [Unicode, Table 3-5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Table 3-5 of [Unicode] writes
     the 21 bits of such a scalar value as
     @('000uuuuuxxxxxxxxxxxxxxxx'),
     and the low-surrogate code unit as
     @('110111xxxxxxxxxx'),
     where @('xxxxxxxxxx') are the bits 9 to 0 of the scalar value."))
  (b* ((sv (scalar-value-fix sv))
       (xxxxxxxxxx (acl2::slice 9 0 sv)))
    (acl2::bvcat 6 #b110111 10 xxxxxxxxxx))
  :guard-hints (("Goal" :in-theory (enable natp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

; We prove the facts about the surrogates that we need
; by checking them on each scalar value from #x10000 to #x10FFFF,
; and on each pair of a high and a low surrogate.

(local
 (define supplementary-ok ((sv natp))
   :verify-guards nil
   :hooks nil
   (b* ((high (utf-16-high-surrogate sv))
        (low (utf-16-low-surrogate sv)))
     (and (equal high (logior #xD800 (ash (- sv #x10000) -10)))
          (equal low (logior #xDC00 (logand sv #x3FF)))
          (high-surrogatep high)
          (low-surrogatep low)
          (equal (acl2::combine-utf-16-surrogates high low) sv)))))

(local
 (std::deflist supplementary-ok-listp (x)
   (supplementary-ok x)
   :verify-guards nil))

(local (comp t)) ; Compile the checks before running them on a million values.

(defrulel supplementary-ok-listp-of-integers-from-to
  (supplementary-ok-listp (integers-from-to #x10000 #x10FFFF))
  :enable ((:e integers-from-to)))

(defrulel supplementary-ok-when-in-range
  (implies (and (natp sv)
                (<= #x10000 sv)
                (<= sv #x10FFFF))
           (supplementary-ok sv))
  :disable ((:e integers-from-to))
  :use (:instance supplementary-ok-when-member-equal-of-supplementary-ok-listp
                  (acl2::a sv)
                  (x (integers-from-to #x10000 #x10FFFF))))

(local
 (define pair-ok ((high natp) (low natp))
   :verify-guards nil
   :hooks nil
   (b* ((sv (acl2::combine-utf-16-surrogates high low)))
     (and (<= #x10000 sv)
          (equal (utf-16-high-surrogate sv) high)
          (equal (utf-16-low-surrogate sv) low)))))

(local
 (std::deflist pair-ok-listp (x high)
   (pair-ok high x)
   :verify-guards nil))

(local
 (define high-ok ((high natp))
   :verify-guards nil
   :hooks nil
   (pair-ok-listp (integers-from-to #xDC00 #xDFFF) high)))

(local
 (std::deflist high-ok-listp (x)
   (high-ok x)
   :verify-guards nil))

(local (comp t)) ; Compile the checks before running them on a million pairs.

(defrulel high-ok-listp-of-integers-from-to
  (high-ok-listp (integers-from-to #xD800 #xDBFF))
  :enable ((:e integers-from-to)))

(defrulel pair-ok-when-surrogates
  (implies (and (natp high)
                (natp low)
                (high-surrogatep high)
                (low-surrogatep low))
           (pair-ok high low))
  :enable (high-surrogatep low-surrogatep high-ok)
  :disable ((:e integers-from-to))
  :use ((:instance high-ok-when-member-equal-of-high-ok-listp
                   (acl2::a high)
                   (x (integers-from-to #xD800 #xDBFF)))
        (:instance pair-ok-when-member-equal-of-pair-ok-listp
                   (acl2::a low)
                   (x (integers-from-to #xDC00 #xDFFF)))))

;;;;;;;;;;;;;;;;;;;;

; The facts that the checks give, in a form for rewriting.

(defrulel supplementary-facts
  (implies (<= #x10000 (scalar-value-fix sv))
           (and (high-surrogatep (utf-16-high-surrogate sv))
                (low-surrogatep (utf-16-low-surrogate sv))
                (equal (acl2::combine-utf-16-surrogates
                        (utf-16-high-surrogate sv)
                        (utf-16-low-surrogate sv))
                       (scalar-value-fix sv))))
  :enable (supplementary-ok scalar-value-p code-point-p)
  :disable (supplementary-ok-when-in-range
            supplementary-ok-when-member-equal-of-supplementary-ok-listp)
  :use (:instance supplementary-ok-when-in-range
                  (sv (scalar-value-fix sv))))

(defruledl surrogates-as-most-implementations-compute-them
  (implies (and (scalar-value-p sv)
                (<= #x10000 sv))
           (and (equal (utf-16-high-surrogate sv)
                       (logior #xD800 (ash (- sv #x10000) -10)))
                (equal (utf-16-low-surrogate sv)
                       (logior #xDC00 (logand sv #x3FF)))))
  :enable (supplementary-ok scalar-value-p code-point-p)
  :disable (supplementary-ok-when-in-range
            supplementary-ok-when-member-equal-of-supplementary-ok-listp)
  :use supplementary-ok-when-in-range)

(defrulel pair-facts
  (implies (and (natp high)
                (natp low)
                (high-surrogatep high)
                (low-surrogatep low))
           (and (<= #x10000 (acl2::combine-utf-16-surrogates high low))
                (equal (utf-16-high-surrogate
                        (acl2::combine-utf-16-surrogates high low))
                       high)
                (equal (utf-16-low-surrogate
                        (acl2::combine-utf-16-surrogates high low))
                       low)))
  :enable pair-ok
  :disable (pair-ok-when-surrogates
            pair-ok-when-member-equal-of-pair-ok-listp)
  :use pair-ok-when-surrogates)

(defrulel scalar-value-p-of-combine-utf-16-surrogates
  (implies (and (natp high)
                (natp low)
                (high-surrogatep high)
                (low-surrogatep low))
           (scalar-value-p (acl2::combine-utf-16-surrogates high low)))
  :enable (scalar-value-p-alt-def)
  :disable (scalar-value-p pair-facts)
  :use pair-facts)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-encode-scalar-value ((sv scalar-value-p))
  :returns (units acl2::ubyte16-listp
                  :hints (("Goal" :in-theory (enable acl2::ubyte16-listp
                                                     high-surrogatep
                                                     low-surrogatep)
                           :cases ((< (scalar-value-fix sv) #x10000)))))
  :short "Encode a scalar value in UTF-16 [Unicode, D91, Table 3-5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Table 3-5 of [Unicode] gives the bits of the code units
     in terms of the bits of the scalar value:")
   (xdoc::codeblock
    "Scalar value                UTF-16"
    "xxxxxxxxxxxxxxxx            xxxxxxxxxxxxxxxx"
    "000uuuuuxxxxxxxxxxxxxxxx    110110wwwwxxxxxx 110111xxxxxxxxxx")
   (xdoc::p
    "where @('wwww') is @('uuuuu') minus 1.
     The first row is for the scalar values up to @('#xFFFF'),
     the second for those from @('#x10000') to @('#x10FFFF').
     The logical definition follows the table:
     the two code units of the second row are
     @(tsee utf-16-high-surrogate) and @(tsee utf-16-low-surrogate).")
   (xdoc::p
    "The executable code computes the code units of the second row
     as most implementations do:
     it subtracts @('#x10000') from the scalar value,
     which leaves 20 bits,
     and puts the upper 10 bits in the high surrogate
     and the lower 10 bits in the low surrogate
     [Unicode, Section 3.9.2].
     The guard proof shows that the two computations are equal,
     by checking them on each scalar value
     from @('#x10000') to @('#x10FFFF')."))
  (b* ((sv (mbe :logic (scalar-value-fix sv) :exec sv)))
    (if (< sv #x10000)
        (list sv)
      (mbe :logic (list (utf-16-high-surrogate sv)
                        (utf-16-low-surrogate sv))
           :exec (list (logior #xD800 (ash (- sv #x10000) -10))
                       (logior #xDC00 (logand sv #x3FF))))))
  :guard-hints
  (("Goal"
    :in-theory (enable surrogates-as-most-implementations-compute-them)))
  :hooks (:fix)

  ///

  (defrule consp-of-utf-16-encode-scalar-value
    (consp (utf-16-encode-scalar-value sv))
    :rule-classes :type-prescription)

  (defrule len-of-utf-16-encode-scalar-value
    (equal (len (utf-16-encode-scalar-value sv))
           (if (< (scalar-value-fix sv) #x10000) 1 2))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-encode-loop ((svs scalar-value-listp)
                            (acc acl2::ubyte16-listp))
  :returns (units acl2::ubyte16-listp)
  :parents (utf-16-encode)
  :short "Tail-recursive code of @(tsee utf-16-encode)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This puts the code units in front of @('acc'),
     in the reverse order."))
  (if (endp svs)
      (acl2::ubyte16-list-fix acc)
    (utf-16-encode-loop (cdr svs)
                        (revappend (utf-16-encode-scalar-value (car svs))
                                   (acl2::ubyte16-list-fix acc))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-encode ((svs scalar-value-listp))
  :returns (units acl2::ubyte16-listp)
  :short "Encode a list of scalar values in UTF-16 [Unicode, D91]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code units of the scalar values one after the other.
     The executable code is tail-recursive:
     see @(tsee utf-16-encode-loop)."))
  (mbe :logic (if (endp svs)
                  nil
                (append (utf-16-encode-scalar-value (car svs))
                        (utf-16-encode (cdr svs))))
       :exec (rev (utf-16-encode-loop svs nil)))
  :verify-guards nil
  :hooks (:fix)

  ///

  (defrule utf-16-encode-of-nil
    (equal (utf-16-encode nil) nil))

  (defrule utf-16-encode-of-cons
    (equal (utf-16-encode (cons sv svs))
           (append (utf-16-encode-scalar-value sv)
                   (utf-16-encode svs))))

  (defrule utf-16-encode-loop-is-revappend-of-utf-16-encode
    (equal (utf-16-encode-loop svs acc)
           (revappend (utf-16-encode svs)
                      (acl2::ubyte16-list-fix acc)))
    :induct (utf-16-encode-loop svs acc)
    :enable (utf-16-encode-loop))

  (verify-guards utf-16-encode
    :hints (("Goal" :expand ((utf-16-encode svs))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-well-formed-p ((units acl2::ubyte16-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-16 code unit sequence is well-formed
          [Unicode, D85, D87]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that each high-surrogate code unit
     is followed by a low-surrogate code unit,
     and that each low-surrogate code unit
     follows a high-surrogate code unit.
     The theorem @('utf-16-encoded-p-is-utf-16-well-formed-p')
     in @(see utf-16-encoded-p) says that
     this is the same as being the encoding of a list of scalar values."))
  (b* (((when (endp units)) t)
       (unit (acl2::ubyte16-fix (car units)))
       ((when (and (high-surrogatep unit)
                   (consp (cdr units))
                   (low-surrogatep (acl2::ubyte16-fix (cadr units)))))
        (utf-16-well-formed-p (cddr units)))
       ((when (or (high-surrogatep unit)
                  (low-surrogatep unit)))
        nil))
    (utf-16-well-formed-p (cdr units)))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable natp)))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-16-well-formed-p units)
                         :in-theory (enable utf-16-well-formed-p
                                            acl2::ubyte16-list-fix)))))

  ///

  (defrule utf-16-well-formed-p-of-nil
    (utf-16-well-formed-p nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-decode-loop ((units acl2::ubyte16-listp)
                            (acc scalar-value-listp))
  :returns (svs scalar-value-listp)
  :parents (utf-16-decode)
  :short "Tail-recursive code of @(tsee utf-16-decode)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This puts the scalar values in front of @('acc'),
     in the reverse order."))
  (b* (((when (endp units)) (scalar-value-list-fix acc))
       (unit (acl2::ubyte16-fix (car units)))
       ((when (and (high-surrogatep unit)
                   (consp (cdr units))
                   (low-surrogatep (acl2::ubyte16-fix (cadr units)))))
        (utf-16-decode-loop
         (cddr units)
         (cons (acl2::combine-utf-16-surrogates unit
                                                (acl2::ubyte16-fix
                                                 (cadr units)))
               acc)))
       ((when (or (high-surrogatep unit)
                  (low-surrogatep unit)))
        (utf-16-decode-loop (cdr units) (cons #xFFFD acc))))
    (utf-16-decode-loop (cdr units) (cons unit acc)))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable natp)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-16-decode ((units acl2::ubyte16-listp))
  :returns (svs scalar-value-listp)
  :short "Decode a UTF-16 code unit sequence into scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "A high-surrogate code unit followed by a low-surrogate code unit
     is a surrogate pair,
     which stands for the scalar value
     that @('acl2::combine-utf-16-surrogates')
     (in @('[books]/kestrel/unicode-light/surrogates')) computes.
     Any other surrogate code unit is isolated:
     it has no interpretation on its own [Unicode, Section 3.8],
     and it is replaced by U+FFFD REPLACEMENT CHARACTER.
     Every other code unit is a scalar value by itself.")
   (xdoc::p
    "On well-formed code unit sequences,
     this is the inverse of @(tsee utf-16-encode);
     on the others, this is the practice of
     U+FFFD Substitution of Maximal Subparts:
     see @(see utf-16-substitution).")
   (xdoc::p
    "The executable code is tail-recursive:
     see @(tsee utf-16-decode-loop)."))
  (mbe :logic
       (b* (((when (endp units)) nil)
            (unit (acl2::ubyte16-fix (car units)))
            ((when (and (high-surrogatep unit)
                        (consp (cdr units))
                        (low-surrogatep (acl2::ubyte16-fix (cadr units)))))
             (cons (acl2::combine-utf-16-surrogates
                    unit (acl2::ubyte16-fix (cadr units)))
                   (utf-16-decode (cddr units))))
            ((when (or (high-surrogatep unit)
                       (low-surrogatep unit)))
             (cons #xFFFD (utf-16-decode (cdr units)))))
         (cons unit (utf-16-decode (cdr units))))
       :exec (rev (utf-16-decode-loop units nil)))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards nil
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-16-decode units)
                         :in-theory (enable utf-16-decode
                                            acl2::ubyte16-list-fix)))))

  ///

  (defrule utf-16-decode-of-nil
    (equal (utf-16-decode nil) nil))

  (defrule consp-of-utf-16-decode
    (equal (consp (utf-16-decode units))
           (consp units))
    :expand ((utf-16-decode units)))

  (defrule utf-16-decode-loop-is-revappend-of-utf-16-decode
    (equal (utf-16-decode-loop units acc)
           (revappend (utf-16-decode units)
                      (scalar-value-list-fix acc)))
    :induct (utf-16-decode-loop units acc)
    :enable (utf-16-decode-loop utf-16-decode))

  (verify-guards utf-16-decode
    :hints (("Goal" :expand ((utf-16-decode units))
             :in-theory (enable natp)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lemmas about the code units of one scalar value.

(defrulel utf-16-decode-of-append-utf-16-encode-scalar-value
  (equal (utf-16-decode (append (utf-16-encode-scalar-value sv) units))
         (cons (scalar-value-fix sv) (utf-16-decode units)))
  :enable (utf-16-encode-scalar-value utf-16-decode))

(defrulel utf-16-well-formed-p-of-append-utf-16-encode-scalar-value
  (equal (utf-16-well-formed-p
          (append (utf-16-encode-scalar-value sv) units))
         (utf-16-well-formed-p units))
  :enable (utf-16-encode-scalar-value utf-16-well-formed-p))

(defrulel utf-16-encode-scalar-value-of-combine-utf-16-surrogates
  (implies (and (natp high)
                (natp low)
                (high-surrogatep high)
                (low-surrogatep low))
           (equal (utf-16-encode-scalar-value
                   (acl2::combine-utf-16-surrogates high low))
                  (list high low)))
  :enable utf-16-encode-scalar-value)

(defrulel utf-16-encode-scalar-value-when-not-surrogate
  (implies (and (acl2::ubyte16p unit)
                (not (high-surrogatep unit))
                (not (low-surrogatep unit)))
           (equal (utf-16-encode-scalar-value unit)
                  (list unit)))
  :enable utf-16-encode-scalar-value)

(defrulel utf-16-decode-of-utf-16-encode-scalar-value
  (equal (utf-16-decode (utf-16-encode-scalar-value sv))
         (list (scalar-value-fix sv)))
  :enable (utf-16-encode-scalar-value utf-16-decode))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-16-round-trips
  :short "Decoding undoes encoding,
          and encoding undoes the decoding of a well-formed sequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem implies that the encoding is one-to-one
     [Unicode, D79].
     The last two theorems are that property,
     for lists of scalar values and for single scalar values:
     two lists, or two scalar values, have the same encoding
     only if they are the same."))

  (defrule utf-16-decode-of-utf-16-encode
    (equal (utf-16-decode (utf-16-encode svs))
           (scalar-value-list-fix svs))
    :induct (len svs)
    :enable (utf-16-encode scalar-value-list-fix len))

  (defrule utf-16-well-formed-p-of-utf-16-encode
    (utf-16-well-formed-p (utf-16-encode svs))
    :induct (len svs)
    :enable (utf-16-encode len))

  (defrule utf-16-encode-of-utf-16-decode
    (implies (utf-16-well-formed-p units)
             (equal (utf-16-encode (utf-16-decode units))
                    (acl2::ubyte16-list-fix units)))
    :induct (utf-16-decode units)
    :enable (utf-16-decode utf-16-well-formed-p acl2::ubyte16-list-fix))

  (defrule equal-of-utf-16-encode
    (equal (equal (utf-16-encode svs1) (utf-16-encode svs2))
           (scalar-value-list-equiv svs1 svs2))
    :use ((:instance utf-16-decode-of-utf-16-encode (svs svs1))
          (:instance utf-16-decode-of-utf-16-encode (svs svs2)))
    :disable utf-16-decode-of-utf-16-encode)

  (defrule equal-of-utf-16-encode-scalar-value
    (equal (equal (utf-16-encode-scalar-value sv1)
                  (utf-16-encode-scalar-value sv2))
           (scalar-value-equiv sv1 sv2))
    :hints (("Goal" :cases ((scalar-value-equiv sv1 sv2)))
            ("Subgoal 1" :expand ((utf-16-encode-scalar-value sv1)
                                  (utf-16-encode-scalar-value sv2)))
            ("Subgoal 2"
             :use ((:instance utf-16-decode-of-utf-16-encode-scalar-value
                              (sv sv1))
                   (:instance utf-16-decode-of-utf-16-encode-scalar-value
                              (sv sv2)))
             :in-theory (disable
                         utf-16-decode-of-utf-16-encode-scalar-value)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-16-encoded-p ((units acl2::ubyte16-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-16 code unit sequence is
          the encoding of a list of scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code unit sequence is well-formed
     if and only if it follows the specification of UTF-16
     [Unicode, D85, D87],
     that is, of the mapping from scalar values to code units
     [Unicode, D79, D91],
     which is @(tsee utf-16-encode-scalar-value).
     A well-formed code unit sequence is a sequence of
     minimal well-formed code unit subsequences [Unicode, D85a],
     each of which is the encoding of one scalar value.
     So a code unit sequence is well-formed
     if and only if it is the encoding of a list of scalar values,
     which is what this predicate says.")
   (xdoc::p
    "This predicate is not executable, because of the quantifier.
     The theorem @('utf-16-encoded-p-is-utf-16-well-formed-p')
     says that @(tsee utf-16-well-formed-p) checks the same.
     The theorem @('utf-16-encoded-p-witness-is-utf-16-decode')
     says that the scalar values that the quantifier finds
     are those that @(tsee utf-16-decode) gives:
     the decoder is the reverse mapping
     that [Unicode, D79] says can always be derived."))
  (exists (svs)
          (and (scalar-value-listp svs)
               (equal (utf-16-encode svs)
                      (acl2::ubyte16-list-fix units))))

  ///

  (defrule utf-16-encoded-p-witness-is-utf-16-decode
    (implies (utf-16-encoded-p units)
             (equal (utf-16-encoded-p-witness units)
                    (utf-16-decode units)))
    :enable utf-16-encoded-p
    :use (:instance utf-16-decode-of-utf-16-encode
                    (svs (utf-16-encoded-p-witness units)))
    :disable utf-16-decode-of-utf-16-encode)

  (defrule utf-16-encoded-p-is-utf-16-well-formed-p
    (equal (utf-16-encoded-p units)
           (utf-16-well-formed-p units))
    :use ((:instance utf-16-encoded-p-suff
                     (svs (utf-16-decode units)))
          (:instance utf-16-well-formed-p-of-utf-16-encode
                     (svs (utf-16-encoded-p-witness units))))
    :enable utf-16-encoded-p
    :disable (utf-16-encoded-p-suff
              utf-16-well-formed-p-of-utf-16-encode
              utf-16-encoded-p-witness-is-utf-16-decode)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-16-concatenation
  :short "How UTF-16 encoding and decoding go with concatenation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The encoding of a concatenation of lists of scalar values
     is the concatenation of their encodings.
     The concatenation of two well-formed code unit sequences
     is well-formed,
     and the decoding of a concatenation
     whose first part is well-formed
     is the concatenation of the decodings.
     The concatenation of two ill-formed code unit sequences
     may be well-formed:
     see the example in @(see utf-16-examples)."))

  (defrule utf-16-encode-of-append
    (equal (utf-16-encode (append svs1 svs2))
           (append (utf-16-encode svs1) (utf-16-encode svs2)))
    :induct (len svs1)
    :enable (utf-16-encode len))

  (defrule utf-16-well-formed-p-of-append
    (implies (and (utf-16-well-formed-p units1)
                  (utf-16-well-formed-p units2))
             (utf-16-well-formed-p (append units1 units2)))
    :induct (utf-16-well-formed-p units1)
    :enable utf-16-well-formed-p)

  (defrule utf-16-decode-of-append
    (implies (utf-16-well-formed-p units1)
             (equal (utf-16-decode (append units1 units2))
                    (append (utf-16-decode units1) (utf-16-decode units2))))
    :induct (utf-16-decode units1)
    :enable (utf-16-decode utf-16-well-formed-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-16-examples
  :short "Examples of UTF-16 from [Unicode, Section 3.9]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is the example of D91 and of Table 3-4:
     the code points U+004D, U+0430, U+4E8C and U+10302
     are encoded as five code units,
     the last two of which are the surrogate pair of U+10302.
     The second theorem is the example of D89:
     each of two code unit sequences is ill-formed,
     but their concatenation is well-formed.
     The third theorem says that
     an isolated surrogate code unit is ill-formed [Unicode, D91],
     so that the encoding is not onto [Unicode, D79]."))

  (defrule utf-16-encode-example
    (equal (utf-16-encode '(#x004D #x0430 #x4E8C #x10302))
           '(#x004D #x0430 #x4E8C #xD800 #xDF02))
    :rule-classes nil)

  (defrule utf-16-concatenation-example
    (and (not (utf-16-well-formed-p '(#x004D #xD800)))
         (not (utf-16-well-formed-p '(#xDF02 #x004D)))
         (utf-16-well-formed-p (append '(#x004D #xD800) '(#xDF02 #x004D))))
    :rule-classes nil)

  (defrule utf-16-isolated-surrogate-example
    (implies (and (acl2::ubyte16p unit)
                  (or (high-surrogatep unit)
                      (low-surrogatep unit)))
             (not (utf-16-encoded-p (list unit))))
    :rule-classes nil
    :enable utf-16-well-formed-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ utf-16-substitution
  :short "U+FFFD Substitution of Maximal Subparts in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "A process that interprets a code unit sequence
     must not interpret its ill-formed subsequences as characters
     [Unicode, D89, C10].
     [Unicode, Section 3.9.6] describes how many implementations
     go on after an ill-formed subsequence:
     whenever the conversion of a code unit sequence
     reaches an unconvertible offset,
     it replaces the maximal subpart at that offset
     by one U+FFFD REPLACEMENT CHARACTER,
     and proceeds at the offset just after the maximal subpart.
     The Standard says that this practice
     can be trivially applied to UTF-16.")
   (xdoc::p
    "We formalize the definitions of that section,
     D93a and D93b,
     with quantifiers over the well-formed code unit sequences,
     as @(tsee utf-16-encoded-p) gives them,
     and the conversion, @(tsee utf-16-substitute-maximal-subparts),
     in terms of them.
     An offset in a code unit sequence is represented by
     the code units from that offset to the end.
     None of these functions is executable.")
   (xdoc::p
    "The theorem
     @('utf-16-substitute-maximal-subparts-is-utf-16-decode')
     says that @(tsee utf-16-decode) does what they say.
     The other theorems say what this means for UTF-16:
     an offset is unconvertible exactly where
     an isolated surrogate code unit starts,
     and the maximal subpart there is that code unit alone."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-16-starts-with-scalar-value-p ((units acl2::ubyte16-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-16 code unit sequence starts with
          a minimal well-formed code unit subsequence [Unicode, D85a]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A minimal well-formed code unit subsequence
     is a well-formed code unit sequence
     that maps to a single scalar value [Unicode, D85a],
     that is, the encoding of a scalar value.
     The function @('utf-16-first-scalar-value')
     gives the scalar value, when there is one."))
  (exists (sv)
          (and (scalar-value-p sv)
               (acl2::prefixp (utf-16-encode-scalar-value sv)
                              (acl2::ubyte16-list-fix units))))
  :skolem-name utf-16-first-scalar-value)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-16-unconvertible-p ((units acl2::ubyte16-listp))
  :returns (yes/no booleanp)
  :short "Check if the offset where some UTF-16 code units start
          is unconvertible [Unicode, D93a]."
  :long
  (xdoc::topstring
   (xdoc::p
    "An offset is unconvertible if
     no code unit subsequence starting at that offset is well-formed.
     The code units from the offset to the end are @('units').
     A code unit subsequence starting at the offset
     is @('(take k units)')
     for some @('k') from 1 to the length of @('units'):
     a code unit sequence has at least one code unit [Unicode, D78]."))
  (forall (k)
          (implies (and (posp k)
                        (<= k (len units)))
                   (not (utf-16-encoded-p (take k units)))))
  :guard-hints (("Goal" :in-theory (enable nfix posp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-16-well-formed-prefix-p ((units acl2::ubyte16-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-16 code unit sequence is
          the initial subsequence of a well-formed code unit sequence
          [Unicode, D93b]."
  (exists (svs)
          (and (scalar-value-listp svs)
               (acl2::prefixp (acl2::ubyte16-list-fix units)
                              (utf-16-encode svs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-maximal-subpart-length-loop ((units acl2::ubyte16-listp)
                                            (k natp))
  :guard (<= k (len units))
  :returns (length posp :rule-classes :type-prescription)
  :short "The largest @('n') from 1 to @('k')
          such that @('n') is 1
          or the first @('n') code units
          are the initial subsequence of a well-formed sequence."
  (b* ((k (nfix k)))
    (cond ((<= k 1) 1)
          ((utf-16-well-formed-prefix-p (take k units)) k)
          (t (utf-16-maximal-subpart-length-loop units (1- k)))))
  :measure (nfix k)
  :hints (("Goal" :in-theory (enable nfix o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-maximal-subpart-length ((units acl2::ubyte16-listp))
  :returns (length posp :rule-classes :type-prescription)
  :short "The length of the maximal subpart of an ill-formed subsequence
          at an offset [Unicode, D93b]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The maximal subpart is the longest code unit subsequence
     starting at an unconvertible offset that is either
     the initial subsequence of a well-formed code unit sequence
     or a subsequence of length one [Unicode, D93b].
     The code units from the offset to the end are @('units')."))
  (utf-16-maximal-subpart-length-loop units (len units))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-substitute-maximal-subparts ((units acl2::ubyte16-listp))
  :returns (svs scalar-value-listp)
  :short "Convert UTF-16 code units to scalar values
          with U+FFFD Substitution of Maximal Subparts
          [Unicode, Section 3.9.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "At an unconvertible offset,
     the maximal subpart is replaced by one U+FFFD.
     At any other offset,
     a minimal well-formed code unit subsequence starts
     (as a theorem in @(see utf-16-substitution) says),
     and it is converted to its scalar value.
     In both cases the conversion proceeds
     just after what it has converted or replaced."))
  (b* ((units (acl2::ubyte16-list-fix units))
       ((when (endp units)) nil)
       ((when (utf-16-unconvertible-p units))
        (cons #xFFFD
              (utf-16-substitute-maximal-subparts
               (nthcdr (utf-16-maximal-subpart-length units) units))))
       (sv (scalar-value-fix (utf-16-first-scalar-value units))))
    (cons sv
          (utf-16-substitute-maximal-subparts
           (nthcdr (len (utf-16-encode-scalar-value sv)) units))))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An isolated surrogate code unit at the start of a code unit sequence.

(local
 (define isolated-at-start-p ((units acl2::ubyte16-listp))
   :returns (yes/no booleanp)
   (and (consp units)
        (b* ((unit (acl2::ubyte16-fix (car units))))
          (or (low-surrogatep unit)
              (and (high-surrogatep unit)
                   (not (and (consp (cdr units))
                             (low-surrogatep
                              (acl2::ubyte16-fix (cadr units)))))))))
   :guard-hints (("Goal" :in-theory (enable natp)))))

; No non-empty initial subsequence is well-formed.

(defrulel not-utf-16-well-formed-p-of-take-when-isolated-at-start-p
  (implies (and (isolated-at-start-p units)
                (posp k)
                (<= k (len units)))
           (not (utf-16-well-formed-p (take k units))))
  :enable (isolated-at-start-p take posp utf-16-well-formed-p)
  :expand ((take k units)
           (take (+ -1 k) (cdr units))))

; What a well-formed sequence starts with.

(local
 (define prefix-ok ((units acl2::ubyte16-listp))
   :returns (yes/no booleanp)
   (b* (((when (endp units)) t)
        (unit (acl2::ubyte16-fix (car units)))
        ((when (high-surrogatep unit))
         (or (endp (cdr units))
             (and (low-surrogatep (acl2::ubyte16-fix (cadr units)))
                  (prefix-ok (cddr units)))))
        ((when (low-surrogatep unit)) nil))
     (prefix-ok (cdr units)))
   :measure (len units)
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   :hooks nil))

(local
 (define prefix-ok-induct (x y)
   (b* (((when (endp x)) nil)
        (unit (acl2::ubyte16-fix (car x)))
        ((when (high-surrogatep unit))
         (if (endp (cdr x))
             nil
           (prefix-ok-induct (cddr x) (cddr y))))
        ((when (low-surrogatep unit)) nil))
     (prefix-ok-induct (cdr x) (cdr y)))
   :measure (len x)
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   :irrelevant-formals-ok t
   :verify-guards nil
   :hooks nil))

(defrulel prefix-ok-when-prefixp-of-well-formed
  (implies (and (acl2::prefixp x y)
                (utf-16-well-formed-p y))
           (prefix-ok x))
  :induct (prefix-ok-induct x y)
  :enable (prefix-ok-induct prefix-ok utf-16-well-formed-p acl2::prefixp)
  :expand ((utf-16-well-formed-p y)))

(defrulel not-prefix-ok-of-take-when-isolated-at-start-p
  (implies (and (isolated-at-start-p units)
                (integerp k)
                (<= 2 k)
                (<= k (len units)))
           (not (prefix-ok (take k units))))
  :enable (isolated-at-start-p take prefix-ok)
  :expand ((take k units)
           (take (+ -1 k) (cdr units))))

(defrulel not-utf-16-well-formed-prefix-p-of-take-when-isolated-at-start-p
  (implies (and (isolated-at-start-p units)
                (acl2::ubyte16-listp units)
                (integerp k)
                (<= 2 k)
                (<= k (len units)))
           (not (utf-16-well-formed-prefix-p (take k units))))
  :enable (utf-16-well-formed-prefix-p nfix)
  :disable (prefix-ok-when-prefixp-of-well-formed
            not-prefix-ok-of-take-when-isolated-at-start-p)
  :use (not-prefix-ok-of-take-when-isolated-at-start-p
        (:instance prefix-ok-when-prefixp-of-well-formed
                   (x (take k units))
                   (y (utf-16-encode
                       (utf-16-well-formed-prefix-p-witness (take k units)))))))

(defrulel utf-16-maximal-subpart-length-loop-when-isolated-at-start-p
  (implies (and (isolated-at-start-p units)
                (acl2::ubyte16-listp units)
                (<= (nfix k) (len units)))
           (equal (utf-16-maximal-subpart-length-loop units k)
                  1))
  :induct (utf-16-maximal-subpart-length-loop units k)
  :enable (utf-16-maximal-subpart-length-loop nfix))

(defrulel utf-16-unconvertible-p-when-isolated-at-start-p
  (implies (isolated-at-start-p units)
           (utf-16-unconvertible-p units))
  :enable utf-16-unconvertible-p)

; A sequence that starts with a scalar value decodes to that value first.

(defrulel car-of-utf-16-decode-when-prefixp
  (implies (acl2::prefixp (utf-16-encode-scalar-value sv) units)
           (equal (car (utf-16-decode units))
                  (scalar-value-fix sv)))
  :use (:instance utf-16-decode-of-append-utf-16-encode-scalar-value
                  (units (nthcdr (len (utf-16-encode-scalar-value sv)) units)))
  :disable (utf-16-decode-of-append-utf-16-encode-scalar-value
            len-of-utf-16-encode-scalar-value))

; Where no isolated surrogate starts, the offset is convertible,
; and the minimal well-formed subsequence there
; is that of the first scalar value of the decoding.

(defrulel utf-16-starts-with-scalar-value-p-when-not-isolated-at-start-p
  (implies (and (acl2::ubyte16-listp units)
                (consp units)
                (not (isolated-at-start-p units)))
           (utf-16-starts-with-scalar-value-p units))
  :enable isolated-at-start-p
  :expand ((utf-16-decode units))
  :use (:instance utf-16-starts-with-scalar-value-p-suff
                  (sv (car (utf-16-decode units))))
  :disable utf-16-starts-with-scalar-value-p-suff)

(defrulel first-scalar-value-lemma
  (implies (and (acl2::ubyte16-listp units)
                (utf-16-starts-with-scalar-value-p units))
           (equal (utf-16-first-scalar-value units)
                  (car (utf-16-decode units))))
  :enable utf-16-starts-with-scalar-value-p)

(defrulel not-utf-16-unconvertible-p-when-not-isolated-at-start-p
  (implies (and (acl2::ubyte16-listp units)
                (consp units)
                (not (isolated-at-start-p units)))
           (not (utf-16-unconvertible-p units)))
  :enable (isolated-at-start-p utf-16-well-formed-p)
  :expand ((take 1 units)
           (take 2 units)
           (take 1 (cdr units)))
  :use ((:instance utf-16-unconvertible-p-necc (k 1))
        (:instance utf-16-unconvertible-p-necc (k 2)))
  :disable utf-16-unconvertible-p-necc)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel utf-16-substitute-maximal-subparts-when-ubyte16-listp
  (implies (acl2::ubyte16-listp units)
           (equal (utf-16-substitute-maximal-subparts units)
                  (utf-16-decode units)))
  :induct (utf-16-decode units)
  :enable (utf-16-decode
           utf-16-maximal-subpart-length
           isolated-at-start-p
           nfix)
  :expand ((utf-16-substitute-maximal-subparts units)))

(defrulel utf-16-unconvertible-p-when-not-consp
  (implies (not (consp units))
           (utf-16-unconvertible-p units))
  :enable (utf-16-unconvertible-p len))

(defruledl utf-16-unconvertible-p-in-terms-of-isolated-at-start-p
  (implies (acl2::ubyte16-listp units)
           (equal (utf-16-unconvertible-p units)
                  (or (endp units)
                      (isolated-at-start-p units))))
  :cases ((and (consp units) (isolated-at-start-p units))
          (and (consp units) (not (isolated-at-start-p units)))
          (not (consp units))))

(defrulel utf-16-well-formed-p-of-utf-16-encode-scalar-value
  (utf-16-well-formed-p (utf-16-encode-scalar-value sv))
  :enable (utf-16-encode-scalar-value utf-16-well-formed-p))

(defrulel posp-of-len-of-utf-16-encode-scalar-value
  (posp (len (utf-16-encode-scalar-value sv))))

(defrulel not-utf-16-starts-with-scalar-value-p-when-isolated-at-start-p
  (implies (and (acl2::ubyte16-listp units)
                (isolated-at-start-p units))
           (not (utf-16-starts-with-scalar-value-p units)))
  :enable utf-16-starts-with-scalar-value-p
  :use (:instance not-utf-16-well-formed-p-of-take-when-isolated-at-start-p
                  (k (len (utf-16-encode-scalar-value
                           (utf-16-first-scalar-value units)))))
  :disable (not-utf-16-well-formed-p-of-take-when-isolated-at-start-p
            len-of-utf-16-encode-scalar-value))

(defrulel not-utf-16-starts-with-scalar-value-p-when-not-consp
  (implies (not (consp units))
           (not (utf-16-starts-with-scalar-value-p units)))
  :enable utf-16-starts-with-scalar-value-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-16-substitution-theorems
  :short "Theorems about U+FFFD Substitution of Maximal Subparts in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that @(tsee utf-16-decode)
     does the U+FFFD Substitution of Maximal Subparts.
     The others say what the definitions mean for UTF-16,
     for a list of 16-bit code units:
     an offset is unconvertible
     where the code units end
     or where an isolated surrogate code unit starts,
     that is, a low-surrogate code unit,
     or a high-surrogate code unit not followed by a low-surrogate one;
     an offset is unconvertible
     exactly where no minimal well-formed subsequence starts;
     the maximal subpart at an unconvertible offset
     is a single code unit;
     and the minimal well-formed subsequence at a convertible offset
     is that of the scalar value that @(tsee utf-16-decode) gives first."))

  (defrule utf-16-substitute-maximal-subparts-is-utf-16-decode
    (equal (utf-16-substitute-maximal-subparts units)
           (utf-16-decode units))
    :enable utf-16-substitute-maximal-subparts
    :disable utf-16-substitute-maximal-subparts-when-ubyte16-listp
    :use (:instance utf-16-substitute-maximal-subparts-when-ubyte16-listp
                    (units (acl2::ubyte16-list-fix units))))

  (defruled utf-16-unconvertible-p-alt-def
    (implies (acl2::ubyte16-listp units)
             (equal (utf-16-unconvertible-p units)
                    (or (endp units)
                        (low-surrogatep (car units))
                        (and (high-surrogatep (car units))
                             (not (and (consp (cdr units))
                                       (low-surrogatep (cadr units))))))))
    :enable (utf-16-unconvertible-p-in-terms-of-isolated-at-start-p
             isolated-at-start-p))

  (defrule utf-16-starts-with-scalar-value-p-is-not-unconvertible
    (implies (acl2::ubyte16-listp units)
             (equal (utf-16-starts-with-scalar-value-p units)
                    (not (utf-16-unconvertible-p units))))
    :cases ((and (consp units) (isolated-at-start-p units))
            (and (consp units) (not (isolated-at-start-p units)))
            (not (consp units))))

  (defrule utf-16-maximal-subpart-length-when-unconvertible-p
    (implies (and (acl2::ubyte16-listp units)
                  (consp units)
                  (utf-16-unconvertible-p units))
             (equal (utf-16-maximal-subpart-length units)
                    1))
    :enable (utf-16-maximal-subpart-length
             nfix
             utf-16-unconvertible-p-in-terms-of-isolated-at-start-p))

  (defrule utf-16-first-scalar-value-when-starts-with-scalar-value-p
    (implies (and (acl2::ubyte16-listp units)
                  (utf-16-starts-with-scalar-value-p units))
             (equal (utf-16-first-scalar-value units)
                    (car (utf-16-decode units))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The guards of the conversion are verified with the theorems above:
; at a convertible offset, the minimal well-formed subsequence
; is that of a scalar value.

(defrulel scalar-value-p-of-utf-16-first-scalar-value
  (implies (and (acl2::ubyte16-listp units)
                (not (utf-16-unconvertible-p units)))
           (scalar-value-p (utf-16-first-scalar-value units)))
  :enable utf-16-starts-with-scalar-value-p)

(verify-guards utf-16-substitute-maximal-subparts
  :hints (("Goal" :in-theory (enable nfix))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruledl nthcdr-of-plus-1-and-2
  (implies (natp n)
           (and (equal (nthcdr (+ 1 n) x)
                       (cdr (nthcdr n x)))
                (equal (nthcdr (+ 2 n) x)
                       (cddr (nthcdr n x)))))
  :expand ((nthcdr (+ 1 n) x)
           (nthcdr (+ 2 n) x)
           (nthcdr (+ 1 n) (cdr x)))
  :enable fix)

(defruledl take-when-posp
  (implies (posp n)
           (equal (take n x)
                  (cons (car x) (take (- n 1) (cdr x)))))
  :enable take)

(local
 (defun utf-16-error-offset-induct (units k)
   (declare (xargs :measure (len units)
                   :hints (("Goal" :in-theory (enable len
                                                      o-p o-finp o<)))
                   :verify-guards nil))
   (b* (((when (endp units)) (list units k))
        (unit (acl2::ubyte16-fix (car units)))
        ((when (and (high-surrogatep unit)
                    (consp (cdr units))
                    (low-surrogatep (acl2::ubyte16-fix (cadr units)))))
         (utf-16-error-offset-induct (cddr units) (- k 2)))
        ((when (or (high-surrogatep unit)
                   (low-surrogatep unit)))
         (list units k)))
     (utf-16-error-offset-induct (cdr units) (- k 1)))))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-error-offset ((units acl2::ubyte16-listp))
  :returns (offset natp :rule-classes (:rewrite :type-prescription))
  :parents (utf-16-substitution)
  :short "The offset of the first error in a UTF-16 code unit sequence,
          or its length if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "A conversion that treats ill-formed code units as an error
     [Unicode, D93, C10]
     goes through the code units as @(tsee utf-16-well-formed-p) does,
     and stops at the first isolated surrogate code unit,
     where the offset is unconvertible [Unicode, D93a]
     (see @(see utf-16-substitution-theorems)).
     This is that offset.
     If the code units are well-formed, it is their length,
     which this library counts as unconvertible too.")
   (xdoc::p
    "As for @(tsee utf-8-error-offset),
     the theorems below say that
     the code units before the offset are well-formed,
     that no longer prefix of the code units is,
     that the offset is the length of the code units
     exactly when they are well-formed,
     and that it is unconvertible."))
  (b* (((when (endp units)) 0)
       (unit (acl2::ubyte16-fix (car units)))
       ((when (and (high-surrogatep unit)
                   (consp (cdr units))
                   (low-surrogatep (acl2::ubyte16-fix (cadr units)))))
        (+ 2 (utf-16-error-offset (cddr units))))
       ((when (or (high-surrogatep unit)
                  (low-surrogatep unit)))
        0))
    (+ 1 (utf-16-error-offset (cdr units))))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-16-error-offset units)
                         :in-theory (enable utf-16-error-offset
                                            acl2::ubyte16-list-fix)))))

  ///

  (defrule utf-16-error-offset-upper-bound
    (<= (utf-16-error-offset units) (len units))
    :rule-classes :linear
    :induct (utf-16-error-offset units)
    :enable len)

  (defrule utf-16-well-formed-p-of-take-of-utf-16-error-offset
    (utf-16-well-formed-p (take (utf-16-error-offset units) units))
    :induct (utf-16-error-offset units)
    :enable (utf-16-well-formed-p take-when-posp fix))

  (defrule utf-16-well-formed-p-of-take-past-utf-16-error-offset
    (implies (and (natp k)
                  (< (utf-16-error-offset units) k)
                  (<= k (len units)))
             (not (utf-16-well-formed-p (take k units))))
    :induct (utf-16-error-offset-induct units k)
    :enable (utf-16-well-formed-p take-when-posp fix len natp))

  (defrule equal-of-utf-16-error-offset-and-len
    (equal (equal (utf-16-error-offset units) (len units))
           (utf-16-well-formed-p units))
    :induct (utf-16-error-offset units)
    :enable (utf-16-well-formed-p len))

  (defrule utf-16-unconvertible-p-of-nthcdr-of-utf-16-error-offset
    (implies (acl2::ubyte16-listp units)
             (utf-16-unconvertible-p
              (nthcdr (utf-16-error-offset units) units)))
    :induct (utf-16-error-offset units)
    :enable (utf-16-unconvertible-p-alt-def nthcdr-of-plus-1-and-2))
)
