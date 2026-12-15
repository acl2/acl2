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

(include-book "kestrel/fty/ubyte32-list" :dir :system)
(include-book "std/lists/prefixp" :dir :system)
(include-book "std/util/define-sk" :dir :system)

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ utf-32
  :parents (unicode)
  :short "The UTF-32 encoding form."
  :long
  (xdoc::topstring
   (xdoc::p
    "UTF-32 is the encoding form of the Unicode Standard
     that represents each scalar value
     by one 32-bit code unit with the same value [Unicode, D90];
     UTF is short for Unicode Transformation Format.
     A code unit [Unicode, D77] of UTF-32 is a value of 32 bits,
     that is, a value of the fixtype @(tsee acl2::ubyte32);
     a code unit sequence [Unicode, D78]
     is a value of the fixtype @(tsee acl2::ubyte32-list).
     A code unit sequence need not be well-formed:
     a Unicode 32-bit string [Unicode, D83]
     is any sequence of 32-bit code units.")
   (xdoc::p
    "The code units that are not scalar values are ill-formed:
     those from @('#xD800') to @('#xDFFF'),
     which are surrogate code points,
     and those above @('#x10FFFF') [Unicode, D90].
     A code unit sequence is well-formed [Unicode, D85, D88]
     if it is the encoding of a list of scalar values,
     as @(tsee utf-32-encoded-p) says;
     @(tsee utf-32-well-formed-p) checks
     that each code unit is a scalar value,
     and a theorem in @(tsee utf-32-encoded-p)
     says that the two are the same.")
   (xdoc::p
    "@(tsee utf-32-decode) turns code units into scalar values.
     On a well-formed sequence,
     it is the inverse of @(tsee utf-32-encode)
     (see @(see utf-32-round-trips)).
     It replaces each ill-formed code unit
     by U+FFFD REPLACEMENT CHARACTER,
     which is the practice of U+FFFD Substitution of Maximal Subparts
     of [Unicode, Section 3.9.6]:
     see @(see utf-32-substitution).")
   (xdoc::p
    "Facts about how the decoder and the encoder
     go with concatenation are in @(see utf-32-concatenation);
     examples from [Unicode, Section 3.9] are in
     @(see utf-32-examples)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about 32-bit values.

(defrulel ubyte32p-when-scalar-value-p
  (implies (scalar-value-p x)
           (acl2::ubyte32p x))
  :enable (scalar-value-p code-point-p acl2::ubyte32p
                          unsigned-byte-p integer-range-p))

(defrulel ubyte32-listp-when-scalar-value-listp
  (implies (scalar-value-listp x)
           (acl2::ubyte32-listp x))
  :induct (len x)
  :enable (scalar-value-listp acl2::ubyte32-listp len))

(defrulel scalar-value-p-of-fffd
  (scalar-value-p #xFFFD))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-encode-scalar-value ((sv scalar-value-p))
  :returns (units acl2::ubyte32-listp)
  :short "Encode a scalar value in UTF-32 [Unicode, D90]."
  :long
  (xdoc::topstring
   (xdoc::p
    "One code unit with the same value."))
  (list (scalar-value-fix sv))
  :hooks (:fix)

  ///

  (defrule consp-of-utf-32-encode-scalar-value
    (consp (utf-32-encode-scalar-value sv))
    :rule-classes :type-prescription)

  (defrule len-of-utf-32-encode-scalar-value
    (equal (len (utf-32-encode-scalar-value sv))
           1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-encode ((svs scalar-value-listp))
  :returns (units acl2::ubyte32-listp)
  :short "Encode a list of scalar values in UTF-32 [Unicode, D90]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each scalar value is a code unit with the same value,
     so the code units are the scalar values."))
  (scalar-value-list-fix svs)
  :hooks (:fix)

  ///

  (defrule utf-32-encode-of-nil
    (equal (utf-32-encode nil) nil))

  (defrule utf-32-encode-of-cons
    (equal (utf-32-encode (cons sv svs))
           (append (utf-32-encode-scalar-value sv)
                   (utf-32-encode svs)))
    :enable utf-32-encode-scalar-value))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-well-formed-p ((units acl2::ubyte32-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-32 code unit sequence is well-formed
          [Unicode, D85, D88]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that each code unit is a scalar value.
     The theorem @('utf-32-encoded-p-is-utf-32-well-formed-p')
     in @(see utf-32-encoded-p) says that
     this is the same as being the encoding of a list of scalar values."))
  (or (endp units)
      (and (scalar-value-p (acl2::ubyte32-fix (car units)))
           (utf-32-well-formed-p (cdr units))))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-32-well-formed-p units)
                         :in-theory (enable utf-32-well-formed-p
                                            acl2::ubyte32-list-fix)))))

  ///

  (defrule utf-32-well-formed-p-of-nil
    (utf-32-well-formed-p nil))

  (defruled utf-32-well-formed-p-alt-def
    (implies (acl2::ubyte32-listp units)
             (equal (utf-32-well-formed-p units)
                    (scalar-value-listp units)))
    :induct (len units)
    :enable (utf-32-well-formed-p scalar-value-listp len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-decode-loop ((units acl2::ubyte32-listp)
                            (acc scalar-value-listp))
  :returns (svs scalar-value-listp)
  :parents (utf-32-decode)
  :short "Tail-recursive code of @(tsee utf-32-decode)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This puts the scalar values in front of @('acc'),
     in the reverse order."))
  (b* (((when (endp units)) (scalar-value-list-fix acc))
       (unit (acl2::ubyte32-fix (car units))))
    (utf-32-decode-loop (cdr units)
                        (cons (if (scalar-value-p unit) unit #xFFFD) acc)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-32-decode ((units acl2::ubyte32-listp))
  :returns (svs scalar-value-listp)
  :short "Decode a UTF-32 code unit sequence into scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each code unit that is a scalar value stands for itself;
     each other code unit is replaced by U+FFFD REPLACEMENT CHARACTER.
     On well-formed code unit sequences,
     this is the inverse of @(tsee utf-32-encode);
     on the others, this is the practice of
     U+FFFD Substitution of Maximal Subparts:
     see @(see utf-32-substitution).")
   (xdoc::p
    "The executable code is tail-recursive:
     see @(tsee utf-32-decode-loop)."))
  (mbe :logic (b* (((when (endp units)) nil)
                   (unit (acl2::ubyte32-fix (car units))))
                (cons (if (scalar-value-p unit) unit #xFFFD)
                      (utf-32-decode (cdr units))))
       :exec (rev (utf-32-decode-loop units nil)))
  :verify-guards nil
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-32-decode units)
                         :in-theory (enable utf-32-decode
                                            acl2::ubyte32-list-fix)))))

  ///

  (defrule utf-32-decode-of-nil
    (equal (utf-32-decode nil) nil))

  (defrule consp-of-utf-32-decode
    (equal (consp (utf-32-decode units))
           (consp units))
    :expand ((utf-32-decode units)))

  (defrule utf-32-decode-loop-is-revappend-of-utf-32-decode
    (equal (utf-32-decode-loop units acc)
           (revappend (utf-32-decode units)
                      (scalar-value-list-fix acc)))
    :induct (utf-32-decode-loop units acc)
    :enable (utf-32-decode-loop utf-32-decode))

  (verify-guards utf-32-decode
    :hints (("Goal" :expand ((utf-32-decode units))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-32-round-trips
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

  (defrule utf-32-decode-of-utf-32-encode
    (equal (utf-32-decode (utf-32-encode svs))
           (scalar-value-list-fix svs))
    :induct (len svs)
    :enable (utf-32-encode utf-32-decode scalar-value-list-fix len))

  (defrule utf-32-well-formed-p-of-utf-32-encode
    (utf-32-well-formed-p (utf-32-encode svs))
    :induct (len svs)
    :enable (utf-32-encode utf-32-well-formed-p scalar-value-list-fix len))

  (defrulel utf-32-decode-when-utf-32-well-formed-p
    (implies (utf-32-well-formed-p units)
             (equal (utf-32-decode units)
                    (acl2::ubyte32-list-fix units)))
    :induct (utf-32-decode units)
    :enable (utf-32-decode utf-32-well-formed-p acl2::ubyte32-list-fix))

  (defrule utf-32-encode-of-utf-32-decode
    (implies (utf-32-well-formed-p units)
             (equal (utf-32-encode (utf-32-decode units))
                    (acl2::ubyte32-list-fix units)))
    :enable utf-32-encode
    :disable utf-32-decode-when-utf-32-well-formed-p
    :use utf-32-decode-when-utf-32-well-formed-p)

  (defrule equal-of-utf-32-encode
    (equal (equal (utf-32-encode svs1) (utf-32-encode svs2))
           (scalar-value-list-equiv svs1 svs2))
    :enable (utf-32-encode scalar-value-list-equiv))

  (defrule equal-of-utf-32-encode-scalar-value
    (equal (equal (utf-32-encode-scalar-value sv1)
                  (utf-32-encode-scalar-value sv2))
           (scalar-value-equiv sv1 sv2))
    :enable (utf-32-encode-scalar-value scalar-value-equiv)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-32-encoded-p ((units acl2::ubyte32-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-32 code unit sequence is
          the encoding of a list of scalar values."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code unit sequence is well-formed
     if and only if it follows the specification of UTF-32
     [Unicode, D85, D88],
     that is, of the mapping from scalar values to code units
     [Unicode, D79, D90],
     which is @(tsee utf-32-encode-scalar-value).
     As for @(tsee utf-16-encoded-p),
     this means being the encoding of a list of scalar values.")
   (xdoc::p
    "This predicate is not executable, because of the quantifier.
     The theorem @('utf-32-encoded-p-is-utf-32-well-formed-p')
     says that @(tsee utf-32-well-formed-p) checks the same.
     The theorem @('utf-32-encoded-p-witness-is-utf-32-decode')
     says that the scalar values that the quantifier finds
     are those that @(tsee utf-32-decode) gives."))
  (exists (svs)
          (and (scalar-value-listp svs)
               (equal (utf-32-encode svs)
                      (acl2::ubyte32-list-fix units))))

  ///

  (defrule utf-32-encoded-p-witness-is-utf-32-decode
    (implies (utf-32-encoded-p units)
             (equal (utf-32-encoded-p-witness units)
                    (utf-32-decode units)))
    :enable utf-32-encoded-p
    :use (:instance utf-32-decode-of-utf-32-encode
                    (svs (utf-32-encoded-p-witness units)))
    :disable utf-32-decode-of-utf-32-encode)

  (defrule utf-32-encoded-p-is-utf-32-well-formed-p
    (equal (utf-32-encoded-p units)
           (utf-32-well-formed-p units))
    :use ((:instance utf-32-encoded-p-suff
                     (svs (utf-32-decode units)))
          (:instance utf-32-well-formed-p-of-utf-32-encode
                     (svs (utf-32-encoded-p-witness units))))
    :enable utf-32-encoded-p
    :disable (utf-32-encoded-p-suff
              utf-32-well-formed-p-of-utf-32-encode
              utf-32-encoded-p-witness-is-utf-32-decode)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-32-concatenation
  :short "How UTF-32 encoding and decoding go with concatenation."
  :long
  (xdoc::topstring
   (xdoc::p
    "In UTF-32 each code unit is decoded on its own,
     so decoding distributes over every concatenation,
     and a concatenation is well-formed
     if and only if its parts are."))

  (defrule utf-32-encode-of-append
    (equal (utf-32-encode (append svs1 svs2))
           (append (utf-32-encode svs1) (utf-32-encode svs2)))
    :enable utf-32-encode)

  (defrule utf-32-well-formed-p-of-append
    (equal (utf-32-well-formed-p (append units1 units2))
           (and (utf-32-well-formed-p units1)
                (utf-32-well-formed-p units2)))
    :induct (len units1)
    :enable (utf-32-well-formed-p len))

  (defrule utf-32-decode-of-append
    (equal (utf-32-decode (append units1 units2))
           (append (utf-32-decode units1) (utf-32-decode units2)))
    :induct (len units1)
    :enable (utf-32-decode len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-32-examples
  :short "Examples of UTF-32 from [Unicode, Section 3.9]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is the example of D90 and of Table 3-4:
     the code points U+004D, U+0430, U+4E8C and U+10302
     are encoded as four code units with the same values.
     The second theorem says that
     a code unit that is a surrogate code point
     or that is above @('#x10FFFF') is ill-formed [Unicode, D90],
     so that the encoding is not onto [Unicode, D79]."))

  (defrule utf-32-encode-example
    (equal (utf-32-encode '(#x004D #x0430 #x4E8C #x10302))
           '(#x0000004D #x00000430 #x00004E8C #x00010302))
    :rule-classes nil)

  (defrule utf-32-ill-formed-code-unit-example
    (implies (and (acl2::ubyte32p unit)
                  (or (and (<= #xD800 unit)
                           (<= unit #xDFFF))
                      (< #x10FFFF unit)))
             (not (utf-32-encoded-p (list unit))))
    :rule-classes nil
    :enable (utf-32-well-formed-p scalar-value-p-alt-def)
    :disable scalar-value-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ utf-32-substitution
  :short "U+FFFD Substitution of Maximal Subparts in UTF-32."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the formalization of [Unicode, Section 3.9.6] for UTF-32,
     in the same way as @(see utf-16-substitution) is for UTF-16.
     The theorem
     @('utf-32-substitute-maximal-subparts-is-utf-32-decode')
     says that @(tsee utf-32-decode) does what the definitions say.
     The other theorems say what this means for UTF-32:
     an offset is unconvertible exactly where
     a code unit that is not a scalar value starts,
     and the maximal subpart there is that code unit alone."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-32-starts-with-scalar-value-p ((units acl2::ubyte32-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-32 code unit sequence starts with
          a minimal well-formed code unit subsequence [Unicode, D85a]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, with the encoding of a scalar value.
     The function @('utf-32-first-scalar-value')
     gives the scalar value, when there is one."))
  (exists (sv)
          (and (scalar-value-p sv)
               (acl2::prefixp (utf-32-encode-scalar-value sv)
                              (acl2::ubyte32-list-fix units))))
  :skolem-name utf-32-first-scalar-value)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-32-unconvertible-p ((units acl2::ubyte32-listp))
  :returns (yes/no booleanp)
  :short "Check if the offset where some UTF-32 code units start
          is unconvertible [Unicode, D93a]."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee utf-16-unconvertible-p)."))
  (forall (k)
          (implies (and (posp k)
                        (<= k (len units)))
                   (not (utf-32-encoded-p (take k units)))))
  :guard-hints (("Goal" :in-theory (enable nfix posp))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-32-well-formed-prefix-p ((units acl2::ubyte32-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-32 code unit sequence is
          the initial subsequence of a well-formed code unit sequence
          [Unicode, D93b]."
  (exists (svs)
          (and (scalar-value-listp svs)
               (acl2::prefixp (acl2::ubyte32-list-fix units)
                              (utf-32-encode svs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-maximal-subpart-length-loop ((units acl2::ubyte32-listp)
                                            (k natp))
  :guard (<= k (len units))
  :returns (length posp :rule-classes :type-prescription)
  :short "The largest @('n') from 1 to @('k')
          such that @('n') is 1
          or the first @('n') code units
          are the initial subsequence of a well-formed sequence."
  (b* ((k (nfix k)))
    (cond ((<= k 1) 1)
          ((utf-32-well-formed-prefix-p (take k units)) k)
          (t (utf-32-maximal-subpart-length-loop units (1- k)))))
  :measure (nfix k)
  :hints (("Goal" :in-theory (enable nfix o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-maximal-subpart-length ((units acl2::ubyte32-listp))
  :returns (length posp :rule-classes :type-prescription)
  :short "The length of the maximal subpart of an ill-formed subsequence
          at an offset [Unicode, D93b]."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee utf-16-maximal-subpart-length)."))
  (utf-32-maximal-subpart-length-loop units (len units))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-substitute-maximal-subparts ((units acl2::ubyte32-listp))
  :returns (svs scalar-value-listp)
  :short "Convert UTF-32 code units to scalar values
          with U+FFFD Substitution of Maximal Subparts
          [Unicode, Section 3.9.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee utf-16-substitute-maximal-subparts)."))
  (b* ((units (acl2::ubyte32-list-fix units))
       ((when (endp units)) nil)
       ((when (utf-32-unconvertible-p units))
        (cons #xFFFD
              (utf-32-substitute-maximal-subparts
               (nthcdr (utf-32-maximal-subpart-length units) units))))
       (sv (scalar-value-fix (utf-32-first-scalar-value units))))
    (cons sv
          (utf-32-substitute-maximal-subparts
           (nthcdr (len (utf-32-encode-scalar-value sv)) units))))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A code unit that is not a scalar value at the start of a sequence.

(local
 (define bad-at-start-p ((units acl2::ubyte32-listp))
   :returns (yes/no booleanp)
   (and (consp units)
        (not (scalar-value-p (acl2::ubyte32-fix (car units)))))))

(defrulel not-utf-32-well-formed-p-of-take-when-bad-at-start-p
  (implies (and (bad-at-start-p units)
                (posp k))
           (not (utf-32-well-formed-p (take k units))))
  :enable (bad-at-start-p take posp utf-32-well-formed-p)
  :expand ((take k units)))

(defrulel utf-32-well-formed-p-when-prefixp
  (implies (and (acl2::prefixp x y)
                (utf-32-well-formed-p y))
           (utf-32-well-formed-p x))
  :induct (acl2::prefixp x y)
  :enable (acl2::prefixp utf-32-well-formed-p))

(defrulel not-utf-32-well-formed-prefix-p-of-take-when-bad-at-start-p
  (implies (and (bad-at-start-p units)
                (acl2::ubyte32-listp units)
                (posp k)
                (<= k (len units)))
           (not (utf-32-well-formed-prefix-p (take k units))))
  :enable (utf-32-well-formed-prefix-p nfix)
  :disable utf-32-well-formed-p-when-prefixp
  :use (:instance utf-32-well-formed-p-when-prefixp
                  (x (take k units))
                  (y (utf-32-encode
                      (utf-32-well-formed-prefix-p-witness (take k units))))))

(defrulel utf-32-maximal-subpart-length-loop-when-bad-at-start-p
  (implies (and (bad-at-start-p units)
                (acl2::ubyte32-listp units)
                (<= (nfix k) (len units)))
           (equal (utf-32-maximal-subpart-length-loop units k)
                  1))
  :induct (utf-32-maximal-subpart-length-loop units k)
  :enable (utf-32-maximal-subpart-length-loop nfix))

(defrulel utf-32-unconvertible-p-when-bad-at-start-p
  (implies (bad-at-start-p units)
           (utf-32-unconvertible-p units))
  :enable utf-32-unconvertible-p)

(defrulel utf-32-starts-with-scalar-value-p-when-not-bad-at-start-p
  (implies (and (acl2::ubyte32-listp units)
                (consp units)
                (not (bad-at-start-p units)))
           (utf-32-starts-with-scalar-value-p units))
  :enable (bad-at-start-p utf-32-encode-scalar-value)
  :use (:instance utf-32-starts-with-scalar-value-p-suff
                  (sv (car units)))
  :disable utf-32-starts-with-scalar-value-p-suff)

(defrulel first-scalar-value-lemma
  (implies (and (acl2::ubyte32-listp units)
                (utf-32-starts-with-scalar-value-p units))
           (equal (utf-32-first-scalar-value units)
                  (car units)))
  :enable (utf-32-starts-with-scalar-value-p utf-32-encode-scalar-value))

(defrulel not-utf-32-unconvertible-p-when-not-bad-at-start-p
  (implies (and (acl2::ubyte32-listp units)
                (consp units)
                (not (bad-at-start-p units)))
           (not (utf-32-unconvertible-p units)))
  :enable (bad-at-start-p utf-32-well-formed-p)
  :expand ((take 1 units))
  :use (:instance utf-32-unconvertible-p-necc (k 1))
  :disable utf-32-unconvertible-p-necc)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel utf-32-substitute-maximal-subparts-when-ubyte32-listp
  (implies (acl2::ubyte32-listp units)
           (equal (utf-32-substitute-maximal-subparts units)
                  (utf-32-decode units)))
  :induct (utf-32-decode units)
  :enable (utf-32-decode
           utf-32-maximal-subpart-length
           bad-at-start-p
           nfix)
  :expand ((utf-32-substitute-maximal-subparts units)))

(defrulel utf-32-unconvertible-p-when-not-consp
  (implies (not (consp units))
           (utf-32-unconvertible-p units))
  :enable (utf-32-unconvertible-p len))

(defruledl utf-32-unconvertible-p-in-terms-of-bad-at-start-p
  (implies (acl2::ubyte32-listp units)
           (equal (utf-32-unconvertible-p units)
                  (or (endp units)
                      (bad-at-start-p units))))
  :cases ((and (consp units) (bad-at-start-p units))
          (and (consp units) (not (bad-at-start-p units)))
          (not (consp units))))

(defrulel not-utf-32-starts-with-scalar-value-p-when-bad-at-start-p
  (implies (and (acl2::ubyte32-listp units)
                (bad-at-start-p units))
           (not (utf-32-starts-with-scalar-value-p units)))
  :enable (utf-32-starts-with-scalar-value-p
           utf-32-encode-scalar-value
           bad-at-start-p))

(defrulel not-utf-32-starts-with-scalar-value-p-when-not-consp
  (implies (not (consp units))
           (not (utf-32-starts-with-scalar-value-p units)))
  :enable utf-32-starts-with-scalar-value-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-32-substitution-theorems
  :short "Theorems about U+FFFD Substitution of Maximal Subparts in UTF-32."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that @(tsee utf-32-decode)
     does the U+FFFD Substitution of Maximal Subparts.
     The others say what the definitions mean for UTF-32,
     for a list of 32-bit code units:
     an offset is unconvertible
     where the code units end
     or where a code unit that is not a scalar value starts;
     an offset is unconvertible
     exactly where no minimal well-formed subsequence starts;
     the maximal subpart at an unconvertible offset
     is a single code unit;
     and the minimal well-formed subsequence at a convertible offset
     is the code unit there."))

  (defrule utf-32-substitute-maximal-subparts-is-utf-32-decode
    (equal (utf-32-substitute-maximal-subparts units)
           (utf-32-decode units))
    :enable utf-32-substitute-maximal-subparts
    :disable utf-32-substitute-maximal-subparts-when-ubyte32-listp
    :use (:instance utf-32-substitute-maximal-subparts-when-ubyte32-listp
                    (units (acl2::ubyte32-list-fix units))))

  (defruled utf-32-unconvertible-p-alt-def
    (implies (acl2::ubyte32-listp units)
             (equal (utf-32-unconvertible-p units)
                    (or (endp units)
                        (not (scalar-value-p (car units))))))
    :enable (utf-32-unconvertible-p-in-terms-of-bad-at-start-p
             bad-at-start-p))

  (defrule utf-32-starts-with-scalar-value-p-is-not-unconvertible
    (implies (acl2::ubyte32-listp units)
             (equal (utf-32-starts-with-scalar-value-p units)
                    (not (utf-32-unconvertible-p units))))
    :cases ((and (consp units) (bad-at-start-p units))
            (and (consp units) (not (bad-at-start-p units)))
            (not (consp units))))

  (defrule utf-32-maximal-subpart-length-when-unconvertible-p
    (implies (and (acl2::ubyte32-listp units)
                  (consp units)
                  (utf-32-unconvertible-p units))
             (equal (utf-32-maximal-subpart-length units)
                    1))
    :enable (utf-32-maximal-subpart-length
             nfix
             utf-32-unconvertible-p-in-terms-of-bad-at-start-p))

  (defrule utf-32-first-scalar-value-when-starts-with-scalar-value-p
    (implies (and (acl2::ubyte32-listp units)
                  (utf-32-starts-with-scalar-value-p units))
             (equal (utf-32-first-scalar-value units)
                    (car units)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The guards of the conversion are verified with the theorems above:
; at a convertible offset, the minimal well-formed subsequence
; is that of a scalar value.

(defrulel scalar-value-p-of-utf-32-first-scalar-value
  (implies (and (acl2::ubyte32-listp units)
                (not (utf-32-unconvertible-p units)))
           (scalar-value-p (utf-32-first-scalar-value units)))
  :use utf-32-starts-with-scalar-value-p-is-not-unconvertible
  :enable utf-32-starts-with-scalar-value-p
  :disable utf-32-starts-with-scalar-value-p-is-not-unconvertible)

(verify-guards utf-32-substitute-maximal-subparts
  :hints (("Goal" :in-theory (enable nfix utf-32-unconvertible-p-alt-def))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defruledl nthcdr-of-plus-1
  (implies (natp n)
           (equal (nthcdr (+ 1 n) x)
                  (cdr (nthcdr n x))))
  :expand ((nthcdr (+ 1 n) x))
  :enable fix)

(defruledl take-when-posp
  (implies (posp n)
           (equal (take n x)
                  (cons (car x) (take (- n 1) (cdr x)))))
  :enable take)

(local
 (defun utf-32-error-offset-induct (units k)
   (declare (xargs :verify-guards nil))
   (if (or (endp units)
           (not (scalar-value-p (acl2::ubyte32-fix (car units)))))
       (list units k)
     (utf-32-error-offset-induct (cdr units) (- k 1)))))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-error-offset ((units acl2::ubyte32-listp))
  :returns (offset natp :rule-classes (:rewrite :type-prescription))
  :parents (utf-32-substitution)
  :short "The offset of the first error in a UTF-32 code unit sequence,
          or its length if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the offset of the first code unit that is not a scalar value,
     where a conversion that treats ill-formed code units as an error
     [Unicode, D93, C10] stops.
     If the code units are well-formed, it is their length.
     The theorems below say the same as those of
     @(tsee utf-8-error-offset) and @(tsee utf-16-error-offset)."))
  (if (or (endp units)
          (not (scalar-value-p (acl2::ubyte32-fix (car units)))))
      0
    (+ 1 (utf-32-error-offset (cdr units))))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-32-error-offset units)
                         :in-theory (enable utf-32-error-offset
                                            acl2::ubyte32-list-fix)))))

  ///

  (defrule utf-32-error-offset-upper-bound
    (<= (utf-32-error-offset units) (len units))
    :rule-classes :linear
    :induct (utf-32-error-offset units)
    :enable len)

  (defrule utf-32-well-formed-p-of-take-of-utf-32-error-offset
    (utf-32-well-formed-p (take (utf-32-error-offset units) units))
    :induct (utf-32-error-offset units)
    :enable (utf-32-well-formed-p take-when-posp fix))

  (defrule utf-32-well-formed-p-of-take-past-utf-32-error-offset
    (implies (and (natp k)
                  (< (utf-32-error-offset units) k)
                  (<= k (len units)))
             (not (utf-32-well-formed-p (take k units))))
    :induct (utf-32-error-offset-induct units k)
    :enable (utf-32-well-formed-p take-when-posp fix len natp))

  (defrule equal-of-utf-32-error-offset-and-len
    (equal (equal (utf-32-error-offset units) (len units))
           (utf-32-well-formed-p units))
    :induct (utf-32-error-offset units)
    :enable (utf-32-well-formed-p len))

  (defrule utf-32-unconvertible-p-of-nthcdr-of-utf-32-error-offset
    (implies (acl2::ubyte32-listp units)
             (utf-32-unconvertible-p
              (nthcdr (utf-32-error-offset units) units)))
    :induct (utf-32-error-offset units)
    :enable (utf-32-unconvertible-p-alt-def nthcdr-of-plus-1))
)
