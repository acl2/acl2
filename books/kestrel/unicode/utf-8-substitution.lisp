; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "utf-8")

(include-book "kestrel/fty/ubyte8-list" :dir :system)
(include-book "std/lists/prefixp" :dir :system)
(include-book "std/util/define-sk" :dir :system)

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ utf-8-substitution
  :parents (utf-8)
  :short "Decoding UTF-8 with U+FFFD Substitution of Maximal Subparts."
  :long
  (xdoc::topstring
   (xdoc::p
    "A process that interprets a code unit sequence
     must not interpret its ill-formed subsequences as characters
     [Unicode, D89, C10].
     The UTF-8 decoder of @('[books]/unicode')
     (see @(see utf-8)) fails on an ill-formed byte sequence.
     [Unicode, Section 3.9.6] describes how many implementations
     go on instead:
     whenever the conversion of a code unit sequence
     reaches an unconvertible offset,
     it replaces the maximal subpart at that offset
     by one U+FFFD REPLACEMENT CHARACTER,
     and proceeds at the offset just after the maximal subpart.
     The Standard says that this practice
     is primarily of interest for UTF-8.")
   (xdoc::p
    "A byte is a value of the fixtype @(tsee acl2::ubyte8),
     and a byte sequence one of the fixtype @(tsee acl2::ubyte8-list).
     A byte sequence is well-formed in UTF-8 [Unicode, D86]
     if it is the UTF-8 encoding of a list of scalar values;
     the encoding of one scalar value is a row of Table 3-7 of [Unicode],
     of one to four bytes.
     The encoder of @('[books]/unicode') gives the encodings:
     see @(tsee utf-8-encoded-p).")
   (xdoc::p
    "We formalize the definitions of that section,
     D93a and D93b,
     with quantifiers over the well-formed byte sequences,
     and the conversion, @(tsee utf-8-substitute-maximal-subparts),
     in terms of them.
     An offset in a byte sequence is represented by
     the bytes from that offset to the end.
     None of these functions is executable.")
   (xdoc::p
    "@(tsee utf-8-decode) is the executable conversion.
     At each offset, it compares the bytes there with the rows of Table 3-7:
     if the bytes match a whole row,
     they are the encoding of a scalar value, which it gives;
     otherwise it replaces by U+FFFD the bytes that match the start of a row,
     or the first byte if none does.
     The theorem
     @('utf-8-substitute-maximal-subparts-is-utf-8-decode')
     says that it does what the definitions say
     (see @(see utf-8-substitution-theorems)).
     On a well-formed byte sequence,
     it gives what the decoder of @('[books]/unicode') gives
     (see @(see utf-8-round-trips)).
     @(tsee utf-8-well-formed-p) checks
     that a byte sequence is well-formed."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about bytes.

(defrulel ubyte8p-upper-bound
  (implies (acl2::ubyte8p x)
           (< x 256))
  :rule-classes :forward-chaining
  :enable (acl2::ubyte8p unsigned-byte-p integer-range-p))

(defrulel ubyte8p-when-natp-and-below
  (implies (and (natp x)
                (< x 256))
           (acl2::ubyte8p x))
  :enable (acl2::ubyte8p unsigned-byte-p integer-range-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-8-row-length ((byte acl2::ubyte8p))
  :returns (length natp :rule-classes (:rewrite :type-prescription))
  :short "The length of the rows of Table 3-7 of [Unicode]
          whose first byte can be a byte, or 0 if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first byte of a well-formed UTF-8 sequence [Unicode, Table 3-7]
     is from @('00') to @('7F') for a sequence of one byte,
     from @('C2') to @('DF') for two bytes,
     from @('E0') to @('EF') for three bytes,
     and from @('F0') to @('F4') for four bytes.
     No row starts with
     @('80') to @('C1') or @('F5') to @('FF')."))
  (b* ((byte (acl2::ubyte8-fix byte)))
    (cond ((<= byte #x7F) 1)
          ((and (<= #xC2 byte) (<= byte #xDF)) 2)
          ((and (<= #xE0 byte) (<= byte #xEF)) 3)
          ((and (<= #xF0 byte) (<= byte #xF4)) 4)
          (t 0)))
  :hooks (:fix)

  ///

  (defrule utf-8-row-length-upper-bound
    (<= (utf-8-row-length byte) 4)
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-second-byte-p ((first acl2::ubyte8p) (byte acl2::ubyte8p))
  :returns (yes/no booleanp)
  :short "Check if a byte can be the second byte
          of a row of Table 3-7 of [Unicode] that starts with a byte."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second byte is from @('80') to @('BF'),
     except after @('E0'), where it is from @('A0') to @('BF'),
     after @('ED'), where it is from @('80') to @('9F'),
     after @('F0'), where it is from @('90') to @('BF'),
     and after @('F4'), where it is from @('80') to @('8F')
     [Unicode, Table 3-7].
     These exceptions leave out
     the encodings that are not the shortest,
     those of the surrogate code points,
     and those of numbers above @('#x10FFFF').
     The first byte here is one of a row of two bytes or more."))
  (b* ((first (acl2::ubyte8-fix first))
       (byte (acl2::ubyte8-fix byte)))
    (cond ((eql first #xE0) (and (<= #xA0 byte) (<= byte #xBF)))
          ((eql first #xED) (and (<= #x80 byte) (<= byte #x9F)))
          ((eql first #xF0) (and (<= #x90 byte) (<= byte #xBF)))
          ((eql first #xF4) (and (<= #x80 byte) (<= byte #x8F)))
          (t (and (<= #x80 byte) (<= byte #xBF)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-trailing-byte-p ((byte acl2::ubyte8p))
  :returns (yes/no booleanp)
  :short "Check if a byte can be the third or the fourth byte
          of a row of Table 3-7 of [Unicode]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, from @('80') to @('BF')."))
  (b* ((byte (acl2::ubyte8-fix byte)))
    (and (<= #x80 byte) (<= byte #xBF)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-matched-length ((bytes acl2::ubyte8-listp))
  :returns (length posp :rule-classes (:rewrite :type-prescription))
  :short "The number of bytes at the start of a byte sequence
          that match the start of a row of Table 3-7 of [Unicode],
          or 1 if there are none."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first byte decides the row
     (see @(tsee utf-8-row-length) and @(tsee utf-8-second-byte-p)).
     The bytes match the row up to the first one that does not,
     or up to the end of the row or of the bytes.
     When the bytes match the whole row,
     this is the length of the row:
     see @(tsee utf-8-complete-p)."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((unless (consp bytes)) 1)
       (first (car bytes))
       (n (utf-8-row-length first))
       ((when (<= n 1)) 1)
       ((unless (and (consp (cdr bytes))
                     (utf-8-second-byte-p first (cadr bytes))))
        1)
       ((when (eql n 2)) 2)
       ((unless (and (consp (cddr bytes))
                     (utf-8-trailing-byte-p (caddr bytes))))
        2)
       ((when (eql n 3)) 3)
       ((unless (and (consp (cdddr bytes))
                     (utf-8-trailing-byte-p (cadddr bytes))))
        3))
    4)
  :hooks (:fix)

  ///

  (defrule utf-8-matched-length-upper-bound
    (<= (utf-8-matched-length bytes) 4)
    :rule-classes :linear)

  (defrule utf-8-matched-length-upper-bound-len
    (implies (consp bytes)
             (<= (utf-8-matched-length bytes) (len bytes)))
    :rule-classes ((:linear :trigger-terms ((utf-8-matched-length bytes))))
    :enable len))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-complete-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if a byte sequence starts with
          a whole row of Table 3-7 of [Unicode]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it starts with the encoding of a scalar value,
     which is then the first @(tsee utf-8-matched-length) bytes."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes)))
    (and (consp bytes)
         (equal (utf-8-matched-length bytes)
                (utf-8-row-length (car bytes)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about byte sequences.

(defrulel natp-of-car-when-ubyte8-listp
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes))
           (natp (car bytes)))
  :rule-classes :type-prescription
  :enable (acl2::ubyte8-listp acl2::ubyte8p unsigned-byte-p integer-range-p))

(defrulel car-upper-bound-when-ubyte8-listp
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes))
           (< (car bytes) 256))
  :rule-classes :linear
  :enable (acl2::ubyte8-listp acl2::ubyte8p unsigned-byte-p integer-range-p))

(defrulel unsigned-byte-listp-of-take-when-ubyte8-listp
  (implies (and (acl2::ubyte8-listp bytes)
                (<= (nfix k) (len bytes)))
           (acl2::unsigned-byte-listp 8 (take k bytes)))
  :induct (take k bytes)
  :enable (take acl2::ubyte8-listp acl2::ubyte8p acl2::unsigned-byte-listp
                len nfix zp))

; The decoder of [books]/unicode decodes one scalar value
; from a list of one to four bytes, or gives nil.

(local
 (acl2::def-ruleset utf8-char-theory
   '(acl2::utf8-char=>uchar
     acl2::utf8-combine2-guard
     acl2::utf8-combine3-guard
     acl2::utf8-combine4-guard
     acl2::utf8-table36-byte-1/1?
     acl2::utf8-table36-byte-1/2?
     acl2::utf8-table36-byte-1/3?
     acl2::utf8-table36-byte-1/4?
     acl2::utf8-table36-trailing-byte?
     acl2::utf8-table37-bytes-2?
     acl2::utf8-table37-bytes-3?
     acl2::utf8-table37-bytes-4?
     acl2::utf8-table37-bytes-5?
     acl2::utf8-table37-bytes-6?
     acl2::utf8-table37-bytes-7?
     acl2::utf8-table37-bytes-8?
     acl2::utf8-table37-bytes-9?)))

(local
 (acl2::def-ruleset utf-8-row-theory
   '(utf-8-complete-p
     utf-8-matched-length
     utf-8-row-length
     utf-8-second-byte-p
     utf-8-trailing-byte-p)))

(defrulel consp-when-utf-8-complete-p
  (implies (utf-8-complete-p bytes)
           (consp bytes))
  :rule-classes :forward-chaining
  :enable utf-8-complete-p)

; A whole row decodes to a scalar value.

(defrulel utf8-char=>uchar-of-take-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (acl2::utf8-char=>uchar (take (utf-8-matched-length bytes) bytes)))
  :enable (utf8-char-theory utf-8-row-theory take len
                            acl2::unsigned-byte-listp unsigned-byte-p
                            integer-range-p))

; The first one to four bytes that decode to a scalar value
; are a whole row.

(defrulel utf-8-complete-p-when-utf8-char=>uchar-of-take
  (implies (and (acl2::ubyte8-listp bytes)
                (member-equal k '(1 2 3 4))
                (<= k (len bytes))
                (acl2::utf8-char=>uchar (take k bytes)))
           (and (utf-8-complete-p bytes)
                (equal (utf-8-matched-length bytes) k)))
  :enable (utf8-char-theory utf-8-row-theory take len member-equal))

; A row that the bytes match only in part can be completed.

(local
 (define utf-8-completion ((bytes acl2::ubyte8-listp))
   :guard (consp bytes)
   :returns (row true-listp)
   (append (take (utf-8-matched-length bytes)
                 (acl2::ubyte8-list-fix bytes))
           (repeat (- (utf-8-row-length (car (acl2::ubyte8-list-fix bytes)))
                      (utf-8-matched-length bytes))
                   #x80))
   :verify-guards nil
   :hooks nil))

(defrulel utf-8-complete-p-of-utf-8-completion
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes)
                (not (utf-8-complete-p bytes))
                (<= 2 (utf-8-matched-length bytes)))
           (and (acl2::ubyte8-listp (utf-8-completion bytes))
                (utf-8-complete-p (utf-8-completion bytes))
                (equal (utf-8-matched-length (utf-8-completion bytes))
                       (len (utf-8-completion bytes)))))
  :enable (utf-8-completion utf-8-row-theory take len repeat))

(defrulel utf8-char=>uchar-of-utf-8-completion
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes)
                (not (utf-8-complete-p bytes))
                (<= 2 (utf-8-matched-length bytes)))
           (acl2::utf8-char=>uchar (utf-8-completion bytes)))
  :use (:instance utf8-char=>uchar-of-take-when-utf-8-complete-p
                  (bytes (utf-8-completion bytes)))
  :disable utf8-char=>uchar-of-take-when-utf-8-complete-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel scalar-value-p-of-utf8-char=>uchar
  (implies (acl2::utf8-char=>uchar bytes)
           (scalar-value-p (acl2::utf8-char=>uchar bytes)))
  :enable uchar?-is-scalar-value-p
  :disable acl2::uchar?-of-utf8-char=>uchar
  :use (:instance acl2::uchar?-of-utf8-char=>uchar (acl2::x bytes)))

(defrulel scalar-value-p-of-utf8-char=>uchar-when-utf-8-complete-p
  (implies (utf-8-complete-p bytes)
           (scalar-value-p
            (acl2::utf8-char=>uchar
             (take (utf-8-matched-length bytes)
                   (acl2::ubyte8-list-fix bytes)))))
  :use (:instance utf8-char=>uchar-of-take-when-utf-8-complete-p
                  (bytes (acl2::ubyte8-list-fix bytes)))
  :disable utf8-char=>uchar-of-take-when-utf-8-complete-p)

;;;;;;;;;;;;;;;;;;;;

(define utf-8-decode-loop ((bytes acl2::ubyte8-listp)
                           (acc scalar-value-listp))
  :returns (svs scalar-value-listp)
  :parents (utf-8-decode)
  :short "Tail-recursive code of @(tsee utf-8-decode)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This puts the scalar values in front of @('acc'),
     in the reverse order."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((when (endp bytes)) (scalar-value-list-fix acc))
       (n (utf-8-matched-length bytes))
       ((when (utf-8-complete-p bytes))
        (utf-8-decode-loop (nthcdr n bytes)
                           (cons (acl2::utf8-char=>uchar (take n bytes))
                                 acc))))
    (utf-8-decode-loop (nthcdr n bytes) (cons #xFFFD acc)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-8-decode ((bytes acl2::ubyte8-listp))
  :returns (svs scalar-value-listp)
  :short "Decode a UTF-8 byte sequence into scalar values,
          with U+FFFD Substitution of Maximal Subparts."
  :long
  (xdoc::topstring
   (xdoc::p
    "At each offset, the bytes there are compared
     with the rows of Table 3-7 of [Unicode]
     (see @(tsee utf-8-matched-length)).
     If they match a whole row
     (see @(tsee utf-8-complete-p)),
     they are the encoding of a scalar value,
     which the decoder of @('[books]/unicode') gives
     (@('acl2::utf8-char=>uchar')).
     Otherwise the bytes that match the start of a row,
     or the first byte if none does,
     are replaced by U+FFFD REPLACEMENT CHARACTER.
     Either way, decoding goes on after those bytes.")
   (xdoc::p
    "This is the practice of U+FFFD Substitution of Maximal Subparts:
     see @(see utf-8-substitution)
     and @(see utf-8-substitution-theorems).
     On a well-formed byte sequence,
     this is the decoder of @('[books]/unicode'),
     which fails on the others:
     see @(see utf-8-round-trips).")
   (xdoc::p
    "The executable code is tail-recursive:
     see @(tsee utf-8-decode-loop)."))
  (mbe :logic
       (b* ((bytes (acl2::ubyte8-list-fix bytes))
            ((when (endp bytes)) nil)
            (n (utf-8-matched-length bytes))
            ((when (utf-8-complete-p bytes))
             (cons (acl2::utf8-char=>uchar (take n bytes))
                   (utf-8-decode (nthcdr n bytes)))))
         (cons #xFFFD (utf-8-decode (nthcdr n bytes))))
       :exec (rev (utf-8-decode-loop bytes nil)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :verify-guards nil
  :hooks (:fix)

  ///

  (defrule utf-8-decode-of-nil
    (equal (utf-8-decode nil) nil))

  (defrule consp-of-utf-8-decode
    (equal (consp (utf-8-decode bytes))
           (consp bytes))
    :expand ((utf-8-decode bytes)))

  (defrule utf-8-decode-loop-is-revappend-of-utf-8-decode
    (equal (utf-8-decode-loop bytes acc)
           (revappend (utf-8-decode bytes)
                      (scalar-value-list-fix acc)))
    :induct (utf-8-decode-loop bytes acc)
    :enable (utf-8-decode-loop utf-8-decode))

  (verify-guards utf-8-decode
    :hints (("Goal" :expand ((utf-8-decode bytes))
             :in-theory (enable nfix)))))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-well-formed-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-8 byte sequence is well-formed [Unicode, D86]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that the bytes are one row of Table 3-7 of [Unicode]
     after another (see @(tsee utf-8-complete-p)).
     The theorem @('utf-8-encoded-p-is-utf-8-well-formed-p')
     in @(see utf-8-round-trips) says that
     this is the same as being the encoding of a list of scalar values."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((when (endp bytes)) t)
       ((unless (utf-8-complete-p bytes)) nil))
    (utf-8-well-formed-p (nthcdr (utf-8-matched-length bytes) bytes)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix)

  ///

  (defrule utf-8-well-formed-p-of-nil
    (utf-8-well-formed-p nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The definitions of [Unicode, Section 3.9.6].

(std::define-sk utf-8-encoded-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if a byte sequence is well-formed in UTF-8
          [Unicode, D85, D86]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A byte sequence is well-formed if it follows the specification of UTF-8
     [Unicode, D92, Table 3-7],
     that is, if it is the encoding of a list of scalar values.
     The encoding is that of @('[books]/unicode')
     (@('acl2::ustring=>utf8')).")
   (xdoc::p
    "This predicate is not executable, because of the quantifier.
     The theorem @('utf-8-encoded-p-is-utf-8-well-formed-p')
     says that @(tsee utf-8-well-formed-p) checks the same,
     and the theorem @('utf-8-encoded-p-witness-is-utf-8-decode')
     says that the scalar values that the quantifier finds
     are those that @(tsee utf-8-decode) gives:
     see @(see utf-8-round-trips)."))
  (exists (svs)
          (and (scalar-value-listp svs)
               (equal (acl2::ustring=>utf8 svs)
                      (acl2::ubyte8-list-fix bytes))))
  :guard-hints (("Goal" :in-theory (enable ustring?-is-scalar-value-listp))))

;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-8-starts-with-scalar-value-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-8 byte sequence starts with
          a minimal well-formed code unit subsequence [Unicode, D85a]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A minimal well-formed code unit subsequence
     is a well-formed code unit sequence
     that maps to a single scalar value [Unicode, D85a],
     that is, the encoding of a scalar value.
     The function @('utf-8-first-scalar-value')
     gives the scalar value, when there is one."))
  (exists (sv)
          (and (scalar-value-p sv)
               (acl2::prefixp (acl2::uchar=>utf8 sv)
                              (acl2::ubyte8-list-fix bytes))))
  :skolem-name utf-8-first-scalar-value
  :guard-hints (("Goal" :in-theory (enable uchar?-is-scalar-value-p))))

;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-8-unconvertible-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if the offset where some UTF-8 bytes start
          is unconvertible [Unicode, D93a]."
  :long
  (xdoc::topstring
   (xdoc::p
    "An offset is unconvertible if
     no code unit subsequence starting at that offset is well-formed.
     The bytes from the offset to the end are @('bytes').
     A code unit subsequence starting at the offset
     is @('(take k bytes)')
     for some @('k') from 1 to the length of @('bytes'):
     a code unit sequence has at least one code unit [Unicode, D78]."))
  (forall (k)
          (implies (and (posp k)
                        (<= k (len bytes)))
                   (not (utf-8-encoded-p (take k bytes)))))
  :guard-hints (("Goal" :in-theory (enable nfix posp))))

;;;;;;;;;;;;;;;;;;;;

(std::define-sk utf-8-well-formed-prefix-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if a UTF-8 byte sequence is
          the initial subsequence of a well-formed code unit sequence
          [Unicode, D93b]."
  (exists (svs)
          (and (scalar-value-listp svs)
               (acl2::prefixp (acl2::ubyte8-list-fix bytes)
                              (acl2::ustring=>utf8 svs))))
  :guard-hints (("Goal" :in-theory (enable ustring?-is-scalar-value-listp))))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-maximal-subpart-length-loop ((bytes acl2::ubyte8-listp)
                                           (k natp))
  :guard (<= k (len bytes))
  :returns (length posp :rule-classes :type-prescription)
  :short "The largest @('n') from 1 to @('k')
          such that @('n') is 1
          or the first @('n') bytes
          are the initial subsequence of a well-formed sequence."
  (b* ((k (nfix k)))
    (cond ((<= k 1) 1)
          ((utf-8-well-formed-prefix-p (take k bytes)) k)
          (t (utf-8-maximal-subpart-length-loop bytes (1- k)))))
  :measure (nfix k)
  :hints (("Goal" :in-theory (enable nfix o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-8-maximal-subpart-length ((bytes acl2::ubyte8-listp))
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
     The bytes from the offset to the end are @('bytes')."))
  (utf-8-maximal-subpart-length-loop bytes (len bytes))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-8-substitute-maximal-subparts ((bytes acl2::ubyte8-listp))
  :returns (svs scalar-value-listp)
  :short "Convert UTF-8 bytes to scalar values
          with U+FFFD Substitution of Maximal Subparts
          [Unicode, Section 3.9.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "At an unconvertible offset,
     the maximal subpart is replaced by one U+FFFD.
     At any other offset,
     a minimal well-formed code unit subsequence starts
     (as a theorem in @(see utf-8-substitution-theorems) says),
     and it is converted to its scalar value.
     In both cases the conversion proceeds
     just after what it has converted or replaced."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((when (endp bytes)) nil)
       ((when (utf-8-unconvertible-p bytes))
        (cons #xFFFD
              (utf-8-substitute-maximal-subparts
               (nthcdr (utf-8-maximal-subpart-length bytes) bytes))))
       (sv (scalar-value-fix (utf-8-first-scalar-value bytes))))
    (cons sv
          (utf-8-substitute-maximal-subparts
           (nthcdr (len (acl2::uchar=>utf8 sv)) bytes))))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<
                                     uchar?-is-scalar-value-p)))
  :verify-guards nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about lists.

(defrulel nthcdr-of-len-of-append
  (equal (nthcdr (len x) (append x y))
         y)
  :induct (len x)
  :enable (len nthcdr fix)
  :expand ((append x y)))

(defrulel nthcdr-of-take-same
  (equal (nthcdr n (take n x))
         nil)
  :induct (take n x)
  :enable (take nthcdr))

(defruledl car-when-prefixp
  (implies (and (acl2::prefixp x y)
                (consp x))
           (equal (car y)
                  (car x)))
  :enable acl2::prefixp)

(defrulel prefixp-of-take-and-take
  (implies (and (<= (nfix n) (nfix m))
                (<= (nfix m) (len x)))
           (acl2::prefixp (take n x) (take m x)))
  :use (:instance acl2::prefixp-of-take
                  (acl2::n n)
                  (acl2::x (take m x)))
  :disable acl2::prefixp-of-take)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about the encoding of one scalar value by [books]/unicode.

(defrulel utf8-char=>uchar-of-uchar=>utf8
  (implies (scalar-value-p sv)
           (equal (acl2::utf8-char=>uchar (acl2::uchar=>utf8 sv))
                  sv))
  :enable uchar?-is-scalar-value-p)

(defrulel consp-of-uchar=>utf8
  (consp (acl2::uchar=>utf8 sv))
  :rule-classes :type-prescription
  :enable acl2::uchar=>utf8)

(defrulel true-listp-of-uchar=>utf8
  (true-listp (acl2::uchar=>utf8 sv))
  :rule-classes :type-prescription
  :enable acl2::uchar=>utf8)

(defrulel len-of-uchar=>utf8-upper-bound
  (implies (scalar-value-p sv)
           (<= (len (acl2::uchar=>utf8 sv)) 4))
  :rule-classes :linear
  :enable uchar?-is-scalar-value-p)

(defrulel ubyte8-listp-of-uchar=>utf8
  (implies (scalar-value-p sv)
           (acl2::ubyte8-listp (acl2::uchar=>utf8 sv)))
  :enable (uchar?-is-scalar-value-p
           acl2::ubyte8-listp-rewrite-unsigned-byte-listp))

(defrulel ubyte8-listp-of-ustring=>utf8
  (implies (scalar-value-listp svs)
           (acl2::ubyte8-listp (acl2::ustring=>utf8 svs)))
  :induct (len svs)
  :enable len)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about the rows of Table 3-7 that bytes start with.

(defrulel utf-8-matched-length-upper-bound-row-length
  (implies (and (acl2::ubyte8-listp bytes)
                (< 1 (utf-8-matched-length bytes)))
           (<= (utf-8-matched-length bytes)
               (utf-8-row-length (car bytes))))
  :rule-classes :linear
  :enable utf-8-matched-length)

; The first bytes decide the match.

(defrulel utf-8-matched-length-of-take
  (implies (and (acl2::ubyte8-listp bytes)
                (posp n)
                (<= n (len bytes)))
           (equal (utf-8-matched-length (take n bytes))
                  (min n (utf-8-matched-length bytes))))
  :enable (utf-8-matched-length posp nfix min)
  :expand ((take n bytes)
           (take (+ -1 n) (cdr bytes))
           (take (+ -2 n) (cddr bytes))
           (take (+ -3 n) (cdddr bytes))))

(defrulel utf-8-complete-p-of-take
  (implies (and (acl2::ubyte8-listp bytes)
                (posp n)
                (<= n (len bytes)))
           (equal (utf-8-complete-p (take n bytes))
                  (and (utf-8-complete-p bytes)
                       (<= (utf-8-matched-length bytes) n))))
  :enable (utf-8-complete-p posp nfix min)
  :cases ((< 1 (utf-8-matched-length bytes))))

(defrulel utf-8-matched-length-when-prefixp
  (implies (and (acl2::prefixp x y)
                (consp x)
                (acl2::ubyte8-listp x)
                (acl2::ubyte8-listp y))
           (equal (utf-8-matched-length x)
                  (min (len x) (utf-8-matched-length y))))
  :use (:instance utf-8-matched-length-of-take (n (len x)) (bytes y))
  :disable utf-8-matched-length-of-take
  :enable posp)

(defrulel utf-8-complete-p-when-prefixp
  (implies (and (acl2::prefixp x y)
                (utf-8-complete-p y)
                (consp x)
                (acl2::ubyte8-listp x)
                (acl2::ubyte8-listp y))
           (equal (utf-8-complete-p x)
                  (<= (utf-8-matched-length y) (len x))))
  :enable (utf-8-complete-p car-when-prefixp min))

;;;;;;;;;;;;;;;;;;;;

; Bytes that start with the encoding of a scalar value
; start with a whole row, which is that encoding.

(defrulel utf-8-complete-p-when-prefixp-of-uchar=>utf8
  (implies (and (acl2::prefixp (acl2::uchar=>utf8 sv) bytes)
                (scalar-value-p sv)
                (acl2::ubyte8-listp bytes))
           (and (utf-8-complete-p bytes)
                (equal (utf-8-matched-length bytes)
                       (len (acl2::uchar=>utf8 sv)))))
  :use (:instance utf-8-complete-p-when-utf8-char=>uchar-of-take
                  (k (len (acl2::uchar=>utf8 sv))))
  :disable utf-8-complete-p-when-utf8-char=>uchar-of-take
  :enable member-equal)

(defrulel utf-8-complete-p-of-append-uchar=>utf8
  (implies (and (scalar-value-p sv)
                (acl2::ubyte8-listp rest))
           (and (utf-8-complete-p (append (acl2::uchar=>utf8 sv) rest))
                (equal (utf-8-matched-length
                        (append (acl2::uchar=>utf8 sv) rest))
                       (len (acl2::uchar=>utf8 sv)))))
  :use (:instance utf-8-complete-p-when-prefixp-of-uchar=>utf8
                  (bytes (append (acl2::uchar=>utf8 sv) rest)))
  :disable utf-8-complete-p-when-prefixp-of-uchar=>utf8)

; A whole row is the encoding of the scalar value that it decodes to.

(defrulel uchar=>utf8-of-utf8-char=>uchar-of-take
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (equal (acl2::uchar=>utf8
                   (acl2::utf8-char=>uchar
                    (take (utf-8-matched-length bytes) bytes)))
                  (take (utf-8-matched-length bytes) bytes))))

;;;;;;;;;;;;;;;;;;;;

; Decoding and well-formedness of an encoding.

(defrulel utf-8-decode-of-append-uchar=>utf8
  (implies (and (scalar-value-p sv)
                (acl2::ubyte8-listp rest))
           (equal (utf-8-decode (append (acl2::uchar=>utf8 sv) rest))
                  (cons sv (utf-8-decode rest))))
  :expand ((utf-8-decode (append (acl2::uchar=>utf8 sv) rest)))
  :enable nfix)

(defrulel utf-8-well-formed-p-of-append-uchar=>utf8
  (implies (and (scalar-value-p sv)
                (acl2::ubyte8-listp rest))
           (equal (utf-8-well-formed-p (append (acl2::uchar=>utf8 sv) rest))
                  (utf-8-well-formed-p rest)))
  :expand ((utf-8-well-formed-p (append (acl2::uchar=>utf8 sv) rest))))

; The decoder of [books]/unicode fails where the bytes cannot be split
; into encodings of scalar values.

(defrulel utf8=>ustring-when-not-utf8-partition
  (implies (not (mv-nth 0 (acl2::utf8-partition bytes)))
           (equal (acl2::utf8=>ustring bytes)
                  'acl2::fail))
  :enable acl2::utf8=>ustring)

(defrulel ustring=>utf8-of-utf-8-decode-when-ubyte8-listp
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-well-formed-p bytes))
           (equal (acl2::ustring=>utf8 (utf-8-decode bytes))
                  bytes))
  :induct (utf-8-well-formed-p bytes)
  :enable (utf-8-well-formed-p utf-8-decode nfix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-8-round-trips
  :parents (utf-8-substitution)
  :short "Theorems relating @(tsee utf-8-decode)
          to the UTF-8 encoder and decoder of @('[books]/unicode')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The encoder of @('[books]/unicode') is @('acl2::ustring=>utf8').
     The first three theorems say that
     @(tsee utf-8-decode) gives back the scalar values that were encoded,
     that encodings are well-formed,
     and that encoding the decoding of well-formed bytes
     gives back the bytes.
     The next two say that being well-formed
     is the same as being the encoding of a list of scalar values,
     and that @(tsee utf-8-decode) gives the scalar values
     that the quantifier of @(tsee utf-8-encoded-p) finds.")
   (xdoc::p
    "The decoder of @('[books]/unicode') is @('acl2::utf8=>ustring'),
     which gives @('acl2::fail') on ill-formed bytes.
     The last theorem says that it gives the same as @(tsee utf-8-decode)
     on well-formed bytes.
     It is disabled:
     enable it to rewrite that decoder to the one here."))

  (defrule utf-8-decode-of-ustring=>utf8
    (implies (scalar-value-listp svs)
             (equal (utf-8-decode (acl2::ustring=>utf8 svs))
                    svs))
    :induct (len svs)
    :enable len
    :expand ((acl2::ustring=>utf8 svs)))

  (defrule utf-8-well-formed-p-of-ustring=>utf8
    (implies (scalar-value-listp svs)
             (utf-8-well-formed-p (acl2::ustring=>utf8 svs)))
    :induct (len svs)
    :enable len
    :expand ((acl2::ustring=>utf8 svs)))

  (defrule ustring=>utf8-of-utf-8-decode
    (implies (utf-8-well-formed-p bytes)
             (equal (acl2::ustring=>utf8 (utf-8-decode bytes))
                    (acl2::ubyte8-list-fix bytes)))
    :use (:instance ustring=>utf8-of-utf-8-decode-when-ubyte8-listp
                    (bytes (acl2::ubyte8-list-fix bytes))))

  (defrule utf-8-encoded-p-is-utf-8-well-formed-p
    (equal (utf-8-encoded-p bytes)
           (utf-8-well-formed-p bytes))
    :use ((:instance utf-8-encoded-p-suff
                     (svs (utf-8-decode bytes)))
          (:instance utf-8-well-formed-p-of-ustring=>utf8
                     (svs (utf-8-encoded-p-witness bytes))))
    :enable utf-8-encoded-p
    :disable (utf-8-encoded-p-suff
              utf-8-well-formed-p-of-ustring=>utf8))

  (defrule utf-8-encoded-p-witness-is-utf-8-decode
    (implies (utf-8-encoded-p bytes)
             (equal (utf-8-encoded-p-witness bytes)
                    (utf-8-decode bytes)))
    :enable utf-8-encoded-p
    :use (:instance utf-8-decode-of-ustring=>utf8
                    (svs (utf-8-encoded-p-witness bytes)))
    :disable (utf-8-decode-of-ustring=>utf8
              utf-8-encoded-p-is-utf-8-well-formed-p))

  (defruled utf8=>ustring-in-terms-of-utf-8-decode
    (implies (acl2::ubyte8-listp bytes)
             (equal (acl2::utf8=>ustring bytes)
                    (if (utf-8-well-formed-p bytes)
                        (utf-8-decode bytes)
                      'acl2::fail)))
    :use ((:instance acl2::utf8=>ustring-of-ustring=>utf8
                     (acl2::x (utf-8-decode bytes)))
          (:instance utf-8-encoded-p-suff
                     (svs (acl2::utf8=>ustring bytes))))
    :disable (acl2::utf8=>ustring-of-ustring=>utf8
              utf-8-encoded-p-suff)
    :enable ustring?-is-scalar-value-listp
    :cases ((mv-nth 0 (acl2::utf8-partition bytes)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An offset is convertible exactly where a whole row starts.

(defrulel utf-8-unconvertible-p-when-not-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (not (utf-8-complete-p bytes)))
           (utf-8-unconvertible-p bytes))
  :enable (utf-8-unconvertible-p posp nfix)
  :expand ((utf-8-well-formed-p
            (take (utf-8-unconvertible-p-witness bytes) bytes))))

(defrulel not-utf-8-unconvertible-p-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (not (utf-8-unconvertible-p bytes)))
  :use (:instance utf-8-unconvertible-p-necc
                  (k (utf-8-matched-length bytes)))
  :disable utf-8-unconvertible-p-necc
  :enable (posp nfix min)
  :expand ((utf-8-well-formed-p (take (utf-8-matched-length bytes) bytes))))

(defrulel utf-8-starts-with-scalar-value-p-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (utf-8-starts-with-scalar-value-p bytes))
  :use (:instance utf-8-starts-with-scalar-value-p-suff
                  (sv (acl2::utf8-char=>uchar
                       (take (utf-8-matched-length bytes) bytes))))
  :disable utf-8-starts-with-scalar-value-p-suff
  :enable nfix)

(defrulel utf-8-complete-p-when-utf-8-starts-with-scalar-value-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-starts-with-scalar-value-p bytes))
           (utf-8-complete-p bytes))
  :enable utf-8-starts-with-scalar-value-p)

(defrulel utf-8-first-scalar-value-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (equal (utf-8-first-scalar-value bytes)
                  (acl2::utf8-char=>uchar
                   (take (utf-8-matched-length bytes) bytes))))
  :use (utf-8-starts-with-scalar-value-p-when-utf-8-complete-p
        (:instance utf-8-complete-p-when-prefixp-of-uchar=>utf8
                   (sv (utf-8-first-scalar-value bytes))))
  :disable (utf-8-starts-with-scalar-value-p-when-utf-8-complete-p
            utf-8-complete-p-when-prefixp-of-uchar=>utf8)
  :enable utf-8-starts-with-scalar-value-p)

;;;;;;;;;;;;;;;;;;;;

; The start of an encoding is a whole row,
; or the start of a row up to the end of the bytes.

(defrulel not-prefixp-of-ustring=>utf8
  (implies (and (consp x)
                (acl2::ubyte8-listp x)
                (not (utf-8-complete-p x))
                (not (equal (utf-8-matched-length x) (len x)))
                (scalar-value-listp svs))
           (not (acl2::prefixp x (acl2::ustring=>utf8 svs))))
  :expand ((acl2::ustring=>utf8 svs))
  :disable acl2::prefixp-of-append-arg2
  :enable min)

(defrulel not-utf-8-well-formed-prefix-p-of-take
  (implies (and (acl2::ubyte8-listp bytes)
                (not (utf-8-complete-p bytes))
                (natp n)
                (< (utf-8-matched-length bytes) n)
                (<= n (len bytes)))
           (not (utf-8-well-formed-prefix-p (take n bytes))))
  :use (:instance not-prefixp-of-ustring=>utf8
                  (x (take n bytes))
                  (svs (utf-8-well-formed-prefix-p-witness (take n bytes))))
  :disable not-prefixp-of-ustring=>utf8
  :enable (utf-8-well-formed-prefix-p posp nfix zp min))

; Bytes that match the start of a row in two or more bytes
; are the start of an encoding.

(defrulel prefixp-of-take-and-utf-8-completion
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes)
                (<= (nfix n) (utf-8-matched-length bytes)))
           (acl2::prefixp (take n bytes) (utf-8-completion bytes)))
  :enable (utf-8-completion nfix))

(defrulel utf-8-well-formed-prefix-p-of-take
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes)
                (not (utf-8-complete-p bytes))
                (natp n)
                (<= 2 n)
                (<= n (utf-8-matched-length bytes)))
           (utf-8-well-formed-prefix-p (take n bytes)))
  :use (:instance utf-8-well-formed-prefix-p-suff
                  (bytes (take n bytes))
                  (svs (list (acl2::utf8-char=>uchar
                              (utf-8-completion bytes)))))
  :disable utf-8-well-formed-prefix-p-suff
  :enable nfix)

(defrulel utf-8-maximal-subpart-length-loop-when-not-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes)
                (not (utf-8-complete-p bytes))
                (natp k)
                (<= (utf-8-matched-length bytes) k)
                (<= k (len bytes)))
           (equal (utf-8-maximal-subpart-length-loop bytes k)
                  (utf-8-matched-length bytes)))
  :induct (utf-8-maximal-subpart-length-loop bytes k)
  :enable (utf-8-maximal-subpart-length-loop nfix))

(defrulel utf-8-maximal-subpart-length-when-not-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes)
                (not (utf-8-complete-p bytes)))
           (equal (utf-8-maximal-subpart-length bytes)
                  (utf-8-matched-length bytes)))
  :enable utf-8-maximal-subpart-length)

;;;;;;;;;;;;;;;;;;;;

(defrulel utf-8-substitute-maximal-subparts-when-ubyte8-listp
  (implies (acl2::ubyte8-listp bytes)
           (equal (utf-8-substitute-maximal-subparts bytes)
                  (utf-8-decode bytes)))
  :induct (utf-8-decode bytes)
  :enable (utf-8-decode nfix)
  :expand ((utf-8-substitute-maximal-subparts bytes)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-8-substitution-theorems
  :parents (utf-8-substitution)
  :short "Theorems about U+FFFD Substitution of Maximal Subparts in UTF-8."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that @(tsee utf-8-decode)
     does the U+FFFD Substitution of Maximal Subparts.
     The others say what the definitions mean for UTF-8,
     for a list of bytes:
     an offset is unconvertible
     exactly where the bytes do not start with a whole row of Table 3-7
     (see @(tsee utf-8-complete-p)),
     which includes where the bytes end;
     an offset is unconvertible
     exactly where no minimal well-formed subsequence starts;
     the maximal subpart at an unconvertible offset
     consists of the bytes that match the start of a row,
     or of the first byte if none does
     (see @(tsee utf-8-matched-length));
     and the minimal well-formed subsequence at a convertible offset
     is that of the scalar value that @(tsee utf-8-decode) gives first."))

  (defrule utf-8-substitute-maximal-subparts-is-utf-8-decode
    (equal (utf-8-substitute-maximal-subparts bytes)
           (utf-8-decode bytes))
    :enable utf-8-substitute-maximal-subparts
    :disable utf-8-substitute-maximal-subparts-when-ubyte8-listp
    :use (:instance utf-8-substitute-maximal-subparts-when-ubyte8-listp
                    (bytes (acl2::ubyte8-list-fix bytes))))

  (defruled utf-8-unconvertible-p-alt-def
    (implies (acl2::ubyte8-listp bytes)
             (equal (utf-8-unconvertible-p bytes)
                    (not (utf-8-complete-p bytes))))
    :cases ((utf-8-complete-p bytes)))

  (defrule utf-8-starts-with-scalar-value-p-is-not-unconvertible
    (implies (acl2::ubyte8-listp bytes)
             (equal (utf-8-starts-with-scalar-value-p bytes)
                    (not (utf-8-unconvertible-p bytes))))
    :cases ((utf-8-complete-p bytes)))

  (defrule utf-8-maximal-subpart-length-when-unconvertible-p
    (implies (and (acl2::ubyte8-listp bytes)
                  (consp bytes)
                  (utf-8-unconvertible-p bytes))
             (equal (utf-8-maximal-subpart-length bytes)
                    (utf-8-matched-length bytes)))
    :cases ((utf-8-complete-p bytes)))

  (defrule utf-8-first-scalar-value-when-starts-with-scalar-value-p
    (implies (and (acl2::ubyte8-listp bytes)
                  (utf-8-starts-with-scalar-value-p bytes))
             (equal (utf-8-first-scalar-value bytes)
                    (car (utf-8-decode bytes))))
    :expand ((utf-8-decode bytes))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(verify-guards utf-8-substitute-maximal-subparts
  :hints (("Goal" :in-theory (enable nfix uchar?-is-scalar-value-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local
 (defun nthcdr-of-take-induct (n m x)
   (if (or (zp n) (zp m))
       (list n m x)
     (nthcdr-of-take-induct (- n 1) (- m 1) (cdr x)))))

(defruledl nthcdr-of-take
  (equal (nthcdr n (take m x))
         (take (- (nfix m) (nfix n)) (nthcdr n x)))
  :induct (nthcdr-of-take-induct n m x)
  :enable (nthcdr take nfix fix))

(defrulel len-of-nthcdr-linear
  (implies (and (natp n)
                (<= n (len x)))
           (equal (len (nthcdr n x))
                  (- (len x) n)))
  :rule-classes :linear
  :enable nfix)

(defrulel utf-8-well-formed-p-of-take-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes)
                (natp k)
                (<= (utf-8-matched-length bytes) k)
                (<= k (len bytes)))
           (equal (utf-8-well-formed-p (take k bytes))
                  (utf-8-well-formed-p
                   (take (- k (utf-8-matched-length bytes))
                         (nthcdr (utf-8-matched-length bytes) bytes)))))
  :expand ((utf-8-well-formed-p (take k bytes)))
  :enable (nthcdr-of-take nfix min posp))

(defrulel utf-8-well-formed-p-of-take-of-plus-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes)
                (natp m)
                (<= m (len (nthcdr (utf-8-matched-length bytes) bytes))))
           (equal (utf-8-well-formed-p
                   (take (+ (utf-8-matched-length bytes) m) bytes))
                  (utf-8-well-formed-p
                   (take m (nthcdr (utf-8-matched-length bytes) bytes)))))
  :expand ((utf-8-well-formed-p
            (take (+ m (utf-8-matched-length bytes)) bytes))
           (utf-8-well-formed-p
            (take (+ (utf-8-matched-length bytes) m) bytes)))
  :enable (nthcdr-of-take nfix fix min posp)
  :disable utf-8-well-formed-p-of-take-when-utf-8-complete-p)

(local
 (defun utf-8-error-offset-induct (bytes k)
   (declare (xargs :measure (len bytes)
                   :hints (("Goal" :in-theory (enable len nfix
                                                      o-p o-finp o<)))
                   :verify-guards nil))
   (b* ((bytes (acl2::ubyte8-list-fix bytes))
        ((unless (utf-8-complete-p bytes)) (list bytes k))
        (n (utf-8-matched-length bytes)))
     (utf-8-error-offset-induct (nthcdr n bytes) (- k n)))))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-error-offset ((bytes acl2::ubyte8-listp))
  :returns (offset natp :rule-classes (:rewrite :type-prescription))
  :short "The offset of the first error in a UTF-8 byte sequence,
          or its length if there is none."
  :long
  (xdoc::topstring
   (xdoc::p
    "A conversion that treats ill-formed bytes as an error
     [Unicode, D93, C10]
     goes from one row of Table 3-7 of [Unicode] to the next,
     as @(tsee utf-8-well-formed-p) does,
     and stops at the first offset where no whole row starts,
     which is unconvertible [Unicode, D93a]
     (see @(see utf-8-substitution-theorems)).
     This is that offset.
     If the bytes are well-formed, it is their length,
     which this library counts as unconvertible too.")
   (xdoc::p
    "The theorems below say what the offset is
     without reference to how it is computed:
     the bytes before it are well-formed,
     and no longer prefix of the bytes is.
     The other theorems say
     that the offset is the length of the bytes
     exactly when they are well-formed,
     and that it is unconvertible.
     The maximal subpart there,
     which the conversion of @(tsee utf-8-decode) replaces by U+FFFD,
     has the length that the theorem
     @('utf-8-maximal-subpart-length-when-unconvertible-p')
     in @(see utf-8-substitution-theorems) gives."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((unless (utf-8-complete-p bytes)) 0)
       (n (utf-8-matched-length bytes)))
    (+ n (utf-8-error-offset (nthcdr n bytes))))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defrule utf-8-error-offset-upper-bound
    (<= (utf-8-error-offset bytes) (len bytes))
    :rule-classes :linear
    :induct (utf-8-error-offset bytes)
    :enable nfix)

  (defrule utf-8-well-formed-p-of-take-of-utf-8-error-offset
    (implies (acl2::ubyte8-listp bytes)
             (utf-8-well-formed-p (take (utf-8-error-offset bytes) bytes)))
    :induct (utf-8-error-offset bytes)
    :enable nfix
    :disable utf-8-well-formed-p-of-take-when-utf-8-complete-p)

  (defrule utf-8-well-formed-p-of-take-past-utf-8-error-offset
    (implies (and (acl2::ubyte8-listp bytes)
                  (natp k)
                  (< (utf-8-error-offset bytes) k)
                  (<= k (len bytes)))
             (not (utf-8-well-formed-p (take k bytes))))
    :induct (utf-8-error-offset-induct bytes k)
    :enable (nfix nthcdr-of-take posp natp min fix)
    :expand ((utf-8-well-formed-p (take k bytes))))

  (defrule equal-of-utf-8-error-offset-and-len
    (equal (equal (utf-8-error-offset bytes) (len bytes))
           (utf-8-well-formed-p bytes))
    :induct (utf-8-error-offset bytes)
    :enable (utf-8-well-formed-p nfix fix len))

  (defrule utf-8-unconvertible-p-of-nthcdr-of-utf-8-error-offset
    (implies (acl2::ubyte8-listp bytes)
             (utf-8-unconvertible-p (nthcdr (utf-8-error-offset bytes) bytes)))
    :induct (utf-8-error-offset bytes)
    :enable nfix)
)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc utf-8-code-point-boundaries
  :parents (utf-8)
  :short "The offsets of a UTF-8 byte sequence
          at which the encoding of a scalar value starts."
  :long
  (xdoc::topstring
   (xdoc::p
    "A well-formed UTF-8 byte sequence is
     the encodings of some scalar values, one after the other
     [Unicode, D85a and D86].
     A program that cuts such a sequence in two
     must cut between two of those encodings,
     so that both parts are well-formed:
     at an offset where the encoding of a scalar value starts,
     or at the end.
     These offsets are the code point boundaries.
     The Unicode Standard speaks of the boundaries of code points
     in a code unit sequence [Unicode, Section 2.5]
     without a numbered definition.")
   (xdoc::p
    "Here an offset is a code point boundary of a byte sequence
     if the bytes before it are well-formed
     (see @(tsee utf-8-code-point-boundary-p)).
     The theorems say that, in the encoding of a list of scalar values,
     these are the offsets at which the encodings
     of the scalar values start, and the length
     (see @(tsee utf-8-code-point-offsets));
     and that, in a well-formed byte sequence,
     an offset before the end is a boundary
     exactly when the byte there is not
     one of @('80') to @('BF') (see @(tsee utf-8-trailing-byte-p)),
     which is the test that implementations use
     (see @(see utf-8-code-point-boundary-theorems)).")))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-code-point-boundary-p ((offset natp)
                                     (bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :parents (utf-8-code-point-boundaries)
  :short "Check if an offset of a UTF-8 byte sequence
          is a code point boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "The offset is a number of bytes from the start of the sequence.
     It is a boundary if it is at most the length of the sequence
     and the bytes before it are well-formed
     (see @(tsee utf-8-well-formed-p)).
     So 0 is a boundary of every sequence,
     the length is a boundary exactly when the sequence is well-formed,
     and no greater number is one.
     See @(see utf-8-code-point-boundaries)."))
  (b* ((offset (lnfix offset))
       (bytes (acl2::ubyte8-list-fix bytes)))
    (and (<= offset (len bytes))
         (utf-8-well-formed-p (take offset bytes))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-code-point-offsets ((svs scalar-value-listp) (offset natp))
  :returns (offsets nat-listp)
  :parents (utf-8-code-point-boundaries)
  :short "The offsets at which the encodings of the scalar values
          of a list start in UTF-8, and the offset at which they end."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument is the offset at which
     the encoding of the first scalar value starts:
     0 for the offsets in the encoding of the list.
     The result has one more element than the list;
     the last one is the offset just after the last encoding.
     The encoder is that of @('[books]/unicode')
     (@('acl2::uchar=>utf8'))."))
  (b* ((offset (lnfix offset))
       ((when (endp svs)) (list offset)))
    (cons offset
          (utf-8-code-point-offsets
           (cdr svs)
           (+ offset
              (len (acl2::uchar=>utf8 (scalar-value-fix (car svs))))))))
  :guard-hints (("Goal" :in-theory (enable uchar?-is-scalar-value-p)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Inside a row of Table 3-7, after the first byte,
; the bytes are from 80 to BF and no prefix is well-formed.

(defrulel utf-8-trailing-byte-p-of-nth-inside-row
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes)
                (natp k)
                (< k (utf-8-matched-length bytes)))
           (equal (utf-8-trailing-byte-p (nth k bytes))
                  (not (equal k 0))))
  :enable (utf-8-row-theory nth natp)
  :cases ((equal k 0) (equal k 1) (equal k 2) (equal k 3)))

(defrulel utf-8-well-formed-p-of-take-inside-row
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes)
                (natp k)
                (< k (utf-8-matched-length bytes)))
           (equal (utf-8-well-formed-p (take k bytes))
                  (equal k 0)))
  :cases ((equal k 0))
  :expand ((utf-8-well-formed-p (take k bytes)))
  :enable (posp natp nfix))

(local
 (defun utf-8-boundary-induct (bytes k)
   (declare (xargs :measure (len bytes)
                   :hints (("Goal" :in-theory (enable len nfix o-p o-finp
                                                      o<)))))
   (b* (((unless (utf-8-complete-p bytes)) (list bytes k))
        (n (utf-8-matched-length bytes))
        ((when (< (nfix k) n)) (list bytes k)))
     (utf-8-boundary-induct (nthcdr n bytes) (- (nfix k) n)))))

(defrulel nth-in-terms-of-nthcdr
  (implies (and (natp k)
                (natp n)
                (<= n k))
           (equal (nth k x)
                  (nth (- k n) (nthcdr n x))))
  :rule-classes nil
  :enable (natp nfix fix))

(defrulel utf-8-well-formed-p-of-take-in-terms-of-trailing-byte
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-well-formed-p bytes)
                (natp k)
                (< k (len bytes)))
           (equal (utf-8-well-formed-p (take k bytes))
                  (not (utf-8-trailing-byte-p (nth k bytes)))))
  :induct (utf-8-boundary-induct bytes k)
  :expand ((utf-8-well-formed-p bytes))
  :enable (nfix natp posp fix)
  :hints ('(:use (:instance nth-in-terms-of-nthcdr
                            (x bytes)
                            (n (utf-8-matched-length bytes))))))

; The offsets of a list of scalar values are at or after the first one.

(defrulel lower-bound-when-member-equal-of-utf-8-code-point-offsets
  (implies (member-equal k (utf-8-code-point-offsets svs offset))
           (<= (nfix offset) k))
  :rule-classes nil
  :induct (utf-8-code-point-offsets svs offset)
  :enable (utf-8-code-point-offsets member-equal nfix))

(local
 (defun utf-8-offsets-induct (svs k offset)
   (if (endp svs)
       (list k offset)
     (utf-8-offsets-induct
      (cdr svs)
      (- k (len (acl2::uchar=>utf8 (car svs))))
      (+ offset (len (acl2::uchar=>utf8 (car svs))))))))

(defrulel utf-8-code-point-offsets-when-not-consp
  (implies (not (consp svs))
           (equal (utf-8-code-point-offsets svs offset)
                  (list (nfix offset))))
  :enable utf-8-code-point-offsets)

(defrulel len-of-uchar=>utf8-lower-bound
  (<= 1 (len (acl2::uchar=>utf8 sv)))
  :rule-classes :linear
  :enable len)

(defrulel utf-8-well-formed-p-of-take-of-append-uchar=>utf8
  (implies (and (scalar-value-p sv)
                (acl2::ubyte8-listp rest)
                (natp k)
                (<= k (+ (len (acl2::uchar=>utf8 sv)) (len rest))))
           (equal (utf-8-well-formed-p
                   (take k (append (acl2::uchar=>utf8 sv) rest)))
                  (if (< k (len (acl2::uchar=>utf8 sv)))
                      (equal k 0)
                    (utf-8-well-formed-p
                     (take (- k (len (acl2::uchar=>utf8 sv))) rest)))))
  :use ((:instance utf-8-well-formed-p-of-take-inside-row
                   (bytes (append (acl2::uchar=>utf8 sv) rest)))
        (:instance utf-8-well-formed-p-of-take-when-utf-8-complete-p
                   (bytes (append (acl2::uchar=>utf8 sv) rest))))
  :disable (utf-8-well-formed-p-of-take-inside-row
            utf-8-well-formed-p-of-take-when-utf-8-complete-p
            acl2::take-of-append))

(defrulel utf-8-well-formed-p-of-take-of-ustring=>utf8
  (implies (and (scalar-value-listp svs)
                (natp k)
                (natp offset)
                (<= k (len (acl2::ustring=>utf8 svs))))
           (iff (utf-8-well-formed-p (take k (acl2::ustring=>utf8 svs)))
                (member-equal (+ offset k)
                              (utf-8-code-point-offsets svs offset))))
  :rule-classes nil
  :induct (utf-8-offsets-induct svs k offset)
  :expand ((acl2::ustring=>utf8 svs)
           (utf-8-code-point-offsets svs offset))
  :enable (member-equal nfix natp fix len)
  :disable acl2::take-of-append
  :hints ('(:use (:instance
                  lower-bound-when-member-equal-of-utf-8-code-point-offsets
                  (k (+ offset k))
                  (svs (cdr svs))
                  (offset (+ offset
                             (len (acl2::uchar=>utf8 (car svs)))))))))

(defrulel not-member-equal-of-utf-8-code-point-offsets-when-above
  (implies (and (scalar-value-listp svs)
                (< (+ (nfix offset) (len (acl2::ustring=>utf8 svs))) k))
           (not (member-equal k (utf-8-code-point-offsets svs offset))))
  :induct (utf-8-code-point-offsets svs offset)
  :expand ((acl2::ustring=>utf8 svs))
  :enable (utf-8-code-point-offsets member-equal nfix fix len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection utf-8-code-point-boundary-theorems
  :parents (utf-8-code-point-boundaries)
  :short "Theorems about the code point boundaries
          of a UTF-8 byte sequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first two theorems are about the offsets 0
     and the length of the sequence.
     The third says that, in a well-formed sequence,
     an offset before the end is a boundary
     exactly when the byte at that offset
     is not one of @('80') to @('BF').
     The fourth says that the boundaries of the encoding
     of a list of scalar values are the offsets
     that @(tsee utf-8-code-point-offsets) gives.
     The encoder is that of @('[books]/unicode')
     (@('acl2::ustring=>utf8')).")
   (xdoc::p
    "The last two theorems are about any byte sequence:
     the offset of its first error (see @(tsee utf-8-error-offset))
     is a boundary, and no boundary is after it."))

  (defrule utf-8-code-point-boundary-p-of-0
    (utf-8-code-point-boundary-p 0 bytes)
    :enable utf-8-code-point-boundary-p)

  (defrule utf-8-code-point-boundary-p-of-len
    (equal (utf-8-code-point-boundary-p (len bytes) bytes)
           (utf-8-well-formed-p bytes))
    :enable (utf-8-code-point-boundary-p nfix)
    :use (:instance lemma (bytes (acl2::ubyte8-list-fix bytes)))
    :prep-lemmas
    ((defrule lemma
       (implies (true-listp bytes)
                (equal (take (len bytes) bytes)
                       bytes))
       :rule-classes nil)))

  (defrule utf-8-code-point-boundary-p-in-terms-of-trailing-byte
    (implies (and (utf-8-well-formed-p bytes)
                  (natp offset)
                  (< offset (len bytes)))
             (equal (utf-8-code-point-boundary-p offset bytes)
                    (not (utf-8-trailing-byte-p
                          (nth offset (acl2::ubyte8-list-fix bytes))))))
    :enable (utf-8-code-point-boundary-p nfix))

  (defrule utf-8-code-point-boundary-p-of-ustring=>utf8
    (implies (scalar-value-listp svs)
             (iff (utf-8-code-point-boundary-p offset
                                               (acl2::ustring=>utf8 svs))
                  (member-equal (nfix offset)
                                (utf-8-code-point-offsets svs 0))))
    :enable (utf-8-code-point-boundary-p nfix fix)
    :use ((:instance utf-8-well-formed-p-of-take-of-ustring=>utf8
                     (k (nfix offset))
                     (offset 0))
          (:instance not-member-equal-of-utf-8-code-point-offsets-when-above
                     (k (nfix offset))
                     (offset 0)))
    :disable not-member-equal-of-utf-8-code-point-offsets-when-above)

  (defrule utf-8-code-point-boundary-p-of-utf-8-error-offset
    (utf-8-code-point-boundary-p (utf-8-error-offset bytes) bytes)
    :enable (utf-8-code-point-boundary-p nfix)
    :use (:instance utf-8-well-formed-p-of-take-of-utf-8-error-offset
                    (bytes (acl2::ubyte8-list-fix bytes)))
    :disable utf-8-well-formed-p-of-take-of-utf-8-error-offset)

  (defrule utf-8-error-offset-when-utf-8-code-point-boundary-p
    (implies (utf-8-code-point-boundary-p offset bytes)
             (<= (nfix offset) (utf-8-error-offset bytes)))
    :rule-classes ((:linear :trigger-terms ((utf-8-error-offset bytes))))
    :enable (utf-8-code-point-boundary-p nfix)
    :use (:instance utf-8-well-formed-p-of-take-past-utf-8-error-offset
                    (bytes (acl2::ubyte8-list-fix bytes))
                    (k (nfix offset)))
    :disable utf-8-well-formed-p-of-take-past-utf-8-error-offset))
