; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "utf-8-substitution")
(include-book "utf-16")
(include-book "utf-32")

(local (include-book "kestrel/bv/bvcat" :dir :system))
(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ encoding-form-conversions
  :parents (unicode)
  :short "Conversions between the encoding forms UTF-8, UTF-16 and UTF-32
          [Unicode, D93]."
  :long
  (xdoc::topstring
   (xdoc::p
    "An encoding form conversion goes directly
     from the code units of one encoding form
     to those of another [Unicode, D93].
     [Unicode, Section 3.9.4] says that it gives the same result
     as converting the code units into scalar values
     and the scalar values into the code units of the other form,
     and that a conformant conversion treats
     an ill-formed code unit sequence as an error condition,
     so that it neither interprets nor emits one [Unicode, C10].")
   (xdoc::p
    "This topic has two conversions
     from each of the three forms to each of the others.
     One, such as @(tsee utf-8-to-utf-16),
     goes on after an ill-formed part:
     it replaces each maximal subpart by U+FFFD,
     as the decoders do
     (see @(see utf-8-substitution), @(see utf-16-substitution)
     and @(see utf-32-substitution)).
     The other, such as @(tsee utf-8-to-utf-16-strict),
     treats an ill-formed part as an error:
     it says whether the code units are well-formed,
     and it converts the code units before the first error
     (see @(tsee utf-8-error-offset)).")
   (xdoc::p
    "The conversions between UTF-8 and UTF-16 compute
     the code units of each character from those of the other form,
     with the bits of Tables 3-5 and 3-6 of [Unicode],
     without computing its scalar value:
     see @(tsee utf-8-minimal-subsequence-to-utf-16)
     and @(tsee utf-16-minimal-subsequence-to-utf-8).
     The code units of UTF-32 are the scalar values
     (see @(tsee utf-32-encode)),
     so the decoders are the conversions to UTF-32,
     and the conversions from UTF-32 encode each code unit.")
   (xdoc::p
    "The theorems say that each conversion
     gives what decoding and then encoding gives,
     as [Unicode, D93] requires.
     For example, @('utf-8-to-utf-16-is-utf-16-encode-of-utf-8-decode')
     says that @('(utf-8-to-utf-16 bytes)') is
     @('(utf-16-encode (utf-8-decode bytes))').
     The theorems of the strict conversions say that,
     when the code units are well-formed,
     they give what the other conversions give.
     The encoder of UTF-8 is @('acl2::ustring=>utf8')
     (see @(see utf-8-round-trips))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts about code units.

(defrulel natp-of-car-when-ubyte8-listp
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes))
           (natp (car bytes)))
  :rule-classes :type-prescription
  :enable (acl2::ubyte8-listp acl2::ubyte8p unsigned-byte-p integer-range-p))

(defrulel car-upper-bound-when-ubyte8-listp
  (implies (and (acl2::ubyte8-listp bytes)
                (consp bytes))
           (< (car bytes) #x100))
  :rule-classes :linear
  :enable (acl2::ubyte8-listp acl2::ubyte8p unsigned-byte-p integer-range-p))

(defrulel ubyte8-listp-of-uchar=>utf8
  (implies (scalar-value-p sv)
           (acl2::ubyte8-listp (acl2::uchar=>utf8 sv)))
  :enable (uchar?-is-scalar-value-p
           acl2::ubyte8-listp-rewrite-unsigned-byte-listp))

(defrulel ubyte16-fix-upper-bound
  (< (acl2::ubyte16-fix x) #x10000)
  :rule-classes :linear
  :enable (acl2::ubyte16-fix acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel car-upper-bound-when-ubyte16-listp
  (implies (and (acl2::ubyte16-listp units)
                (consp units))
           (< (car units) #x10000))
  :rule-classes :linear
  :enable (acl2::ubyte16-listp acl2::ubyte16p unsigned-byte-p
                               integer-range-p))

(defrulel ubyte16p-when-ubyte8p
  (implies (acl2::ubyte8p x)
           (acl2::ubyte16p x))
  :enable (acl2::ubyte8p acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel ubyte8p-when-natp-and-below
  (implies (and (natp x)
                (< x #x100))
           (acl2::ubyte8p x))
  :enable (acl2::ubyte8p unsigned-byte-p integer-range-p))

(defrulel ubyte16p-when-natp-and-below
  (implies (and (natp x)
                (< x #x10000))
           (acl2::ubyte16p x))
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel ubyte8p-of-bvcat
  (implies (and (natp highsize)
                (natp lowsize)
                (equal (+ highsize lowsize) 8))
           (acl2::ubyte8p (acl2::bvcat highsize x lowsize y)))
  :enable acl2::ubyte8p)

(defrulel ubyte16p-of-bvcat
  (implies (and (natp highsize)
                (natp lowsize)
                (<= (+ highsize lowsize) 16))
           (acl2::ubyte16p (acl2::bvcat highsize x lowsize y)))
  :enable acl2::ubyte16p)

(defrulel ubyte32-listp-when-scalar-value-listp
  (implies (scalar-value-listp x)
           (acl2::ubyte32-listp x))
  :induct (len x)
  :enable (scalar-value-listp acl2::ubyte32-listp len
           scalar-value-p code-point-p acl2::ubyte32p
           unsigned-byte-p integer-range-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-8-minimal-subsequence-to-utf-16 ((bytes acl2::ubyte8-listp))
  :guard (and (consp bytes)
              (<= (len bytes) 4))
  :returns (units acl2::ubyte16-listp)
  :short "The UTF-16 code units of the scalar value
          that a minimal well-formed UTF-8 subsequence encodes,
          computed from its bytes [Unicode, Tables 3-5 and 3-6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A minimal well-formed subsequence [Unicode, D85a] of UTF-8
     is the encoding of a scalar value, of one to four bytes.
     Table 3-6 of [Unicode] gives the bits of the bytes
     in terms of the bits of the scalar value:")
   (xdoc::codeblock
    "Scalar value               Bytes"
    "00000000 0xxxxxxx          0xxxxxxx"
    "00000yyy yyxxxxxx          110yyyyy 10xxxxxx"
    "zzzzyyyy yyxxxxxx          1110zzzz 10yyyyyy 10xxxxxx"
    "000uuuuu zzzzyyyy yyxxxxxx 11110uuu 10uuzzzz 10yyyyyy 10xxxxxx")
   (xdoc::p
    "A scalar value of one to three bytes is below @('#x10000'),
     and it is its own code unit in UTF-16.
     The two code units of a scalar value of four bytes are
     @('110110wwwwzzzzyy') and @('110111yyyyxxxxxx'),
     where @('wwww') is @('uuuuu') minus 1 [Unicode, Table 3-5].
     This function takes the bits from the bytes
     and puts them in the code units.
     The theorem @('utf-8-minimal-subsequence-to-utf-16-of-uchar=>utf8')
     in @(see encoding-form-conversion-theorems)
     says that this gives the UTF-16 encoding
     of the scalar value that the bytes encode."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       (n (len bytes))
       (byte1 (car bytes))
       ((when (eql n 1)) (list byte1))
       (byte2 (cadr bytes))
       ((when (eql n 2))
        (list (acl2::bvcat 5 (acl2::slice 4 0 byte1)
                           6 (acl2::slice 5 0 byte2))))
       (byte3 (caddr bytes))
       ((when (eql n 3))
        (list (acl2::bvcat 4 (acl2::slice 3 0 byte1)
                           12 (acl2::bvcat 6 (acl2::slice 5 0 byte2)
                                           6 (acl2::slice 5 0 byte3)))))
       (byte4 (cadddr bytes))
       (uuuuu (acl2::bvcat 3 (acl2::slice 2 0 byte1)
                           2 (acl2::slice 5 4 byte2)))
       (wwww (- uuuuu 1))
       (zzzz (acl2::slice 3 0 byte2)))
    (list (acl2::bvcat 6 #b110110
                       10 (acl2::bvcat 4 wwww
                                       6 (acl2::bvcat 4 zzzz
                                                      2 (acl2::slice 5 4
                                                                     byte3))))
          (acl2::bvcat 6 #b110111
                       10 (acl2::bvcat 4 (acl2::slice 3 0 byte3)
                                       6 (acl2::slice 5 0 byte4)))))
  :guard-hints (("Goal" :in-theory (enable acl2::ubyte8-listp
                                           acl2::ubyte8p
                                           unsigned-byte-p
                                           integer-range-p
                                           len)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-minimal-subsequence-to-utf-8 ((units acl2::ubyte16-listp))
  :guard (and (consp units)
              (<= (len units) 2))
  :returns (bytes acl2::ubyte8-listp)
  :short "The UTF-8 bytes of the scalar value
          that a minimal well-formed UTF-16 subsequence encodes,
          computed from its code units [Unicode, Tables 3-5 and 3-6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A minimal well-formed subsequence [Unicode, D85a] of UTF-16
     is a code unit that is not a surrogate,
     which is the scalar value,
     or a surrogate pair,
     whose code units are @('110110wwwwzzzzyy') and @('110111yyyyxxxxxx')
     [Unicode, Table 3-5].
     This function puts the bits in the bytes of Table 3-6
     (see @(tsee utf-8-minimal-subsequence-to-utf-16)),
     with @('uuuuu') being @('wwww') plus 1.
     The theorem
     @('utf-16-minimal-subsequence-to-utf-8-of-utf-16-encode-scalar-value')
     in @(see encoding-form-conversion-theorems)
     says that this gives the UTF-8 encoding
     of the scalar value that the code units encode."))
  (b* ((units (acl2::ubyte16-list-fix units))
       (unit1 (acl2::ubyte16-fix (car units)))
       ((when (consp (cdr units)))
        (b* ((unit2 (cadr units))
             (uuuuu (+ (acl2::slice 9 6 unit1) 1)))
          (list (acl2::bvcat 5 #b11110 3 (acl2::slice 4 2 uuuuu))
                (acl2::bvcat 2 #b10
                             6 (acl2::bvcat 2 (acl2::slice 1 0 uuuuu)
                                            4 (acl2::slice 5 2 unit1)))
                (acl2::bvcat 2 #b10
                             6 (acl2::bvcat 2 (acl2::slice 1 0 unit1)
                                            4 (acl2::slice 9 6 unit2)))
                (acl2::bvcat 2 #b10 6 (acl2::slice 5 0 unit2)))))
       ((when (< unit1 #x80)) (list unit1))
       ((when (< unit1 #x800))
        (list (acl2::bvcat 3 #b110 5 (acl2::slice 10 6 unit1))
              (acl2::bvcat 2 #b10 6 (acl2::slice 5 0 unit1)))))
    (list (acl2::bvcat 4 #b1110 4 (acl2::slice 15 12 unit1))
          (acl2::bvcat 2 #b10 6 (acl2::slice 11 6 unit1))
          (acl2::bvcat 2 #b10 6 (acl2::slice 5 0 unit1))))
  :guard-hints (("Goal" :in-theory (enable acl2::ubyte16-listp
                                           acl2::ubyte16p
                                           unsigned-byte-p
                                           integer-range-p)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-8-to-utf-16 ((bytes acl2::ubyte8-listp))
  :returns (units acl2::ubyte16-listp)
  :short "Convert UTF-8 to UTF-16,
          replacing each maximal subpart by U+FFFD."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bytes are taken as @(tsee utf-8-decode) takes them.
     A whole row of Table 3-7 of [Unicode]
     gives the UTF-16 code units of its scalar value
     (see @(tsee utf-8-minimal-subsequence-to-utf-16)).
     The bytes that match only the start of a row,
     or a byte that matches none,
     give the code unit of U+FFFD."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((when (endp bytes)) nil)
       (n (utf-8-matched-length bytes)))
    (append (if (utf-8-complete-p bytes)
                (utf-8-minimal-subsequence-to-utf-16 (take n bytes))
              (list #xFFFD))
            (utf-8-to-utf-16 (nthcdr n bytes))))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len nfix o-p o-finp o<)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-to-utf-8 ((units acl2::ubyte16-listp))
  :returns (bytes acl2::ubyte8-listp)
  :short "Convert UTF-16 to UTF-8,
          replacing each isolated surrogate code unit by U+FFFD."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code units are taken as @(tsee utf-16-decode) takes them.
     A surrogate pair, or a code unit that is not a surrogate,
     gives the UTF-8 bytes of its scalar value
     (see @(tsee utf-16-minimal-subsequence-to-utf-8)).
     An isolated surrogate code unit gives the bytes of U+FFFD,
     @('EF BF BD')."))
  (b* (((when (endp units)) nil)
       (unit (acl2::ubyte16-fix (car units)))
       ((when (and (high-surrogatep unit)
                   (consp (cdr units))
                   (low-surrogatep (acl2::ubyte16-fix (cadr units)))))
        (append (utf-16-minimal-subsequence-to-utf-8
                 (list unit (acl2::ubyte16-fix (cadr units))))
                (utf-16-to-utf-8 (cddr units))))
       ((when (or (high-surrogatep unit)
                  (low-surrogatep unit)))
        (append (list #xEF #xBF #xBD)
                (utf-16-to-utf-8 (cdr units)))))
    (append (utf-16-minimal-subsequence-to-utf-8 (list unit))
            (utf-16-to-utf-8 (cdr units))))
  :measure (len units)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-16-to-utf-8 units)
                         :in-theory (enable utf-16-to-utf-8
                                            acl2::ubyte16-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-to-utf-32 ((bytes acl2::ubyte8-listp))
  :returns (units acl2::ubyte32-listp)
  :short "Convert UTF-8 to UTF-32,
          replacing each maximal subpart by U+FFFD."
  :long
  (xdoc::topstring
   (xdoc::p
    "The UTF-32 code units are the scalar values
     that @(tsee utf-8-decode) gives."))
  (utf-8-decode bytes)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-to-utf-32 ((units acl2::ubyte16-listp))
  :returns (units32 acl2::ubyte32-listp)
  :short "Convert UTF-16 to UTF-32,
          replacing each isolated surrogate code unit by U+FFFD."
  :long
  (xdoc::topstring
   (xdoc::p
    "The UTF-32 code units are the scalar values
     that @(tsee utf-16-decode) gives."))
  (utf-16-decode units)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-to-utf-8 ((units acl2::ubyte32-listp))
  :returns (bytes acl2::ubyte8-listp)
  :short "Convert UTF-32 to UTF-8,
          replacing each code unit that is not a scalar value by U+FFFD."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code unit that is a scalar value gives its UTF-8 bytes,
     which @('acl2::uchar=>utf8') computes with Table 3-6 of [Unicode];
     the others give the bytes of U+FFFD, @('EF BF BD')."))
  (b* (((when (endp units)) nil)
       (unit (acl2::ubyte32-fix (car units))))
    (append (if (scalar-value-p unit)
                (acl2::uchar=>utf8 unit)
              (list #xEF #xBF #xBD))
            (utf-32-to-utf-8 (cdr units))))
  :guard-hints (("Goal" :in-theory (enable uchar?-is-scalar-value-p)))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-32-to-utf-8 units)
                         :in-theory (enable utf-32-to-utf-8
                                            acl2::ubyte32-list-fix))))))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-to-utf-16 ((units acl2::ubyte32-listp))
  :returns (units16 acl2::ubyte16-listp)
  :short "Convert UTF-32 to UTF-16,
          replacing each code unit that is not a scalar value by U+FFFD."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code unit that is a scalar value gives its UTF-16 code units
     (see @(tsee utf-16-encode-scalar-value));
     the others give the code unit of U+FFFD."))
  (b* (((when (endp units)) nil)
       (unit (acl2::ubyte32-fix (car units))))
    (append (if (scalar-value-p unit)
                (utf-16-encode-scalar-value unit)
              (list #xFFFD))
            (utf-32-to-utf-16 (cdr units))))
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-32-to-utf-16 units)
                         :in-theory (enable utf-32-to-utf-16
                                            acl2::ubyte32-list-fix))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-8-to-utf-16-strict ((bytes acl2::ubyte8-listp))
  :returns (mv (ok booleanp) (units acl2::ubyte16-listp))
  :short "Convert UTF-8 to UTF-16,
          treating ill-formed bytes as an error [Unicode, C10]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the bytes are well-formed.
     The second is the conversion of the bytes before the first error
     (see @(tsee utf-8-error-offset)),
     which are all the bytes if they are well-formed.
     The other strict conversions are alike."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes)))
    (mv (utf-8-well-formed-p bytes)
        (utf-8-to-utf-16 (take (utf-8-error-offset bytes) bytes))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

(define utf-16-to-utf-8-strict ((units acl2::ubyte16-listp))
  :returns (mv (ok booleanp) (bytes acl2::ubyte8-listp))
  :short "Convert UTF-16 to UTF-8,
          treating ill-formed code units as an error [Unicode, C10]."
  (b* ((units (acl2::ubyte16-list-fix units)))
    (mv (utf-16-well-formed-p units)
        (utf-16-to-utf-8 (take (utf-16-error-offset units) units))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

(define utf-8-to-utf-32-strict ((bytes acl2::ubyte8-listp))
  :returns (mv (ok booleanp) (units acl2::ubyte32-listp))
  :short "Convert UTF-8 to UTF-32,
          treating ill-formed bytes as an error [Unicode, C10]."
  (b* ((bytes (acl2::ubyte8-list-fix bytes)))
    (mv (utf-8-well-formed-p bytes)
        (utf-8-to-utf-32 (take (utf-8-error-offset bytes) bytes))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

(define utf-16-to-utf-32-strict ((units acl2::ubyte16-listp))
  :returns (mv (ok booleanp) (units32 acl2::ubyte32-listp))
  :short "Convert UTF-16 to UTF-32,
          treating ill-formed code units as an error [Unicode, C10]."
  (b* ((units (acl2::ubyte16-list-fix units)))
    (mv (utf-16-well-formed-p units)
        (utf-16-to-utf-32 (take (utf-16-error-offset units) units))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

(define utf-32-to-utf-8-strict ((units acl2::ubyte32-listp))
  :returns (mv (ok booleanp) (bytes acl2::ubyte8-listp))
  :short "Convert UTF-32 to UTF-8,
          treating ill-formed code units as an error [Unicode, C10]."
  (b* ((units (acl2::ubyte32-list-fix units)))
    (mv (utf-32-well-formed-p units)
        (utf-32-to-utf-8 (take (utf-32-error-offset units) units))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

(define utf-32-to-utf-16-strict ((units acl2::ubyte32-listp))
  :returns (mv (ok booleanp) (units16 acl2::ubyte16-listp))
  :short "Convert UTF-32 to UTF-16,
          treating ill-formed code units as an error [Unicode, C10]."
  (b* ((units (acl2::ubyte32-list-fix units)))
    (mv (utf-32-well-formed-p units)
        (utf-32-to-utf-16 (take (utf-32-error-offset units) units))))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conversions of one scalar value between UTF-8 and UTF-16
; are checked on every code point.

(local
 (define conversion-ok ((cp code-point-p))
   :verify-guards nil
   :hooks nil
   (or (not (scalar-value-p cp))
       (and (equal (utf-8-minimal-subsequence-to-utf-16
                    (acl2::uchar=>utf8 cp))
                   (utf-16-encode-scalar-value cp))
            (equal (utf-16-minimal-subsequence-to-utf-8
                    (utf-16-encode-scalar-value cp))
                   (acl2::uchar=>utf8 cp))))))

(local
 (std::deflist conversion-ok-listp (x)
   (conversion-ok x)
   :verify-guards nil))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel conversion-ok-listp-of-all-code-points
  (conversion-ok-listp (all-code-points))
  :enable ((:e all-code-points)))

(defrulel conversion-ok-when-scalar-value-p
  (implies (scalar-value-p sv)
           (conversion-ok sv))
  :enable (scalar-value-p code-point-fix)
  :disable conversion-ok-when-member-equal-of-conversion-ok-listp
  :use (:instance
        conversion-ok-when-member-equal-of-conversion-ok-listp
        (acl2::a sv)
        (x (all-code-points))))

;;;;;;;;;;;;;;;;;;;;

; Facts about the encodings of one scalar value.

(defrulel minimal-subsequence-conversions
  (implies (scalar-value-p sv)
           (and (equal (utf-8-minimal-subsequence-to-utf-16
                        (acl2::uchar=>utf8 sv))
                       (utf-16-encode-scalar-value sv))
                (equal (utf-16-minimal-subsequence-to-utf-8
                        (utf-16-encode-scalar-value sv))
                       (acl2::uchar=>utf8 sv))))
  :enable conversion-ok
  :disable (conversion-ok-when-scalar-value-p
            conversion-ok-when-member-equal-of-conversion-ok-listp)
  :use conversion-ok-when-scalar-value-p)

(defrulel scalar-value-p-of-utf8-char=>uchar
  (implies (acl2::utf8-char=>uchar bytes)
           (scalar-value-p (acl2::utf8-char=>uchar bytes)))
  :enable uchar?-is-scalar-value-p
  :disable acl2::uchar?-of-utf8-char=>uchar
  :use (:instance acl2::uchar?-of-utf8-char=>uchar (acl2::x bytes)))

(defrulel utf-8-minimal-subsequence-to-utf-16-when-utf8-char=>uchar
  (implies (acl2::utf8-char=>uchar row)
           (equal (utf-8-minimal-subsequence-to-utf-16 row)
                  (utf-16-encode-scalar-value (acl2::utf8-char=>uchar row))))
  :enable uchar?-is-scalar-value-p
  :disable minimal-subsequence-conversions
  :use (:instance minimal-subsequence-conversions
                  (sv (acl2::utf8-char=>uchar row))))

(defrulel scalar-value-p-of-utf8-char=>uchar-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (scalar-value-p
            (acl2::utf8-char=>uchar
             (take (utf-8-matched-length bytes) bytes))))
  :use scalar-value-listp-of-utf-8-decode
  :expand ((utf-8-decode bytes))
  :disable scalar-value-listp-of-utf-8-decode)

(defrulel utf8-char=>uchar-when-utf-8-complete-p
  (implies (and (acl2::ubyte8-listp bytes)
                (utf-8-complete-p bytes))
           (acl2::utf8-char=>uchar
            (take (utf-8-matched-length bytes) bytes)))
  :disable scalar-value-p-of-utf8-char=>uchar-when-utf-8-complete-p
  :use scalar-value-p-of-utf8-char=>uchar-when-utf-8-complete-p)

(defrulel utf-16-encode-scalar-value-of-combine-utf-16-surrogates
  (implies (and (acl2::ubyte16p high)
                (acl2::ubyte16p low)
                (high-surrogatep high)
                (low-surrogatep low))
           (and (scalar-value-p (acl2::combine-utf-16-surrogates high low))
                (equal (utf-16-encode-scalar-value
                        (acl2::combine-utf-16-surrogates high low))
                       (list high low))))
  :use ((:instance utf-16-encode-of-utf-16-decode
                   (units (list high low)))
        (:instance scalar-value-listp-of-utf-16-decode
                   (units (list high low))))
  :expand ((utf-16-decode (list high low))
           (utf-16-well-formed-p (list high low))
           (utf-16-well-formed-p nil))
  :disable (utf-16-encode-of-utf-16-decode
            scalar-value-listp-of-utf-16-decode))

(defrulel utf-16-encode-scalar-value-when-not-surrogate
  (implies (and (acl2::ubyte16p unit)
                (not (high-surrogatep unit))
                (not (low-surrogatep unit)))
           (and (scalar-value-p unit)
                (equal (utf-16-encode-scalar-value unit)
                       (list unit))))
  :enable (utf-16-encode-scalar-value scalar-value-p-alt-def
           high-surrogatep low-surrogatep
           acl2::ubyte16p unsigned-byte-p integer-range-p)
  :disable scalar-value-p)

(defrulel utf-16-minimal-subsequence-to-utf-8-of-pair
  (implies (and (acl2::ubyte16p high)
                (acl2::ubyte16p low)
                (high-surrogatep high)
                (low-surrogatep low))
           (equal (utf-16-minimal-subsequence-to-utf-8 (list high low))
                  (acl2::uchar=>utf8
                   (acl2::combine-utf-16-surrogates high low))))
  :disable minimal-subsequence-conversions
  :use (:instance minimal-subsequence-conversions
                  (sv (acl2::combine-utf-16-surrogates high low))))

(defrulel utf-16-minimal-subsequence-to-utf-8-of-single
  (implies (and (acl2::ubyte16p unit)
                (not (high-surrogatep unit))
                (not (low-surrogatep unit)))
           (equal (utf-16-minimal-subsequence-to-utf-8 (list unit))
                  (acl2::uchar=>utf8 unit)))
  :disable minimal-subsequence-conversions
  :use (:instance minimal-subsequence-conversions
                  (sv unit)))

;;;;;;;;;;;;;;;;;;;;

; The conversions with substitution, on code units of the right size.

(defrulel utf-8-to-utf-16-when-ubyte8-listp
  (implies (acl2::ubyte8-listp bytes)
           (equal (utf-8-to-utf-16 bytes)
                  (utf-16-encode (utf-8-decode bytes))))
  :induct (utf-8-to-utf-16 bytes)
  :enable (utf-8-to-utf-16 utf-8-decode))

(defrulel utf-16-to-utf-8-when-ubyte16-listp
  (implies (acl2::ubyte16-listp units)
           (equal (utf-16-to-utf-8 units)
                  (acl2::ustring=>utf8 (utf-16-decode units))))
  :induct (utf-16-to-utf-8 units)
  :enable (utf-16-to-utf-8 utf-16-decode)
  :expand ((:free (sv svs) (acl2::ustring=>utf8 (cons sv svs)))))

;;;;;;;;;;;;;;;;;;;;

(defsection encoding-form-conversion-theorems
  :short "Theorems about the conversions between encoding forms."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first two theorems say that
     the bits of the characters are put in the right places:
     on the UTF-8 encoding of a scalar value,
     @(tsee utf-8-minimal-subsequence-to-utf-16)
     gives the UTF-16 encoding,
     and on the UTF-16 encoding,
     @(tsee utf-16-minimal-subsequence-to-utf-8)
     gives the UTF-8 encoding.
     They are proved by checking every scalar value.")
   (xdoc::p
    "The next six theorems say that each conversion
     gives what decoding and then encoding gives [Unicode, D93],
     with U+FFFD for each maximal subpart.
     The last six say that the strict conversions
     give what the others give when the code units are well-formed.
     The code units that a strict conversion converts
     are well-formed in all cases
     (see @(tsee utf-8-error-offset) and the corresponding functions
     @(tsee utf-16-error-offset) and @(tsee utf-32-error-offset)),
     so that none of them is replaced by U+FFFD."))

  (defrule utf-8-minimal-subsequence-to-utf-16-of-uchar=>utf8
    (implies (scalar-value-p sv)
             (equal (utf-8-minimal-subsequence-to-utf-16
                     (acl2::uchar=>utf8 sv))
                    (utf-16-encode-scalar-value sv)))
    :enable minimal-subsequence-conversions)

  (defrule utf-16-minimal-subsequence-to-utf-8-of-utf-16-encode-scalar-value
    (implies (scalar-value-p sv)
             (equal (utf-16-minimal-subsequence-to-utf-8
                     (utf-16-encode-scalar-value sv))
                    (acl2::uchar=>utf8 sv)))
    :use minimal-subsequence-conversions)

  (defrule utf-8-to-utf-16-is-utf-16-encode-of-utf-8-decode
    (equal (utf-8-to-utf-16 bytes)
           (utf-16-encode (utf-8-decode bytes)))
    :disable utf-8-to-utf-16-when-ubyte8-listp
    :use (:instance utf-8-to-utf-16-when-ubyte8-listp
                    (bytes (acl2::ubyte8-list-fix bytes))))

  (defrule utf-16-to-utf-8-is-ustring=>utf8-of-utf-16-decode
    (equal (utf-16-to-utf-8 units)
           (acl2::ustring=>utf8 (utf-16-decode units)))
    :disable utf-16-to-utf-8-when-ubyte16-listp
    :use (:instance utf-16-to-utf-8-when-ubyte16-listp
                    (units (acl2::ubyte16-list-fix units))))

  (defrule utf-8-to-utf-32-is-utf-32-encode-of-utf-8-decode
    (equal (utf-8-to-utf-32 bytes)
           (utf-32-encode (utf-8-decode bytes)))
    :enable (utf-8-to-utf-32 utf-32-encode))

  (defrule utf-16-to-utf-32-is-utf-32-encode-of-utf-16-decode
    (equal (utf-16-to-utf-32 units)
           (utf-32-encode (utf-16-decode units)))
    :enable (utf-16-to-utf-32 utf-32-encode))

  (defrule utf-32-to-utf-8-is-ustring=>utf8-of-utf-32-decode
    (equal (utf-32-to-utf-8 units)
           (acl2::ustring=>utf8 (utf-32-decode units)))
    :induct (utf-32-to-utf-8 units)
    :enable (utf-32-to-utf-8 utf-32-decode)
    :expand ((:free (sv svs) (acl2::ustring=>utf8 (cons sv svs)))))

  (defrule utf-32-to-utf-16-is-utf-16-encode-of-utf-32-decode
    (equal (utf-32-to-utf-16 units)
           (utf-16-encode (utf-32-decode units)))
    :induct (utf-32-to-utf-16 units)
    :enable (utf-32-to-utf-16 utf-32-decode))

  (defrule utf-8-to-utf-16-strict-when-utf-8-well-formed-p
    (implies (utf-8-well-formed-p bytes)
             (equal (utf-8-to-utf-16-strict bytes)
                    (mv t (utf-8-to-utf-16 bytes))))
    :enable (utf-8-to-utf-16-strict
             equal-of-utf-8-error-offset-and-len))

  (defrule utf-16-to-utf-8-strict-when-utf-16-well-formed-p
    (implies (utf-16-well-formed-p units)
             (equal (utf-16-to-utf-8-strict units)
                    (mv t (utf-16-to-utf-8 units))))
    :enable (utf-16-to-utf-8-strict
             equal-of-utf-16-error-offset-and-len))

  (defrule utf-8-to-utf-32-strict-when-utf-8-well-formed-p
    (implies (utf-8-well-formed-p bytes)
             (equal (utf-8-to-utf-32-strict bytes)
                    (mv t (utf-8-to-utf-32 bytes))))
    :enable (utf-8-to-utf-32-strict
             equal-of-utf-8-error-offset-and-len))

  (defrule utf-16-to-utf-32-strict-when-utf-16-well-formed-p
    (implies (utf-16-well-formed-p units)
             (equal (utf-16-to-utf-32-strict units)
                    (mv t (utf-16-to-utf-32 units))))
    :enable (utf-16-to-utf-32-strict
             equal-of-utf-16-error-offset-and-len))

  (defrule utf-32-to-utf-8-strict-when-utf-32-well-formed-p
    (implies (utf-32-well-formed-p units)
             (equal (utf-32-to-utf-8-strict units)
                    (mv t (utf-32-to-utf-8 units))))
    :enable (utf-32-to-utf-8-strict
             equal-of-utf-32-error-offset-and-len))

  (defrule utf-32-to-utf-16-strict-when-utf-32-well-formed-p
    (implies (utf-32-well-formed-p units)
             (equal (utf-32-to-utf-16-strict units)
                    (mv t (utf-32-to-utf-16 units))))
    :enable (utf-32-to-utf-16-strict
             equal-of-utf-32-error-offset-and-len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection encoding-form-conversion-examples
  :short "Examples of the conversions between encoding forms."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem converts the example of Table 3-4 of [Unicode],
     the code points U+004D, U+0430, U+4E8C and U+10302,
     between the three forms.
     The second converts the ill-formed bytes of Table 3-8 of [Unicode]:
     with U+FFFD for each maximal subpart,
     and strictly, which stops at the first error, after one byte."))

  (defrule encoding-form-conversion-example
    (b* ((utf-8 '(#x4D #xD0 #xB0 #xE4 #xBA #x8C #xF0 #x90 #x8C #x82))
         (utf-16 '(#x004D #x0430 #x4E8C #xD800 #xDF02))
         (utf-32 '(#x0000004D #x00000430 #x00004E8C #x00010302)))
      (and (equal (utf-8-to-utf-16 utf-8) utf-16)
           (equal (utf-8-to-utf-32 utf-8) utf-32)
           (equal (utf-16-to-utf-8 utf-16) utf-8)
           (equal (utf-16-to-utf-32 utf-16) utf-32)
           (equal (utf-32-to-utf-8 utf-32) utf-8)
           (equal (utf-32-to-utf-16 utf-32) utf-16)))
    :rule-classes nil)

  (defrule encoding-form-conversion-ill-formed-example
    (b* ((bytes '(#x61 #xF1 #x80 #x80 #xE1 #x80 #xC2
                  #x62 #x80 #x63 #x80 #xBF #x64)))
      (and (equal (utf-8-to-utf-16 bytes)
                  '(#x61 #xFFFD #xFFFD #xFFFD #x62 #xFFFD
                    #x63 #xFFFD #xFFFD #x64))
           (equal (utf-8-error-offset bytes) 1)
           (equal (mv-list 2 (utf-8-to-utf-16-strict bytes))
                  '(nil (#x61)))))
    :rule-classes nil))
