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

(include-book "kestrel/fty/ubyte8-list" :dir :system)

(local (include-book "kestrel/bv/bvcat" :dir :system))
(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ cesu-8
  :parents (unicode)
  :short "CESU-8, the Compatibility Encoding Scheme for UTF-16: 8-Bit."
  :long
  (xdoc::topstring
   (xdoc::p
    "CESU-8 [UTR #26] represents a text by the bytes
     of its UTF-16 code units:
     each code unit is written with one, two or three bytes,
     by the bit distribution of UTF-8,
     as if the code unit were a scalar value.
     So a code point up to U+FFFF has the bytes that it has in UTF-8,
     and a code point above U+FFFF has six bytes,
     three for each of its two surrogate code units,
     where UTF-8 has four.
     No byte of CESU-8 is @('#xF0') or more.")
   (xdoc::p
    "[UTR #26] is a Unicode Technical Report, which is informative:
     CESU-8 is not an encoding form of the Unicode Standard.
     The report says that it is for internal use,
     in systems that need byte strings
     that sort like the UTF-16 code units,
     and that it is not for open interchange.
     The report is stabilized: it will not be updated.")
   (xdoc::p
    "This library has the encoder, a strict decoder,
     and the recognizer of the well-formed byte sequences:
     see @(tsee cesu-8-encode), @(tsee cesu-8-decode)
     and @(tsee cesu-8-well-formed-p).
     Each goes through the UTF-16 code units
     (see @(see utf-16)).
     The theorems say that the decoder undoes the encoder
     and the encoder undoes the decoder
     (see @(see cesu-8-round-trips));
     that CESU-8 and UTF-8 give the same bytes
     exactly to the texts without a code point above U+FFFF,
     and that the order of two encoded texts, byte by byte,
     is the order of their UTF-16 code units
     (see @(see cesu-8-theorems)).")
   (xdoc::p
    "The `modified UTF-8' of the Java language
     is CESU-8 with one change:
     it writes U+0000 with the two bytes @('#xC0') and @('#x80').
     That is not in [UTR #26], and it is not modeled:
     those two bytes are ill-formed here."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel ubyte8p-of-bvcat
  (implies (and (<= (+ highsize lowsize) 8)
                (natp highsize)
                (natp lowsize))
           (acl2::ubyte8p (acl2::bvcat highsize highval lowsize lowval)))
  :enable acl2::ubyte8p)

(defrulel ubyte16p-of-bvcat
  (implies (and (<= (+ highsize lowsize) 16)
                (natp highsize)
                (natp lowsize))
           (acl2::ubyte16p (acl2::bvcat highsize highval lowsize lowval)))
  :enable acl2::ubyte16p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define cesu-8-encode-code-unit ((unit acl2::ubyte16p))
  :returns (bytes acl2::ubyte8-listp
                  :hints (("Goal" :in-theory (enable acl2::ubyte8-listp
                                                     acl2::ubyte8p
                                                     acl2::ubyte16p
                                                     acl2::ubyte16-fix
                                                     unsigned-byte-p
                                                     integer-range-p))))
  :short "The bytes of a UTF-16 code unit in CESU-8
          [UTR #26, Section 2.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table of [UTR #26, Section 2.2] gives the bytes
     in terms of the 16 bits of the code unit:")
   (xdoc::codeblock
    "000000000xxxxxxx   0xxxxxxx"
    "00000yyyyyxxxxxx   110yyyyy 10xxxxxx"
    "zzzzyyyyyyxxxxxx   1110zzzz 10yyyyyy 10xxxxxx")
   (xdoc::p
    "The first row is for the code units below @('#x80'),
     the second for those below @('#x800'),
     and the third for the others, the surrogate code units among them.
     This is the bit distribution of UTF-8 [Unicode, Table 3-6]
     without its row of four bytes.
     The function @('acl2::slice') of @('[books]/kestrel/bv')
     takes a range of bits,
     and the function @('acl2::bvcat') of the same library
     puts bits side by side."))
  (b* ((unit (acl2::ubyte16-fix unit)))
    (cond ((< unit #x80) (list unit))
          ((< unit #x800)
           (list (acl2::bvcat 3 #b110 5 (acl2::slice 10 6 unit))
                 (acl2::bvcat 2 #b10 6 (acl2::slice 5 0 unit))))
          (t
           (list (acl2::bvcat 4 #b1110 4 (acl2::slice 15 12 unit))
                 (acl2::bvcat 2 #b10 6 (acl2::slice 11 6 unit))
                 (acl2::bvcat 2 #b10 6 (acl2::slice 5 0 unit))))))
  :hooks (:fix)

  ///

  (defrule consp-of-cesu-8-encode-code-unit
    (consp (cesu-8-encode-code-unit unit))
    :rule-classes :type-prescription)

  (defrule len-of-cesu-8-encode-code-unit
    (equal (len (cesu-8-encode-code-unit unit))
           (cond ((< (acl2::ubyte16-fix unit) #x80) 1)
                 ((< (acl2::ubyte16-fix unit) #x800) 2)
                 (t 3)))
    :enable len))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-encode-code-units ((units acl2::ubyte16-listp))
  :returns (bytes acl2::ubyte8-listp
                  :hints (("Goal"
                           :induct (cesu-8-encode-code-units units)
                           :in-theory (enable cesu-8-encode-code-units))))
  :short "The bytes of a list of UTF-16 code units in CESU-8."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bytes of the code units, one after the other
     (see @(tsee cesu-8-encode-code-unit)).
     The code units need not be well-formed UTF-16."))
  (if (endp units)
      nil
    (append (cesu-8-encode-code-unit (car units))
            (cesu-8-encode-code-units (cdr units))))
  :verify-guards :after-returns
  :hooks nil ; done below

  ///

  (fty::deffixequiv cesu-8-encode-code-units
    :hints (("Goal"
             :induct (cesu-8-encode-code-units units)
             :expand ((cesu-8-encode-code-units
                       (acl2::ubyte16-list-fix units))
                      (cesu-8-encode-code-units units))
             :in-theory (enable acl2::ubyte16-list-fix))))

  (defrule cesu-8-encode-code-units-of-nil
    (equal (cesu-8-encode-code-units nil) nil))

  (defrule cesu-8-encode-code-units-of-cons
    (equal (cesu-8-encode-code-units (cons unit units))
           (append (cesu-8-encode-code-unit unit)
                   (cesu-8-encode-code-units units))))

  (defrule cesu-8-encode-code-units-of-append
    (equal (cesu-8-encode-code-units (append units1 units2))
           (append (cesu-8-encode-code-units units1)
                   (cesu-8-encode-code-units units2)))
    :induct (len units1)
    :enable (len append)))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-encode ((svs scalar-value-listp))
  :returns (bytes acl2::ubyte8-listp)
  :short "Encode a list of scalar values in CESU-8
          [UTR #26, Section 2.1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The scalar values are encoded in UTF-16
     (see @(tsee utf-16-encode)),
     so that each one above @('#xFFFF') becomes two surrogate code units,
     and the code units are written in bytes
     (see @(tsee cesu-8-encode-code-units)).
     The result has one, two or three bytes for a scalar value
     up to @('#xFFFF'), and six bytes for one above it."))
  (cesu-8-encode-code-units (utf-16-encode svs))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define cesu-8-length-of-first-byte ((byte acl2::ubyte8p))
  :returns (length natp :rule-classes (:rewrite :type-prescription))
  :short "The number of bytes of a UTF-16 code unit in CESU-8,
          from the first of them."
  :long
  (xdoc::topstring
   (xdoc::p
    "By the table of [UTR #26, Section 2.2]
     (see @(tsee cesu-8-encode-code-unit)),
     a byte below @('#x80') is a code unit by itself,
     a byte from @('#xC0') to @('#xDF') starts two bytes,
     and a byte from @('#xE0') to @('#xEF') starts three.
     [UTR #26, Section 2.1] applies the shortest form rule of UTF-8,
     by which two bytes give a code unit of @('#x80') or more:
     so no code unit starts with @('#xC0') or @('#xC1').
     The result is 0 for these two bytes,
     for a byte from @('#x80') to @('#xBF'),
     which is a second or a third byte,
     and for a byte from @('#xF0') on, which no byte of CESU-8 is."))
  (b* ((byte (acl2::ubyte8-fix byte)))
    (cond ((< byte #x80) 1)
          ((< byte #xC2) 0)
          ((< byte #xE0) 2)
          ((< byte #xF0) 3)
          (t 0)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-trailing-byte-p ((byte acl2::ubyte8p))
  :returns (yes/no booleanp)
  :short "Check if a byte is from @('#x80') to @('#xBF')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the bytes of the form @('10xxxxxx'),
     which are the second and the third byte of a code unit
     [UTR #26, Section 2.2]."))
  (b* ((byte (acl2::ubyte8-fix byte)))
    (and (<= #x80 byte)
         (<= byte #xBF)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-decode-code-unit ((bytes acl2::ubyte8-listp))
  :returns (mv (ok booleanp)
               (unit acl2::ubyte16p
                     :hints (("Goal" :in-theory (enable acl2::ubyte16p
                                                        acl2::ubyte8p
                                                        acl2::ubyte8-fix
                                                        unsigned-byte-p
                                                        integer-range-p)))))
  :short "The UTF-16 code unit whose bytes in CESU-8
          a byte sequence is."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the sequence
     is the bytes of one code unit,
     and the second result is that code unit, or 0.")
   (xdoc::p
    "The sequence must have the number of bytes
     that its first byte gives
     (see @(tsee cesu-8-length-of-first-byte)),
     and each byte after the first must have the form @('10xxxxxx').
     By the shortest form rule [UTR #26, Section 2.1],
     three bytes give a code unit of @('#x800') or more:
     so after the byte @('#xE0') the second byte is @('#xA0') or more.
     The code unit is read from the bytes
     by the table of [UTR #26, Section 2.2]
     (see @(tsee cesu-8-encode-code-unit)).
     The three bytes of a surrogate code unit are accepted here:
     whether the surrogates are paired
     is a question about the code units."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes))
       ((unless (and (consp bytes)
                     (equal (len bytes)
                            (cesu-8-length-of-first-byte (car bytes)))))
        (mv nil 0))
       (byte1 (car bytes))
       ((when (< byte1 #x80)) (mv t byte1))
       (byte2 (cadr bytes))
       ((unless (cesu-8-trailing-byte-p byte2)) (mv nil 0))
       ((when (< byte1 #xE0))
        (mv t (acl2::bvcat 5 (acl2::slice 4 0 byte1)
                           6 (acl2::slice 5 0 byte2))))
       (byte3 (caddr bytes))
       ((unless (and (cesu-8-trailing-byte-p byte3)
                     (or (not (equal byte1 #xE0))
                         (<= #xA0 byte2))))
        (mv nil 0)))
    (mv t (acl2::bvcat 4 (acl2::slice 3 0 byte1)
                       12 (acl2::bvcat 6 (acl2::slice 5 0 byte2)
                                       6 (acl2::slice 5 0 byte3)))))
  :guard-hints (("Goal" :in-theory (enable cesu-8-length-of-first-byte
                                           len)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-decode-code-units ((bytes acl2::ubyte8-listp))
  :returns (mv (ok booleanp)
               (units acl2::ubyte16-listp
                      :hints (("Goal"
                               :induct (cesu-8-decode-code-units bytes)
                               :in-theory
                               (enable cesu-8-decode-code-units)))))
  :short "The UTF-16 code units whose bytes in CESU-8
          a byte sequence is."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the sequence
     is the bytes of code units, one after the other,
     and the second result is the list of those code units,
     or @('nil').
     The first byte of each code unit gives the number of its bytes
     (see @(tsee cesu-8-length-of-first-byte)
     and @(tsee cesu-8-decode-code-unit)).
     The code units need not be well-formed UTF-16."))
  (b* ((bytes (mbe :logic (acl2::ubyte8-list-fix bytes) :exec bytes))
       ((when (endp bytes)) (mv t nil))
       (n (cesu-8-length-of-first-byte (car bytes)))
       ((when (or (equal n 0)
                  (< (len bytes) n)))
        (mv nil nil))
       ((mv ok unit) (cesu-8-decode-code-unit (take n bytes)))
       ((unless ok) (mv nil nil))
       ((mv ok units) (cesu-8-decode-code-units (nthcdr n bytes)))
       ((unless ok) (mv nil nil)))
    (mv t (cons unit units)))
  :measure (len (acl2::ubyte8-list-fix bytes))
  :hints (("Goal" :in-theory (enable len o-p o-finp o< nfix)))
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv cesu-8-decode-code-units
    :hints (("Goal"
             :expand ((cesu-8-decode-code-units
                       (acl2::ubyte8-list-fix bytes))
                      (cesu-8-decode-code-units bytes)))))

  (defrule cesu-8-decode-code-units-of-nil
    (equal (cesu-8-decode-code-units nil)
           (mv t nil))))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-well-formed-p ((bytes acl2::ubyte8-listp))
  :returns (yes/no booleanp)
  :short "Check if a byte sequence is well-formed CESU-8."
  :long
  (xdoc::topstring
   (xdoc::p
    "The sequence must be the bytes of UTF-16 code units
     (see @(tsee cesu-8-decode-code-units)),
     and those code units must be well-formed UTF-16
     (see @(tsee utf-16-well-formed-p)):
     each surrogate code unit is in a surrogate pair.
     [UTR #26, Section 2.1] encodes code points,
     so the bytes of a surrogate code unit that is not in a pair
     are not the bytes of a text.")
   (xdoc::p
    "The well-formed sequences are the results of the encoder:
     see @(see cesu-8-round-trips)."))
  (b* (((mv ok units) (cesu-8-decode-code-units bytes)))
    (and ok
         (utf-16-well-formed-p units)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define cesu-8-decode ((bytes acl2::ubyte8-listp))
  :returns (mv (ok booleanp)
               (svs scalar-value-listp))
  :short "Decode a CESU-8 byte sequence into scalar values,
          treating an ill-formed sequence as an error."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the sequence is well-formed
     (see @(tsee cesu-8-well-formed-p)).
     If it is, the second result is the list of the scalar values
     that the sequence encodes:
     the bytes are read as UTF-16 code units
     (see @(tsee cesu-8-decode-code-units)),
     which are decoded (see @(tsee utf-16-decode)).
     If it is not, the second result is @('nil'):
     [UTR #26] does not say what to put
     in the place of ill-formed bytes."))
  (b* (((mv ok units) (cesu-8-decode-code-units bytes))
       ((unless (and ok (utf-16-well-formed-p units))) (mv nil nil)))
    (mv t (utf-16-decode units)))
  :hooks (:fix)

  ///

  (defrule mv-nth-0-of-cesu-8-decode
    (equal (mv-nth 0 (cesu-8-decode bytes))
           (cesu-8-well-formed-p bytes))
    :enable cesu-8-well-formed-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; We prove the facts about the bytes of one code unit that we need
; by checking them on each of the 65,536 code units,
; and the fact about the code unit of a byte sequence
; by checking it on each sequence of one, two or three bytes
; whose first byte is not below #xE0 when there are three.

(local
 (define bytes-below-f0-p (bytes)
   :returns (yes/no booleanp)
   (or (atom bytes)
       (and (natp (car bytes))
            (< (car bytes) #xF0)
            (bytes-below-f0-p (cdr bytes))))))

(local
 (define unit-ok ((unit natp))
   :verify-guards nil
   :hooks nil
   (b* ((bytes (cesu-8-encode-code-unit unit))
        ((mv ok unit1) (cesu-8-decode-code-unit bytes)))
     (and ok
          (equal unit1 unit)
          (equal (cesu-8-length-of-first-byte (car bytes)) (len bytes))
          (bytes-below-f0-p bytes)
          (or (and (<= #xD800 unit) (<= unit #xDFFF))
              (equal bytes (acl2::uchar=>utf8 unit)))
          (or (equal unit #xFFFF)
              (b* ((next (cesu-8-encode-code-unit (+ 1 unit))))
                (and (lexorder bytes next)
                     (not (equal bytes next)))))))))

(local
 (std::deflist unit-ok-listp (x)
   (unit-ok x)
   :verify-guards nil))

(local
 (define chunk-ok (chunk)
   :verify-guards nil
   :hooks nil
   (b* (((mv ok unit) (cesu-8-decode-code-unit chunk)))
     (or (not ok)
         (equal (cesu-8-encode-code-unit unit) chunk)))))

(local
 (define chunk-3-ok (byte1 byte2 byte3)
   :verify-guards nil
   :hooks nil
   (chunk-ok (list byte1 byte2 byte3))))

(local
 (std::deflist chunk-3-ok-listp (x byte1 byte2)
   (chunk-3-ok byte1 byte2 x)
   :verify-guards nil))

(local
 (define byte2-ok (byte1 byte2)
   :verify-guards nil
   :hooks nil
   (and (chunk-ok (list byte1 byte2))
        (or (< byte1 #xE0)
            (chunk-3-ok-listp (integers-from-to 0 255) byte1 byte2)))))

(local
 (std::deflist byte2-ok-listp (x byte1)
   (byte2-ok byte1 x)
   :verify-guards nil))

(local
 (define byte1-ok (byte1)
   :verify-guards nil
   :hooks nil
   (and (chunk-ok (list byte1))
        (byte2-ok-listp (integers-from-to 0 255) byte1))))

(local
 (std::deflist byte1-ok-listp (x)
   (byte1-ok x)
   :verify-guards nil))

(local (comp t)) ; Compile the checks before running them on two million values.

(defrulel unit-ok-listp-of-integers-from-to
  (unit-ok-listp (integers-from-to 0 #xFFFF))
  :enable ((:e integers-from-to)))

(defrulel byte1-ok-listp-of-integers-from-to
  (byte1-ok-listp (integers-from-to 0 255))
  :enable ((:e integers-from-to)))

(defrulel unit-ok-when-ubyte16p
  (implies (acl2::ubyte16p unit)
           (unit-ok unit))
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p)
  :disable ((:e integers-from-to))
  :use (:instance unit-ok-when-member-equal-of-unit-ok-listp
                  (acl2::a unit)
                  (x (integers-from-to 0 #xFFFF))))

(defrulel chunk-ok-of-one
  (implies (acl2::ubyte8p byte1)
           (chunk-ok (list byte1)))
  :enable (acl2::ubyte8p unsigned-byte-p integer-range-p byte1-ok)
  :disable ((:e integers-from-to)
            byte1-ok-when-member-equal-of-byte1-ok-listp)
  :use (:instance byte1-ok-when-member-equal-of-byte1-ok-listp
                  (acl2::a byte1)
                  (x (integers-from-to 0 255))))

(defrulel chunk-ok-of-two
  (implies (and (acl2::ubyte8p byte1)
                (acl2::ubyte8p byte2))
           (chunk-ok (list byte1 byte2)))
  :enable (acl2::ubyte8p unsigned-byte-p integer-range-p byte1-ok byte2-ok)
  :disable ((:e integers-from-to)
            byte1-ok-when-member-equal-of-byte1-ok-listp
            byte2-ok-when-member-equal-of-byte2-ok-listp)
  :use ((:instance byte1-ok-when-member-equal-of-byte1-ok-listp
                   (acl2::a byte1)
                   (x (integers-from-to 0 255)))
        (:instance byte2-ok-when-member-equal-of-byte2-ok-listp
                   (acl2::a byte2)
                   (x (integers-from-to 0 255)))))

(defrulel chunk-ok-of-three
  (implies (and (acl2::ubyte8p byte1)
                (acl2::ubyte8p byte2)
                (acl2::ubyte8p byte3))
           (chunk-ok (list byte1 byte2 byte3)))
  :enable (acl2::ubyte8p
           unsigned-byte-p
           integer-range-p
           byte1-ok
           byte2-ok
           chunk-3-ok)
  :disable ((:e integers-from-to)
            byte1-ok-when-member-equal-of-byte1-ok-listp
            byte2-ok-when-member-equal-of-byte2-ok-listp
            chunk-3-ok-when-member-equal-of-chunk-3-ok-listp)
  :cases ((< byte1 #xE0))
  :use ((:instance byte1-ok-when-member-equal-of-byte1-ok-listp
                   (acl2::a byte1)
                   (x (integers-from-to 0 255)))
        (:instance byte2-ok-when-member-equal-of-byte2-ok-listp
                   (acl2::a byte2)
                   (x (integers-from-to 0 255)))
        (:instance chunk-3-ok-when-member-equal-of-chunk-3-ok-listp
                   (acl2::a byte3)
                   (x (integers-from-to 0 255))))
  :prep-lemmas
  ((defrule three-bytes-below-e0
     (implies (and (acl2::ubyte8p byte1)
                   (< byte1 #xE0))
              (chunk-ok (list byte1 byte2 byte3)))
     :enable (chunk-ok
              cesu-8-decode-code-unit
              cesu-8-length-of-first-byte
              acl2::ubyte8-list-fix
              len))))

;;;;;;;;;;;;;;;;;;;;

; The facts that the checks give, in a form for rewriting.

(defrulel unit-facts
  (b* ((bytes (cesu-8-encode-code-unit unit)))
    (and (mv-nth 0 (cesu-8-decode-code-unit bytes))
         (equal (mv-nth 1 (cesu-8-decode-code-unit bytes))
                (acl2::ubyte16-fix unit))
         (equal (cesu-8-length-of-first-byte (car bytes))
                (len bytes))
         (bytes-below-f0-p bytes)))
  :enable unit-ok
  :disable (unit-ok-when-ubyte16p
            len-of-cesu-8-encode-code-unit)
  :use (:instance unit-ok-when-ubyte16p
                  (unit (acl2::ubyte16-fix unit))))

(defrulel equal-of-cons-of-car
  (implies (consp x)
           (equal (equal x (cons (car x) y))
                  (equal (cdr x) y))))

(defrulel equal-of-list-of-car
  (implies (and (true-listp x)
                (equal (len x) 1))
           (equal (equal x (list (car x))) t))
  :expand ((len x) (len (cdr x))))

(defrulel equal-of-list-of-car-and-cadr
  (implies (and (true-listp x)
                (equal (len x) 2))
           (equal (equal x (list (car x) (cadr x))) t))
  :expand ((len x) (len (cdr x)) (len (cddr x))))

(defrulel equal-of-list-of-car-and-cadr-and-caddr
  (implies (and (true-listp x)
                (equal (len x) 3))
           (equal (equal x (list (car x) (cadr x) (caddr x))) t))
  :expand ((len x) (len (cdr x)) (len (cddr x)) (len (cdddr x))))

(defrulel chunk-ok-when-equal-of-list
  (and (implies (and (equal chunk (list byte1))
                     (acl2::ubyte8p byte1))
                (chunk-ok chunk))
       (implies (and (equal chunk (list byte1 byte2))
                     (acl2::ubyte8p byte1)
                     (acl2::ubyte8p byte2))
                (chunk-ok chunk))
       (implies (and (equal chunk (list byte1 byte2 byte3))
                     (acl2::ubyte8p byte1)
                     (acl2::ubyte8p byte2)
                     (acl2::ubyte8p byte3))
                (chunk-ok chunk)))
  :rule-classes nil)

(defrulel chunk-ok-when-not-one-to-three-bytes
  (implies (and (not (equal (len chunk) 1))
                (not (equal (len chunk) 2))
                (not (equal (len chunk) 3)))
           (chunk-ok chunk))
  :enable (chunk-ok
           cesu-8-decode-code-unit
           cesu-8-length-of-first-byte))

(defrulel chunk-ok-when-ubyte8-listp
  (implies (acl2::ubyte8-listp chunk)
           (chunk-ok chunk))
  :cases ((equal (len chunk) 1)
          (equal (len chunk) 2)
          (equal (len chunk) 3))
  :use (:instance chunk-ok-when-equal-of-list
                  (byte1 (car chunk))
                  (byte2 (cadr chunk))
                  (byte3 (caddr chunk))))

(defrulel chunk-facts
  (implies (mv-nth 0 (cesu-8-decode-code-unit chunk))
           (equal (cesu-8-encode-code-unit
                   (mv-nth 1 (cesu-8-decode-code-unit chunk)))
                  (acl2::ubyte8-list-fix chunk)))
  :enable chunk-ok
  :disable chunk-ok-when-ubyte8-listp
  :use (:instance chunk-ok-when-ubyte8-listp
                  (chunk (acl2::ubyte8-list-fix chunk))))

(defrulel nthcdr-of-len-and-append
  (equal (nthcdr (len x) (append x y))
         y)
  :induct (len x)
  :enable (len append nthcdr fix))

(defrulel decode-units-of-append-of-encode-unit
  (equal (cesu-8-decode-code-units
          (append (cesu-8-encode-code-unit unit) rest))
         (if (mv-nth 0 (cesu-8-decode-code-units rest))
             (mv t (cons (acl2::ubyte16-fix unit)
                         (mv-nth 1 (cesu-8-decode-code-units rest))))
           (mv nil nil)))
  :expand (cesu-8-decode-code-units
           (append (cesu-8-encode-code-unit unit) rest))
  :disable len-of-cesu-8-encode-code-unit)

(defrulel append-of-ubyte8-list-fix-of-take-and-nthcdr
  (implies (and (natp n)
                (<= n (len bytes)))
           (equal (append (acl2::ubyte8-list-fix (take n bytes))
                          (acl2::ubyte8-list-fix (nthcdr n bytes)))
                  (acl2::ubyte8-list-fix bytes)))
  :induct (nthcdr n bytes)
  :enable (take nthcdr acl2::ubyte8-list-fix len nfix fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cesu-8-round-trips
  :short "Decoding CESU-8 undoes encoding,
          and encoding undoes the decoding of a well-formed sequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first two theorems are about the bytes of UTF-16 code units
     (see @(tsee cesu-8-encode-code-units)
     and @(tsee cesu-8-decode-code-units)),
     which need not be well-formed UTF-16.
     The next three are about scalar values
     (see @(tsee cesu-8-encode), @(tsee cesu-8-decode)
     and @(tsee cesu-8-well-formed-p)):
     the result of the encoder is well-formed,
     the decoder gives back the scalar values,
     and a well-formed byte sequence is the result of the encoder
     on the scalar values that the decoder finds in it.
     So the well-formed sequences are exactly the results of the encoder.
     The last theorem says that the encoding is one-to-one."))

  (defrule cesu-8-decode-code-units-of-cesu-8-encode-code-units
    (equal (cesu-8-decode-code-units (cesu-8-encode-code-units units))
           (mv t (acl2::ubyte16-list-fix units)))
    :induct (len units)
    :enable (cesu-8-encode-code-units acl2::ubyte16-list-fix len))

  (defrule cesu-8-encode-code-units-of-cesu-8-decode-code-units
    (implies (mv-nth 0 (cesu-8-decode-code-units bytes))
             (equal (cesu-8-encode-code-units
                     (mv-nth 1 (cesu-8-decode-code-units bytes)))
                    (acl2::ubyte8-list-fix bytes)))
    :induct (cesu-8-decode-code-units bytes)
    :enable cesu-8-decode-code-units)

  (defrule cesu-8-well-formed-p-of-cesu-8-encode
    (cesu-8-well-formed-p (cesu-8-encode svs))
    :enable (cesu-8-well-formed-p cesu-8-encode))

  (defrule cesu-8-decode-of-cesu-8-encode
    (equal (cesu-8-decode (cesu-8-encode svs))
           (mv t (scalar-value-list-fix svs)))
    :enable (cesu-8-decode cesu-8-encode))

  (defrule cesu-8-encode-of-cesu-8-decode
    (implies (cesu-8-well-formed-p bytes)
             (equal (cesu-8-encode (mv-nth 1 (cesu-8-decode bytes)))
                    (acl2::ubyte8-list-fix bytes)))
    :enable (cesu-8-decode cesu-8-encode cesu-8-well-formed-p))

  (defrule equal-of-cesu-8-encode
    (equal (equal (cesu-8-encode svs1) (cesu-8-encode svs2))
           (scalar-value-list-equiv svs1 svs2))
    :use ((:instance cesu-8-decode-of-cesu-8-encode (svs svs1))
          (:instance cesu-8-decode-of-cesu-8-encode (svs svs2)))
    :disable cesu-8-decode-of-cesu-8-encode))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; More facts about one code unit, from the same check,
; and facts about one scalar value above #xFFFF,
; checked on each scalar value.

(defrulel unit-facts-utf-8
  (implies (and (acl2::ubyte16p unit)
                (not (and (<= #xD800 unit)
                          (<= unit #xDFFF))))
           (equal (cesu-8-encode-code-unit unit)
                  (acl2::uchar=>utf8 unit)))
  :enable unit-ok
  :disable unit-ok-when-ubyte16p
  :use unit-ok-when-ubyte16p)

(defrulel unit-facts-order
  (implies (and (acl2::ubyte16p unit)
                (not (equal unit #xFFFF)))
           (and (lexorder (cesu-8-encode-code-unit unit)
                          (cesu-8-encode-code-unit (+ 1 unit)))
                (not (equal (cesu-8-encode-code-unit unit)
                            (cesu-8-encode-code-unit (+ 1 unit))))))
  :rule-classes nil
  :enable unit-ok
  :disable unit-ok-when-ubyte16p
  :use unit-ok-when-ubyte16p)

(defrulel len-of-encode-unit-by-first-byte
  (equal (len (cesu-8-encode-code-unit unit))
         (cesu-8-length-of-first-byte
          (car (cesu-8-encode-code-unit unit))))
  :rule-classes nil)

(local
 (define supplementary-ok ((cp code-point-p))
   :returns (yes/no booleanp)
   (b* ((cp (code-point-fix cp))
        ((unless (and (scalar-value-p cp)
                      (<= #x10000 cp)))
         t))
     (and (equal (len (cesu-8-encode-code-units
                       (utf-16-encode-scalar-value cp)))
                 6)
          (equal (len (acl2::uchar=>utf8 cp))
                 4)))
   :guard-hints (("Goal" :in-theory (enable uchar?-is-scalar-value-p)))
   :hooks nil))

(local
 (std::deflist supplementary-ok-listp (x)
   :guard (code-point-listp x)
   (supplementary-ok x)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel supplementary-ok-listp-of-all-code-points
  (supplementary-ok-listp (all-code-points))
  :enable ((:e all-code-points))
  :disable supplementary-ok-listp-of-cons)

(defrulel supplementary-facts
  (implies (and (scalar-value-p sv)
                (<= #x10000 sv))
           (and (equal (len (cesu-8-encode-code-units
                             (utf-16-encode-scalar-value sv)))
                       6)
                (equal (len (acl2::uchar=>utf8 sv))
                       4)))
  :enable supplementary-ok
  :disable supplementary-ok-when-member-equal-of-supplementary-ok-listp
  :use (:instance supplementary-ok-when-member-equal-of-supplementary-ok-listp
                  (acl2::a sv)
                  (x (all-code-points))))

;;;;;;;;;;;;;;;;;;;;

; The bytes of the code units are in the order of the code units,
; and the bytes of a code unit are not a prefix of those of another.

(local
 (defun unit-chain (a b)
   (declare (xargs :measure (nfix (- (nfix b) (nfix a)))
                   :hints (("Goal" :in-theory (enable o-p o-finp o< nfix)))))
   (if (and (natp a)
            (natp b)
            (< a b))
       (unit-chain (+ 1 a) b)
     t)))

(defrulel ubyte16p-facts
  (implies (and (acl2::ubyte16p a)
                (acl2::ubyte16p b)
                (< a b))
           (and (acl2::ubyte16p (+ 1 a))
                (<= (+ 1 a) b)
                (not (equal a #xFFFF))
                (natp a)
                (natp b)))
  :rule-classes nil
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p))

(defrulel encode-unit-in-order
  (implies (and (acl2::ubyte16p a)
                (acl2::ubyte16p b)
                (< a b))
           (and (lexorder (cesu-8-encode-code-unit a)
                          (cesu-8-encode-code-unit b))
                (not (lexorder (cesu-8-encode-code-unit b)
                               (cesu-8-encode-code-unit a)))))
  :hints
  (("Goal" :induct (unit-chain a b))
   (and stable-under-simplificationp
        '(:cases ((equal b (+ 1 a)))
          :use (ubyte16p-facts
                (:instance unit-facts-order (unit a))
                (:instance acl2::lexorder-transitive
                           (x (cesu-8-encode-code-unit a))
                           (y (cesu-8-encode-code-unit (+ 1 a)))
                           (z (cesu-8-encode-code-unit b)))
                (:instance acl2::lexorder-transitive
                           (x (cesu-8-encode-code-unit b))
                           (y (cesu-8-encode-code-unit a))
                           (z (cesu-8-encode-code-unit (+ 1 a))))
                (:instance acl2::lexorder-anti-symmetric
                           (x (cesu-8-encode-code-unit a))
                           (y (cesu-8-encode-code-unit (+ 1 a))))
                (:instance acl2::lexorder-anti-symmetric
                           (x (cesu-8-encode-code-unit (+ 1 a)))
                           (y (cesu-8-encode-code-unit b))))))))

(defrulel equal-of-encode-unit-when-prefixp
  (implies (acl2::prefixp (cesu-8-encode-code-unit a)
                          (cesu-8-encode-code-unit b))
           (equal (cesu-8-encode-code-unit a)
                  (cesu-8-encode-code-unit b)))
  :rule-classes nil
  :use ((:instance acl2::prefixp-when-equal-lengths
                   (x (cesu-8-encode-code-unit a))
                   (y (cesu-8-encode-code-unit b)))
        (:instance len-of-encode-unit-by-first-byte (unit a))
        (:instance len-of-encode-unit-by-first-byte (unit b)))
  :expand ((acl2::prefixp (cesu-8-encode-code-unit a)
                          (cesu-8-encode-code-unit b)))
  :enable list-equiv
  :disable (acl2::prefixp-when-equal-lengths
            len-of-cesu-8-encode-code-unit
            unit-facts))

(defrulel not-prefixp-of-encode-unit
  (implies (and (acl2::ubyte16p a)
                (acl2::ubyte16p b)
                (not (equal a b)))
           (not (acl2::prefixp (cesu-8-encode-code-unit a)
                               (cesu-8-encode-code-unit b))))
  :use (equal-of-encode-unit-when-prefixp
        (:instance encode-unit-in-order (a a) (b b))
        (:instance encode-unit-in-order (a b) (b a)))
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p)
  :disable encode-unit-in-order
  :cases ((< a b)))

(defrulel lexorder-of-append-and-append-same
  (equal (lexorder (append p u) (append p v))
         (lexorder u v))
  :induct (len p)
  :enable (lexorder (:induction len)))

(local
 (defun two-cdrs (p q)
   (if (and (consp p) (consp q))
       (two-cdrs (cdr p) (cdr q))
     (list p q))))

(defrulel lexorder-of-append-and-append-when-not-prefixp
  (implies (and (not (acl2::prefixp p q))
                (not (acl2::prefixp q p)))
           (equal (lexorder (append p u) (append q v))
                  (lexorder p q)))
  :induct (two-cdrs p q)
  :enable (acl2::prefixp lexorder))

(defrulel lexorder-of-encode-unit
  (implies (and (acl2::ubyte16p a)
                (acl2::ubyte16p b)
                (not (equal a b)))
           (equal (lexorder (cesu-8-encode-code-unit a)
                            (cesu-8-encode-code-unit b))
                  (< a b)))
  :enable (encode-unit-in-order
           acl2::ubyte16p
           unsigned-byte-p
           integer-range-p)
  :cases ((< a b)))

;;;;;;;;;;;;;;;;;;;;

; No byte is #xF0 or more.

(defrulel bytes-below-f0-p-of-append
  (equal (bytes-below-f0-p (append x y))
         (and (bytes-below-f0-p x)
              (bytes-below-f0-p y)))
  :induct (len x)
  :enable (bytes-below-f0-p len append))

(defrulel bytes-below-f0-p-of-cesu-8-encode-code-units
  (bytes-below-f0-p (cesu-8-encode-code-units units))
  :induct (len units)
  :enable (cesu-8-encode-code-units bytes-below-f0-p len))

(defrulel below-f0-when-member-equal
  (implies (and (bytes-below-f0-p bytes)
                (member-equal byte bytes))
           (< byte #xF0))
  :induct (len bytes)
  :enable (bytes-below-f0-p member-equal len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cesu-8-theorems
  :short "CESU-8 and UTF-8 give the same bytes
          to the texts without a code point above U+FFFF,
          and to no other text;
          and CESU-8 keeps the order of the UTF-16 code units."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is about a list of scalar values
     up to @('#xFFFF'): its bytes in CESU-8 are its bytes in UTF-8,
     which the encoder @('acl2::ustring=>utf8') gives
     (see @(see utf-8)).
     The second theorem is about a list with a scalar value
     above @('#xFFFF'): it has more bytes in CESU-8 than in UTF-8,
     because such a scalar value has six bytes in CESU-8
     and four in UTF-8.
     These two theorems are disabled,
     because they are about functions that are not of this library.")
   (xdoc::p
    "The third theorem says that no byte of CESU-8
     is @('#xF0') or more [UTR #26, Section 2.1]:
     the first of the four bytes of UTF-8 is such a byte.")
   (xdoc::p
    "The last two theorems are about the order of two byte sequences,
     byte by byte, where the first byte in which they differ decides
     and a proper prefix of a sequence comes before it:
     on two lists of natural numbers,
     that is the order @(tsee lexorder) of ACL2
     (see @(see binary-order)).
     The bytes of two lists of code units
     are in the order of the lists of code units;
     so the CESU-8 bytes of two texts
     are in the order of their UTF-16 code units,
     which is what CESU-8 is for [UTR #26, Section 1].
     That is not the order of the code points:
     see @(see binary-order-theorems)."))

  (defruled cesu-8-encode-when-below-10000
    (implies (and (scalar-value-listp svs)
                  (code-points-below-p svs #x10000))
             (equal (cesu-8-encode svs)
                    (acl2::ustring=>utf8 svs)))
    :induct (len svs)
    :enable (cesu-8-encode
             utf-16-encode
             utf-16-encode-scalar-value
             code-points-below-p
             acl2::ustring=>utf8
             scalar-value-p-alt-def
             acl2::ubyte16p
             unsigned-byte-p
             integer-range-p
             len)
    :disable scalar-value-p)

  (defrulel len-of-ustring=>utf8-and-cesu-8-encode
    (implies (scalar-value-listp svs)
             (and (<= (len (acl2::ustring=>utf8 svs))
                      (len (cesu-8-encode svs)))
                  (implies (not (code-points-below-p svs #x10000))
                           (< (len (acl2::ustring=>utf8 svs))
                              (len (cesu-8-encode svs))))))
    :rule-classes nil
    :induct (len svs)
    :enable (cesu-8-encode
             utf-16-encode
             code-points-below-p
             acl2::ustring=>utf8
             len)
    :disable scalar-value-p
    :hints ('(:use ((:instance supplementary-facts (sv (car svs)))
                    (:instance lemma (sv (car svs))))))
    :prep-lemmas
    ((defrule lemma
       (implies (and (scalar-value-p sv)
                     (< sv #x10000))
                (equal (len (cesu-8-encode-code-units
                             (utf-16-encode-scalar-value sv)))
                       (len (acl2::uchar=>utf8 sv))))
       :rule-classes nil
       :enable (utf-16-encode-scalar-value
                scalar-value-p-alt-def
                acl2::ubyte16p
                unsigned-byte-p
                integer-range-p)
       :disable (scalar-value-p len-of-cesu-8-encode-code-unit))))

  (defruled len-of-cesu-8-encode-when-not-below-10000
    (implies (and (scalar-value-listp svs)
                  (not (code-points-below-p svs #x10000)))
             (< (len (acl2::ustring=>utf8 svs))
                (len (cesu-8-encode svs))))
    :rule-classes (:rewrite :linear)
    :use len-of-ustring=>utf8-and-cesu-8-encode)

  (defrule cesu-8-bytes-below-f0
    (implies (member-equal byte (cesu-8-encode-code-units units))
             (< byte #xF0))
    :rule-classes nil
    :use (:instance below-f0-when-member-equal
                    (bytes (cesu-8-encode-code-units units))))

  (defrule lexorder-of-cesu-8-encode-code-units
    (implies (and (acl2::ubyte16-listp x)
                  (acl2::ubyte16-listp y))
             (equal (lexorder (cesu-8-encode-code-units x)
                              (cesu-8-encode-code-units y))
                    (lexorder x y)))
    :induct (two-cdrs x y)
    :enable (lexorder
             alphorder
             cesu-8-encode-code-units
             acl2::ubyte16p
             unsigned-byte-p
             integer-range-p)
    :expand ((lexorder x y)))

  (defrule lexorder-of-cesu-8-encode
    (equal (lexorder (cesu-8-encode svs1) (cesu-8-encode svs2))
           (lexorder (utf-16-encode svs1) (utf-16-encode svs2)))
    :enable cesu-8-encode))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection cesu-8-examples
  :short "Examples of CESU-8."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem is the example of [UTR #26, Section 2.1]:
     the three scalar values U+004D, U+0061 and U+F0000
     are the eight bytes
     @('#x4D'), @('#x61'), @('#xED'), @('#xAE'), @('#x80'),
     @('#xED'), @('#xB0') and @('#x80').
     The last six are the bytes of the surrogate code units
     @('#xDB80') and @('#xDC00').
     In UTF-8 the same text has six bytes.")
   (xdoc::p
    "The second theorem has byte sequences that are ill-formed:
     the four bytes of U+10000 in UTF-8,
     whose first byte is @('#xF0');
     the three bytes of a high-surrogate code unit
     without a low-surrogate code unit after it;
     the two bytes @('#xC0') and @('#x80'),
     which the `modified UTF-8' of the Java language uses for U+0000
     and which are not in the shortest form;
     and three bytes that are not in the shortest form.
     It also says that the six bytes of U+10000 in CESU-8
     are well-formed CESU-8 and ill-formed UTF-8
     (see @(tsee utf-8-well-formed-p))."))

  (defrule cesu-8-encode-example
    (and (equal (cesu-8-encode '(#x4D #x61 #xF0000))
                '(#x4D #x61 #xED #xAE #x80 #xED #xB0 #x80))
         (equal (utf-16-encode '(#xF0000))
                '(#xDB80 #xDC00))
         (equal (acl2::ustring=>utf8 '(#x4D #x61 #xF0000))
                '(#x4D #x61 #xF3 #xB0 #x80 #x80))
         (equal (cesu-8-decode '(#x4D #x61 #xED #xAE #x80 #xED #xB0 #x80))
                (mv t '(#x4D #x61 #xF0000))))
    :rule-classes nil)

  (defrule cesu-8-well-formed-p-examples
    (and (not (cesu-8-well-formed-p '(#xF0 #x90 #x80 #x80)))
         (not (cesu-8-well-formed-p '(#xED #xA0 #x80)))
         (not (cesu-8-well-formed-p '(#xC0 #x80)))
         (not (cesu-8-well-formed-p '(#xE0 #x80 #x80)))
         (cesu-8-well-formed-p '(#xED #xA0 #x80 #xED #xB0 #x80))
         (equal (cesu-8-encode '(#x10000))
                '(#xED #xA0 #x80 #xED #xB0 #x80))
         (not (utf-8-well-formed-p '(#xED #xA0 #x80 #xED #xB0 #x80))))
    :rule-classes nil))
