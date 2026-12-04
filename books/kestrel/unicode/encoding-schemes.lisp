; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "utf-16")
(include-book "utf-32")

(include-book "kestrel/fty/ubyte8-list" :dir :system)

(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ encoding-schemes
  :parents (unicode)
  :short "The UTF-16 and UTF-32 encoding schemes."
  :long
  (xdoc::topstring
   (xdoc::p
    "An encoding scheme is a way to write
     the code units of an encoding form as bytes,
     including what to do with a byte order mark (BOM)
     [Unicode, D94].
     The Unicode Standard has seven encoding schemes
     [Unicode, Section 3.10].
     The UTF-8 encoding scheme writes the bytes of UTF-8 as they are
     [Unicode, D95].
     The others are those of UTF-16 and UTF-32:")
   (xdoc::ul
    (xdoc::li
     "UTF-16BE writes each 16-bit code unit as two bytes,
      the most significant first (big-endian) [Unicode, D96];
      UTF-16LE writes the least significant byte first
      (little-endian) [Unicode, D97].
      See @(tsee utf-16-serialize) and @(tsee utf-16-deserialize).")
    (xdoc::li
     "UTF-32BE and UTF-32LE do the same with four bytes
      for each 32-bit code unit [Unicode, D99, D100].
      See @(tsee utf-32-serialize) and @(tsee utf-32-deserialize).")
    (xdoc::li
     "The UTF-16 encoding scheme writes the code units
      in either byte order [Unicode, D98].
      An initial U+FEFF ZERO WIDTH NO-BREAK SPACE, in either order,
      is a byte order mark:
      the bytes @('FE FF') mean big-endian,
      and @('FF FE') mean little-endian;
      the byte order mark is not part of the text.
      Without a byte order mark,
      and without a higher-level protocol,
      the byte order is big-endian.
      See @(tsee utf-16-scheme-deserialize).")
    (xdoc::li
     "The UTF-32 encoding scheme does the same,
      with @('00 00 FE FF') and @('FF FE 00 00')
      as the byte order marks [Unicode, D101].
      See @(tsee utf-32-scheme-deserialize)."))
   (xdoc::p
    "A byte is a value of the fixtype @(tsee acl2::ubyte8),
     and a byte sequence is a value of the fixtype
     @(tsee acl2::ubyte8-list).
     A byte sequence whose length is not a multiple of
     the size of the code unit is not the serialization
     of any code unit sequence;
     the deserializers here ignore the bytes
     after the last complete code unit.")
   (xdoc::p
    "The theorems in @(see encoding-scheme-round-trips)
     say that deserializing undoes serializing,
     also with each of the byte order marks,
     and when the UTF-16 or UTF-32 encoding scheme
     undoes serializing without a byte order mark.
     The examples of [Unicode, Section 3.10] are in
     @(see encoding-scheme-examples)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum byte-order
  :short "Fixtype of the two byte orders."
  :long
  (xdoc::topstring
   (xdoc::p
    "Big-endian puts the most significant byte of a code unit first;
     little-endian puts the least significant byte first."))
  (:big-endian ())
  (:little-endian ()))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Arithmetic facts.

(defrulel natp-when-ubyte8p
  (implies (ubyte8p x)
           (natp x))
  :rule-classes :compound-recognizer
  :enable (ubyte8p unsigned-byte-p integer-range-p))

(defrulel ubyte8p-alt-def
  (equal (ubyte8p x)
         (and (natp x)
              (< x 256)))
  :enable (ubyte8p unsigned-byte-p integer-range-p natp))

(defrulel ubyte16p-alt-def
  (equal (acl2::ubyte16p x)
         (and (natp x)
              (< x 65536)))
  :enable (acl2::ubyte16p unsigned-byte-p integer-range-p natp))

(defrulel ubyte32p-alt-def
  (equal (acl2::ubyte32p x)
         (and (natp x)
              (< x 4294967296)))
  :enable (acl2::ubyte32p unsigned-byte-p integer-range-p natp))

(defrulel ubyte8-fix-upper-bound
  (< (ubyte8-fix x) 256)
  :rule-classes :linear
  :enable ubyte8-fix)

(defrulel ubyte16-fix-upper-bound
  (< (acl2::ubyte16-fix x) 65536)
  :rule-classes :linear
  :enable acl2::ubyte16-fix)

(defrulel ubyte32-fix-upper-bound
  (< (acl2::ubyte32-fix x) 4294967296)
  :rule-classes :linear
  :enable acl2::ubyte32-fix)

(defrulel natp-of-floor
  (implies (and (natp x)
                (posp y))
           (natp (floor x y)))
  :rule-classes :type-prescription
  :enable natp)

(defrulel natp-of-mod
  (implies (and (natp x)
                (posp y))
           (natp (mod x y)))
  :rule-classes :type-prescription
  :enable natp)

(defrulel floor-256-upper-bound
  (implies (and (natp x)
                (< x 65536))
           (< (floor x 256) 256))
  :rule-classes :linear
  :enable natp)

(defrulel floor-65536-upper-bound
  (implies (and (natp x)
                (< x 4294967296))
           (< (floor x 65536) 65536))
  :rule-classes :linear
  :enable natp)

(defrulel mod-upper-bound
  (implies (and (natp x)
                (posp y))
           (< (mod x y) y))
  :rule-classes :linear
  :enable natp)

(defrulel floor-256-of-+-of-*
  (implies (and (natp high)
                (natp low)
                (< low 256))
           (equal (floor (+ (* 256 high) low) 256)
                  high))
  :enable natp
  :use (:instance acl2::floor-unique
                  (i (+ (* 256 high) low)) (j 256) (n high)))

(defrulel floor-65536-of-+-of-*
  (implies (and (natp high)
                (natp low)
                (< low 65536))
           (equal (floor (+ (* 65536 high) low) 65536)
                  high))
  :enable natp
  :use (:instance acl2::floor-unique
                  (i (+ (* 65536 high) low)) (j 65536) (n high)))

(defrulel floor-256-of-+-of-*-alt
  (implies (and (natp high)
                (natp low)
                (< low 256))
           (equal (floor (+ low (* 256 high)) 256)
                  high))
  :use floor-256-of-+-of-*
  :disable floor-256-of-+-of-*)

(defrulel floor-65536-of-+-of-*-alt
  (implies (and (natp high)
                (natp low)
                (< low 65536))
           (equal (floor (+ low (* 65536 high)) 65536)
                  high))
  :use floor-65536-of-+-of-*
  :disable floor-65536-of-+-of-*)

(defrulel mod-256-of-+-of-*
  (implies (and (natp high)
                (natp low)
                (< low 256))
           (equal (mod (+ (* 256 high) low) 256)
                  low))
  :enable (mod natp fix))

(defrulel mod-65536-of-+-of-*
  (implies (and (natp high)
                (natp low)
                (< low 65536))
           (equal (mod (+ (* 65536 high) low) 65536)
                  low))
  :enable (mod natp fix))

(defrulel mod-256-of-+-of-*-alt
  (implies (and (natp high)
                (natp low)
                (< low 256))
           (equal (mod (+ low (* 256 high)) 256)
                  low))
  :enable (mod natp fix))

(defrulel mod-65536-of-+-of-*-alt
  (implies (and (natp high)
                (natp low)
                (< low 65536))
           (equal (mod (+ low (* 65536 high)) 65536)
                  low))
  :enable (mod natp fix))

(defrulel floor-and-mod-256
  (implies (natp x)
           (equal (+ (* 256 (floor x 256)) (mod x 256))
                  x))
  :enable (mod natp fix))

(defrulel floor-and-mod-65536
  (implies (natp x)
           (equal (+ (* 65536 (floor x 65536)) (mod x 65536))
                  x))
  :enable (mod natp fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-16-unit-bytes ((unit acl2::ubyte16p) (order byte-order-p))
  :returns (bytes acl2::ubyte8-listp)
  :short "The two bytes of a 16-bit code unit, in a byte order."
  (b* ((unit (acl2::ubyte16-fix unit))
       (high (floor unit 256))
       (low (mod unit 256)))
    (byte-order-case order
                     :big-endian (list high low)
                     :little-endian (list low high)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-bytes-unit ((byte1 ubyte8p) (byte2 ubyte8p) (order byte-order-p))
  :returns (unit acl2::ubyte16p)
  :short "The 16-bit code unit of two bytes, in a byte order."
  (b* ((byte1 (ubyte8-fix byte1))
       (byte2 (ubyte8-fix byte2)))
    (byte-order-case order
                     :big-endian (+ (* 256 byte1) byte2)
                     :little-endian (+ (* 256 byte2) byte1)))
  :hooks (:fix))

(defrulel utf-16-bytes-unit-upper-bound
  (< (utf-16-bytes-unit byte1 byte2 order) 65536)
  :rule-classes :linear
  :use ubyte16p-of-utf-16-bytes-unit
  :disable ubyte16p-of-utf-16-bytes-unit)

;;;;;;;;;;;;;;;;;;;;

(define utf-16-serialize-loop ((units acl2::ubyte16-listp)
                               (order byte-order-p)
                               (acc acl2::ubyte8-listp))
  :returns (bytes acl2::ubyte8-listp)
  :parents (utf-16-serialize)
  :short "Tail-recursive code of @(tsee utf-16-serialize)."
  (if (endp units)
      (acl2::ubyte8-list-fix acc)
    (utf-16-serialize-loop (cdr units)
                           order
                           (revappend (utf-16-unit-bytes (car units) order)
                                      (acl2::ubyte8-list-fix acc))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-16-serialize ((units acl2::ubyte16-listp) (order byte-order-p))
  :returns (bytes acl2::ubyte8-listp)
  :short "Serialize a UTF-16 code unit sequence as bytes
          in the UTF-16BE or UTF-16LE encoding scheme
          [Unicode, D96, D97]."
  :long
  (xdoc::topstring
   (xdoc::p
    "UTF-16BE is the big-endian byte order,
     UTF-16LE the little-endian one.
     The executable code is tail-recursive:
     see @(tsee utf-16-serialize-loop)."))
  (mbe :logic (if (endp units)
                  nil
                (append (utf-16-unit-bytes (car units) order)
                        (utf-16-serialize (cdr units) order)))
       :exec (rev (utf-16-serialize-loop units order nil)))
  :verify-guards nil
  :hooks (:fix)

  ///

  (defrule utf-16-serialize-loop-is-revappend-of-utf-16-serialize
    (equal (utf-16-serialize-loop units order acc)
           (revappend (utf-16-serialize units order)
                      (acl2::ubyte8-list-fix acc)))
    :induct (utf-16-serialize-loop units order acc)
    :enable utf-16-serialize-loop)

  (verify-guards utf-16-serialize
    :hints (("Goal" :expand ((utf-16-serialize units order))))))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-deserialize-loop ((bytes acl2::ubyte8-listp)
                                 (order byte-order-p)
                                 (acc acl2::ubyte16-listp))
  :returns (units acl2::ubyte16-listp)
  :parents (utf-16-deserialize)
  :short "Tail-recursive code of @(tsee utf-16-deserialize)."
  (if (or (endp bytes)
          (endp (cdr bytes)))
      (acl2::ubyte16-list-fix acc)
    (utf-16-deserialize-loop (cddr bytes)
                             order
                             (cons (utf-16-bytes-unit (car bytes)
                                                      (cadr bytes)
                                                      order)
                                   acc)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-16-deserialize ((bytes acl2::ubyte8-listp) (order byte-order-p))
  :returns (units acl2::ubyte16-listp)
  :short "Deserialize bytes into a UTF-16 code unit sequence
          in the UTF-16BE or UTF-16LE encoding scheme
          [Unicode, D96, D97]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each two bytes are a code unit;
     a last byte without a partner is ignored.
     The executable code is tail-recursive:
     see @(tsee utf-16-deserialize-loop)."))
  (mbe :logic (if (or (endp bytes)
                      (endp (cdr bytes)))
                  nil
                (cons (utf-16-bytes-unit (car bytes) (cadr bytes) order)
                      (utf-16-deserialize (cddr bytes) order)))
       :exec (rev (utf-16-deserialize-loop bytes order nil)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards nil
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-16-deserialize bytes order)
                         :in-theory (enable utf-16-deserialize
                                            acl2::ubyte8-list-fix)))))

  ///

  (defrule utf-16-deserialize-loop-is-revappend-of-utf-16-deserialize
    (equal (utf-16-deserialize-loop bytes order acc)
           (revappend (utf-16-deserialize bytes order)
                      (acl2::ubyte16-list-fix acc)))
    :induct (utf-16-deserialize-loop bytes order acc)
    :enable utf-16-deserialize-loop)

  (verify-guards utf-16-deserialize
    :hints (("Goal" :expand ((utf-16-deserialize bytes order))))))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-scheme-deserialize ((bytes acl2::ubyte8-listp))
  :returns (units acl2::ubyte16-listp)
  :short "Deserialize bytes into a UTF-16 code unit sequence
          in the UTF-16 encoding scheme [Unicode, D98]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Initial bytes @('FE FF') are a byte order mark for big-endian,
     and initial bytes @('FF FE') are a byte order mark for little-endian;
     the byte order mark is not part of the result.
     Without a byte order mark, the byte order is big-endian."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes)))
    (cond ((acl2::prefixp '(#xFE #xFF) bytes)
           (utf-16-deserialize (cddr bytes) (byte-order-big-endian)))
          ((acl2::prefixp '(#xFF #xFE) bytes)
           (utf-16-deserialize (cddr bytes) (byte-order-little-endian)))
          (t (utf-16-deserialize bytes (byte-order-big-endian)))))
  :guard-hints (("Goal" :in-theory (enable acl2::prefixp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-32-unit-bytes ((unit acl2::ubyte32p) (order byte-order-p))
  :returns (bytes acl2::ubyte8-listp)
  :short "The four bytes of a 32-bit code unit, in a byte order."
  :long
  (xdoc::topstring
   (xdoc::p
    "Those of the two 16-bit halves of the code unit,
     the more significant half first in big-endian order
     and the less significant half first in little-endian order."))
  (b* ((unit (acl2::ubyte32-fix unit))
       (high (floor unit 65536))
       (low (mod unit 65536)))
    (byte-order-case order
                     :big-endian (append (utf-16-unit-bytes high order)
                                         (utf-16-unit-bytes low order))
                     :little-endian (append (utf-16-unit-bytes low order)
                                            (utf-16-unit-bytes high order))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-bytes-unit ((byte1 ubyte8p)
                           (byte2 ubyte8p)
                           (byte3 ubyte8p)
                           (byte4 ubyte8p)
                           (order byte-order-p))
  :returns (unit acl2::ubyte32p)
  :short "The 32-bit code unit of four bytes, in a byte order."
  (b* ((half1 (utf-16-bytes-unit byte1 byte2 order))
       (half2 (utf-16-bytes-unit byte3 byte4 order)))
    (byte-order-case order
                     :big-endian (+ (* 65536 half1) half2)
                     :little-endian (+ (* 65536 half2) half1)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-serialize-loop ((units acl2::ubyte32-listp)
                               (order byte-order-p)
                               (acc acl2::ubyte8-listp))
  :returns (bytes acl2::ubyte8-listp)
  :parents (utf-32-serialize)
  :short "Tail-recursive code of @(tsee utf-32-serialize)."
  (if (endp units)
      (acl2::ubyte8-list-fix acc)
    (utf-32-serialize-loop (cdr units)
                           order
                           (revappend (utf-32-unit-bytes (car units) order)
                                      (acl2::ubyte8-list-fix acc))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-32-serialize ((units acl2::ubyte32-listp) (order byte-order-p))
  :returns (bytes acl2::ubyte8-listp)
  :short "Serialize a UTF-32 code unit sequence as bytes
          in the UTF-32BE or UTF-32LE encoding scheme
          [Unicode, D99, D100]."
  :long
  (xdoc::topstring
   (xdoc::p
    "UTF-32BE is the big-endian byte order,
     UTF-32LE the little-endian one.
     The executable code is tail-recursive:
     see @(tsee utf-32-serialize-loop)."))
  (mbe :logic (if (endp units)
                  nil
                (append (utf-32-unit-bytes (car units) order)
                        (utf-32-serialize (cdr units) order)))
       :exec (rev (utf-32-serialize-loop units order nil)))
  :verify-guards nil
  :hooks (:fix)

  ///

  (defrule utf-32-serialize-loop-is-revappend-of-utf-32-serialize
    (equal (utf-32-serialize-loop units order acc)
           (revappend (utf-32-serialize units order)
                      (acl2::ubyte8-list-fix acc)))
    :induct (utf-32-serialize-loop units order acc)
    :enable utf-32-serialize-loop)

  (verify-guards utf-32-serialize
    :hints (("Goal" :expand ((utf-32-serialize units order))))))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-deserialize-loop ((bytes acl2::ubyte8-listp)
                                 (order byte-order-p)
                                 (acc acl2::ubyte32-listp))
  :returns (units acl2::ubyte32-listp)
  :parents (utf-32-deserialize)
  :short "Tail-recursive code of @(tsee utf-32-deserialize)."
  (if (or (endp bytes)
          (endp (cdr bytes))
          (endp (cddr bytes))
          (endp (cdddr bytes)))
      (acl2::ubyte32-list-fix acc)
    (utf-32-deserialize-loop (cddddr bytes)
                             order
                             (cons (utf-32-bytes-unit (car bytes)
                                                      (cadr bytes)
                                                      (caddr bytes)
                                                      (cadddr bytes)
                                                      order)
                                   acc)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define utf-32-deserialize ((bytes acl2::ubyte8-listp) (order byte-order-p))
  :returns (units acl2::ubyte32-listp)
  :short "Deserialize bytes into a UTF-32 code unit sequence
          in the UTF-32BE or UTF-32LE encoding scheme
          [Unicode, D99, D100]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each four bytes are a code unit;
     one to three last bytes that do not make a code unit are ignored.
     The executable code is tail-recursive:
     see @(tsee utf-32-deserialize-loop)."))
  (mbe :logic (if (or (endp bytes)
                      (endp (cdr bytes))
                      (endp (cddr bytes))
                      (endp (cdddr bytes)))
                  nil
                (cons (utf-32-bytes-unit (car bytes)
                                         (cadr bytes)
                                         (caddr bytes)
                                         (cadddr bytes)
                                         order)
                      (utf-32-deserialize (cddddr bytes) order)))
       :exec (rev (utf-32-deserialize-loop bytes order nil)))
  :measure (len bytes)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards nil
  :hooks ((:fix :hints (("Goal"
                         :induct (utf-32-deserialize bytes order)
                         :in-theory (enable utf-32-deserialize
                                            acl2::ubyte8-list-fix)))))

  ///

  (defrule utf-32-deserialize-loop-is-revappend-of-utf-32-deserialize
    (equal (utf-32-deserialize-loop bytes order acc)
           (revappend (utf-32-deserialize bytes order)
                      (acl2::ubyte32-list-fix acc)))
    :induct (utf-32-deserialize-loop bytes order acc)
    :enable utf-32-deserialize-loop)

  (verify-guards utf-32-deserialize
    :hints (("Goal" :expand ((utf-32-deserialize bytes order))))))

;;;;;;;;;;;;;;;;;;;;

(define utf-32-scheme-deserialize ((bytes acl2::ubyte8-listp))
  :returns (units acl2::ubyte32-listp)
  :short "Deserialize bytes into a UTF-32 code unit sequence
          in the UTF-32 encoding scheme [Unicode, D101]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Initial bytes @('00 00 FE FF') are a byte order mark for big-endian,
     and initial bytes @('FF FE 00 00')
     are a byte order mark for little-endian;
     the byte order mark is not part of the result.
     Without a byte order mark, the byte order is big-endian."))
  (b* ((bytes (acl2::ubyte8-list-fix bytes)))
    (cond ((acl2::prefixp '(#x00 #x00 #xFE #xFF) bytes)
           (utf-32-deserialize (cddddr bytes) (byte-order-big-endian)))
          ((acl2::prefixp '(#xFF #xFE #x00 #x00) bytes)
           (utf-32-deserialize (cddddr bytes) (byte-order-little-endian)))
          (t (utf-32-deserialize bytes (byte-order-big-endian)))))
  :guard-hints (("Goal" :in-theory (enable acl2::prefixp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bytes of one code unit.

(defrulel utf-16-bytes-unit-of-utf-16-unit-bytes
  (b* ((bytes (utf-16-unit-bytes unit order)))
    (equal (utf-16-bytes-unit (car bytes) (cadr bytes) order)
           (acl2::ubyte16-fix unit)))
  :enable (utf-16-unit-bytes utf-16-bytes-unit))

(defrulel utf-16-unit-bytes-of-utf-16-bytes-unit
  (equal (utf-16-unit-bytes (utf-16-bytes-unit byte1 byte2 order) order)
         (list (ubyte8-fix byte1) (ubyte8-fix byte2)))
  :enable (utf-16-unit-bytes utf-16-bytes-unit))

(defrulel len-of-utf-16-unit-bytes
  (equal (len (utf-16-unit-bytes unit order))
         2)
  :enable utf-16-unit-bytes)

(defrulel utf-16-unit-bytes-as-list
  (equal (utf-16-unit-bytes unit order)
         (list (car (utf-16-unit-bytes unit order))
               (cadr (utf-16-unit-bytes unit order))))
  :rule-classes nil
  :enable utf-16-unit-bytes)

(defrulel append-of-utf-16-unit-bytes
  (equal (append (utf-16-unit-bytes unit order) rest)
         (list* (car (utf-16-unit-bytes unit order))
                (cadr (utf-16-unit-bytes unit order))
                rest))
  :enable utf-16-unit-bytes)

(defrulel ubyte8p-of-car-of-utf-16-unit-bytes
  (ubyte8p (car (utf-16-unit-bytes unit order)))
  :enable utf-16-unit-bytes)

(defrulel ubyte8p-of-cadr-of-utf-16-unit-bytes
  (ubyte8p (cadr (utf-16-unit-bytes unit order)))
  :enable utf-16-unit-bytes)

(defrulel utf-32-bytes-unit-of-utf-32-unit-bytes
  (b* ((bytes (utf-32-unit-bytes unit order)))
    (equal (utf-32-bytes-unit (car bytes) (cadr bytes)
                              (caddr bytes) (cadddr bytes)
                              order)
           (acl2::ubyte32-fix unit)))
  :enable (utf-32-unit-bytes utf-32-bytes-unit))

(defrulel utf-32-unit-bytes-of-utf-32-bytes-unit
  (equal (utf-32-unit-bytes (utf-32-bytes-unit byte1 byte2 byte3 byte4 order)
                            order)
         (list (ubyte8-fix byte1) (ubyte8-fix byte2)
               (ubyte8-fix byte3) (ubyte8-fix byte4)))
  :enable (utf-32-unit-bytes utf-32-bytes-unit))

(defrulel append-of-utf-32-unit-bytes
  (equal (append (utf-32-unit-bytes unit order) rest)
         (list* (car (utf-32-unit-bytes unit order))
                (cadr (utf-32-unit-bytes unit order))
                (caddr (utf-32-unit-bytes unit order))
                (cadddr (utf-32-unit-bytes unit order))
                rest))
  :enable utf-32-unit-bytes)

(defrulel len-of-utf-32-unit-bytes
  (equal (len (utf-32-unit-bytes unit order))
         4)
  :enable (utf-32-unit-bytes utf-16-unit-bytes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection encoding-scheme-round-trips
  :short "Deserializing undoes serializing, in each encoding scheme."
  :long
  (xdoc::topstring
   (xdoc::p
    "In UTF-16BE, UTF-16LE, UTF-32BE and UTF-32LE,
     deserializing undoes serializing,
     and serializing undoes deserializing
     when the bytes are whole code units.
     In the UTF-16 and UTF-32 encoding schemes,
     deserializing undoes serializing with a byte order mark
     in either byte order.
     Without a byte order mark,
     it undoes serializing in big-endian order
     exactly when the first code unit does not look like a byte order mark:
     in UTF-16 the code unit @('#xFEFF') would be taken for the mark
     and dropped,
     and the code unit @('#xFFFE') would be taken for
     the mark of little-endian order;
     in UTF-32 the same happens with
     @('#x0000FEFF') and @('#xFFFE0000').
     The code unit @('#xFFFE') is the noncharacter U+FFFE,
     and @('#xFFFE0000') is not a scalar value."))

  (defrule utf-16-deserialize-of-utf-16-serialize
    (equal (utf-16-deserialize (utf-16-serialize units order) order)
           (acl2::ubyte16-list-fix units))
    :induct (len units)
    :enable (utf-16-serialize utf-16-deserialize len acl2::ubyte16-list-fix)
    :hints (("Subgoal *1/2" :use (:instance utf-16-unit-bytes-as-list
                                            (unit (car units))))))

  (defrule utf-16-serialize-of-utf-16-deserialize
    (implies (evenp (len bytes))
             (equal (utf-16-serialize (utf-16-deserialize bytes order) order)
                    (acl2::ubyte8-list-fix bytes)))
    :induct (utf-16-deserialize bytes order)
    :enable (utf-16-serialize utf-16-deserialize evenp len
                              acl2::ubyte8-list-fix))

  (defrule utf-32-deserialize-of-utf-32-serialize
    (equal (utf-32-deserialize (utf-32-serialize units order) order)
           (acl2::ubyte32-list-fix units))
    :induct (len units)
    :enable (utf-32-serialize utf-32-deserialize len acl2::ubyte32-list-fix))

  (defrule utf-32-serialize-of-utf-32-deserialize
    (implies (equal (mod (len bytes) 4) 0)
             (equal (utf-32-serialize (utf-32-deserialize bytes order) order)
                    (acl2::ubyte8-list-fix bytes)))
    :induct (utf-32-deserialize bytes order)
    :enable (utf-32-serialize utf-32-deserialize len acl2::ubyte8-list-fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel consp-of-utf-16-serialize
  (equal (consp (utf-16-serialize units order))
         (consp units))
  :expand ((utf-16-serialize units order)))

(defrulel consp-of-utf-32-serialize
  (equal (consp (utf-32-serialize units order))
         (consp units))
  :expand ((utf-32-serialize units order)))

(defrulel car-of-utf-16-serialize
  (implies (consp units)
           (equal (car (utf-16-serialize units order))
                  (car (utf-16-unit-bytes (car units) order))))
  :expand ((utf-16-serialize units order)))

(defrulel cadr-of-utf-16-serialize
  (implies (consp units)
           (equal (cadr (utf-16-serialize units order))
                  (cadr (utf-16-unit-bytes (car units) order))))
  :expand ((utf-16-serialize units order)))

(defrulel consp-of-cdr-of-utf-16-serialize
  (equal (consp (cdr (utf-16-serialize units order)))
         (consp units))
  :expand ((utf-16-serialize units order)))

(defrulel cddr-of-utf-16-serialize
  (implies (consp units)
           (equal (cddr (utf-16-serialize units order))
                  (utf-16-serialize (cdr units) order)))
  :expand ((utf-16-serialize units order)))

(defrulel len-of-utf-16-serialize
  (equal (len (utf-16-serialize units order))
         (* 2 (len units)))
  :induct (len units)
  :enable (utf-16-serialize len))

(defrulel car-of-utf-32-serialize
  (implies (consp units)
           (equal (car (utf-32-serialize units order))
                  (car (utf-32-unit-bytes (car units) order))))
  :expand ((utf-32-serialize units order)))

(defrulel cadr-of-utf-32-serialize
  (implies (consp units)
           (equal (cadr (utf-32-serialize units order))
                  (cadr (utf-32-unit-bytes (car units) order))))
  :expand ((utf-32-serialize units order)))

(defrulel caddr-of-utf-32-serialize
  (implies (consp units)
           (equal (caddr (utf-32-serialize units order))
                  (caddr (utf-32-unit-bytes (car units) order))))
  :expand ((utf-32-serialize units order)))

(defrulel cadddr-of-utf-32-serialize
  (implies (consp units)
           (equal (cadddr (utf-32-serialize units order))
                  (cadddr (utf-32-unit-bytes (car units) order))))
  :expand ((utf-32-serialize units order)))

(defrulel consp-of-cdr-of-utf-32-serialize
  (equal (consp (cdr (utf-32-serialize units order)))
         (consp units))
  :expand ((utf-32-serialize units order)))

(defrulel consp-of-cddr-of-utf-32-serialize
  (equal (consp (cddr (utf-32-serialize units order)))
         (consp units))
  :expand ((utf-32-serialize units order)))

(defrulel consp-of-cdddr-of-utf-32-serialize
  (equal (consp (cdddr (utf-32-serialize units order)))
         (consp units))
  :expand ((utf-32-serialize units order)))

(defrulel cddddr-of-utf-32-serialize
  (implies (consp units)
           (equal (cddddr (utf-32-serialize units order))
                  (utf-32-serialize (cdr units) order)))
  :expand ((utf-32-serialize units order)))

(defrulel len-of-utf-32-serialize
  (equal (len (utf-32-serialize units order))
         (* 4 (len units)))
  :induct (len units)
  :enable (utf-32-serialize len))

(defrulel len-of-utf-32-deserialize-upper-bound
  (<= (len (utf-32-deserialize bytes order))
      (floor (len bytes) 4))
  :rule-classes :linear
  :induct (utf-32-deserialize bytes order)
  :enable (utf-32-deserialize len))

(defrulel not-equal-when-len-differs
  (implies (not (equal (len x) (len y)))
           (not (equal x y))))

(defrulel len-of-utf-16-deserialize-upper-bound
  (<= (len (utf-16-deserialize bytes order))
      (floor (len bytes) 2))
  :rule-classes :linear
  :induct (utf-16-deserialize bytes order)
  :enable (utf-16-deserialize len))

(defsection encoding-scheme-byte-order-marks
  :short "Deserializing in the UTF-16 and UTF-32 encoding schemes."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see encoding-scheme-round-trips)."))

  (defrule utf-16-scheme-deserialize-with-big-endian-mark
    (equal (utf-16-scheme-deserialize
            (list* #xFE #xFF (utf-16-serialize units (byte-order-big-endian))))
           (acl2::ubyte16-list-fix units))
    :enable (utf-16-scheme-deserialize acl2::prefixp))

  (defrule utf-16-scheme-deserialize-with-little-endian-mark
    (equal (utf-16-scheme-deserialize
            (list* #xFF #xFE
                   (utf-16-serialize units (byte-order-little-endian))))
           (acl2::ubyte16-list-fix units))
    :enable (utf-16-scheme-deserialize acl2::prefixp))

  (defrule utf-16-scheme-deserialize-without-mark
    (equal (equal (utf-16-scheme-deserialize
                   (utf-16-serialize units (byte-order-big-endian)))
                  (acl2::ubyte16-list-fix units))
           (not (and (consp units)
                     (or (equal (acl2::ubyte16-fix (car units)) #xFEFF)
                         (equal (acl2::ubyte16-fix (car units)) #xFFFE)))))
    :enable (utf-16-scheme-deserialize acl2::prefixp)
    :use (:instance utf-16-bytes-unit-of-utf-16-unit-bytes
                    (unit (car units))
                    (order (byte-order-big-endian)))
    :disable utf-16-bytes-unit-of-utf-16-unit-bytes)

  (defrule utf-32-scheme-deserialize-with-big-endian-mark
    (equal (utf-32-scheme-deserialize
            (list* #x00 #x00 #xFE #xFF
                   (utf-32-serialize units (byte-order-big-endian))))
           (acl2::ubyte32-list-fix units))
    :enable (utf-32-scheme-deserialize acl2::prefixp))

  (defrule utf-32-scheme-deserialize-with-little-endian-mark
    (equal (utf-32-scheme-deserialize
            (list* #xFF #xFE #x00 #x00
                   (utf-32-serialize units (byte-order-little-endian))))
           (acl2::ubyte32-list-fix units))
    :enable (utf-32-scheme-deserialize acl2::prefixp))

  (defrule utf-32-scheme-deserialize-without-mark
    (equal (equal (utf-32-scheme-deserialize
                   (utf-32-serialize units (byte-order-big-endian)))
                  (acl2::ubyte32-list-fix units))
           (not (and (consp units)
                     (or (equal (acl2::ubyte32-fix (car units)) #x0000FEFF)
                         (equal (acl2::ubyte32-fix (car units)) #xFFFE0000)))))
    :enable (utf-32-scheme-deserialize acl2::prefixp)
    :use (:instance utf-32-bytes-unit-of-utf-32-unit-bytes
                    (unit (car units))
                    (order (byte-order-big-endian)))
    :disable utf-32-bytes-unit-of-utf-32-unit-bytes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection encoding-scheme-examples
  :short "Examples of the encoding schemes from [Unicode, Section 3.10]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code unit sequences are those of the examples
     of D90 and D91 in [Unicode, Section 3.9],
     for the code points U+004D, U+0430, U+4E8C and U+10302.
     The theorems check the byte sequences
     of D96, D97 and D98 and of Table 3-12 for UTF-16,
     and of D99, D100 and D101 and of Table 3-13 for UTF-32,
     and the sentences of D96, D97, D99 and D100
     that say that in UTF-16BE, UTF-16LE, UTF-32BE and UTF-32LE
     an initial U+FEFF is a character,
     not a byte order mark."))

  (defrule utf-16-serialize-example
    (b* ((units '(#x004D #x0430 #x4E8C #xD800 #xDF02)))
      (and (equal (utf-16-serialize units (byte-order-big-endian))
                  '(#x00 #x4D #x04 #x30 #x4E #x8C #xD8 #x00 #xDF #x02))
           (equal (utf-16-serialize units (byte-order-little-endian))
                  '(#x4D #x00 #x30 #x04 #x8C #x4E #x00 #xD8 #x02 #xDF))))
    :rule-classes nil)

  (defrule utf-16-scheme-deserialize-example
    (b* ((units '(#x004D #x0430 #x4E8C #xD800 #xDF02)))
      (and (equal (utf-16-scheme-deserialize
                   '(#xFE #xFF #x00 #x4D #x04 #x30
                     #x4E #x8C #xD8 #x00 #xDF #x02))
                  units)
           (equal (utf-16-scheme-deserialize
                   '(#xFF #xFE #x4D #x00 #x30 #x04
                     #x8C #x4E #x00 #xD8 #x02 #xDF))
                  units)
           (equal (utf-16-scheme-deserialize
                   '(#x00 #x4D #x04 #x30 #x4E #x8C #xD8 #x00 #xDF #x02))
                  units)))
    :rule-classes nil)

  (defrule utf-16-initial-feff-example
    (and (equal (utf-16-deserialize '(#xFE #xFF #x00 #x4D)
                                    (byte-order-big-endian))
                '(#xFEFF #x004D))
         (equal (utf-16-deserialize '(#xFF #xFE #x4D #x00)
                                    (byte-order-little-endian))
                '(#xFEFF #x004D))
         (equal (utf-16-scheme-deserialize '(#xFE #xFF #x00 #x4D))
                '(#x004D))
         (equal (utf-16-scheme-deserialize '(#xFF #xFE #x4D #x00))
                '(#x004D)))
    :rule-classes nil)

  (defrule utf-32-serialize-example
    (b* ((units '(#x0000004D #x00000430 #x00004E8C #x00010302)))
      (and (equal (utf-32-serialize units (byte-order-big-endian))
                  '(#x00 #x00 #x00 #x4D #x00 #x00 #x04 #x30
                    #x00 #x00 #x4E #x8C #x00 #x01 #x03 #x02))
           (equal (utf-32-serialize units (byte-order-little-endian))
                  '(#x4D #x00 #x00 #x00 #x30 #x04 #x00 #x00
                    #x8C #x4E #x00 #x00 #x02 #x03 #x01 #x00))))
    :rule-classes nil)

  (defrule utf-32-scheme-deserialize-example
    (b* ((units '(#x0000004D #x00000430 #x00004E8C #x00010302)))
      (and (equal (utf-32-scheme-deserialize
                   '(#x00 #x00 #xFE #xFF #x00 #x00 #x00 #x4D #x00 #x00 #x04 #x30
                     #x00 #x00 #x4E #x8C #x00 #x01 #x03 #x02))
                  units)
           (equal (utf-32-scheme-deserialize
                   '(#xFF #xFE #x00 #x00 #x4D #x00 #x00 #x00 #x30 #x04 #x00 #x00
                     #x8C #x4E #x00 #x00 #x02 #x03 #x01 #x00))
                  units)
           (equal (utf-32-scheme-deserialize
                   '(#x00 #x00 #x00 #x4D #x00 #x00 #x04 #x30
                     #x00 #x00 #x4E #x8C #x00 #x01 #x03 #x02))
                  units)))
    :rule-classes nil)

  (defrule utf-32-initial-feff-example
    (and (equal (utf-32-deserialize '(#x00 #x00 #xFE #xFF #x00 #x00 #x00 #x4D)
                                    (byte-order-big-endian))
                '(#x0000FEFF #x0000004D))
         (equal (utf-32-deserialize '(#xFF #xFE #x00 #x00 #x4D #x00 #x00 #x00)
                                    (byte-order-little-endian))
                '(#x0000FEFF #x0000004D))
         (equal (utf-32-scheme-deserialize
                 '(#x00 #x00 #xFE #xFF #x00 #x00 #x00 #x4D))
                '(#x0000004D))
         (equal (utf-32-scheme-deserialize
                 '(#xFF #xFE #x00 #x00 #x4D #x00 #x00 #x00))
                '(#x0000004D)))
    :rule-classes nil))
