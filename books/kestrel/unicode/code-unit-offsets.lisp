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

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Who counts in what.
;
; A position in a text of this library is a number of code points.
; Interfaces of programming languages give positions in a string
; as offsets in the code units of the encoding form of the string:
;   bytes of UTF-8             Rust (the type str, and the crate regex), Go
;   code units of UTF-16       JavaScript, Java
;   code points                Python
; A specification of such an interface on top of this library
; turns the positions of this library into offsets with the functions here.

(defxdoc+ code-unit-offsets
  :parents (unicode)
  :short "The number of code units of a text in an encoding form,
          and the offsets, in code units, of the positions of a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The functions of this library that work on a text
     take it as a list of code points,
     and a position in the text is the number of code points before it:
     the boundaries of the segments
     and the matches of a regular expression are such positions.
     A text that is stored in an encoding form
     is a sequence of code units [Unicode, Section 3.9]:
     bytes in UTF-8, 16-bit code units in UTF-16,
     and 32-bit code units in UTF-32.
     A position in a stored text is usually given as an offset,
     the number of code units before it.")
   (xdoc::p
    "@(tsee utf-8-length) and @(tsee utf-16-length)
     give the number of code units of a code point
     in the first two encoding forms,
     and @(tsee utf-8-list-length) and @(tsee utf-16-list-length)
     that of a list of code points;
     theorems relate them to the encoders.
     @(tsee code-unit-length) is the same for an encoding form
     that is an argument (see @(tsee encoding-form)).")
   (xdoc::p
    "@(tsee code-unit-offset) gives the offset of a position of a text,
     and @(tsee code-unit-offset-position) the position of an offset,
     if the offset is that of a position:
     the other offsets are inside the code units of one code point.
     The theorems say that the offsets grow with the positions,
     that the last one is the number of code units of the text
     (see @(tsee code-unit-count)),
     and that the two functions are inverses of each other.")
   (xdoc::p
    "For UTF-8, the offsets of the positions of a text of scalar values
     are the code point boundaries of the bytes that encode the text
     (see @(see utf-8-code-point-boundaries)),
     which are defined on the bytes:
     see @(see code-unit-offsets-and-code-point-boundaries)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define utf-8-length ((cp code-point-p))
  :returns (n posp :rule-classes (:rewrite :type-prescription))
  :short "The number of bytes that represent a code point in UTF-8."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is one byte up to U+007F, two up to U+07FF,
     three up to U+FFFF, and four above
     [Unicode, Section 3.9, Table 3-6].
     UTF-8 represents scalar values only;
     for a surrogate code point the result is three,
     as for the other code points of that range.
     The theorem says that, for a scalar value,
     this is the length of what the encoder
     of the library @(see acl2::unicode) gives.
     It is disabled by default:
     enable it to rewrite that length to this function."))
  (b* ((cp (code-point-fix cp)))
    (cond ((< cp #x80) 1)
          ((< cp #x800) 2)
          ((< cp #x10000) 3)
          (t 4)))
  :hooks (:fix)

  ///

  (defruled len-of-uchar=>utf8-is-utf-8-length
    (implies (scalar-value-p sv)
             (equal (len (acl2::uchar=>utf8 sv))
                    (utf-8-length sv)))
    :enable (acl2::uchar=>utf8
             scalar-value-p
             code-point-p
             len)))

;;;;;;;;;;;;;;;;;;;;

(define utf-8-list-length ((cps code-point-listp))
  :returns (n natp :rule-classes (:rewrite :type-prescription))
  :short "The number of bytes that represent
          a list of code points in UTF-8."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the sum of @(tsee utf-8-length) over the code points.
     The last theorem says that, for a list of scalar values,
     this is the length of what the encoder
     of the library @(see acl2::unicode) gives.
     It is disabled by default."))
  (if (endp cps)
      0
    (+ (utf-8-length (car cps))
       (utf-8-list-length (cdr cps))))
  :hooks nil

  ///

  (fty::deffixequiv utf-8-list-length
    :hints (("Goal"
             :induct (utf-8-list-length cps)
             :expand ((utf-8-list-length cps)
                      (utf-8-list-length (code-point-list-fix cps))))))

  (defrule utf-8-list-length-of-nil
    (equal (utf-8-list-length nil) 0))

  (defrule utf-8-list-length-of-cons
    (equal (utf-8-list-length (cons cp cps))
           (+ (utf-8-length cp)
              (utf-8-list-length cps))))

  (defrule utf-8-list-length-of-append
    (equal (utf-8-list-length (append cps1 cps2))
           (+ (utf-8-list-length cps1)
              (utf-8-list-length cps2)))
    :induct (utf-8-list-length cps1)
    :enable fix)

  (defruled len-of-ustring=>utf8-is-utf-8-list-length
    (implies (scalar-value-listp svs)
             (equal (len (acl2::ustring=>utf8 svs))
                    (utf-8-list-length svs)))
    :induct (utf-8-list-length svs)
    :enable (acl2::ustring=>utf8
             len-of-uchar=>utf8-is-utf-8-length)))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-length ((cp code-point-p))
  :returns (n posp :rule-classes (:rewrite :type-prescription))
  :short "The number of 16-bit code units
          that represent a code point in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is one code unit up to U+FFFF and two above
     [Unicode, Section 3.9, Table 3-5].
     The theorem says that, for a scalar value,
     this is the length of what
     @(tsee utf-16-encode-scalar-value) gives.
     It is disabled by default:
     that function has a rule for the length already."))
  (if (< (code-point-fix cp) #x10000) 1 2)
  :hooks (:fix)

  ///

  (defruled len-of-utf-16-encode-scalar-value-is-utf-16-length
    (implies (scalar-value-p sv)
             (equal (len (utf-16-encode-scalar-value sv))
                    (utf-16-length sv)))))

;;;;;;;;;;;;;;;;;;;;

(define utf-16-list-length ((cps code-point-listp))
  :returns (n natp :rule-classes (:rewrite :type-prescription))
  :short "The number of 16-bit code units
          that represent a list of code points in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the sum of @(tsee utf-16-length) over the code points.
     The last theorem says that, for a list of scalar values,
     this is the length of what @(tsee utf-16-encode) gives.
     It is disabled by default."))
  (if (endp cps)
      0
    (+ (utf-16-length (car cps))
       (utf-16-list-length (cdr cps))))
  :hooks nil

  ///

  (fty::deffixequiv utf-16-list-length
    :hints (("Goal"
             :induct (utf-16-list-length cps)
             :expand ((utf-16-list-length cps)
                      (utf-16-list-length (code-point-list-fix cps))))))

  (defrule utf-16-list-length-of-nil
    (equal (utf-16-list-length nil) 0))

  (defrule utf-16-list-length-of-cons
    (equal (utf-16-list-length (cons cp cps))
           (+ (utf-16-length cp)
              (utf-16-list-length cps))))

  (defrule utf-16-list-length-of-append
    (equal (utf-16-list-length (append cps1 cps2))
           (+ (utf-16-list-length cps1)
              (utf-16-list-length cps2)))
    :induct (utf-16-list-length cps1)
    :enable fix)

  (defruled len-of-utf-16-encode-is-utf-16-list-length
    (implies (scalar-value-listp svs)
             (equal (len (utf-16-encode svs))
                    (utf-16-list-length svs)))
    :induct (utf-16-list-length svs)
    :enable (utf-16-encode
             utf-16-length)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum encoding-form
  :short "Fixtype of the names of the three encoding forms."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard has three encoding forms,
     UTF-8, UTF-16 and UTF-32 [Unicode, Section 3.9]
     (see @(see utf-8), @(see utf-16) and @(see utf-32))."))
  (:utf-8 ())
  (:utf-16 ())
  (:utf-32 ())
  :pred encoding-form-p)

;;;;;;;;;;;;;;;;;;;;

(define code-unit-length ((form encoding-form-p) (cp code-point-p))
  :returns (n posp :rule-classes (:rewrite :type-prescription))
  :short "The number of code units that represent a code point
          in an encoding form."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee utf-8-length) for UTF-8,
     @(tsee utf-16-length) for UTF-16, and 1 for UTF-32."))
  (encoding-form-case form
                      :utf-8 (utf-8-length cp)
                      :utf-16 (utf-16-length cp)
                      :utf-32 1)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-unit-offset ((form encoding-form-p)
                          (position natp)
                          (cps code-point-listp))
  :returns (offset natp :rule-classes (:rewrite :type-prescription))
  :short "The offset of a position of a text,
          in the code units of an encoding form."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is a number of code points,
     and the result is the number of code units
     that represent the code points before the position.
     For a position after the end of the text,
     it is the number of code units of the whole text.")
   (xdoc::p
    "The theorems say that the offset of a position
     is at least the position, and at most the offset of a later position;
     that two positions of a text have two offsets;
     and that in UTF-8 and in UTF-16 the offset is the length
     of the list of the code points before the position
     (see @(tsee utf-8-list-length) and @(tsee utf-16-list-length)),
     and in UTF-32 the position itself."))
  (if (or (zp position)
          (endp cps))
      0
    (+ (code-unit-length form (car cps))
       (code-unit-offset form (- position 1) (cdr cps))))
  :hooks nil

  ///

  (fty::deffixequiv code-unit-offset
    :hints (("Goal"
             :induct (code-unit-offset form position cps)
             :in-theory (enable nfix)
             :expand ((:free (form position)
                       (code-unit-offset form position cps))
                      (:free (form position)
                       (code-unit-offset form
                                         position
                                         (code-point-list-fix cps)))))))

  (defrule code-unit-offset-of-0
    (equal (code-unit-offset form 0 cps) 0))

  (defrule code-unit-offset-when-not-consp
    (implies (not (consp cps))
             (equal (code-unit-offset form position cps) 0)))

  (defrule code-unit-offset-lower-bound
    (implies (<= (nfix position) (len cps))
             (<= (nfix position) (code-unit-offset form position cps)))
    :rule-classes :linear
    :induct (code-unit-offset form position cps)
    :enable (nfix len))

  (defrule code-unit-offset-monotone
    (implies (<= (nfix position1) (nfix position2))
             (<= (code-unit-offset form position1 cps)
                 (code-unit-offset form position2 cps)))
    :rule-classes :linear
    :induct (list (code-unit-offset form position1 cps)
                  (code-unit-offset form position2 cps))
    :enable nfix)

  (defrule code-unit-offset-strictly-monotone
    (implies (and (< (nfix position1) (nfix position2))
                  (<= (nfix position2) (len cps)))
             (< (code-unit-offset form position1 cps)
                (code-unit-offset form position2 cps)))
    :rule-classes :linear
    :induct (list (code-unit-offset form position1 cps)
                  (code-unit-offset form position2 cps))
    :enable (nfix len))

  (defruled code-unit-offset-is-utf-8-list-length
    (implies (and (equal (encoding-form-kind form) :utf-8)
                  (<= (nfix position) (len cps)))
             (equal (code-unit-offset form position cps)
                    (utf-8-list-length (take position cps))))
    :induct (code-unit-offset form position cps)
    :enable (code-unit-length utf-8-list-length nfix len take))

  (defruled code-unit-offset-is-utf-16-list-length
    (implies (and (equal (encoding-form-kind form) :utf-16)
                  (<= (nfix position) (len cps)))
             (equal (code-unit-offset form position cps)
                    (utf-16-list-length (take position cps))))
    :induct (code-unit-offset form position cps)
    :enable (code-unit-length utf-16-list-length nfix len take))

  (defrule code-unit-offset-of-utf-32
    (implies (and (equal (encoding-form-kind form) :utf-32)
                  (<= (nfix position) (len cps)))
             (equal (code-unit-offset form position cps)
                    (nfix position)))
    :induct (code-unit-offset form position cps)
    :enable (code-unit-length nfix fix zp len)))

;;;;;;;;;;;;;;;;;;;;

(define code-unit-count ((form encoding-form-p) (cps code-point-listp))
  :returns (n natp :rule-classes (:rewrite :type-prescription))
  :short "The number of code units that represent a text
          in an encoding form."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the offset of the end of the text
     (see @(tsee code-unit-offset)).
     No position has a larger offset.
     In UTF-8 and in UTF-16 it is @(tsee utf-8-list-length)
     and @(tsee utf-16-list-length), which the encoders give
     for a list of scalar values, and in UTF-32
     it is the number of code points.
     The last theorem, that a position after the end has this offset,
     is disabled by default:
     it rewrites the definition of this function to itself."))
  (code-unit-offset form (len cps) cps)
  :hooks (:fix)

  ///

  (defrule code-unit-offset-upper-bound
    (<= (code-unit-offset form position cps)
        (code-unit-count form cps))
    :rule-classes :linear
    :induct (code-unit-offset form position cps)
    :enable (code-unit-offset nfix fix len)
    :expand ((code-unit-offset form (+ 1 (len (cdr cps))) cps)))

  (defruled code-unit-count-of-utf-8
    (implies (equal (encoding-form-kind form) :utf-8)
             (equal (code-unit-count form cps)
                    (utf-8-list-length cps)))
    :induct (len cps)
    :enable (code-unit-offset code-unit-length utf-8-list-length fix len)
    :expand ((code-unit-offset form (+ 1 (len (cdr cps))) cps)))

  (defruled code-unit-count-of-utf-16
    (implies (equal (encoding-form-kind form) :utf-16)
             (equal (code-unit-count form cps)
                    (utf-16-list-length cps)))
    :induct (len cps)
    :enable (code-unit-offset code-unit-length utf-16-list-length fix len)
    :expand ((code-unit-offset form (+ 1 (len (cdr cps))) cps)))

  (defrule code-unit-count-of-utf-32
    (implies (equal (encoding-form-kind form) :utf-32)
             (equal (code-unit-count form cps)
                    (len cps)))
    :enable nfix)

  (defruled code-unit-offset-when-after-the-end
    (implies (<= (len cps) (nfix position))
             (equal (code-unit-offset form position cps)
                    (code-unit-count form cps)))
    :induct (code-unit-offset form position cps)
    :enable (code-unit-offset nfix fix len)
    :expand ((code-unit-offset form (+ 1 (len (cdr cps))) cps))))

;;;;;;;;;;;;;;;;;;;;

(define code-unit-offset-position ((form encoding-form-p)
                                   (offset natp)
                                   (cps code-point-listp))
  :returns (mv (found booleanp)
               (position natp :rule-classes (:rewrite :type-prescription)))
  :short "The position of a text that has an offset
          in the code units of an encoding form, if there is one."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the offset is that of a position
     (see @(tsee code-unit-offset)),
     and the second result is then the position.
     An offset that is not that of a position
     is inside the code units of one code point,
     or after the end of the text.")
   (xdoc::p
    "The theorems say that this function and @(tsee code-unit-offset)
     are inverses of each other."))
  (b* (((when (zp offset)) (mv t 0))
       ((when (endp cps)) (mv nil 0))
       (n (code-unit-length form (car cps)))
       ((when (< offset n)) (mv nil 0))
       ((mv found position)
        (code-unit-offset-position form (- offset n) (cdr cps))))
    (mv found (+ 1 position)))
  :measure (len cps)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks nil

  ///

  (fty::deffixequiv code-unit-offset-position
    :hints (("Goal"
             :induct (code-unit-offset-position form offset cps)
             :in-theory (enable nfix)
             :expand ((:free (form offset)
                       (code-unit-offset-position form offset cps))
                      (:free (form offset)
                       (code-unit-offset-position
                        form
                        offset
                        (code-point-list-fix cps)))))))

  (defrule code-unit-offset-position-of-code-unit-offset
    (implies (<= (nfix position) (len cps))
             (equal (code-unit-offset-position
                     form
                     (code-unit-offset form position cps)
                     cps)
                    (mv t (nfix position))))
    :induct (code-unit-offset form position cps)
    :enable (code-unit-offset nfix fix zp len)
    :expand ((:free (offset) (code-unit-offset-position form offset cps))))

  (defrule code-unit-offset-of-code-unit-offset-position
    (b* (((mv found position)
          (code-unit-offset-position form offset cps)))
      (implies found
               (and (equal (code-unit-offset form position cps)
                           (nfix offset))
                    (<= position (len cps)))))
    :induct (code-unit-offset-position form offset cps)
    :enable (code-unit-offset nfix fix zp len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection code-unit-offsets-and-code-point-boundaries
  :short "In UTF-8, the offsets of the positions of a text
          are the code point boundaries of its encoding."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code point boundaries of a UTF-8 byte sequence
     are defined on the bytes: an offset is one
     if the bytes before it are well-formed
     (see @(tsee utf-8-code-point-boundary-p)).
     The theorem says that, in the encoding of a list of scalar values,
     an offset is a code point boundary exactly when
     it is the offset of a position of the list
     (see @(tsee code-unit-offset-position)).
     It is disabled by default:
     enable it to rewrite the first to the second."))

  (defruledl member-equal-of-utf-8-code-point-offsets
    (implies (and (scalar-value-listp svs)
                  (equal (encoding-form-kind form) :utf-8)
                  (natp k)
                  (natp offset))
             (iff (member-equal k (utf-8-code-point-offsets svs offset))
                  (and (<= offset k)
                       (mv-nth 0 (code-unit-offset-position
                                  form (- k offset) svs)))))
    :induct (utf-8-code-point-offsets svs offset)
    :enable (utf-8-code-point-offsets
             code-unit-offset-position
             code-unit-length
             len-of-uchar=>utf8-is-utf-8-length
             member-equal
             natp
             nfix
             fix
             zp))

  (defruled utf-8-code-point-boundary-p-is-code-unit-offset-position
    (implies (and (scalar-value-listp svs)
                  (equal (encoding-form-kind form) :utf-8))
             (iff (utf-8-code-point-boundary-p offset
                                               (acl2::ustring=>utf8 svs))
                  (mv-nth 0 (code-unit-offset-position form offset svs))))
    :cases ((natp offset))
    :enable (member-equal-of-utf-8-code-point-offsets nfix fix zp natp)
    :expand ((code-unit-offset-position form offset svs)
             (code-unit-offset-position form 0 svs))))
