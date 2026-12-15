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
(include-book "utf-16")
(include-book "utf-32")

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ binary-order
  :parents (unicode)
  :short "The order of strings by their code units:
          UTF-8 and UTF-32 keep the order of the code points,
          and UTF-16 keeps it only below U+10000."
  :long
  (xdoc::topstring
   (xdoc::p
    "A binary order compares two strings by their code units:
     the first code unit in which they differ decides,
     and a proper prefix of a string comes before it
     [Unicode, Section 5.17].
     On two lists of natural numbers,
     that is the order @(tsee lexorder) of ACL2.")
   (xdoc::p
    "[Unicode, Section 5.17] says that text in UTF-8 and in UTF-32
     sorts in code point order,
     and so does text in UTF-16 with no code point above U+FFFF;
     but text in UTF-16 with code points above U+FFFF and below it
     does not: a code point above U+FFFF is encoded by two code units
     between @('#xD800') and @('#xDFFF'),
     which are below the code points from U+E000 to U+FFFF.
     The theorems of @(see binary-order-theorems) prove the first three
     and give an example of the fourth.")
   (xdoc::p
    "The section also has two routines,
     one that compares UTF-8 in UTF-16 order
     and one that compares UTF-16 in code point order,
     and says which of the encoding schemes
     sort in code point order byte by byte.
     These are not modeled."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection binary-order-theorems
  :short "UTF-8 and UTF-32 keep the order of the code points,
          and UTF-16 keeps it below U+10000 and not above."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorem for UTF-8 is about the encoder
     @('acl2::ustring=>utf8') (see @(see utf-8)).
     Its proof rests on facts about the bytes of one scalar value,
     which are checked on every scalar value:
     the first byte tells how many bytes there are,
     and the bytes of two consecutive scalar values
     are different and in the order @(tsee lexorder).
     So the bytes of a scalar value are not a proper prefix
     of the bytes of another,
     and the bytes of the scalar values are in the order of the values.
     The theorem is disabled, because it is about functions
     that are not of this library:
     enable it to rewrite the order of two encoded lists
     to the order of the lists.")
   (xdoc::p
    "The theorem for UTF-32 holds
     because its code units are the scalar values
     (see @(tsee utf-32-encode)),
     and the one for UTF-16
     because a scalar value below U+10000
     is one code unit of the same value (see @(tsee utf-16-encode)).
     In the example, U+FF61 HALFWIDTH IDEOGRAPHIC FULL STOP
     comes before U+10000 LINEAR B SYLLABLE B008 A,
     and its code unit comes after their code units,
     which are @('#xD800') and @('#xDC00')."))

  ;; The number of bytes that a first byte gives.

  (local
   (define utf-8-length-of-first-byte (byte)
     :returns (length natp)
     (cond ((not (natp byte)) 0)
           ((< byte #x80) 1)
           ((< byte #xE0) 2)
           ((< byte #xF0) 3)
           (t 4))))

  ;; The scalar value after a scalar value.

  (local
   (define next-scalar-value ((sv natp))
     :returns (next natp)
     (if (equal (lnfix sv) #xD7FF)
         #xE000
       (+ 1 (lnfix sv)))))

  ;; The facts about one scalar value.

  (local
   (define utf-8-order-ok ((cp code-point-p))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          ((unless (scalar-value-p cp)) t)
          (bytes (acl2::uchar=>utf8 cp))
          ((unless (equal (len bytes)
                          (utf-8-length-of-first-byte (car bytes))))
           nil)
          ((when (equal cp #x10FFFF)) t)
          (next (acl2::uchar=>utf8 (next-scalar-value cp))))
       (and (lexorder bytes next)
            (not (equal bytes next))))
     :guard-hints (("Goal" :in-theory (enable uchar?-is-scalar-value-p
                                              scalar-value-p-alt-def
                                              next-scalar-value
                                              nfix)))
     :hooks nil))

  (local
   (std::deflist utf-8-order-ok-listp (x)
     :guard (code-point-listp x)
     (utf-8-order-ok x)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel utf-8-order-ok-listp-of-all-code-points
    (utf-8-order-ok-listp (all-code-points))
    :enable ((:e all-code-points))
    :disable utf-8-order-ok-listp-of-cons)

  (defrulel utf-8-order-ok-when-scalar-value-p
    (implies (scalar-value-p sv)
             (and (equal (len (acl2::uchar=>utf8 sv))
                         (utf-8-length-of-first-byte
                          (car (acl2::uchar=>utf8 sv))))
                  (implies (not (equal sv #x10FFFF))
                           (and (lexorder (acl2::uchar=>utf8 sv)
                                          (acl2::uchar=>utf8
                                           (next-scalar-value sv)))
                                (not (equal (acl2::uchar=>utf8 sv)
                                            (acl2::uchar=>utf8
                                             (next-scalar-value sv))))))))
    :rule-classes nil
    :enable utf-8-order-ok
    :use (:instance utf-8-order-ok-when-member-equal-of-utf-8-order-ok-listp
                    (acl2::a sv)
                    (x (all-code-points))))

  ;; The scalar value after one is above it, is a scalar value,
  ;; and is not above a later one.

  (defrulel next-scalar-value-greater
    (< (nfix sv) (next-scalar-value sv))
    :rule-classes :linear
    :enable (next-scalar-value nfix))

  (defrulel next-scalar-value-facts
    (implies (and (scalar-value-p a)
                  (scalar-value-p b)
                  (< a b))
             (and (scalar-value-p (next-scalar-value a))
                  (<= (next-scalar-value a) b)
                  (< a (next-scalar-value a))
                  (not (equal a #x10FFFF))))
    :enable (next-scalar-value scalar-value-p-alt-def nfix))

  ;; The bytes of the scalar values are in their order.

  (local
   (defun utf-8-chain (a b)
     (declare (xargs :measure (nfix (- (nfix b) (nfix a)))
                     :hints (("Goal" :in-theory (enable o-p o-finp o< nfix)))))
     (if (and (scalar-value-p a)
              (scalar-value-p b)
              (< a b))
         (utf-8-chain (next-scalar-value a) b)
       t)))

  (defrulel uchar=>utf8-in-order
    (implies (and (scalar-value-p a)
                  (scalar-value-p b)
                  (< a b))
             (and (lexorder (acl2::uchar=>utf8 a) (acl2::uchar=>utf8 b))
                  (not (lexorder (acl2::uchar=>utf8 b)
                                 (acl2::uchar=>utf8 a)))))
    :hints
    (("Goal" :induct (utf-8-chain a b))
     (and stable-under-simplificationp
          '(:cases ((equal b (next-scalar-value a)))
            :in-theory (disable next-scalar-value-facts)
            :use (next-scalar-value-facts
                  (:instance utf-8-order-ok-when-scalar-value-p (sv a))
                  (:instance acl2::lexorder-transitive
                             (x (acl2::uchar=>utf8 a))
                             (y (acl2::uchar=>utf8 (next-scalar-value a)))
                             (z (acl2::uchar=>utf8 b)))
                  (:instance acl2::lexorder-transitive
                             (x (acl2::uchar=>utf8 b))
                             (y (acl2::uchar=>utf8 a))
                             (z (acl2::uchar=>utf8 (next-scalar-value a))))
                  (:instance acl2::lexorder-anti-symmetric
                             (x (acl2::uchar=>utf8 a))
                             (y (acl2::uchar=>utf8 (next-scalar-value a))))
                  (:instance acl2::lexorder-anti-symmetric
                             (x (acl2::uchar=>utf8 (next-scalar-value a)))
                             (y (acl2::uchar=>utf8 b))))))))

  ;; The bytes of a scalar value are not a prefix of those of another.

  (defrulel len-of-uchar=>utf8-by-first-byte
    (implies (scalar-value-p sv)
             (equal (len (acl2::uchar=>utf8 sv))
                    (utf-8-length-of-first-byte
                     (car (acl2::uchar=>utf8 sv)))))
    :use utf-8-order-ok-when-scalar-value-p)

  (defrulel true-listp-of-uchar=>utf8
    (true-listp (acl2::uchar=>utf8 x))
    :enable acl2::uchar=>utf8)

  (defrulel equal-of-uchar=>utf8-when-prefixp
    (implies (and (scalar-value-p a)
                  (scalar-value-p b)
                  (acl2::prefixp (acl2::uchar=>utf8 a)
                                 (acl2::uchar=>utf8 b)))
             (equal (acl2::uchar=>utf8 a) (acl2::uchar=>utf8 b)))
    :rule-classes nil
    :use (:instance acl2::prefixp-when-equal-lengths
                    (x (acl2::uchar=>utf8 a))
                    (y (acl2::uchar=>utf8 b)))
    :expand ((acl2::prefixp (acl2::uchar=>utf8 a) (acl2::uchar=>utf8 b)))
    :enable (uchar?-is-scalar-value-p list-equiv)
    :disable acl2::prefixp-when-equal-lengths)

  (defrulel not-prefixp-of-uchar=>utf8
    (implies (and (scalar-value-p a)
                  (scalar-value-p b)
                  (not (equal a b)))
             (not (acl2::prefixp (acl2::uchar=>utf8 a)
                                 (acl2::uchar=>utf8 b))))
    :use (equal-of-uchar=>utf8-when-prefixp
          (:instance uchar=>utf8-in-order (a a) (b b))
          (:instance uchar=>utf8-in-order (a b) (b a)))
    :disable uchar=>utf8-in-order
    :cases ((< a b)))

  ;; Two lemmas about lexorder.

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

  ;; UTF-8.

  (defrulel lexorder-of-uchar=>utf8
    (implies (and (scalar-value-p a)
                  (scalar-value-p b)
                  (not (equal a b)))
             (equal (lexorder (acl2::uchar=>utf8 a) (acl2::uchar=>utf8 b))
                    (< a b)))
    :use ((:instance uchar=>utf8-in-order (a a) (b b))
          (:instance uchar=>utf8-in-order (a b) (b a)))
    :cases ((< a b)))

  (defruled lexorder-of-ustring=>utf8
    (implies (and (scalar-value-listp x)
                  (scalar-value-listp y))
             (equal (lexorder (acl2::ustring=>utf8 x)
                              (acl2::ustring=>utf8 y))
                    (lexorder x y)))
    :induct (two-cdrs x y)
    :enable (lexorder alphorder uchar?-is-scalar-value-p)
    :expand ((lexorder x y)
             (acl2::ustring=>utf8 x)
             (acl2::ustring=>utf8 y)))

  ;; UTF-32.

  (defrule lexorder-of-utf-32-encode
    (equal (lexorder (utf-32-encode x) (utf-32-encode y))
           (lexorder (scalar-value-list-fix x) (scalar-value-list-fix y)))
    :enable utf-32-encode)

  ;; UTF-16.

  (defrulel utf-16-encode-when-below-10000
    (implies (and (scalar-value-listp x)
                  (code-points-below-p x #x10000))
             (equal (utf-16-encode x) x))
    :induct (len x)
    :enable ((:induction len)
             utf-16-encode
             utf-16-encode-scalar-value
             code-points-below-p))

  (defrule lexorder-of-utf-16-encode-when-below-10000
    (implies (and (scalar-value-listp x)
                  (scalar-value-listp y)
                  (code-points-below-p x #x10000)
                  (code-points-below-p y #x10000))
             (equal (lexorder (utf-16-encode x) (utf-16-encode y))
                    (lexorder x y))))

  (defrule lexorder-of-utf-16-encode-example
    (and (lexorder '(#xFF61) '(#x10000))
         (equal (utf-16-encode '(#x10000)) '(#xD800 #xDC00))
         (not (lexorder (utf-16-encode '(#xFF61))
                        (utf-16-encode '(#x10000)))))
    :rule-classes nil))
