; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "normalization")
(include-book "case-folding")
(include-book "utf-8")
(include-book "utf-16")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ expansion-factors
  :parents (unicode)
  :short "How much longer case folding and normalization
          can make a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "A program that folds the case of a text or normalizes it
     has to know how much room the result may need.
     The Unicode Standard promises
     that case folding makes no text more than three times as long,
     and that the canonical decomposition mappings are such
     that Normalization Form C does not either,
     where the length is counted in code units
     [Stability, Property Value Stability].")
   (xdoc::p
    "The length of a text depends on the encoding form:
     it is the number of bytes in UTF-8,
     of 16-bit code units in UTF-16,
     and of code points in UTF-32.
     @(tsee utf-8-length) and @(tsee utf-16-length)
     give the first two for a code point,
     and @(tsee utf-8-list-length) and @(tsee utf-16-list-length)
     for a list of code points;
     theorems relate them to the encoders.")
   (xdoc::p
    "@(see case-folding-expansion) proves the promise about case folding,
     for every text and each of the three encoding forms.
     @(see normalization-expansion) proves, for each code point,
     how much longer each of the four normalization forms can make it,
     in each of the three encoding forms.
     For Normalization Form C the factor is three, as promised.
     The theorems there are about one code point,
     not about a text of several:
     that Normalization Form C of a text
     is at most three times as long as the text
     is not proved here."))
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

(defsection case-folding-expansion
  :short "Case folding makes no text more than three times as long,
          in code points, in UTF-8 and in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a row of the table of
     [Stability, Property Value Stability], about @('Case_Folding').
     We check, on every code point and for each version,
     that @(tsee full-case-folding) gives
     at most three code points,
     at most three times as many bytes of UTF-8,
     and at most three times as many code units of UTF-16.
     The theorems about a text, which is folded
     one code point at a time by @(tsee to-casefold),
     follow by induction.
     The last two are about the encoders, for a text of scalar values;
     the case folding of scalar values gives scalar values.")
   (xdoc::p
    "The factor three is reached in each of the three:
     U+0390 GREEK SMALL LETTER IOTA WITH DIALYTIKA AND TONOS,
     which is two bytes in UTF-8,
     folds to three code points of two bytes each."))

  (local
   (define folding-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((folding (full-case-folding cp ver)))
       (and (<= (len folding) 3)
            (<= (utf-8-list-length folding)
                (* 3 (utf-8-length cp)))
            (<= (utf-16-list-length folding)
                (* 3 (utf-16-length cp)))
            (or (not (scalar-value-p (code-point-fix cp)))
                (scalar-value-listp folding))))
     :hooks nil))

  (local
   (std::deflist folding-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (folding-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel folding-ok-listp-of-all-code-points
    (folding-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable folding-ok-listp-of-cons)

  (defrulel folding-ok-holds
    (folding-ok cp ver)
    :rule-classes nil
    :use (:instance folding-ok-when-member-equal-of-folding-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable folding-ok)

  ;; One code point.

  (defrule len-of-full-case-folding-upper-bound
    (<= (len (full-case-folding cp ver)) 3)
    :rule-classes :linear
    :enable folding-ok
    :use folding-ok-holds)

  (defrule utf-8-list-length-of-full-case-folding-upper-bound
    (<= (utf-8-list-length (full-case-folding cp ver))
        (* 3 (utf-8-length cp)))
    :rule-classes :linear
    :enable folding-ok
    :use folding-ok-holds)

  (defrule utf-16-list-length-of-full-case-folding-upper-bound
    (<= (utf-16-list-length (full-case-folding cp ver))
        (* 3 (utf-16-length cp)))
    :rule-classes :linear
    :enable folding-ok
    :use folding-ok-holds)

  (defrule scalar-value-listp-of-full-case-folding
    (implies (scalar-value-p cp)
             (scalar-value-listp (full-case-folding cp ver)))
    :enable folding-ok
    :use folding-ok-holds)

  ;; A text.

  (defrule len-of-to-casefold-upper-bound
    (<= (len (to-casefold cps ver))
        (* 3 (len cps)))
    :rule-classes :linear
    :induct (len cps)
    :enable (to-casefold len))

  (defrule utf-8-list-length-of-to-casefold-upper-bound
    (<= (utf-8-list-length (to-casefold cps ver))
        (* 3 (utf-8-list-length cps)))
    :rule-classes :linear
    :induct (len cps)
    :enable (to-casefold utf-8-list-length len))

  (defrule utf-16-list-length-of-to-casefold-upper-bound
    (<= (utf-16-list-length (to-casefold cps ver))
        (* 3 (utf-16-list-length cps)))
    :rule-classes :linear
    :induct (len cps)
    :enable (to-casefold utf-16-list-length len))

  (defrule scalar-value-listp-of-to-casefold
    (implies (scalar-value-listp cps)
             (scalar-value-listp (to-casefold cps ver)))
    :induct (len cps)
    :enable (to-casefold len))

  (defrule len-of-ustring=>utf8-of-to-casefold-upper-bound
    (implies (scalar-value-listp svs)
             (<= (len (acl2::ustring=>utf8 (to-casefold svs ver)))
                 (* 3 (len (acl2::ustring=>utf8 svs)))))
    :rule-classes :linear
    :enable len-of-ustring=>utf8-is-utf-8-list-length)

  (defrule len-of-utf-16-encode-of-to-casefold-upper-bound
    (implies (scalar-value-listp svs)
             (<= (len (utf-16-encode (to-casefold svs ver)))
                 (* 3 (len (utf-16-encode svs)))))
    :rule-classes :linear
    :enable len-of-utf-16-encode-is-utf-16-list-length)

  ;; The factor is reached.

  (defrulel case-folding-expansion-is-reached-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (full-case-folding #x0390 ver)
                  '(#x03B9 #x0308 #x0301))
           (equal (utf-8-length #x0390) 2)
           (equal (utf-8-list-length (full-case-folding #x0390 ver)) 6)
           (equal (utf-16-length #x0390) 1)
           (equal (utf-16-list-length (full-case-folding #x0390 ver)) 3)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule case-folding-expansion-is-reached
    (and (equal (full-case-folding #x0390 ver)
                '(#x03B9 #x0308 #x0301))
         (equal (utf-8-length #x0390) 2)
         (equal (utf-8-list-length (full-case-folding #x0390 ver)) 6)
         (equal (utf-16-length #x0390) 1)
         (equal (utf-16-list-length (full-case-folding #x0390 ver)) 3))
    :rule-classes nil
    :use case-folding-expansion-is-reached-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection normalization-expansion
  :short "How much longer each normalization form
          can make a code point,
          in code points, in UTF-8 and in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each code point, in each supported version,
     the normalization form of the code point alone
     is at most this many times as long as the code point:")
   (xdoc::ul
    (xdoc::li
     "Normalization Form C (NFC):
      3 code points, 3 times the bytes of UTF-8,
      3 times the code units of UTF-16.")
    (xdoc::li
     "Normalization Form D (NFD):
      4 code points, 3 times the bytes of UTF-8,
      4 times the code units of UTF-16.")
    (xdoc::li
     "Normalization Form KC (NFKC) and Normalization Form KD (NFKD):
      18 code points, 11 times the bytes of UTF-8,
      18 times the code units of UTF-16."))
   (xdoc::p
    "The line for NFC is a row of the table of
     [Stability, Property Value Stability],
     about the canonical decomposition mappings,
     here for one code point.
     We check all of it on every code point, for each version;
     so adding a version checks it for that version.")
   (xdoc::p
    "Each factor is reached, as the last theorem says:
     for NFC, in code points and in UTF-16,
     by U+FB2C HEBREW LETTER SHIN WITH DAGESH AND SHIN DOT,
     which is excluded from composition,
     and in UTF-8 by U+1D160 MUSICAL SYMBOL EIGHTH NOTE;
     for NFD, in code points and in UTF-16, by
     U+1F82 GREEK SMALL LETTER ALPHA WITH PSILI AND VARIA
     AND YPOGEGRAMMENI,
     and in UTF-8 by U+0390;
     for NFKC and NFKD, by
     U+FDFA ARABIC LIGATURE SALLALLAHOU ALAYHE WASALLAM."))

  (local
   (define forms-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (one (list cp))
          (nfc (nfc one ver))
          (nfd (nfd one ver))
          (nfkc (nfkc one ver))
          (nfkd (nfkd one ver))
          (utf-8 (utf-8-length cp))
          (utf-16 (utf-16-length cp)))
       (and (<= (len nfc) 3)
            (<= (utf-8-list-length nfc) (* 3 utf-8))
            (<= (utf-16-list-length nfc) (* 3 utf-16))
            (<= (len nfd) 4)
            (<= (utf-8-list-length nfd) (* 3 utf-8))
            (<= (utf-16-list-length nfd) (* 4 utf-16))
            (<= (len nfkc) 18)
            (<= (utf-8-list-length nfkc) (* 11 utf-8))
            (<= (utf-16-list-length nfkc) (* 18 utf-16))
            (<= (len nfkd) 18)
            (<= (utf-8-list-length nfkd) (* 11 utf-8))
            (<= (utf-16-list-length nfkd) (* 18 utf-16))))
     :hooks nil))

  (local
   (std::deflist forms-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (forms-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel forms-ok-listp-of-all-code-points
    (forms-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable forms-ok-listp-of-cons)

  (defrulel forms-ok-holds
    (forms-ok cp ver)
    :rule-classes nil
    :use (:instance forms-ok-when-member-equal-of-forms-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable forms-ok)

  (defrule nfc-of-one-code-point-upper-bounds
    (b* ((nfc (nfc (list cp) ver)))
      (and (<= (len nfc) 3)
           (<= (utf-8-list-length nfc) (* 3 (utf-8-length cp)))
           (<= (utf-16-list-length nfc) (* 3 (utf-16-length cp)))))
    :rule-classes :linear
    :enable forms-ok
    :use forms-ok-holds)

  (defrule nfd-of-one-code-point-upper-bounds
    (b* ((nfd (nfd (list cp) ver)))
      (and (<= (len nfd) 4)
           (<= (utf-8-list-length nfd) (* 3 (utf-8-length cp)))
           (<= (utf-16-list-length nfd) (* 4 (utf-16-length cp)))))
    :rule-classes :linear
    :enable forms-ok
    :use forms-ok-holds)

  (defrule nfkc-of-one-code-point-upper-bounds
    (b* ((nfkc (nfkc (list cp) ver)))
      (and (<= (len nfkc) 18)
           (<= (utf-8-list-length nfkc) (* 11 (utf-8-length cp)))
           (<= (utf-16-list-length nfkc) (* 18 (utf-16-length cp)))))
    :rule-classes :linear
    :enable forms-ok
    :use forms-ok-holds)

  (defrule nfkd-of-one-code-point-upper-bounds
    (b* ((nfkd (nfkd (list cp) ver)))
      (and (<= (len nfkd) 18)
           (<= (utf-8-list-length nfkd) (* 11 (utf-8-length cp)))
           (<= (utf-16-list-length nfkd) (* 18 (utf-16-length cp)))))
    :rule-classes :linear
    :enable forms-ok
    :use forms-ok-holds)

  ;; The factors are reached.

  (defrulel normalization-expansion-is-reached-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (nfc '(#xFB2C) ver) '(#x05E9 #x05BC #x05C1))
           (equal (utf-16-list-length (nfc '(#xFB2C) ver)) 3)
           (equal (utf-8-length #x1D160) 4)
           (equal (utf-8-list-length (nfc '(#x1D160) ver)) 12)
           (equal (nfd '(#x1F82) ver) '(#x03B1 #x0313 #x0300 #x0345))
           (equal (utf-16-list-length (nfd '(#x1F82) ver)) 4)
           (equal (utf-8-length #x0390) 2)
           (equal (utf-8-list-length (nfd '(#x0390) ver)) 6)
           (equal (len (nfkc '(#xFDFA) ver)) 18)
           (equal (len (nfkd '(#xFDFA) ver)) 18)
           (equal (utf-8-length #xFDFA) 3)
           (equal (utf-8-list-length (nfkc '(#xFDFA) ver)) 33)
           (equal (utf-8-list-length (nfkd '(#xFDFA) ver)) 33)
           (equal (utf-16-list-length (nfkc '(#xFDFA) ver)) 18)
           (equal (utf-16-list-length (nfkd '(#xFDFA) ver)) 18)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule normalization-expansion-is-reached
    (and (equal (nfc '(#xFB2C) ver) '(#x05E9 #x05BC #x05C1))
         (equal (utf-16-list-length (nfc '(#xFB2C) ver)) 3)
         (equal (utf-8-length #x1D160) 4)
         (equal (utf-8-list-length (nfc '(#x1D160) ver)) 12)
         (equal (nfd '(#x1F82) ver) '(#x03B1 #x0313 #x0300 #x0345))
         (equal (utf-16-list-length (nfd '(#x1F82) ver)) 4)
         (equal (utf-8-length #x0390) 2)
         (equal (utf-8-list-length (nfd '(#x0390) ver)) 6)
         (equal (len (nfkc '(#xFDFA) ver)) 18)
         (equal (len (nfkd '(#xFDFA) ver)) 18)
         (equal (utf-8-length #xFDFA) 3)
         (equal (utf-8-list-length (nfkc '(#xFDFA) ver)) 33)
         (equal (utf-8-list-length (nfkd '(#xFDFA) ver)) 33)
         (equal (utf-16-list-length (nfkc '(#xFDFA) ver)) 18)
         (equal (utf-16-list-length (nfkd '(#xFDFA) ver)) 18))
    :rule-classes nil
    :use normalization-expansion-is-reached-at-version-fix))
