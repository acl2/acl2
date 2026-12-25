; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "ranges")
(include-book "range-trees")
(include-book "range-operations")

(include-book "data/v16.0.0/derived-normalization-props")
(include-book "data/v17.0.0/derived-normalization-props")
(include-book "data/v18.0.0/derived-normalization-props")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ quick-check
  :parents (normalization)
  :short "The quick check properties of the normalization forms."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each normalization form
     (NFD, NFC, NFKD and NFKC: see @(see normalization))
     there is a property, e.g. @('NFC_Quick_Check'),
     that says whether a code point may occur in a text in that form:
     yes, no, or maybe
     [UAX #15, Section 9].
     The answer is `no' for a code point that the form always replaces;
     it is `maybe', for the forms NFC and NFKC,
     for a code point that composes with some code point before it,
     or whose decomposition starts with such a code point,
     so that whether it stays depends on what precedes it.
     These properties make it possible to tell that most texts
     are already normalized without normalizing them.")
   (xdoc::p
    "We take these derived properties
     from the file @('DerivedNormalizationProps.txt')
     of the Unicode Character Database, for each supported version;
     we do not recompute them.
     The tables have the code points whose value is `no' or `maybe';
     all the others have the value `yes',
     which is the default that the file specifies.")
   (xdoc::p
    "The normalization functions of this library do not use these properties.
     The books in the @('tests') directory check, for every code point,
     that the properties agree with those functions,
     which validates the functions against data
     that the Unicode Consortium derived independently.
     For the two decomposed forms, NFD and NFKD,
     this agreement is also proved, in the book @('quick-check-theorems'):
     see @(see quick-check-theorems).")
   (xdoc::p
    "The quick check of a text, which is the algorithm
     of [UAX #15, Section 9] that uses these properties,
     is in the book @('quick-check-algorithm'):
     see @(see quick-check-algorithm).
     Its answers `yes' and `no' are proved to be right,
     for the four forms,
     in the book @('quick-check-algorithm-theorems'):
     see @(see quick-check-algorithm-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum quick-check-value
  :short "Fixtype of the values of the quick check properties."
  (:yes ())
  (:no ())
  (:maybe ())
  :pred quick-check-value-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfd-quick-check-no-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('NFD_Quick_Check') is `no',
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfd-quick-check-no-v16.0.0*
                :v17.0.0 *nfd-quick-check-no-v17.0.0*
                :v18.0.0 *nfd-quick-check-no-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree nfd-quick-check-no-tree
  :ranges (nfd-quick-check-no-ranges ver)
  :enable (nfd-quick-check-no-ranges)
  :short "The search tree of the ranges of the code points
          whose @('NFD_Quick_Check') is `no',
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check-no-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('NFC_Quick_Check') is `no',
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfc-quick-check-no-v16.0.0*
                :v17.0.0 *nfc-quick-check-no-v17.0.0*
                :v18.0.0 *nfc-quick-check-no-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree nfc-quick-check-no-tree
  :ranges (nfc-quick-check-no-ranges ver)
  :enable (nfc-quick-check-no-ranges)
  :short "The search tree of the ranges of the code points
          whose @('NFC_Quick_Check') is `no',
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check-maybe-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('NFC_Quick_Check') is `maybe',
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfc-quick-check-maybe-v16.0.0*
                :v17.0.0 *nfc-quick-check-maybe-v17.0.0*
                :v18.0.0 *nfc-quick-check-maybe-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree nfc-quick-check-maybe-tree
  :ranges (nfc-quick-check-maybe-ranges ver)
  :enable (nfc-quick-check-maybe-ranges)
  :short "The search tree of the ranges of the code points
          whose @('NFC_Quick_Check') is `maybe',
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define nfkd-quick-check-no-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('NFKD_Quick_Check') is `no',
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfkd-quick-check-no-v16.0.0*
                :v17.0.0 *nfkd-quick-check-no-v17.0.0*
                :v18.0.0 *nfkd-quick-check-no-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree nfkd-quick-check-no-tree
  :ranges (nfkd-quick-check-no-ranges ver)
  :enable (nfkd-quick-check-no-ranges)
  :short "The search tree of the ranges of the code points
          whose @('NFKD_Quick_Check') is `no',
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check-no-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('NFKC_Quick_Check') is `no',
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfkc-quick-check-no-v16.0.0*
                :v17.0.0 *nfkc-quick-check-no-v17.0.0*
                :v18.0.0 *nfkc-quick-check-no-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree nfkc-quick-check-no-tree
  :ranges (nfkc-quick-check-no-ranges ver)
  :enable (nfkc-quick-check-no-ranges)
  :short "The search tree of the ranges of the code points
          whose @('NFKC_Quick_Check') is `no',
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check-maybe-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          whose @('NFKC_Quick_Check') is `maybe',
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *nfkc-quick-check-maybe-v16.0.0*
                :v17.0.0 *nfkc-quick-check-maybe-v17.0.0*
                :v18.0.0 *nfkc-quick-check-maybe-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree nfkc-quick-check-maybe-tree
  :ranges (nfkc-quick-check-maybe-ranges ver)
  :enable (nfkc-quick-check-maybe-ranges)
  :short "The search tree of the ranges of the code points
          whose @('NFKC_Quick_Check') is `maybe',
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfd-quick-check ((cp code-point-p) (ver versionp))
  :returns (value quick-check-value-p)
  :short "The @('NFD_Quick_Check') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For this form the value is never `maybe'."))
  (cond ((mbe :logic (code-point-in-ranges-p
                      cp (nfd-quick-check-no-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (nfd-quick-check-no-tree ver)))
         (quick-check-value-no))
        (t (quick-check-value-yes)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check ((cp code-point-p) (ver versionp))
  :returns (value quick-check-value-p)
  :short "The @('NFC_Quick_Check') of a code point,
          in a version of Unicode."
  (cond ((mbe :logic (code-point-in-ranges-p
                      cp (nfc-quick-check-no-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (nfc-quick-check-no-tree ver)))
         (quick-check-value-no))
        ((mbe :logic (code-point-in-ranges-p
                      cp (nfc-quick-check-maybe-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (nfc-quick-check-maybe-tree ver)))
         (quick-check-value-maybe))
        (t (quick-check-value-yes)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkd-quick-check ((cp code-point-p) (ver versionp))
  :returns (value quick-check-value-p)
  :short "The @('NFKD_Quick_Check') of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For this form the value is never `maybe'."))
  (cond ((mbe :logic (code-point-in-ranges-p
                      cp (nfkd-quick-check-no-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (nfkd-quick-check-no-tree ver)))
         (quick-check-value-no))
        (t (quick-check-value-yes)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check ((cp code-point-p) (ver versionp))
  :returns (value quick-check-value-p)
  :short "The @('NFKC_Quick_Check') of a code point,
          in a version of Unicode."
  (cond ((mbe :logic (code-point-in-ranges-p
                      cp (nfkc-quick-check-no-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (nfkc-quick-check-no-tree ver)))
         (quick-check-value-no))
        ((mbe :logic (code-point-in-ranges-p
                      cp (nfkc-quick-check-maybe-ranges ver))
              :exec (code-point-in-range-tree-p
                     cp (nfkc-quick-check-maybe-tree ver)))
         (quick-check-value-maybe))
        (t (quick-check-value-yes)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define quick-check-value-name ((value quick-check-value-p))
  :returns (name stringp)
  :short "The name of a value of the quick check properties."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the long name of the value
     in the file @('PropertyValueAliases.txt')
     of the Unicode Character Database."))
  (quick-check-value-case value
                          :yes "Yes"
                          :no "No"
                          :maybe "Maybe")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nfd-quick-check-ranges ((value quick-check-value-p)
                                (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('NFD_Quick_Check'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For @('Yes') they are the code points
     that are not in the ranges for @('No').
     No code point has the value @('Maybe') for this form."))
  (quick-check-value-case
   value
   :no (nfd-quick-check-no-ranges ver)
   :maybe nil
   :yes (ranges-complement (nfd-quick-check-no-ranges ver)))
  :hooks (:fix)

  ///

  (defruled code-point-in-nfd-quick-check-ranges
    (equal (code-point-in-ranges-p
            cp (nfd-quick-check-ranges value ver))
           (equal (nfd-quick-check cp ver)
                  (quick-check-value-fix value)))
    :enable (nfd-quick-check
             quick-check-value-fix-when-yes
             quick-check-value-fix-when-no
             quick-check-value-fix-when-maybe)))

;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check-ranges ((value quick-check-value-p)
                                (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('NFC_Quick_Check'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For @('Yes') they are the code points
     that are in neither of the two lists of ranges of the other values.
     @(tsee nfc-quick-check) tries @('No') first,
     so the ranges for @('Maybe') are without those for @('No')."))
  (quick-check-value-case
   value
   :no (nfc-quick-check-no-ranges ver)
   :maybe (ranges-difference (nfc-quick-check-maybe-ranges ver)
                             (nfc-quick-check-no-ranges ver))
   :yes (ranges-complement
         (ranges-union (nfc-quick-check-no-ranges ver)
                       (nfc-quick-check-maybe-ranges ver))))
  :hooks (:fix)

  ///

  (defruled code-point-in-nfc-quick-check-ranges
    (equal (code-point-in-ranges-p
            cp (nfc-quick-check-ranges value ver))
           (equal (nfc-quick-check cp ver)
                  (quick-check-value-fix value)))
    :enable (nfc-quick-check
             quick-check-value-fix-when-yes
             quick-check-value-fix-when-no
             quick-check-value-fix-when-maybe)))

;;;;;;;;;;;;;;;;;;;;

(define nfkd-quick-check-ranges ((value quick-check-value-p)
                                 (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('NFKD_Quick_Check'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For @('Yes') they are the code points
     that are not in the ranges for @('No').
     No code point has the value @('Maybe') for this form."))
  (quick-check-value-case
   value
   :no (nfkd-quick-check-no-ranges ver)
   :maybe nil
   :yes (ranges-complement (nfkd-quick-check-no-ranges ver)))
  :hooks (:fix)

  ///

  (defruled code-point-in-nfkd-quick-check-ranges
    (equal (code-point-in-ranges-p
            cp (nfkd-quick-check-ranges value ver))
           (equal (nfkd-quick-check cp ver)
                  (quick-check-value-fix value)))
    :enable (nfkd-quick-check
             quick-check-value-fix-when-yes
             quick-check-value-fix-when-no
             quick-check-value-fix-when-maybe)))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check-ranges ((value quick-check-value-p)
                                 (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('NFKC_Quick_Check'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For @('Yes') they are the code points
     that are in neither of the two lists of ranges of the other values.
     @(tsee nfkc-quick-check) tries @('No') first,
     so the ranges for @('Maybe') are without those for @('No')."))
  (quick-check-value-case
   value
   :no (nfkc-quick-check-no-ranges ver)
   :maybe (ranges-difference (nfkc-quick-check-maybe-ranges ver)
                             (nfkc-quick-check-no-ranges ver))
   :yes (ranges-complement
         (ranges-union (nfkc-quick-check-no-ranges ver)
                       (nfkc-quick-check-maybe-ranges ver))))
  :hooks (:fix)

  ///

  (defruled code-point-in-nfkc-quick-check-ranges
    (equal (code-point-in-ranges-p
            cp (nfkc-quick-check-ranges value ver))
           (equal (nfkc-quick-check cp ver)
                  (quick-check-value-fix value)))
    :enable (nfkc-quick-check
             quick-check-value-fix-when-yes
             quick-check-value-fix-when-no
             quick-check-value-fix-when-maybe)))
