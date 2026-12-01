; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "combining-classes")
(include-book "quick-check")

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ quick-check-algorithm
  :parents (quick-check)
  :short "The quick check of a list of code points,
          for each of the four normalization forms."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #15, Section 9] gives an algorithm, called @('quickCheck'),
     that goes through a text once and answers
     whether the text is in a normalization form:
     yes, no, or maybe.
     The four forms are Normalization Forms D, C, KD and KC
     (NFD, NFC, NFKD and NFKC: see @(see normalization)).
     The algorithm uses the quick check property of the form,
     e.g. @('NFC_Quick_Check') (see @(see quick-check)),
     and the canonical combining classes of the code points
     (see @(see combining-classes)).")
   (xdoc::p
    "The algorithm keeps two things as it goes:
     the class of the previous code point, which is 0 at the start,
     and the answer so far, which is `yes' at the start.
     For each code point of the text:")
   (xdoc::ol
    (xdoc::li
     "If the class of the code point is not 0
      and is lower than the class of the previous code point,
      the answer is `no' and the algorithm stops.
      Such two code points are out of canonical order
      (see @(see canonical-ordering)).")
    (xdoc::li
     "If the quick check value of the code point is `no',
      the answer is `no' and the algorithm stops.")
    (xdoc::li
     "If the quick check value of the code point is `maybe',
      the answer so far becomes `maybe'.")
    (xdoc::li
     "The class of the code point
      becomes the class of the previous code point."))
   (xdoc::p
    "At the end of the text, the answer is the answer so far.")
   (xdoc::p
    "[UAX #15, Section 9] says that the answers `yes' and `no' are definite:
     if the answer is `yes' the text is in the form,
     and if the answer is `no' it is not.
     If the answer is `maybe',
     the text has to be normalized and compared with the result.
     The answer is never `maybe' for NFD and NFKD,
     whose properties have no `maybe' values.
     All this is proved in the book @('quick-check-algorithm-theorems'):
     see @(see quick-check-algorithm-theorems).")
   (xdoc::p
    "There is a function for each form,
     and for each one a function that does the work
     from a given class of the previous code point
     and a given answer so far.
     The functions of this book do not need the normalization functions;
     the book loads the tables of the quick check properties
     and of the canonical combining classes."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The fixing theorems of the four functions that do the work
;; need a hint, and are proved in an order that works.

(defmacro quick-check-of-list-from-fix (fn arg fixed-call)
  `(fty::deffixequiv ,fn
     :args (,arg)
     :hints (("Goal"
              :induct (,fn last-ccc result cps ver)
              :expand ((,fn last-ccc result cps ver)
                       ,fixed-call)
              :in-theory (enable ,fn)))))

(defmacro quick-check-of-list-from-fixes (fn)
  `(progn
     (quick-check-of-list-from-fix
      ,fn
      (cps code-point-listp)
      (,fn last-ccc result (code-point-list-fix cps) ver))
     (quick-check-of-list-from-fix
      ,fn
      (ver versionp)
      (,fn last-ccc result cps (version-fix ver)))
     (quick-check-of-list-from-fix
      ,fn
      (last-ccc natp)
      (,fn (nfix last-ccc) result cps ver))
     (quick-check-of-list-from-fix
      ,fn
      (result quick-check-value-p)
      (,fn last-ccc (quick-check-value-fix result) cps ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfd-quick-check-of-list-from ((last-ccc natp)
                                      (result quick-check-value-p)
                                      (cps code-point-listp)
                                      (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form D (NFD),
          given the class of the code point just before the list
          and the answer so far, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the loop of @('quickCheck') in [UAX #15, Section 9],
     with the property @('NFD_Quick_Check'):
     see @(see quick-check-algorithm).
     Here @('ccc') stands for @('Canonical_Combining_Class')."))
  (b* ((last-ccc (lnfix last-ccc))
       (result (quick-check-value-fix result))
       ((when (endp cps)) result)
       (cp (code-point-fix (car cps)))
       (ccc (canonical-combining-class cp ver))
       ((when (and (> last-ccc ccc)
                   (not (equal ccc 0))))
        (quick-check-value-no))
       (check (nfd-quick-check cp ver))
       ((when (quick-check-value-case check :no)) (quick-check-value-no))
       (result (if (quick-check-value-case check :maybe)
                   (quick-check-value-maybe)
                 result)))
    (nfd-quick-check-of-list-from ccc result (cdr cps) ver))
  :measure (len cps)
  :hooks nil ; done below

  ///

  (quick-check-of-list-from-fixes nfd-quick-check-of-list-from))

;;;;;;;;;;;;;;;;;;;;

(define nfd-quick-check-of-list ((cps code-point-listp) (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form D (NFD), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('quickCheck') of [UAX #15, Section 9],
     with the property @('NFD_Quick_Check'):
     see @(see quick-check-algorithm).
     The answer is `yes' if the list is in NFD and `no' otherwise;
     it is never `maybe'."))
  (nfd-quick-check-of-list-from 0 (quick-check-value-yes) cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check-of-list-from ((last-ccc natp)
                                      (result quick-check-value-p)
                                      (cps code-point-listp)
                                      (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form C (NFC),
          given the class of the code point just before the list
          and the answer so far, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the loop of @('quickCheck') in [UAX #15, Section 9],
     with the property @('NFC_Quick_Check'):
     see @(see quick-check-algorithm).
     Here @('ccc') stands for @('Canonical_Combining_Class')."))
  (b* ((last-ccc (lnfix last-ccc))
       (result (quick-check-value-fix result))
       ((when (endp cps)) result)
       (cp (code-point-fix (car cps)))
       (ccc (canonical-combining-class cp ver))
       ((when (and (> last-ccc ccc)
                   (not (equal ccc 0))))
        (quick-check-value-no))
       (check (nfc-quick-check cp ver))
       ((when (quick-check-value-case check :no)) (quick-check-value-no))
       (result (if (quick-check-value-case check :maybe)
                   (quick-check-value-maybe)
                 result)))
    (nfc-quick-check-of-list-from ccc result (cdr cps) ver))
  :measure (len cps)
  :hooks nil ; done below

  ///

  (quick-check-of-list-from-fixes nfc-quick-check-of-list-from))

;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check-of-list ((cps code-point-listp) (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form C (NFC), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('quickCheck') of [UAX #15, Section 9],
     with the property @('NFC_Quick_Check'):
     see @(see quick-check-algorithm).
     If the answer is `yes' the list is in NFC;
     if it is `no' the list is not in NFC;
     if it is `maybe' the list may be in NFC or not."))
  (nfc-quick-check-of-list-from 0 (quick-check-value-yes) cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkd-quick-check-of-list-from ((last-ccc natp)
                                       (result quick-check-value-p)
                                       (cps code-point-listp)
                                       (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form KD (NFKD),
          given the class of the code point just before the list
          and the answer so far, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the loop of @('quickCheck') in [UAX #15, Section 9],
     with the property @('NFKD_Quick_Check'):
     see @(see quick-check-algorithm).
     Here @('ccc') stands for @('Canonical_Combining_Class')."))
  (b* ((last-ccc (lnfix last-ccc))
       (result (quick-check-value-fix result))
       ((when (endp cps)) result)
       (cp (code-point-fix (car cps)))
       (ccc (canonical-combining-class cp ver))
       ((when (and (> last-ccc ccc)
                   (not (equal ccc 0))))
        (quick-check-value-no))
       (check (nfkd-quick-check cp ver))
       ((when (quick-check-value-case check :no)) (quick-check-value-no))
       (result (if (quick-check-value-case check :maybe)
                   (quick-check-value-maybe)
                 result)))
    (nfkd-quick-check-of-list-from ccc result (cdr cps) ver))
  :measure (len cps)
  :hooks nil ; done below

  ///

  (quick-check-of-list-from-fixes nfkd-quick-check-of-list-from))

;;;;;;;;;;;;;;;;;;;;

(define nfkd-quick-check-of-list ((cps code-point-listp) (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form KD (NFKD), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('quickCheck') of [UAX #15, Section 9],
     with the property @('NFKD_Quick_Check'):
     see @(see quick-check-algorithm).
     The answer is `yes' if the list is in NFKD and `no' otherwise;
     it is never `maybe'."))
  (nfkd-quick-check-of-list-from 0 (quick-check-value-yes) cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check-of-list-from ((last-ccc natp)
                                       (result quick-check-value-p)
                                       (cps code-point-listp)
                                       (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form KC (NFKC),
          given the class of the code point just before the list
          and the answer so far, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the loop of @('quickCheck') in [UAX #15, Section 9],
     with the property @('NFKC_Quick_Check'):
     see @(see quick-check-algorithm).
     Here @('ccc') stands for @('Canonical_Combining_Class')."))
  (b* ((last-ccc (lnfix last-ccc))
       (result (quick-check-value-fix result))
       ((when (endp cps)) result)
       (cp (code-point-fix (car cps)))
       (ccc (canonical-combining-class cp ver))
       ((when (and (> last-ccc ccc)
                   (not (equal ccc 0))))
        (quick-check-value-no))
       (check (nfkc-quick-check cp ver))
       ((when (quick-check-value-case check :no)) (quick-check-value-no))
       (result (if (quick-check-value-case check :maybe)
                   (quick-check-value-maybe)
                 result)))
    (nfkc-quick-check-of-list-from ccc result (cdr cps) ver))
  :measure (len cps)
  :hooks nil ; done below

  ///

  (quick-check-of-list-from-fixes nfkc-quick-check-of-list-from))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check-of-list ((cps code-point-listp) (ver versionp))
  :returns (answer quick-check-value-p)
  :short "The quick check of a list of code points
          for Normalization Form KC (NFKC), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('quickCheck') of [UAX #15, Section 9],
     with the property @('NFKC_Quick_Check'):
     see @(see quick-check-algorithm).
     If the answer is `yes' the list is in NFKC;
     if it is `no' the list is not in NFKC;
     if it is `maybe' the list may be in NFKC or not."))
  (nfkc-quick-check-of-list-from 0 (quick-check-value-yes) cps ver)
  :hooks (:fix))
