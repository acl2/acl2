; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "normalization-inert")
(include-book "quick-check")
(include-book "quick-check-theorems")
(include-book "quick-check-algorithm-theorems")
(include-book "range-operations")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ inert-under-normalization-forms
  :parents (normalization)
  :short "The code points that are inert under each normalization form,
          four properties of [ICU]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The properties @('NFD_Inert'), @('NFC_Inert'),
     @('NFKD_Inert') and @('NFKC_Inert')
     are not properties of Unicode: [ICU] defines them.
     A character is inert under a normalization form
     if the form does not change it
     and it does not interact with the characters next to it,
     so that a text with the character in it can be normalized
     by normalizing what is before the character
     and what is after it apart.
     The four forms are Normalization Forms D, C, KD and KC
     (NFD, NFC, NFKD and NFKC: see @(see normalization)).")
   (xdoc::p
    "[ICU] does not say which code points these are.
     We define the four properties as follows,
     and we have compared them with those of the ICU library,
     on every code point:")
   (xdoc::ul
    (xdoc::li
     "A code point is inert under NFD if it is a starter
      and it is its own canonical decomposition.")
    (xdoc::li
     "A code point is inert under NFKD if it is a starter
      and it is its own compatibility decomposition.")
    (xdoc::li
     "A code point is inert under NFC if it is a starter,
      its @('NFC_Quick_Check') is `yes',
      and for every code point whose @('NFC_Quick_Check') is `maybe',
      the list of the first and the second is in NFC.
      The value `maybe' is that of the code points
      with which a text is or is not in the form
      according to what is around them [UAX #15, Section 9].")
    (xdoc::li
     "A code point is inert under NFKC in the same way,
      with @('NFKC_Quick_Check') and NFKC."))
   (xdoc::p
    "For NFD and NFKD, theorems here say that the form
     of a list, followed by an inert code point, followed by another list,
     is the form of the first list, followed by the code point,
     followed by the form of the second list.")
   (xdoc::p
    "For NFC and NFKC, theorems here say that
     what is before an inert code point is normalized apart:
     the form of a list, followed by an inert code point
     and by another list,
     is the form of the first list,
     followed by the form of the code point and the second list.
     That the code point then stays as it is,
     and that what is after it is normalized apart,
     is proved of the code points
     that are inert under both NFC and NFD,
     which have no canonical decomposition.
     The code points that are inert under both NFKC and NFKD
     are the inert code points of @(see normalization-inert-code-points),
     for which that topic proves the same of all four forms.")
   (xdoc::p
    "A code point that is inert under NFC and not under NFD
     has a canonical decomposition:
     it is a precomposed character, or a Hangul syllable
     with a trailing consonant.
     For those, that the code point stays as it is
     and that the text after it is normalized apart
     is not proved here:
     the definition says it when one code point follows."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfd-inert-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property @('NFD_Inert') of [ICU],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a starter
     and it is its own canonical decomposition:
     see @(see inert-under-normalization-forms)."))
  (and (starter-p cp ver)
       (undecomposable-p cp nil ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nfkd-inert-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property @('NFKD_Inert') of [ICU],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a starter
     and it is its own compatibility decomposition:
     see @(see inert-under-normalization-forms)."))
  (and (starter-p cp ver)
       (undecomposable-p cp t ver))
  :hooks (:fix)

  ///

  (defrule nfd-inert-p-when-nfkd-inert-p
    (implies (nfkd-inert-p cp ver)
             (nfd-inert-p cp ver))
    :enable nfd-inert-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection normalization-around-decomposition-inert-code-point
  :short "NFD and NFKD normalize separately
          what is before and what is after a code point
          that is inert under the form in the sense of [ICU],
          and leave the code point as it is."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see inert-under-normalization-forms).
     The two theorems about NFC are for a code point
     that is inert under NFD
     and that is in no pair that composes;
     a later theorem says that the code points
     that are inert under both NFC and NFD are such."))

  (defrule nfd-of-append-of-cons-when-nfd-inert-p
    (implies (nfd-inert-p cp ver)
             (equal (nfd (append cps1 (cons cp cps2)) ver)
                    (append (nfd cps1 ver)
                            (cons (code-point-fix cp)
                                  (nfd cps2 ver)))))
    :enable (nfd-inert-p
             nfd
             decompose
             decomposition-when-undecomposable-p
             canonical-order-of-append-of-cons-when-starter-p))

  (defrule nfkd-of-append-of-cons-when-nfkd-inert-p
    (implies (nfkd-inert-p cp ver)
             (equal (nfkd (append cps1 (cons cp cps2)) ver)
                    (append (nfkd cps1 ver)
                            (cons (code-point-fix cp)
                                  (nfkd cps2 ver)))))
    :enable (nfkd-inert-p
             nfkd
             decompose
             decomposition-when-undecomposable-p
             canonical-order-of-append-of-cons-when-starter-p))

  (defruled nfc-of-append-of-cons-when-nfd-inert-p-and-not-composing
    (implies (and (nfd-inert-p cp ver)
                  (not (composes-with-previous-p cp ver))
                  (not (composes-with-following-p cp ver)))
             (equal (nfc (append cps1 (cons cp cps2)) ver)
                    (append (nfc cps1 ver)
                            (cons (code-point-fix cp)
                                  (nfc cps2 ver)))))
    :enable
    (nfc
     nfd-inert-p
     canonical-compose-of-append-when-not-composes-with-previous-p
     canonical-compose-of-cons-when-not-composes-with-following-p))

  (defruled nfc-of-cons-when-nfd-inert-p-and-not-composing
    (implies (and (nfd-inert-p cp ver)
                  (not (composes-with-previous-p cp ver))
                  (not (composes-with-following-p cp ver)))
             (equal (nfc (cons cp cps) ver)
                    (cons (code-point-fix cp)
                          (nfc cps ver))))
    :use (:instance nfc-of-append-of-cons-when-nfd-inert-p-and-not-composing
                    (cps1 nil)
                    (cps2 cps))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfc-quick-check-maybe-code-points ((ver versionp))
  :returns (cps code-point-listp)
  :short "The code points whose @('NFC_Quick_Check') is `maybe',
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are in increasing order.
     The list is computed from the ranges of the property at each call.
     It is for the property @('NFC_Inert') of [ICU]
     (see @(tsee nfc-inert-p))."))
  (range-list-code-points (nfc-quick-check-maybe-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-quick-check-maybe-code-points ((ver versionp))
  :returns (cps code-point-listp)
  :short "The code points whose @('NFKC_Quick_Check') is `maybe',
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are in increasing order.
     The list is computed from the ranges of the property at each call.
     It is for the property @('NFKC_Inert') of [ICU]
     (see @(tsee nfkc-inert-p))."))
  (range-list-code-points (nfkc-quick-check-maybe-ranges ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfc-memberp-before-all-p ((cp code-point-p)
                                  (seconds code-point-listp)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point, followed by any one of the code points
          of a list, is a list in NFC, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('NFC_Inert') of [ICU]
     (see @(tsee nfc-inert-p))."))
  (or (endp seconds)
      (and (nfc-memberp (list cp (car seconds)) ver)
           (nfc-memberp-before-all-p cp (cdr seconds) ver)))
  :hooks ((:fix :omit (seconds))))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-memberp-before-all-p ((cp code-point-p)
                                   (seconds code-point-listp)
                                   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point, followed by any one of the code points
          of a list, is a list in NFKC, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the property @('NFKC_Inert') of [ICU]
     (see @(tsee nfkc-inert-p))."))
  (or (endp seconds)
      (and (nfkc-memberp (list cp (car seconds)) ver)
           (nfkc-memberp-before-all-p cp (cdr seconds) ver)))
  :hooks ((:fix :omit (seconds))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection inert-under-composition-lemmas
  :short "A starter that has no decomposition
          and that is in no pair that composes,
          followed by a code point that is in NFC or NFKC alone,
          is a list in that form."
  :long
  (xdoc::topstring
   (xdoc::p
    "These lemmas are for the guards
     of @(tsee nfc-inert-p) and @(tsee nfkc-inert-p),
     which do not go through the whole list of the code points
     whose quick check value is `maybe'
     when the code point is such a starter.
     They use the fact that each of those code points,
     alone, is in the form;
     we check it by evaluation, for each version."))

  (local
   (define nfc-alone-p ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (nfc-memberp (list cp) ver)
          (nfkc-memberp (list cp) ver))
     :hooks (:fix)))

  (local
   (std::deflist nfc-alone-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (nfc-alone-p x ver)))

  (defrulel nfc-alone-listp-of-version-fix
    (equal (nfc-alone-listp x (version-fix ver))
           (nfc-alone-listp x ver))
    :induct t
    :enable nfc-alone-listp)

  (defrulel nfc-alone-listp-of-maybe-code-points-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (nfc-alone-listp (nfc-quick-check-maybe-code-points ver) ver)
           (nfc-alone-listp (nfkc-quick-check-maybe-code-points ver) ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel nfc-alone-listp-of-maybe-code-points
    (and (nfc-alone-listp (nfc-quick-check-maybe-code-points ver) ver)
         (nfc-alone-listp (nfkc-quick-check-maybe-code-points ver) ver))
    :use nfc-alone-listp-of-maybe-code-points-at-version-fix)

  (defrulel nfc-memberp-before-all-p-when-not-composing
    (implies (and (nfd-inert-p cp ver)
                  (not (composes-with-previous-p cp ver))
                  (not (composes-with-following-p cp ver))
                  (nfc-alone-listp seconds ver))
             (nfc-memberp-before-all-p cp seconds ver))
    :induct t
    :enable (nfc-memberp-before-all-p
             nfc-alone-p
             nfc-memberp
             nfc-of-cons-when-nfd-inert-p-and-not-composing))

  (defrulel nfkc-memberp-before-all-p-when-normalization-inert-p
    (implies (and (normalization-inert-p cp ver)
                  (nfc-alone-listp seconds ver))
             (nfkc-memberp-before-all-p cp seconds ver))
    :induct t
    :enable (nfkc-memberp-before-all-p
             nfc-alone-p
             nfkc-memberp))

  (defruled nfc-memberp-before-all-p-of-maybe-code-points
    (implies (and (nfd-inert-p cp ver)
                  (quick-check-value-case (nfc-quick-check cp ver) :yes)
                  (not (composes-with-following-p cp ver)))
             (nfc-memberp-before-all-p
              cp (nfc-quick-check-maybe-code-points ver) ver)))

  (defruled nfkc-memberp-before-all-p-of-maybe-code-points
    (implies (and (nfkd-inert-p cp ver)
                  (quick-check-value-case (nfkc-quick-check cp ver) :yes)
                  (not (composes-with-following-p cp ver)))
             (nfkc-memberp-before-all-p
              cp (nfkc-quick-check-maybe-code-points ver) ver))
    :enable (nfkd-inert-p
             normalization-inert-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nfc-inert-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property @('NFC_Inert') of [ICU],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a starter,
     its @('NFC_Quick_Check') is `yes',
     and the list of the code point
     and of any code point whose @('NFC_Quick_Check') is `maybe'
     is in NFC:
     see @(see inert-under-normalization-forms).")
   (xdoc::p
    "When the code point has no canonical decomposition
     and is not the first code point of a pair that composes,
     the last condition holds:
     the function then does not go through the list."))
  (and (starter-p cp ver)
       (quick-check-value-case (nfc-quick-check cp ver) :yes)
       (mbe :logic (nfc-memberp-before-all-p
                    cp (nfc-quick-check-maybe-code-points ver) ver)
            :exec (or (and (undecomposable-p cp nil ver)
                           (not (composes-with-following-p cp ver)))
                      (nfc-memberp-before-all-p
                       cp (nfc-quick-check-maybe-code-points ver) ver))))
  :hooks (:fix)
  :guard-hints (("Goal"
                 :in-theory
                 (enable nfd-inert-p
                         nfc-memberp-before-all-p-of-maybe-code-points))))

;;;;;;;;;;;;;;;;;;;;

(define nfkc-inert-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point has the property @('NFKC_Inert') of [ICU],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a starter,
     its @('NFKC_Quick_Check') is `yes',
     and the list of the code point
     and of any code point whose @('NFKC_Quick_Check') is `maybe'
     is in NFKC:
     see @(see inert-under-normalization-forms).")
   (xdoc::p
    "When the code point has no compatibility decomposition
     and is not the first code point of a pair that composes,
     the last condition holds:
     the function then does not go through the list."))
  (and (starter-p cp ver)
       (quick-check-value-case (nfkc-quick-check cp ver) :yes)
       (mbe :logic (nfkc-memberp-before-all-p
                    cp (nfkc-quick-check-maybe-code-points ver) ver)
            :exec (or (and (undecomposable-p cp t ver)
                           (not (composes-with-following-p cp ver)))
                      (nfkc-memberp-before-all-p
                       cp (nfkc-quick-check-maybe-code-points ver) ver))))
  :hooks (:fix)
  :guard-hints (("Goal"
                 :in-theory
                 (enable nfkd-inert-p
                         nfkc-memberp-before-all-p-of-maybe-code-points))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection inert-under-normalization-forms-theorems
  :short "How the four properties of [ICU] relate to each other
          and to the inert code points
          of @(see normalization-inert-code-points);
          and NFC and NFKC around a code point that is inert under them."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point that is inert under NFKD is inert under NFD,
     and a code point that is inert under NFKC is inert under NFC.
     The code points that are inert under both NFKD and NFKC
     are exactly those that satisfy @(tsee normalization-inert-p);
     so they are inert under all four forms,
     and what we call inert there, which that topic proves
     to be enough for all four forms,
     is also what the four properties of [ICU] have in common.")
   (xdoc::p
    "A code point that is inert under both NFC and NFD
     is not the first code point of a pair that composes.
     From this, the NFC form of a list, followed by such a code point,
     followed by another list,
     is the NFC form of the first list, followed by the code point,
     followed by the NFC form of the second list.")
   (xdoc::p
    "For any code point that is inert under NFC,
     the NFC form of a list, followed by the code point
     and by another list,
     is the NFC form of the first list,
     followed by the NFC form of the code point and the second list;
     and the same holds for NFKC.
     These two theorems use the facts
     that the decomposition of such a code point starts with a starter
     that does not compose with a code point before it.")
   (xdoc::p
    "The relations between the properties, and those two facts,
     are proved by checking them on every code point, for each version;
     so adding a version checks them for that version."))

  (local
   (define inert-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (or (not (nfc-inert-p cp ver))
              (not (nfd-inert-p cp ver))
              (not (composes-with-following-p cp ver)))
          (equal (normalization-inert-p cp ver)
                 (and (nfkd-inert-p cp ver)
                      (nfkc-inert-p cp ver)))
          (or (not (nfkc-inert-p cp ver))
              (nfc-inert-p cp ver))
          (or (not (nfc-inert-p cp ver))
              (and (starter-p (car (decomposition cp nil ver)) ver)
                   (not (composes-with-previous-p
                         (car (decomposition cp nil ver)) ver))))
          (or (not (nfkc-inert-p cp ver))
              (and (starter-p (car (decomposition cp t ver)) ver)
                   (not (composes-with-previous-p
                         (car (decomposition cp t ver)) ver)))))
     :hooks nil))

  (local
   (std::deflist inert-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (inert-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel inert-ok-listp-of-all-code-points
    (inert-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable inert-ok-listp-of-cons)

  (defrulel inert-ok-holds
    (inert-ok cp ver)
    :rule-classes nil
    :use (:instance
          inert-ok-when-member-equal-of-inert-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable inert-ok)

  (defrule nfc-inert-p-when-nfkc-inert-p
    (implies (nfkc-inert-p cp ver)
             (nfc-inert-p cp ver))
    :enable inert-ok
    :use inert-ok-holds)

  (defruled normalization-inert-p-in-terms-of-forms
    (equal (normalization-inert-p cp ver)
           (and (nfkd-inert-p cp ver)
                (nfkc-inert-p cp ver)))
    :enable inert-ok
    :use inert-ok-holds)

  (defrule inert-under-all-forms-when-normalization-inert-p
    (implies (normalization-inert-p cp ver)
             (and (nfd-inert-p cp ver)
                  (nfc-inert-p cp ver)
                  (nfkd-inert-p cp ver)
                  (nfkc-inert-p cp ver)))
    :enable normalization-inert-p-in-terms-of-forms
    :disable normalization-inert-p)

  (defrule not-composes-with-following-p-when-nfc-inert-p-and-nfd-inert-p
    (implies (and (nfc-inert-p cp ver)
                  (nfd-inert-p cp ver))
             (not (composes-with-following-p cp ver)))
    :enable inert-ok
    :use inert-ok-holds)

  (defrule nfc-of-append-of-cons-when-nfc-inert-p-and-nfd-inert-p
    (implies (and (nfc-inert-p cp ver)
                  (nfd-inert-p cp ver))
             (equal (nfc (append cps1 (cons cp cps2)) ver)
                    (append (nfc cps1 ver)
                            (cons (code-point-fix cp)
                                  (nfc cps2 ver)))))
    :use (nfc-of-append-of-cons-when-nfd-inert-p-and-not-composing
          not-composes-with-following-p-when-nfc-inert-p-and-nfd-inert-p)
    :enable nfc-inert-p
    :disable not-composes-with-following-p-when-nfc-inert-p-and-nfd-inert-p)

  ;; What is before a code point that is inert under NFC or NFKC.

  (defrulel canonical-order-of-append-when-starter-p-of-car
    (implies (and (consp cps2)
                  (starter-p (car cps2) ver))
             (and (equal (canonical-order (append cps1 cps2) ver)
                         (append (canonical-order cps1 ver)
                                 (canonical-order cps2 ver)))
                  (consp (canonical-order cps2 ver))
                  (equal (car (canonical-order cps2 ver))
                         (code-point-fix (car cps2)))))
    :use ((:instance canonical-order-of-append-of-cons-when-starter-p
                     (cp (car cps2))
                     (cps2 (cdr cps2)))
          (:instance canonical-order-of-append-of-cons-when-starter-p
                     (cp (car cps2))
                     (cps1 nil)
                     (cps2 (cdr cps2))))
    :enable acl2::cons-car-cdr)

  (defrulel canonical-compose-of-append-when-car-not-composes-with-previous-p
    (implies (and (consp cps2)
                  (starter-p (car cps2) ver)
                  (not (composes-with-previous-p (car cps2) ver)))
             (equal (canonical-compose (append cps1 cps2) ver)
                    (append (canonical-compose cps1 ver)
                            (canonical-compose cps2 ver))))
    :use (:instance
          canonical-compose-of-append-when-not-composes-with-previous-p
          (cp (car cps2))
          (cps2 (cdr cps2)))
    :enable acl2::cons-car-cdr)

  (defrulel composed-form-of-append-of-cons-when-starter-p-of-car
    (implies (and (starter-p (car (decomposition cp compat ver)) ver)
                  (not (composes-with-previous-p
                        (car (decomposition cp compat ver)) ver)))
             (equal (canonical-compose
                     (canonical-order
                      (decompose (append cps1 (cons cp cps2)) compat ver)
                      ver)
                     ver)
                    (append (canonical-compose
                             (canonical-order (decompose cps1 compat ver) ver)
                             ver)
                            (canonical-compose
                             (canonical-order
                              (decompose (cons cp cps2) compat ver)
                              ver)
                             ver))))
    :enable decompose)

  (defrulel first-of-decomposition-when-inert-under-composition
    (and (implies (nfc-inert-p cp ver)
                  (and (starter-p (car (decomposition cp nil ver)) ver)
                       (not (composes-with-previous-p
                             (car (decomposition cp nil ver)) ver))))
         (implies (nfkc-inert-p cp ver)
                  (and (starter-p (car (decomposition cp t ver)) ver)
                       (not (composes-with-previous-p
                             (car (decomposition cp t ver)) ver)))))
    :enable inert-ok
    :use inert-ok-holds)

  (defrule nfc-of-append-of-cons-when-nfc-inert-p
    (implies (nfc-inert-p cp ver)
             (equal (nfc (append cps1 (cons cp cps2)) ver)
                    (append (nfc cps1 ver)
                            (nfc (cons cp cps2) ver))))
    :enable (nfc
             nfd)
    :use (:instance composed-form-of-append-of-cons-when-starter-p-of-car
                    (compat nil))
    :disable (composed-form-of-append-of-cons-when-starter-p-of-car
              decompose-of-append
              nfc-of-append-of-cons-when-nfc-inert-p-and-nfd-inert-p
              nfd-of-append-of-cons-when-nfd-inert-p))

  (defrule nfkc-of-append-of-cons-when-nfkc-inert-p
    (implies (nfkc-inert-p cp ver)
             (equal (nfkc (append cps1 (cons cp cps2)) ver)
                    (append (nfkc cps1 ver)
                            (nfkc (cons cp cps2) ver))))
    :enable (nfkc
             nfkd)
    :use (:instance composed-form-of-append-of-cons-when-starter-p-of-car
                    (compat t))
    :disable (composed-form-of-append-of-cons-when-starter-p-of-car
              decompose-of-append
              nfkc-of-append-of-cons-when-normalization-inert-p
              nfkd-of-append-of-cons-when-normalization-inert-p
              nfkd-of-append-of-cons-when-nfkd-inert-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection inert-under-normalization-forms-examples
  :short "Examples of code points that are inert
          under some normalization forms and not under others,
          in the sense of [ICU]."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:")
   (xdoc::ul
    (xdoc::li
     "U+0020 SPACE is inert under the four forms.")
    (xdoc::li
     "U+0041 LATIN CAPITAL LETTER A is inert under NFD and NFKD,
      and not under NFC and NFKC:
      it composes with a combining mark after it.
      The same holds of U+1100 HANGUL CHOSEONG KIYEOK,
      which composes with a Hangul vowel after it.")
    (xdoc::li
     "U+00A0 NO-BREAK SPACE and U+FB01 LATIN SMALL LIGATURE FI
      are inert under NFD and NFC, and not under NFKD and NFKC:
      they have compatibility decompositions.")
    (xdoc::li
     "U+AC01 HANGUL SYLLABLE GAG, which has a trailing consonant,
      U+30AC KATAKANA LETTER GA and U+0BCA TAMIL VOWEL SIGN O
      are inert under NFC and NFKC, and not under NFD and NFKD:
      they have canonical decompositions,
      and nothing composes with them.")
    (xdoc::li
     "These are not inert under any form:
      U+AC00 HANGUL SYLLABLE GA,
      which has a decomposition
      and composes with a trailing consonant after it;
      U+00C5 LATIN CAPITAL LETTER A WITH RING ABOVE,
      which has a decomposition
      and composes with U+0301 COMBINING ACUTE ACCENT after it;
      U+01FA LATIN CAPITAL LETTER A WITH RING ABOVE AND ACUTE,
      which is the first code point of no pair that composes,
      and after which U+0323 COMBINING DOT BELOW
      goes before the two marks of its decomposition
      and composes with the letter;
      and U+0301, which is not a starter.")))

  (defrulel inert-under-normalization-forms-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (nfd-inert-p #x0020 ver)
           (nfc-inert-p #x0020 ver)
           (nfkd-inert-p #x0020 ver)
           (nfkc-inert-p #x0020 ver)
           (nfd-inert-p #x0041 ver)
           (not (nfc-inert-p #x0041 ver))
           (nfkd-inert-p #x0041 ver)
           (not (nfkc-inert-p #x0041 ver))
           (nfd-inert-p #x1100 ver)
           (not (nfc-inert-p #x1100 ver))
           (nfkd-inert-p #x1100 ver)
           (not (nfkc-inert-p #x1100 ver))
           (nfd-inert-p #x00A0 ver)
           (nfc-inert-p #x00A0 ver)
           (not (nfkd-inert-p #x00A0 ver))
           (not (nfkc-inert-p #x00A0 ver))
           (nfd-inert-p #xFB01 ver)
           (nfc-inert-p #xFB01 ver)
           (not (nfkd-inert-p #xFB01 ver))
           (not (nfkc-inert-p #xFB01 ver))
           (not (nfd-inert-p #xAC01 ver))
           (nfc-inert-p #xAC01 ver)
           (not (nfkd-inert-p #xAC01 ver))
           (nfkc-inert-p #xAC01 ver)
           (not (nfd-inert-p #x30AC ver))
           (nfc-inert-p #x30AC ver)
           (not (nfkd-inert-p #x30AC ver))
           (nfkc-inert-p #x30AC ver)
           (not (nfd-inert-p #x0BCA ver))
           (nfc-inert-p #x0BCA ver)
           (not (nfkd-inert-p #x0BCA ver))
           (nfkc-inert-p #x0BCA ver)
           (not (nfd-inert-p #xAC00 ver))
           (not (nfc-inert-p #xAC00 ver))
           (not (nfkd-inert-p #xAC00 ver))
           (not (nfkc-inert-p #xAC00 ver))
           (not (nfd-inert-p #x00C5 ver))
           (not (nfc-inert-p #x00C5 ver))
           (not (nfkd-inert-p #x00C5 ver))
           (not (nfkc-inert-p #x00C5 ver))
           (not (nfd-inert-p #x01FA ver))
           (not (nfc-inert-p #x01FA ver))
           (not (nfkd-inert-p #x01FA ver))
           (not (nfkc-inert-p #x01FA ver))
           (not (nfd-inert-p #x0301 ver))
           (not (nfc-inert-p #x0301 ver))
           (not (nfkd-inert-p #x0301 ver))
           (not (nfkc-inert-p #x0301 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule inert-under-normalization-forms-examples
    (and (nfd-inert-p #x0020 ver)
         (nfc-inert-p #x0020 ver)
         (nfkd-inert-p #x0020 ver)
         (nfkc-inert-p #x0020 ver)
         (nfd-inert-p #x0041 ver)
         (not (nfc-inert-p #x0041 ver))
         (nfkd-inert-p #x0041 ver)
         (not (nfkc-inert-p #x0041 ver))
         (nfd-inert-p #x1100 ver)
         (not (nfc-inert-p #x1100 ver))
         (nfkd-inert-p #x1100 ver)
         (not (nfkc-inert-p #x1100 ver))
         (nfd-inert-p #x00A0 ver)
         (nfc-inert-p #x00A0 ver)
         (not (nfkd-inert-p #x00A0 ver))
         (not (nfkc-inert-p #x00A0 ver))
         (nfd-inert-p #xFB01 ver)
         (nfc-inert-p #xFB01 ver)
         (not (nfkd-inert-p #xFB01 ver))
         (not (nfkc-inert-p #xFB01 ver))
         (not (nfd-inert-p #xAC01 ver))
         (nfc-inert-p #xAC01 ver)
         (not (nfkd-inert-p #xAC01 ver))
         (nfkc-inert-p #xAC01 ver)
         (not (nfd-inert-p #x30AC ver))
         (nfc-inert-p #x30AC ver)
         (not (nfkd-inert-p #x30AC ver))
         (nfkc-inert-p #x30AC ver)
         (not (nfd-inert-p #x0BCA ver))
         (nfc-inert-p #x0BCA ver)
         (not (nfkd-inert-p #x0BCA ver))
         (nfkc-inert-p #x0BCA ver)
         (not (nfd-inert-p #xAC00 ver))
         (not (nfc-inert-p #xAC00 ver))
         (not (nfkd-inert-p #xAC00 ver))
         (not (nfkc-inert-p #xAC00 ver))
         (not (nfd-inert-p #x00C5 ver))
         (not (nfc-inert-p #x00C5 ver))
         (not (nfkd-inert-p #x00C5 ver))
         (not (nfkc-inert-p #x00C5 ver))
         (not (nfd-inert-p #x01FA ver))
         (not (nfc-inert-p #x01FA ver))
         (not (nfkd-inert-p #x01FA ver))
         (not (nfkc-inert-p #x01FA ver))
         (not (nfd-inert-p #x0301 ver))
         (not (nfc-inert-p #x0301 ver))
         (not (nfkd-inert-p #x0301 ver))
         (not (nfkc-inert-p #x0301 ver)))
    :rule-classes nil
    :use inert-under-normalization-forms-examples-at-version-fix)

  (defrulel nfc-of-precomposed-and-dot-below-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (nfc '(#x01FA #x0323) ver)
                  '(#x1EA0 #x030A #x0301))
           (not (composes-with-following-p #x01FA ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule nfc-of-precomposed-and-dot-below
    (and (equal (nfc '(#x01FA #x0323) ver)
                '(#x1EA0 #x030A #x0301))
         (not (composes-with-following-p #x01FA ver)))
    :rule-classes nil
    :use nfc-of-precomposed-and-dot-below-at-version-fix))
