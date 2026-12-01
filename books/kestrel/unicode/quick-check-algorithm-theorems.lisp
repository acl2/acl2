; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "composing-pairs")
(include-book "normalization")
(include-book "quick-check-algorithm")

(local (include-book "normalization-inert"))
(local (include-book "quick-check-theorems"))

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ quick-check-algorithm-theorems
  :parents (quick-check)
  :short "The answers `yes' and `no' of the quick check of a list
          are right, for each of the four normalization forms."
  :long
  (xdoc::topstring
   (xdoc::p
    "The quick check of [UAX #15, Section 9]
     (see @(see quick-check-algorithm))
     answers whether a list of code points is in a normalization form:
     yes, no, or maybe.
     The four forms are Normalization Forms D, C, KD and KC
     (NFD, NFC, NFKD and NFKC: see @(see normalization)).
     [UAX #15, Section 9] says that the answers `yes' and `no' are definite.
     We prove that, for every supported version of Unicode:")
   (xdoc::ul
    (xdoc::li
     "For NFD and for NFKD, the answer is `yes' if the list is in the form
      and `no' if it is not; it is never `maybe'.
      See @(see quick-check-algorithm-for-decomposed-forms).")
    (xdoc::li
     "For NFC and for NFKC,
      if the answer is `yes' the list is in the form,
      and if the answer is `no' the list is not in the form.
      See @(see quick-check-algorithm-for-composed-forms)."))
   (xdoc::p
    "So an implementation can use the quick check
     instead of normalizing the list and comparing,
     whenever the answer is not `maybe'.
     For NFC and NFKC the answer `maybe' says nothing:
     the tests of this library have a list in NFC
     and a list that is not in NFC for which the answer is `maybe'.")
   (xdoc::p
    "The normalization functions of this library
     do not use the quick check properties,
     which we take from a file of the Unicode Character Database.
     So these theorems also say something about that file:
     the values `yes' and `no' in it
     are consistent with the decomposition mappings and the composition rules.
     The theorems of @(see quick-check-values-of-composed-forms)
     say what the values mean for a single code point:
     they are the parts of the descriptions of the values
     in [UAX #15, Section 9, Table 9] that the proofs use.")
   (xdoc::p
    "The proofs use facts about the tables,
     which we check on every code point, for each version;
     so adding a version checks them for that version."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The fixing function of lists of code points on something that is not a pair.

(defrulel code-point-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (code-point-list-fix x)
                  nil))
  :enable code-point-list-fix)

;; A list is in canonical order after a code point of a given class.
;; This is what the quick check tests about the classes,
;; from the class of the previous code point on.

(local
 (define ordered-after-p ((last-ccc natp)
                          (cps code-point-listp)
                          (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (b* ((ccc (canonical-combining-class (car cps) ver)))
         (and (or (<= (lnfix last-ccc) ccc)
                  (equal ccc 0))
              (ordered-after-p ccc (cdr cps) ver))))
   :measure (len cps)
   :hooks nil

   ///

   (defruled ordered-after-p-alt-def
     (equal (ordered-after-p last-ccc cps ver)
            (and (canonically-ordered-p cps ver)
                 (or (not (consp cps))
                     (<= (nfix last-ccc)
                         (canonical-combining-class (car cps) ver))
                     (equal (canonical-combining-class (car cps) ver) 0))))
     :induct t
     :enable (canonically-ordered-p
              nfix))

   (defruled ordered-after-p-of-0
     (equal (ordered-after-p 0 cps ver)
            (canonically-ordered-p cps ver))
     :enable ordered-after-p-alt-def)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection quick-check-algorithm-for-decomposed-forms
  :short "The quick check of a list is exact
          for the two decomposed normalization forms, NFD and NFKD."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here NFD and NFKD are Normalization Forms D and KD,
     which are canonical decomposition and compatibility decomposition
     (see @(see normalization)).
     The answer of the quick check for NFD
     (see @(tsee nfd-quick-check-of-list))
     is `yes' if the list is in NFD (see @(tsee nfd-memberp))
     and `no' otherwise;
     and the same holds for NFKD
     (see @(tsee nfkd-quick-check-of-list) and @(tsee nfkd-memberp)).
     So the answer is never `maybe'.")
   (xdoc::p
    "This follows from the theorems of @(see quick-check-theorems):
     a list is in NFD exactly when it is in canonical order
     and every code point has the value `yes' for @('NFD_Quick_Check'),
     which is what the quick check tests.")
   (xdoc::p
    "These rules are disabled."))

  ;; The answer for NFD and for NFKD, without the loop.

  (defruledl nfd-quick-check-of-list-from-alt-def
    (equal (nfd-quick-check-of-list-from last-ccc result cps ver)
           (if (and (ordered-after-p last-ccc cps ver)
                    (nfd-quick-check-yes-listp cps ver))
               (quick-check-value-fix result)
             (quick-check-value-no)))
    :induct (nfd-quick-check-of-list-from last-ccc result cps ver)
    :enable (nfd-quick-check-of-list-from
             ordered-after-p
             nfd-quick-check-yes-p
             nfd-quick-check))

  (defruledl nfkd-quick-check-of-list-from-alt-def
    (equal (nfkd-quick-check-of-list-from last-ccc result cps ver)
           (if (and (ordered-after-p last-ccc cps ver)
                    (nfkd-quick-check-yes-listp cps ver))
               (quick-check-value-fix result)
             (quick-check-value-no)))
    :induct (nfkd-quick-check-of-list-from last-ccc result cps ver)
    :enable (nfkd-quick-check-of-list-from
             ordered-after-p
             nfkd-quick-check-yes-p
             nfkd-quick-check))

  (defruled nfd-quick-check-of-list-in-terms-of-nfd-memberp
    (equal (nfd-quick-check-of-list cps ver)
           (if (nfd-memberp cps ver)
               (quick-check-value-yes)
             (quick-check-value-no)))
    :enable (nfd-quick-check-of-list
             nfd-quick-check-of-list-from-alt-def
             ordered-after-p-of-0
             nfd-memberp-in-terms-of-quick-check))

  (defruled nfkd-quick-check-of-list-in-terms-of-nfkd-memberp
    (equal (nfkd-quick-check-of-list cps ver)
           (if (nfkd-memberp cps ver)
               (quick-check-value-yes)
             (quick-check-value-no)))
    :enable (nfkd-quick-check-of-list
             nfkd-quick-check-of-list-from-alt-def
             ordered-after-p-of-0
             nfkd-memberp-in-terms-of-quick-check)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The rest of this book is about the two composed forms.
;; The local definitions and theorems have a parameter COMPAT:
;; they are about NFKC if it is true, and about NFC otherwise.

;; The value of the quick check property of a code point.

(local
 (define composed-quick-check ((cp code-point-p)
                               (compat booleanp)
                               (ver versionp))
   :returns (value quick-check-value-p)
   (if compat
       (nfkc-quick-check cp ver)
     (nfc-quick-check cp ver))
   :hooks (:fix)))

;; The value is `yes'.

(local
 (define composed-yes-p ((cp code-point-p) (compat booleanp) (ver versionp))
   :returns (yes/no booleanp)
   (quick-check-value-case (composed-quick-check cp compat ver) :yes)
   :hooks (:fix)))

(local
 (std::deflist composed-yes-listp (x compat ver)
   :guard (and (code-point-listp x)
               (booleanp compat)
               (versionp ver))
   (composed-yes-p x compat ver)))

(local
 (fty::deffixequiv composed-yes-listp
   :args ((x code-point-listp))
   :hints (("Goal"
            :induct (composed-yes-listp x compat ver)
            :in-theory (enable composed-yes-listp)))))

;; The value is not `no'.

(local
 (define composed-not-no-p ((cp code-point-p) (compat booleanp) (ver versionp))
   :returns (yes/no booleanp)
   (not (quick-check-value-case (composed-quick-check cp compat ver) :no))
   :hooks (:fix)))

(local
 (std::deflist composed-not-no-listp (x compat ver)
   :guard (and (code-point-listp x)
               (booleanp compat)
               (versionp ver))
   (composed-not-no-p x compat ver)))

(local
 (fty::deffixequiv composed-not-no-listp
   :args ((x code-point-listp))
   :hints (("Goal"
            :induct (composed-not-no-listp x compat ver)
            :in-theory (enable composed-not-no-listp)))))

;; Non-starters.

(local
 (define non-starter-p ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (not (starter-p cp ver))
   :hooks (:fix)))

(local
 (std::deflist non-starter-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (non-starter-p x ver)))

(local
 (fty::deffixequiv non-starter-listp
   :args ((x code-point-listp) (ver versionp))
   :hints (("Goal"
            :induct (non-starter-listp x ver)
            :in-theory (enable non-starter-listp)))))

;; Non-starters that do not compose with a code point before them.
;; We call them plain marks.

(local
 (define plain-mark-p ((cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (and (not (starter-p cp ver))
        (not (composes-with-previous-p cp ver)))
   :hooks (:fix)))

(local
 (std::deflist plain-mark-listp (x ver)
   :guard (and (code-point-listp x)
               (versionp ver))
   (plain-mark-p x ver)))

;; Compose a starter with the code points of a list, one after the other.
;; The result is NIL if one of them does not compose.

(local
 (define compose-all ((starter code-point-p)
                      (cps code-point-listp)
                      (ver versionp))
   :returns (composite? code-point-option-p)
   (b* (((when (endp cps)) (code-point-fix starter))
        (composite (composition starter (car cps) ver)))
     (and composite
          (compose-all composite (cdr cps) ver)))
   :measure (len cps)
   :hooks (:fix)))

;; A list of starters followed by non-starters in canonical order.

(local
 (define starters-then-non-starters-p ((cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (cond ((endp cps) t)
         ((starter-p (car cps) ver)
          (starters-then-non-starters-p (cdr cps) ver))
         (t (and (non-starter-listp cps ver)
                 (canonically-ordered-p cps ver))))
   :measure (len cps)
   :hooks nil

   ///

   (fty::deffixequiv starters-then-non-starters-p
     :args ((ver versionp))
     :hints (("Goal"
              :induct (starters-then-non-starters-p cps ver)
              :in-theory (enable starters-then-non-starters-p))))

   (defrule starters-then-non-starters-p-when-non-starter-listp
     (implies (and (non-starter-listp cps ver)
                   (canonically-ordered-p cps ver))
              (starters-then-non-starters-p cps ver))
     :expand (starters-then-non-starters-p cps ver)
     :enable non-starter-p)))

;; The composed form of a list.

(local
 (define composed-form ((cps code-point-listp)
                        (compat booleanp)
                        (ver versionp))
   :returns (new-cps code-point-listp)
   (canonical-compose (canonical-order (decompose cps compat ver) ver) ver)
   :hooks (:fix)

   ///

   (defruled nfc-is-composed-form
     (equal (nfc cps ver)
            (composed-form cps nil ver))
     :enable (nfc
              nfd))

   (defruled nfkc-is-composed-form
     (equal (nfkc cps ver)
            (composed-form cps t ver))
     :enable (nfkc
              nfkd))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; What we check for a code point whose value is `yes':
;; it does not compose with a code point before it;
;; if its decomposition mapping has more than one code point,
;; the first one has the value `yes';
;; if it is a non-starter, it is its own decomposition;
;; if it is a starter, its decomposition is a starter
;; that does not compose with a code point before it,
;; followed by starters, followed by non-starters in canonical order,
;; and composing the first one with the other ones, one after the other,
;; gives the code point back.

(local
 (define yes-ok ((cp code-point-p) (compat booleanp) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((cp (code-point-fix cp))
        ((unless (composed-yes-p cp compat ver)) t)
        ((mv & mapping) (decomposition-mapping cp ver))
        (d (decomposition cp compat ver)))
     (and (not (composes-with-previous-p cp ver))
          (or (not (consp mapping))
              (not (consp (cdr mapping)))
              (composed-yes-p (car mapping) compat ver))
          (if (starter-p cp ver)
              (and (starter-p (car d) ver)
                   (not (composes-with-previous-p (car d) ver))
                   (starters-then-non-starters-p (cdr d) ver)
                   (equal (compose-all (car d) (cdr d) ver) cp))
            (equal d (list cp)))))
   :hooks nil))

(local
 (std::deflist yes-ok-listp (x compat ver)
   :guard (and (code-point-listp x)
               (booleanp compat)
               (versionp ver))
   (yes-ok x compat ver)))

(local (comp t))

(defrulel yes-ok-listp-of-all-code-points
  (and (yes-ok-listp (all-code-points) nil (version-fix ver))
       (yes-ok-listp (all-code-points) t (version-fix ver)))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable yes-ok-listp-of-cons)

(defruledl yes-ok-of-any-code-point
  (yes-ok cp compat ver)
  :cases (compat)
  :use ((:instance yes-ok-when-member-equal-of-yes-ok-listp
                   (acl2::a (code-point-fix cp))
                   (x (all-code-points))
                   (compat t)
                   (ver (version-fix ver)))
        (:instance yes-ok-when-member-equal-of-yes-ok-listp
                   (acl2::a (code-point-fix cp))
                   (x (all-code-points))
                   (compat nil)
                   (ver (version-fix ver))))
  :enable (yes-ok
           composed-yes-p
           composed-quick-check))

;; What we check for every code point, about the value `no':
;; a code point that is its own decomposition does not have the value `no';
;; and if a code point has a canonical decomposition mapping
;; of two code points, is not excluded from composition,
;; the first code point of the mapping does not have the value `no',
;; and the second one is its own decomposition,
;; then the code point does not have the value `no'.

(local
 (define not-no-ok ((cp code-point-p) (compat booleanp) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((cp (code-point-fix cp))
        ((mv canonical mapping) (decomposition-mapping cp ver)))
     (and (or (not (undecomposable-p cp compat ver))
              (composed-not-no-p cp compat ver))
          (or (not canonical)
              (not (equal (len mapping) 2))
              (full-composition-exclusion-p cp ver)
              (not (composed-not-no-p (first mapping) compat ver))
              (not (undecomposable-p (second mapping) compat ver))
              (composed-not-no-p cp compat ver))))
   :hooks nil))

(local
 (std::deflist not-no-ok-listp (x compat ver)
   :guard (and (code-point-listp x)
               (booleanp compat)
               (versionp ver))
   (not-no-ok x compat ver)))

(local (comp t))

(defrulel not-no-ok-listp-of-all-code-points
  (and (not-no-ok-listp (all-code-points) nil (version-fix ver))
       (not-no-ok-listp (all-code-points) t (version-fix ver)))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable not-no-ok-listp-of-cons)

(defruledl not-no-ok-of-any-code-point
  (not-no-ok cp compat ver)
  :cases (compat)
  :use ((:instance not-no-ok-when-member-equal-of-not-no-ok-listp
                   (acl2::a (code-point-fix cp))
                   (x (all-code-points))
                   (compat t)
                   (ver (version-fix ver)))
        (:instance not-no-ok-when-member-equal-of-not-no-ok-listp
                   (acl2::a (code-point-fix cp))
                   (x (all-code-points))
                   (compat nil)
                   (ver (version-fix ver))))
  :enable (not-no-ok
           composed-not-no-p
           composed-quick-check))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; What the checks say, as rules.

(defruledl decomposition-when-composed-yes-p-and-starter-p
  (implies (and (composed-yes-p cp compat ver)
                (starter-p cp ver))
           (b* ((d (decomposition cp compat ver)))
             (and (starter-p (car d) ver)
                  (not (composes-with-previous-p (car d) ver))
                  (starters-then-non-starters-p (cdr d) ver)
                  (equal (compose-all (car d) (cdr d) ver)
                         (code-point-fix cp)))))
  :use yes-ok-of-any-code-point
  :enable yes-ok)

(defruledl undecomposable-p-and-plain-mark-p-when-composed-yes-p
  (implies (and (composed-yes-p cp compat ver)
                (non-starter-p cp ver))
           (and (undecomposable-p cp compat ver)
                (plain-mark-p cp ver)))
  :use yes-ok-of-any-code-point
  :enable (yes-ok
           non-starter-p
           plain-mark-p
           undecomposable-p))

(defrulel undecomposable-listp-and-plain-mark-listp-when-composed-yes-listp
  (implies (and (composed-yes-listp x compat ver)
                (non-starter-listp x ver))
           (and (undecomposable-listp x compat ver)
                (plain-mark-listp x ver)))
  :induct (non-starter-listp x ver)
  :enable (non-starter-listp
           undecomposable-p-and-plain-mark-p-when-composed-yes-p))

(defrulel composed-not-no-p-when-undecomposable-p
  (implies (undecomposable-p cp compat ver)
           (composed-not-no-p cp compat ver))
  :use not-no-ok-of-any-code-point
  :enable not-no-ok)

(defrulel composed-not-no-p-of-composition
  (implies (and (composition first second ver)
                (composed-not-no-p first compat ver)
                (undecomposable-p second compat ver))
           (composed-not-no-p (composition first second ver) compat ver))
  :use ((:instance not-no-ok-of-any-code-point
                   (cp (composition first second ver)))
        decomposition-mapping-of-composition)
  :enable (not-no-ok
           len)
  :disable decomposition-mapping-of-composition)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; No code point of the canonical composition of a list
;; of code points that are their own decompositions has the value `no'.

(defrulel composed-not-no-listp-of-canonical-compose-from-starter
  (implies (and (code-point-listp pending)
                (composed-not-no-p starter compat ver)
                (composed-not-no-listp pending compat ver)
                (undecomposable-listp cps compat ver))
           (composed-not-no-listp
            (canonical-compose-from-starter starter pending last-ccc cps ver)
            compat
            ver))
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable canonical-compose-from-starter)

(defrulel composed-not-no-listp-of-canonical-compose
  (implies (undecomposable-listp cps compat ver)
           (composed-not-no-listp (canonical-compose cps ver) compat ver))
  :induct (canonical-compose cps ver)
  :enable canonical-compose)

(defrulel composed-not-no-listp-of-composed-form
  (composed-not-no-listp (composed-form cps compat ver) compat ver)
  :enable composed-form)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection quick-check-values-of-composed-forms
  :short "What the values of the quick check properties
          of the two composed normalization forms say about a code point."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two composed forms are Normalization Forms C and KC
     (NFC and NFKC: see @(see normalization)).
     Their quick check properties are
     @('NFC_Quick_Check') and @('NFKC_Quick_Check')
     (see @(see quick-check)).
     [UAX #15, Section 9, Table 9] describes the three values.
     We prove these parts of the descriptions,
     for every supported version of Unicode:")
   (xdoc::ul
    (xdoc::li
     "The value `no': the code point cannot occur in the form.
      No code point of the NFC form of a list
      has the value `no' for @('NFC_Quick_Check'),
      and the same holds for NFKC.
      (The theorems of @(see quick-check-no) say which code points
      have the value `no'.)")
    (xdoc::li
     "The value `yes': the code point
      never composes with a previous character.
      A code point whose value is `yes'
      does not compose with any code point before it
      (see @(tsee composes-with-previous-p)).")
    (xdoc::li
     "The value `yes': if the decomposition mapping of the code point
      has more than one code point,
      the first one of these has the value `yes' too.
      Here the decomposition mapping
      is the property @('Decomposition_Mapping'), not expanded
      (see @(tsee decomposition-mapping))."))
   (xdoc::p
    "Table 9 also says that a code point whose value is `yes' is a starter.
     That does not hold of the values in the Unicode Character Database:
     most combining marks do not compose with anything,
     and their value is `yes'.
     An example is U+0316 COMBINING GRAVE ACCENT BELOW,
     whose canonical combining class is 220
     (the tests of this library check this example).
     The quick check does not need the code point to be a starter:
     it tests separately that the code points are in canonical order.")
   (xdoc::p
    "The theorems about the value `yes' are proved by checking them
     on every code point, for each version.
     The theorems about the value `no' also use the fact
     that the code points of a canonical composition
     either were there before or are made by composing two code points.
     The two theorems about the value `no' are disabled rules:
     their hypothesis has a variable, the list,
     that their conclusion does not have."))

  ;; The value `no'.

  (defruled nfc-quick-check-is-not-no-when-member-equal-of-nfc
    (implies (member-equal cp (nfc cps ver))
             (not (quick-check-value-case (nfc-quick-check cp ver) :no)))
    :use ((:instance
           composed-not-no-p-when-member-equal-of-composed-not-no-listp
           (acl2::a cp)
           (x (composed-form cps nil ver))
           (compat nil))
          (:instance composed-not-no-listp-of-composed-form
                     (compat nil)))
    :enable (nfc-is-composed-form
             composed-not-no-p
             composed-quick-check)
    :disable (composed-not-no-p-when-member-equal-of-composed-not-no-listp
              composed-not-no-listp-of-composed-form))

  (defruled nfkc-quick-check-is-not-no-when-member-equal-of-nfkc
    (implies (member-equal cp (nfkc cps ver))
             (not (quick-check-value-case (nfkc-quick-check cp ver) :no)))
    :use ((:instance
           composed-not-no-p-when-member-equal-of-composed-not-no-listp
           (acl2::a cp)
           (x (composed-form cps t ver))
           (compat t))
          (:instance composed-not-no-listp-of-composed-form
                     (compat t)))
    :enable (nfkc-is-composed-form
             composed-not-no-p
             composed-quick-check)
    :disable (composed-not-no-p-when-member-equal-of-composed-not-no-listp
              composed-not-no-listp-of-composed-form))

  ;; The value `yes'.

  (defrule not-composes-with-previous-p-when-nfc-quick-check-is-yes
    (implies (quick-check-value-case (nfc-quick-check cp ver) :yes)
             (not (composes-with-previous-p cp ver)))
    :use (:instance yes-ok-of-any-code-point (compat nil))
    :enable (yes-ok
             composed-yes-p
             composed-quick-check))

  (defrule not-composes-with-previous-p-when-nfkc-quick-check-is-yes
    (implies (quick-check-value-case (nfkc-quick-check cp ver) :yes)
             (not (composes-with-previous-p cp ver)))
    :use (:instance yes-ok-of-any-code-point (compat t))
    :enable (yes-ok
             composed-yes-p
             composed-quick-check))

  (defrule nfc-quick-check-is-yes-of-first-of-decomposition-mapping
    (b* (((mv & mapping) (decomposition-mapping cp ver)))
      (implies (and (quick-check-value-case (nfc-quick-check cp ver) :yes)
                    (consp (cdr mapping)))
               (quick-check-value-case (nfc-quick-check (car mapping) ver)
                                       :yes)))
    :use (:instance yes-ok-of-any-code-point (compat nil))
    :enable (yes-ok
             composed-yes-p
             composed-quick-check))

  (defrule nfkc-quick-check-is-yes-of-first-of-decomposition-mapping
    (b* (((mv & mapping) (decomposition-mapping cp ver)))
      (implies (and (quick-check-value-case (nfkc-quick-check cp ver) :yes)
                    (consp (cdr mapping)))
               (quick-check-value-case (nfkc-quick-check (car mapping) ver)
                                       :yes)))
    :use (:instance yes-ok-of-any-code-point (compat t))
    :enable (yes-ok
             composed-yes-p
             composed-quick-check)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The rest of this book proves that a list in canonical order
;; whose code points all have the value `yes' is its own composed form.

;; Canonical composition, from a starter on, of plain marks:
;; they all stay.

(defrulel canonical-compose-from-starter-when-plain-mark-listp
  (implies (plain-mark-listp cps ver)
           (equal (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)
                  (cons (code-point-fix starter)
                        (append (rev (code-point-list-fix pending))
                                (code-point-list-fix cps)))))
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable (canonical-compose-from-starter
           plain-mark-p
           starter-p
           composition-when-not-composes-with-previous-p))

;; Canonical composition of non-starters: they all stay.

(defrulel canonical-compose-when-non-starter-listp
  (implies (non-starter-listp cps ver)
           (equal (canonical-compose cps ver)
                  (code-point-list-fix cps)))
  :induct (canonical-compose cps ver)
  :enable (canonical-compose
           non-starter-p
           starter-p))

;; A code point either does not compose with a code point before it,
;; or its class is not below a bound.

(local
 (define plain-or-above-p ((cp code-point-p) (bound natp) (ver versionp))
   :returns (yes/no booleanp)
   (or (<= (lnfix bound) (canonical-combining-class cp ver))
       (not (composes-with-previous-p cp ver)))
   :hooks (:fix)))

(local
 (std::deflist plain-or-above-listp (x bound ver)
   :guard (and (code-point-listp x)
               (natp bound)
               (versionp ver))
   (plain-or-above-p x bound ver)))

(local
 (fty::deffixequiv plain-or-above-listp
   :args ((x code-point-listp))
   :hints (("Goal"
            :induct (plain-or-above-listp x bound ver)
            :in-theory (enable plain-or-above-listp)))))

(defrulel plain-or-above-listp-when-plain-mark-listp
  (implies (plain-mark-listp x ver)
           (plain-or-above-listp x bound ver))
  :induct (plain-mark-listp x ver)
  :enable (plain-mark-listp
           plain-mark-p
           plain-or-above-p))

(defrulel plain-or-above-listp-when-non-starters-in-canonical-order
  (implies (and (non-starter-listp x ver)
                (canonically-ordered-p x ver)
                (natp bound)
                (or (not (consp x))
                    (<= bound (canonical-combining-class (car x) ver))))
           (plain-or-above-listp x bound ver))
  :induct (non-starter-listp x ver)
  :enable (non-starter-listp
           plain-or-above-listp
           canonically-ordered-p
           non-starter-p
           starter-p
           plain-or-above-p
           nfix))

(defrulel plain-or-above-listp-of-canonical-order-insert
  (implies (and (plain-or-above-p cp bound ver)
                (plain-or-above-listp cps bound ver))
           (plain-or-above-listp (canonical-order-insert cp cps ver)
                                 bound
                                 ver))
  :induct (canonical-order-insert cp cps ver)
  :enable canonical-order-insert)

(defrulel plain-or-above-listp-of-canonical-order
  (implies (plain-or-above-listp cps bound ver)
           (plain-or-above-listp (canonical-order cps ver) bound ver))
  :induct (canonical-order cps ver)
  :enable canonical-order)

;; When a code point that composes with the starter
;; is put in its place in a list,
;; and the code points that it moves past
;; do not compose with a code point before them,
;; it composes with the starter:
;; the result is the same as if it were not in the list
;; and the starter were the composite.
;; The induction follows the code point as it moves into the list;
;; the code points that it moves past
;; are added to the ones that have not composed.

(local
 (define insert-induct ((cp code-point-p)
                        (cps code-point-listp)
                        (pending code-point-listp)
                        (last-ccc natp)
                        (ver versionp))
   (b* (((when (endp cps)) nil)
        (next (code-point-fix (car cps)))
        (next-ccc (canonical-combining-class next ver)))
     (if (and (not (equal next-ccc 0))
              (< next-ccc (canonical-combining-class cp ver)))
         (insert-induct cp (cdr cps) (cons next pending) next-ccc ver)
       nil))
   :measure (len cps)
   :hooks nil
   :ignore-ok t
   :irrelevant-formals-ok t))

(defrulel canonical-compose-from-starter-of-insert-when-composition
  (implies (and (code-point-listp pending)
                (natp last-ccc)
                (composition starter cp ver)
                (or (not (consp pending))
                    (< last-ccc (canonical-combining-class cp ver)))
                (plain-or-above-listp cps
                                      (canonical-combining-class cp ver)
                                      ver))
           (equal (canonical-compose-from-starter
                   starter
                   pending
                   last-ccc
                   (canonical-order-insert cp cps ver)
                   ver)
                  (canonical-compose-from-starter (composition starter cp ver)
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)))
  :induct (insert-induct cp cps pending last-ccc ver)
  :enable (insert-induct
           plain-or-above-p
           composition-when-not-composes-with-previous-p
           nfix)
  :expand ((canonical-order-insert cp cps ver)
           (:free (pending a x)
            (canonical-compose-from-starter starter
                                            pending
                                            last-ccc
                                            (cons a x)
                                            ver))
           (:free (pending)
            (canonical-compose-from-starter (composition starter cp ver)
                                            pending
                                            last-ccc
                                            cps
                                            ver))))

;; Starters, then non-starters in canonical order,
;; that all compose with a starter one after the other,
;; followed by plain marks in canonical order:
;; after canonical ordering, the first ones still all compose,
;; and the plain marks stay.

(defrulel canonical-compose-from-starter-of-order-when-all-compose
  (implies (and (starters-then-non-starters-p rest ver)
                (compose-all starter rest ver)
                (plain-mark-listp m ver)
                (canonically-ordered-p m ver))
           (equal (canonical-compose-from-starter
                   starter
                   nil
                   0
                   (canonical-order (append rest m) ver)
                   ver)
                  (cons (compose-all starter rest ver)
                        (code-point-list-fix m))))
  :induct (compose-all starter rest ver)
  :enable (compose-all
           starters-then-non-starters-p
           canonical-order
           canonically-ordered-p
           non-starter-p
           starter-p)
  :expand ((:free (starter a x)
            (canonical-compose-from-starter starter nil 0 (cons a x) ver))))

(defruledl canonical-compose-of-order-when-all-compose
  (implies (and (starter-p s0 ver)
                (starters-then-non-starters-p rest ver)
                (compose-all s0 rest ver)
                (plain-mark-listp m ver)
                (canonically-ordered-p m ver))
           (equal (canonical-compose
                   (canonical-order (cons s0 (append rest m)) ver)
                   ver)
                  (cons (compose-all s0 rest ver)
                        (code-point-list-fix m))))
  :enable starter-p
  :expand ((canonical-order (cons s0 (append rest m)) ver)
           (:free (x) (canonical-compose (cons s0 x) ver))))

;; The composed form of a starter whose value is `yes'
;; followed by non-starters in canonical order whose values are `yes'.

(defrulel composed-form-of-cons-when-yes-and-non-starters
  (implies (and (composed-yes-p c compat ver)
                (starter-p c ver)
                (composed-yes-listp m compat ver)
                (non-starter-listp m ver)
                (canonically-ordered-p m ver))
           (equal (composed-form (cons c m) compat ver)
                  (cons (code-point-fix c)
                        (code-point-list-fix m))))
  :enable (composed-form
           decompose
           decomposition-when-composed-yes-p-and-starter-p)
  :use (:instance canonical-compose-of-order-when-all-compose
                  (s0 (car (decomposition c compat ver)))
                  (rest (cdr (decomposition c compat ver))))
  :expand ((:free (y) (append (decomposition c compat ver) y))))

;; The composed form of non-starters in canonical order
;; whose values are `yes'.

(defrulel composed-form-when-yes-and-non-starters
  (implies (and (composed-yes-listp m compat ver)
                (non-starter-listp m ver)
                (canonically-ordered-p m ver))
           (equal (composed-form m compat ver)
                  (code-point-list-fix m)))
  :enable composed-form)

;; The composed form of a list, followed by a starter whose value is `yes',
;; followed by another list,
;; is the composed form of the first list
;; followed by the composed form of the rest.

(defruledl canonical-compose-of-order-of-append-of-cons-when-starter-p
  (implies (and (starter-p s0 ver)
                (not (composes-with-previous-p s0 ver)))
           (equal (canonical-compose
                   (canonical-order (append x (cons s0 y)) ver)
                   ver)
                  (append (canonical-compose (canonical-order x ver) ver)
                          (canonical-compose
                           (canonical-order (cons s0 y) ver)
                           ver))))
  :enable (canonical-order-of-append-of-cons-when-starter-p
           canonical-compose-of-append-when-not-composes-with-previous-p
           starter-p)
  :expand (canonical-order (cons s0 y) ver))

(defruledl composed-form-of-append-of-cons-when-yes
  (implies (and (composed-yes-p c compat ver)
                (starter-p c ver))
           (equal (composed-form (append a (cons c b)) compat ver)
                  (append (composed-form a compat ver)
                          (composed-form (cons c b) compat ver))))
  :enable (composed-form
           decompose
           decomposition-when-composed-yes-p-and-starter-p)
  :use (:instance canonical-compose-of-order-of-append-of-cons-when-starter-p
                  (x (decompose a compat ver))
                  (s0 (car (decomposition c compat ver)))
                  (y (append (cdr (decomposition c compat ver))
                             (decompose b compat ver))))
  :expand ((:free (y) (append (decomposition c compat ver) y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The non-starters at the start of a list, and the rest of the list.

(local
 (define leading-non-starters ((cps code-point-listp) (ver versionp))
   :returns (non-starters code-point-listp)
   (cond ((endp cps) nil)
         ((starter-p (car cps) ver) nil)
         (t (cons (code-point-fix (car cps))
                  (leading-non-starters (cdr cps) ver))))
   :measure (len cps)
   :hooks nil

   ///

   (defrule non-starter-listp-of-leading-non-starters
     (non-starter-listp (leading-non-starters cps ver) ver)
     :induct t
     :enable non-starter-p)

   (defrule composed-yes-listp-of-leading-non-starters
     (implies (composed-yes-listp cps compat ver)
              (composed-yes-listp (leading-non-starters cps ver) compat ver))
     :induct t)

   (defrule canonically-ordered-p-of-leading-non-starters
     (implies (canonically-ordered-p cps ver)
              (canonically-ordered-p (leading-non-starters cps ver) ver))
     :induct t
     :enable (canonically-ordered-p
              starter-p))))

(local
 (define after-non-starters ((cps code-point-listp) (ver versionp))
   :returns (rest code-point-listp)
   (cond ((endp cps) nil)
         ((starter-p (car cps) ver) (code-point-list-fix cps))
         (t (after-non-starters (cdr cps) ver)))
   :measure (len cps)
   :hooks nil

   ///

   (defrule len-of-after-non-starters
     (<= (len (after-non-starters cps ver))
         (len cps))
     :rule-classes :linear
     :induct t
     :enable len)

   (defrule starter-p-of-car-of-after-non-starters
     (implies (consp (after-non-starters cps ver))
              (starter-p (car (after-non-starters cps ver)) ver))
     :induct t)

   (defrule composed-yes-listp-of-after-non-starters
     (implies (composed-yes-listp cps compat ver)
              (composed-yes-listp (after-non-starters cps ver) compat ver))
     :induct t)

   (defrule canonically-ordered-p-of-after-non-starters
     (implies (canonically-ordered-p cps ver)
              (canonically-ordered-p (after-non-starters cps ver) ver))
     :induct t
     :enable canonically-ordered-p)

   (defrule append-of-leading-non-starters-and-after-non-starters
     (equal (append (leading-non-starters cps ver)
                    (after-non-starters cps ver))
            (code-point-list-fix cps))
     :induct t
     :enable leading-non-starters)))

;; The composed form of a list in canonical order
;; whose code points all have the value `yes' is the list.
;; First for a list that starts with a starter:
;; by induction, from each starter to the next one.

(local
 (define segment-induct ((cps code-point-listp) (ver versionp))
   (if (endp cps)
       nil
     (segment-induct (after-non-starters (cdr cps) ver) ver))
   :measure (len cps)
   :hints (("Goal" :in-theory (enable len)))
   :hooks nil))

(defruledl composed-form-of-segment-and-rest
  (implies (and (composed-yes-p c compat ver)
                (starter-p c ver)
                (composed-yes-listp m compat ver)
                (non-starter-listp m ver)
                (canonically-ordered-p m ver)
                (consp rest)
                (composed-yes-p (car rest) compat ver)
                (starter-p (car rest) ver)
                (equal (composed-form rest compat ver)
                       (code-point-list-fix rest)))
           (equal (composed-form (cons c (append m rest)) compat ver)
                  (cons (code-point-fix c)
                        (append (code-point-list-fix m)
                                (code-point-list-fix rest)))))
  :use (:instance composed-form-of-append-of-cons-when-yes
                  (a (cons c m))
                  (c (car rest))
                  (b (cdr rest))))

(defruledl composed-form-when-yes-and-starter-first-step
  (implies (and (composed-yes-listp cps compat ver)
                (canonically-ordered-p cps ver)
                (consp cps)
                (starter-p (car cps) ver)
                (or (not (consp (after-non-starters (cdr cps) ver)))
                    (equal (composed-form (after-non-starters (cdr cps) ver)
                                          compat
                                          ver)
                           (after-non-starters (cdr cps) ver))))
           (equal (composed-form cps compat ver)
                  (code-point-list-fix cps)))
  :enable canonically-ordered-p
  :use ((:instance composed-form-of-segment-and-rest
                   (c (car cps))
                   (m (leading-non-starters (cdr cps) ver))
                   (rest (after-non-starters (cdr cps) ver)))
        (:instance composed-form-of-cons-when-yes-and-non-starters
                   (c (car cps))
                   (m (leading-non-starters (cdr cps) ver)))
        (:instance append-of-leading-non-starters-and-after-non-starters
                   (cps (cdr cps))))
  :disable (composed-form-of-cons-when-yes-and-non-starters
            append-of-leading-non-starters-and-after-non-starters))

(defruledl composed-form-when-yes-and-starter-first
  (implies (and (composed-yes-listp cps compat ver)
                (canonically-ordered-p cps ver)
                (consp cps)
                (starter-p (car cps) ver))
           (equal (composed-form cps compat ver)
                  (code-point-list-fix cps)))
  :induct (segment-induct cps ver)
  :enable (segment-induct
           composed-form-when-yes-and-starter-first-step
           canonically-ordered-p-of-cdr))

;; Then for any list:
;; the non-starters at its start, and the rest.

(defrulel non-starter-listp-when-not-consp-of-after-non-starters
  (implies (not (consp (after-non-starters cps ver)))
           (non-starter-listp cps ver))
  :induct (after-non-starters cps ver)
  :enable (after-non-starters
           non-starter-p))

(defrulel composed-form-when-yes
  (implies (and (composed-yes-listp cps compat ver)
                (canonically-ordered-p cps ver))
           (equal (composed-form cps compat ver)
                  (code-point-list-fix cps)))
  :cases ((consp (after-non-starters cps ver)))
  :use ((:instance composed-form-of-append-of-cons-when-yes
                   (a (leading-non-starters cps ver))
                   (c (car (after-non-starters cps ver)))
                   (b (cdr (after-non-starters cps ver))))
        (:instance composed-form-when-yes-and-starter-first
                   (cps (after-non-starters cps ver)))
        append-of-leading-non-starters-and-after-non-starters)
  :disable append-of-leading-non-starters-and-after-non-starters)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection quick-check-algorithm-for-composed-forms
  :short "The answers `yes' and `no' of the quick check of a list
          are right for the two composed normalization forms,
          NFC and NFKC."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here NFC and NFKC are Normalization Forms C and KC
     (see @(see normalization)).
     For every supported version of Unicode:
     if the answer of the quick check for NFC
     (see @(tsee nfc-quick-check-of-list)) is `yes',
     the list is in NFC (see @(tsee nfc-memberp));
     if the answer is `no', the list is not in NFC.
     The same holds for NFKC
     (see @(tsee nfkc-quick-check-of-list) and @(tsee nfkc-memberp)).")
   (xdoc::p
    "The answer is `no' if the list is not in canonical order
     or if one of its code points has the value `no'.
     The list is then not in the form:
     a list in NFC or in NFKC is in canonical order
     (see @(see canonical-composition-and-canonical-order)),
     and none of its code points has the value `no'
     (see @(see quick-check-values-of-composed-forms)).")
   (xdoc::p
    "The answer is `yes' if the list is in canonical order
     and all its code points have the value `yes'.
     The proof that the list is then in the form goes as follows.
     The list is made of segments:
     a starter and the non-starters that follow it.
     The decomposition of a starter whose value is `yes'
     starts with a starter that does not compose
     with a code point before it,
     so the form of the list is made of the forms of its segments.
     In a segment, the starter is decomposed,
     and canonical ordering mixes the non-starters of its decomposition
     with the non-starters of the segment.
     These do not compose with a code point before them,
     and each one is put before the non-starters of the decomposition
     whose classes are greater than its own, and after the other ones.
     So no non-starter of the decomposition is blocked,
     they compose again with the starter in the same order,
     and the non-starters of the segment stay as they were.")
   (xdoc::p
    "The facts about the tables that the proof uses
     are checked on every code point, for each version.
     For a code point whose value is `yes':
     if it is a non-starter, it is its own decomposition
     and it does not compose with a code point before it;
     if it is a starter, its decomposition is made of
     a starter that does not compose with a code point before it,
     then starters, then non-starters in canonical order,
     and composing the first one with the other ones, one after the other,
     gives the code point back.
     Only one such decomposition has both starters and non-starters
     after the first code point:
     the one of U+0DDD SINHALA VOWEL SIGN KOMBUVA HAA DIGA AELA-PILLA."))

  ;; The answer for NFC and for NFKC, without the loop.

  (defruledl nfc-quick-check-of-list-from-alt-def
    (equal (nfc-quick-check-of-list-from last-ccc result cps ver)
           (cond ((not (and (ordered-after-p last-ccc cps ver)
                            (composed-not-no-listp cps nil ver)))
                  (quick-check-value-no))
                 ((composed-yes-listp cps nil ver)
                  (quick-check-value-fix result))
                 (t (quick-check-value-maybe))))
    :induct (nfc-quick-check-of-list-from last-ccc result cps ver)
    :enable (nfc-quick-check-of-list-from
             ordered-after-p
             composed-yes-p
             composed-not-no-p
             composed-quick-check))

  (defruledl nfkc-quick-check-of-list-from-alt-def
    (equal (nfkc-quick-check-of-list-from last-ccc result cps ver)
           (cond ((not (and (ordered-after-p last-ccc cps ver)
                            (composed-not-no-listp cps t ver)))
                  (quick-check-value-no))
                 ((composed-yes-listp cps t ver)
                  (quick-check-value-fix result))
                 (t (quick-check-value-maybe))))
    :induct (nfkc-quick-check-of-list-from last-ccc result cps ver)
    :enable (nfkc-quick-check-of-list-from
             ordered-after-p
             composed-yes-p
             composed-not-no-p
             composed-quick-check))

  (defruledl nfc-quick-check-of-list-alt-def
    (equal (nfc-quick-check-of-list cps ver)
           (cond ((not (and (canonically-ordered-p cps ver)
                            (composed-not-no-listp cps nil ver)))
                  (quick-check-value-no))
                 ((composed-yes-listp cps nil ver) (quick-check-value-yes))
                 (t (quick-check-value-maybe))))
    :enable (nfc-quick-check-of-list
             nfc-quick-check-of-list-from-alt-def
             ordered-after-p-of-0))

  (defruledl nfkc-quick-check-of-list-alt-def
    (equal (nfkc-quick-check-of-list cps ver)
           (cond ((not (and (canonically-ordered-p cps ver)
                            (composed-not-no-listp cps t ver)))
                  (quick-check-value-no))
                 ((composed-yes-listp cps t ver) (quick-check-value-yes))
                 (t (quick-check-value-maybe))))
    :enable (nfkc-quick-check-of-list
             nfkc-quick-check-of-list-from-alt-def
             ordered-after-p-of-0))

  ;; The theorems.

  (defrule nfc-memberp-when-nfc-quick-check-of-list-is-yes
    (implies (quick-check-value-case (nfc-quick-check-of-list cps ver) :yes)
             (nfc-memberp cps ver))
    :enable (nfc-quick-check-of-list-alt-def
             nfc-memberp
             nfc-is-composed-form))

  (defrule not-nfc-memberp-when-nfc-quick-check-of-list-is-no
    (implies (quick-check-value-case (nfc-quick-check-of-list cps ver) :no)
             (not (nfc-memberp cps ver)))
    :enable (nfc-quick-check-of-list-alt-def
             nfc-memberp
             nfc-is-composed-form)
    :use ((:instance composed-not-no-listp-of-composed-form (compat nil))
          canonically-ordered-p-of-nfc)
    :disable (composed-not-no-listp-of-composed-form
              canonically-ordered-p-of-nfc
              canonically-ordered-p-when-nfc-memberp))

  (defrule nfkc-memberp-when-nfkc-quick-check-of-list-is-yes
    (implies (quick-check-value-case (nfkc-quick-check-of-list cps ver) :yes)
             (nfkc-memberp cps ver))
    :enable (nfkc-quick-check-of-list-alt-def
             nfkc-memberp
             nfkc-is-composed-form))

  (defrule not-nfkc-memberp-when-nfkc-quick-check-of-list-is-no
    (implies (quick-check-value-case (nfkc-quick-check-of-list cps ver) :no)
             (not (nfkc-memberp cps ver)))
    :enable (nfkc-quick-check-of-list-alt-def
             nfkc-memberp
             nfkc-is-composed-form)
    :use ((:instance composed-not-no-listp-of-composed-form (compat t))
          canonically-ordered-p-of-nfkc)
    :disable (composed-not-no-listp-of-composed-form
              canonically-ordered-p-of-nfkc
              canonically-ordered-p-when-nfkc-memberp
              canonically-ordered-p-when-nfc-memberp)))
