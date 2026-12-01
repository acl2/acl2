; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "normalization")

(local (include-book "normalization-inert"))
(local (include-book "quick-check-algorithm-theorems"))

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ normalization-substrings
  :parents (normalization)
  :short "Every part of a list of code points that is in a normalization form
          is in that form."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #15, Section 1.4] says that
     all the normalization forms are closed under substringing:
     a substring of a normalized string is normalized.
     Here a string is a list of code points,
     and a substring is a part of the list without gaps:
     what is left when some code points are removed
     from the start of the list and from its end.
     The four forms are Normalization Forms D, C, KD and KC
     (NFD, NFC, NFKD and NFKC: see @(see normalization)).")
   (xdoc::p
    "We prove, for each of the four forms
     and for every supported version of Unicode,
     that if two lists, one after the other, make up a list in the form,
     then each of the two is in the form.
     So the first @('n') code points of a list in the form
     are in the form (see @(tsee take)),
     and so is what follows them (see @(tsee nthcdr));
     a substring is one of these two operations after the other.
     See @(see normalization-substrings-theorems).")
   (xdoc::p
    "The other direction does not hold:
     [UAX #15, Section 1.4] says that
     none of the forms is closed under string concatenation.
     The tests of this library have an example,
     from Table 2 of that section:
     U+0061 LATIN SMALL LETTER A is in NFC,
     U+0302 COMBINING CIRCUMFLEX ACCENT is in NFC,
     and the two together are not.
     The two parts can be put together
     when the second one starts with a code point
     that is inert under normalization:
     see @(see normalization-inert-code-points).")
   (xdoc::p
    "For NFD and NFKD the proof is short.
     A list is in one of these forms exactly when
     each of its code points is its own decomposition
     and the list is in canonical order,
     and both hold of every part of such a list.")
   (xdoc::p
    "For NFC and NFKC the proof is longer.
     A list in one of these forms is in canonical order,
     and none of its code points has the value `no'
     for the quick check property of the form
     (see @(see quick-check-algorithm-theorems)).
     We check, on every code point, for each version,
     that a code point whose value is not `no' is
     either a non-starter that is its own decomposition,
     or a starter whose decomposition is a starter,
     followed by starters, followed by non-starters in canonical order,
     such that composing the first one with the other ones,
     one after the other, gives the code point back.
     Then there are two kinds of places where a list can be cut.")
   (xdoc::ul
    (xdoc::li
     "Before a starter.
      Canonical ordering does not move code points
      past the first code point of the decomposition of that starter.
      When canonical composition reaches that code point,
      either it starts again from it,
      and then the form of the list
      is the form of the first part followed by the form of the second part;
      or that code point composes with the last starter before it.
      The second case does not happen
      in a list that is its own form:
      the composite would stand for more code points
      than the code point of the list that is at the same place.
      We prove this by counting
      the lengths of the decompositions of the code points.
      In the first case, the two parts have the same lengths as their forms,
      for the same reason, so they are their forms.")
    (xdoc::li
     "Before a non-starter.
      The second part starts with non-starters,
      which stay as they are in its form,
      followed by nothing or by a part that starts with a starter,
      which is the case above.
      For the first part, we remove the non-starters after the cut
      one by one, from the last one.
      That last one is, in canonical order,
      after all the non-starters of its class and of lower classes,
      and it has not composed, since the list ends with it.
      So the code points before it compose in the same way without it;
      and the code points after it, which have greater classes,
      all compose, with it or without it."))
   (xdoc::p
    "This is what the theorems about the Stream-Safe Text Process
     and the forms NFC and NFKC need:
     see @(see stream-safe-and-normalization-forms)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The proof for the two decomposed forms is short, and is at the end.
;; Most of this book is the proof for the two composed forms.
;; Its local definitions and theorems have a parameter COMPAT:
;; they are about NFKC if it is true, and about NFC otherwise.

;; The fixing function of lists of code points on something that is not a pair.

(defrulel code-point-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (code-point-list-fix x)
                  nil))
  :enable code-point-list-fix)

;; Rules about canonical order that are disabled in the book where they are.

(local (in-theory (enable canonically-ordered-p-of-cdr
                          canonically-ordered-p-of-cons-when-starter-p
                          canonically-ordered-p-of-append-when-starter-p
                          canonically-ordered-p-of-parts-when-append)))

;; The value of the quick check property of a code point is not `no'.

(local
 (define composed-quick-check ((cp code-point-p)
                               (compat booleanp)
                               (ver versionp))
   :returns (value quick-check-value-p)
   (if compat
       (nfkc-quick-check cp ver)
     (nfc-quick-check cp ver))
   :hooks (:fix)))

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
              :in-theory (enable starters-then-non-starters-p))))))

;; The composed form of a list.
;; It is in canonical order, and none of its code points has the value `no'.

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
              nfkd))

   (defrule canonically-ordered-p-of-composed-form
     (canonically-ordered-p (composed-form cps compat ver) ver))

   (defrule composed-form-when-not-consp
     (implies (not (consp cps))
              (equal (composed-form cps compat ver)
                     nil))
     :enable (decompose
              canonical-order
              canonical-compose))))

(defrulel composed-not-no-p-when-member-equal-of-composed-form
  (implies (member-equal cp (composed-form cps compat ver))
           (composed-not-no-p cp compat ver))
  :cases (compat)
  :enable (composed-not-no-p
           composed-quick-check)
  :use ((:instance nfc-quick-check-is-not-no-when-member-equal-of-nfc)
        (:instance nfkc-quick-check-is-not-no-when-member-equal-of-nfkc)
        (:instance nfc-is-composed-form)
        (:instance nfkc-is-composed-form))
  :disable (nfc-quick-check-is-not-no-when-member-equal-of-nfc
            nfkc-quick-check-is-not-no-when-member-equal-of-nfkc))

(defrulel composed-not-no-listp-when-subsetp-equal-of-composed-form
  (implies (subsetp-equal x (composed-form cps compat ver))
           (composed-not-no-listp x compat ver))
  :induct (composed-not-no-listp x compat ver)
  :enable (composed-not-no-listp
           subsetp-equal))

(defrulel composed-not-no-listp-of-composed-form
  (composed-not-no-listp (composed-form cps compat ver) compat ver)
  :use (:instance composed-not-no-listp-when-subsetp-equal-of-composed-form
                  (x (composed-form cps compat ver)))
  :disable composed-not-no-listp-when-subsetp-equal-of-composed-form)

;; Canonical composition of non-starters: they all stay.

(defrulel canonical-compose-when-non-starter-listp
  (implies (non-starter-listp cps ver)
           (equal (canonical-compose cps ver)
                  (code-point-list-fix cps)))
  :induct (canonical-compose cps ver)
  :enable (canonical-compose
           non-starter-p
           starter-p))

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

   (defrule composed-not-no-listp-of-leading-non-starters
     (implies (composed-not-no-listp cps compat ver)
              (composed-not-no-listp (leading-non-starters cps ver)
                                     compat
                                     ver))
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

   (defrule starter-p-of-car-of-after-non-starters
     (implies (consp (after-non-starters cps ver))
              (starter-p (car (after-non-starters cps ver)) ver))
     :induct t)

   (defrule composed-not-no-listp-of-after-non-starters
     (implies (composed-not-no-listp cps compat ver)
              (composed-not-no-listp (after-non-starters cps ver) compat ver))
     :induct t)

   (defrule canonically-ordered-p-of-after-non-starters
     (implies (canonically-ordered-p cps ver)
              (canonically-ordered-p (after-non-starters cps ver) ver))
     :induct t
     :enable canonically-ordered-p)

   (defrule non-starter-listp-when-not-consp-of-after-non-starters
     (implies (not (consp (after-non-starters cps ver)))
              (non-starter-listp cps ver))
     :induct t
     :enable non-starter-p)

   (defrule append-of-leading-non-starters-and-after-non-starters
     (equal (append (leading-non-starters cps ver)
                    (after-non-starters cps ver))
            (code-point-list-fix cps))
     :induct t
     :enable leading-non-starters)))

;; Canonical composition, from a starter on,
;; when the list of the code points that have not composed is not a pair.

(defrulel canonical-compose-from-starter-when-not-consp-pending
  (implies (and (syntaxp (not (equal pending ''nil)))
                (not (consp pending)))
           (equal (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)
                  (canonical-compose-from-starter starter
                                                  nil
                                                  last-ccc
                                                  cps
                                                  ver)))
  :use
  (:instance
   canonical-compose-from-starter-code-point-list-equiv-congruence-on-pending
   (pending-equiv nil))
  :enable code-point-list-equiv)

;; The class of a code point that two code points compose to is 0.

(defrulel canonical-combining-class-of-composition
  (implies (composition first second ver)
           (equal (canonical-combining-class (composition first second ver)
                                             ver)
                  0))
  :use starter-p-of-composition
  :enable starter-p
  :disable starter-p-of-composition)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; What is checked for a code point whose value is not `no'.

(local
 (define shape-ok ((cp code-point-p) (compat booleanp) (ver versionp))
   :returns (yes/no booleanp)
   (b* ((cp (code-point-fix cp))
        (d (decomposition cp compat ver)))
     (or (not (composed-not-no-p cp compat ver))
         (if (starter-p cp ver)
             (and (starter-p (car d) ver)
                  (starters-then-non-starters-p (cdr d) ver)
                  (equal (compose-all (car d) (cdr d) ver) cp))
           (equal d (list cp)))))
   :hooks nil))

(local
 (std::deflist shape-ok-listp (x compat ver)
   :guard (and (code-point-listp x)
               (booleanp compat)
               (versionp ver))
   (shape-ok x compat ver)))

(local (comp t))

(defrulel shape-ok-listp-of-all-code-points
  (and (shape-ok-listp (all-code-points) nil (version-fix ver))
       (shape-ok-listp (all-code-points) t (version-fix ver)))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable shape-ok-listp-of-cons)

(defruledl shape-ok-of-any
  (shape-ok cp compat ver)
  :cases (compat)
  :use ((:instance shape-ok-when-member-equal-of-shape-ok-listp
                   (acl2::a (code-point-fix cp))
                   (x (all-code-points))
                   (compat t)
                   (ver (version-fix ver)))
        (:instance shape-ok-when-member-equal-of-shape-ok-listp
                   (acl2::a (code-point-fix cp))
                   (x (all-code-points))
                   (compat nil)
                   (ver (version-fix ver))))
  :enable (shape-ok
           composed-not-no-p
           composed-quick-check))

(defruledl decomposition-when-composed-not-no-p-and-starter-p
  (implies (and (composed-not-no-p cp compat ver)
                (starter-p cp ver))
           (b* ((d (decomposition cp compat ver)))
             (and (starter-p (car d) ver)
                  (starters-then-non-starters-p (cdr d) ver)
                  (equal (compose-all (car d) (cdr d) ver)
                         (code-point-fix cp)))))
  :use shape-ok-of-any
  :enable shape-ok)

(defruledl undecomposable-p-when-composed-not-no-p-and-non-starter-p
  (implies (and (composed-not-no-p cp compat ver)
                (non-starter-p cp ver))
           (undecomposable-p cp compat ver))
  :use shape-ok-of-any
  :enable (shape-ok
           non-starter-p
           undecomposable-p))

(defrulel undecomposable-listp-when-composed-not-no-listp-and-non-starter-listp
  (implies (and (composed-not-no-listp x compat ver)
                (non-starter-listp x ver))
           (undecomposable-listp x compat ver))
  :induct (non-starter-listp x ver)
  :enable (non-starter-listp
           undecomposable-p-when-composed-not-no-p-and-non-starter-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Canonical composition from a starter on, in three parts:
;; what is before the last starter of the result,
;; that last starter,
;; and the code points after it, most recent first.

(local
 (define compose-emitted ((starter code-point-p)
                          (pending code-point-listp)
                          (last-ccc natp)
                          (cps code-point-listp)
                          (ver versionp))
   :returns (emitted code-point-listp)
   (b* ((starter (code-point-fix starter))
        (pending (code-point-list-fix pending))
        (last-ccc (lnfix last-ccc))
        ((when (endp cps)) nil)
        (cp (code-point-fix (car cps)))
        (ccc (canonical-combining-class cp ver))
        (blocked (and (consp pending)
                      (>= last-ccc ccc)))
        (composite (and (not blocked)
                        (composition starter cp ver)))
        ((when composite)
         (compose-emitted composite pending last-ccc (cdr cps) ver))
        ((when (equal ccc 0))
         (append (cons starter (rev pending))
                 (compose-emitted cp nil 0 (cdr cps) ver))))
     (compose-emitted starter (cons cp pending) ccc (cdr cps) ver))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

(local
 (define compose-last-starter ((starter code-point-p)
                               (pending code-point-listp)
                               (last-ccc natp)
                               (cps code-point-listp)
                               (ver versionp))
   :returns (last-starter code-point-p)
   (b* ((starter (code-point-fix starter))
        (pending (code-point-list-fix pending))
        (last-ccc (lnfix last-ccc))
        ((when (endp cps)) starter)
        (cp (code-point-fix (car cps)))
        (ccc (canonical-combining-class cp ver))
        (blocked (and (consp pending)
                      (>= last-ccc ccc)))
        (composite (and (not blocked)
                        (composition starter cp ver)))
        ((when composite)
         (compose-last-starter composite pending last-ccc (cdr cps) ver))
        ((when (equal ccc 0))
         (compose-last-starter cp nil 0 (cdr cps) ver)))
     (compose-last-starter starter (cons cp pending) ccc (cdr cps) ver))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

(local
 (define compose-last-pending ((starter code-point-p)
                               (pending code-point-listp)
                               (last-ccc natp)
                               (cps code-point-listp)
                               (ver versionp))
   :returns (last-pending code-point-listp)
   (b* ((starter (code-point-fix starter))
        (pending (code-point-list-fix pending))
        (last-ccc (lnfix last-ccc))
        ((when (endp cps)) pending)
        (cp (code-point-fix (car cps)))
        (ccc (canonical-combining-class cp ver))
        (blocked (and (consp pending)
                      (>= last-ccc ccc)))
        (composite (and (not blocked)
                        (composition starter cp ver)))
        ((when composite)
         (compose-last-pending composite pending last-ccc (cdr cps) ver))
        ((when (equal ccc 0))
         (compose-last-pending cp nil 0 (cdr cps) ver)))
     (compose-last-pending starter (cons cp pending) ccc (cdr cps) ver))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

(defrulel compose-emitted-of-code-point-fix-starter
  (equal (compose-emitted (code-point-fix starter) pending last-ccc cps ver)
         (compose-emitted starter pending last-ccc cps ver))
  :expand ((compose-emitted (code-point-fix starter) pending last-ccc cps ver)
           (compose-emitted starter pending last-ccc cps ver)))

(defrulel compose-last-starter-of-code-point-fix-starter
  (equal (compose-last-starter (code-point-fix starter)
                               pending
                               last-ccc
                               cps
                               ver)
         (compose-last-starter starter pending last-ccc cps ver))
  :expand ((compose-last-starter (code-point-fix starter)
                                 pending
                                 last-ccc
                                 cps
                                 ver)
           (compose-last-starter starter pending last-ccc cps ver)))

(defrulel compose-last-pending-of-code-point-fix-starter
  (equal (compose-last-pending (code-point-fix starter)
                               pending
                               last-ccc
                               cps
                               ver)
         (compose-last-pending starter pending last-ccc cps ver))
  :expand ((compose-last-pending (code-point-fix starter)
                                 pending
                                 last-ccc
                                 cps
                                 ver)
           (compose-last-pending starter pending last-ccc cps ver)))

(defruledl canonical-compose-from-starter-in-three-parts
  (equal (canonical-compose-from-starter starter pending last-ccc cps ver)
         (append (compose-emitted starter pending last-ccc cps ver)
                 (cons (compose-last-starter starter pending last-ccc cps ver)
                       (rev (compose-last-pending starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)))))
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable (canonical-compose-from-starter
           compose-emitted
           compose-last-starter
           compose-last-pending))

;; With no code points that have not composed,
;; the class of the last one of them does not matter.

(local
 (define compose-all-induct ((starter code-point-p)
                             (cps code-point-listp)
                             (ver versionp))
   (b* (((when (endp cps)) nil)
        (composite (composition starter (car cps) ver)))
     (if composite
         (compose-all-induct composite (cdr cps) ver)
       nil))
   :measure (len cps)
   :hooks nil))

(defrulel canonical-compose-from-starter-of-nil-and-last-ccc
  (implies (syntaxp (not (equal last-ccc ''0)))
           (equal (canonical-compose-from-starter starter nil last-ccc cps ver)
                  (canonical-compose-from-starter starter nil 0 cps ver)))
  :induct (compose-all-induct starter cps ver)
  :enable compose-all-induct
  :expand ((:free (last-ccc)
            (canonical-compose-from-starter starter nil last-ccc cps ver))))

;; When a starter follows, either it composes with the last starter,
;; which happens only if no code point after that one is left,
;; or the work starts again from it.

(defruledl canonical-compose-from-starter-of-append-of-cons-when-starter-p
  (implies (and (code-point-listp pending)
                (natp last-ccc)
                (starter-p w0 ver))
           (equal (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  (append cps (cons w0 rest))
                                                  ver)
                  (b* ((emitted
                        (compose-emitted starter pending last-ccc cps ver))
                       (last-starter
                        (compose-last-starter starter pending last-ccc cps ver))
                       (last-pending
                        (compose-last-pending starter
                                              pending
                                              last-ccc
                                              cps
                                              ver))
                       (composite (composition last-starter w0 ver)))
                    (if (and (not (consp last-pending))
                             composite)
                        (append emitted
                                (canonical-compose-from-starter composite
                                                                nil
                                                                0
                                                                rest
                                                                ver))
                      (append emitted
                              (cons last-starter
                                    (append (rev last-pending)
                                            (canonical-compose-from-starter
                                             w0 nil 0 rest ver))))))))
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable (canonical-compose-from-starter
           compose-emitted
           compose-last-starter
           compose-last-pending
           starter-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Canonical composition of a list, in parts:
;; what is before the last starter of the result;
;; that last starter;
;; and the code point that it composes to with a starter that follows,
;; if no code point after it is left and the two compose.

(local
 (define compose-before-last ((cps code-point-listp) (ver versionp))
   :returns (before code-point-listp)
   (cond ((endp cps) nil)
         ((starter-p (car cps) ver)
          (compose-emitted (car cps) nil 0 (cdr cps) ver))
         (t (cons (code-point-fix (car cps))
                  (compose-before-last (cdr cps) ver))))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

(local
 (define compose-last ((cps code-point-listp) (ver versionp))
   :returns (last code-point-p)
   (cond ((endp cps) 0)
         ((starter-p (car cps) ver)
          (compose-last-starter (car cps) nil 0 (cdr cps) ver))
         (t (compose-last (cdr cps) ver)))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

(local
 (define compose-crossing ((cps code-point-listp)
                           (next code-point-p)
                           (ver versionp))
   (cond ((endp cps) nil)
         ((starter-p (car cps) ver)
          (and (not (consp (compose-last-pending (car cps)
                                                 nil
                                                 0
                                                 (cdr cps)
                                                 ver)))
               (composition (compose-last-starter (car cps) nil 0 (cdr cps) ver)
                            next
                            ver)))
         (t (compose-crossing (cdr cps) next ver)))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

(defruledl canonical-compose-of-append-of-cons-when-starters
  (implies (and (starter-p w0 ver)
                (consp cps)
                (starter-p (car cps) ver))
           (equal (canonical-compose (append cps (cons w0 rest)) ver)
                  (if (compose-crossing cps w0 ver)
                      (append (compose-before-last cps ver)
                              (canonical-compose-from-starter
                               (compose-crossing cps w0 ver)
                               nil
                               0
                               rest
                               ver))
                    (append (canonical-compose cps ver)
                            (canonical-compose (cons w0 rest) ver)))))
  :enable (compose-crossing
           compose-before-last
           starter-p
           canonical-compose-from-starter-of-append-of-cons-when-starter-p)
  :expand ((canonical-compose (append cps (cons w0 rest)) ver)
           (canonical-compose cps ver)
           (canonical-compose (cons w0 rest) ver))
  :use (:instance canonical-compose-from-starter-in-three-parts
                  (starter (car cps))
                  (pending nil)
                  (last-ccc 0)
                  (cps (cdr cps))))

(defruledl canonical-compose-of-append-of-cons-when-starter-p
  (implies (starter-p w0 ver)
           (equal (canonical-compose (append cps (cons w0 rest)) ver)
                  (if (compose-crossing cps w0 ver)
                      (append (compose-before-last cps ver)
                              (canonical-compose-from-starter
                               (compose-crossing cps w0 ver)
                               nil
                               0
                               rest
                               ver))
                    (append (canonical-compose cps ver)
                            (canonical-compose (cons w0 rest) ver)))))
  :induct (leading-non-starters cps ver)
  :enable (leading-non-starters
           starter-p
           canonical-compose-of-append-of-cons-when-starters)
  :expand ((canonical-compose (append cps (cons w0 rest)) ver)
           (canonical-compose cps ver)
           (compose-crossing cps w0 ver)
           (compose-before-last cps ver)))

(defruledl canonical-compose-when-compose-crossing
  (implies (compose-crossing cps w0 ver)
           (and (equal (canonical-compose cps ver)
                       (append (compose-before-last cps ver)
                               (list (compose-last cps ver))))
                (equal (compose-crossing cps w0 ver)
                       (composition (compose-last cps ver) w0 ver))))
  :induct (leading-non-starters cps ver)
  :enable (leading-non-starters
           starter-p)
  :expand ((canonical-compose cps ver)
           (compose-crossing cps w0 ver)
           (compose-before-last cps ver)
           (compose-last cps ver))
  :hints ('(:use (:instance canonical-compose-from-starter-in-three-parts
                            (starter (car cps))
                            (pending nil)
                            (last-ccc 0)
                            (cps (cdr cps))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The length of the decomposition of a list.

(local
 (define decomposed-length ((cps code-point-listp)
                            (compat booleanp)
                            (ver versionp))
   :returns (length natp :rule-classes (:rewrite :type-prescription))
   (len (decompose cps compat ver))
   :hooks (:fix)

   ///

   (defrule decomposed-length-of-append
     (equal (decomposed-length (append x y) compat ver)
            (+ (decomposed-length x compat ver)
               (decomposed-length y compat ver))))

   (defrule decomposed-length-of-cons
     (equal (decomposed-length (cons cp cps) compat ver)
            (+ (len (decomposition cp compat ver))
               (decomposed-length cps compat ver)))
     :enable decompose)

   (defruled decomposed-length-when-consp
     (implies (consp cps)
              (equal (decomposed-length cps compat ver)
                     (+ (len (decomposition (car cps) compat ver))
                        (decomposed-length (cdr cps) compat ver))))
     :enable decompose)

   (defrule decomposed-length-when-not-consp
     (implies (not (consp cps))
              (equal (decomposed-length cps compat ver)
                     0))
     :enable decompose)

   (defrule decomposed-length-positive-when-consp
     (implies (consp cps)
              (< 0 (decomposed-length cps compat ver)))
     :rule-classes :linear)

   (defrule equal-of-0-and-decomposed-length
     (equal (equal 0 (decomposed-length cps compat ver))
            (not (consp cps))))

   (defrule decomposed-length-of-composed-form
     (equal (decomposed-length (composed-form cps compat ver) compat ver)
            (decomposed-length cps compat ver))
     :enable composed-form
     :use ((:instance len-of-canonical-order
                      (cps (decompose
                            (canonical-compose
                             (canonical-order (decompose cps compat ver) ver)
                             ver)
                            compat
                            ver)))
           (:instance len-of-canonical-order
                      (cps (decompose cps compat ver))))
     :disable len-of-canonical-order)))

(defrulel len-of-decomposition-positive
  (< 0 (len (decomposition cp compat ver)))
  :rule-classes :linear
  :use consp-of-decomposition
  :enable len
  :disable consp-of-decomposition)

;; Two facts about lists that are equal as concatenations.

(local
 (define two-lists-induct (x u)
   :returns (irrelevant null)
   (if (or (atom x) (atom u))
       nil
     (two-lists-induct (cdr x) (cdr u)))
   :hooks nil))

(defrulel equal-of-appends-when-same-decomposed-length
  (implies (and (equal (append x y) (append u v))
                (equal (decomposed-length x compat ver)
                       (decomposed-length u compat ver))
                (true-listp x)
                (true-listp u))
           (and (equal x u)
                (equal y v)))
  :rule-classes nil
  :induct (two-lists-induct x u)
  :enable (two-lists-induct
           append))

(defrulel not-equal-of-cons-and-append-when-decomposed-length-below
  (implies (and (< 0 (decomposed-length u compat ver))
                (< (decomposed-length u compat ver)
                   (len (decomposition cp compat ver))))
           (not (equal (cons cp y) (append u v))))
  :cases ((consp u))
  :enable decomposed-length-when-consp
  :expand (append u v))

(defruledl not-equal-of-appends-when-decomposed-length-between
  (implies (and (< (decomposed-length x compat ver)
                   (decomposed-length u compat ver))
                (< (decomposed-length u compat ver)
                   (+ (decomposed-length x compat ver)
                      (len (decomposition cp compat ver)))))
           (not (equal (append x (cons cp y)) (append u v))))
  :induct (two-lists-induct x u)
  :enable (two-lists-induct
           append
           fix))

;; The decomposition of the first code point of a canonical composition
;; from a starter on is at least as long as the one of the starter.

(defrulel len-of-decomposition-of-car-of-canonical-compose-from-starter
  (<= (len (decomposition starter compat ver))
      (len (decomposition
            (car (canonical-compose-from-starter starter
                                                 pending
                                                 last-ccc
                                                 cps
                                                 ver))
            compat
            ver)))
  :rule-classes :linear
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable canonical-compose-from-starter)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The composed form of a list, followed by a starter
;; whose value is not `no', followed by another list.

(defruledl composed-form-of-append-of-cons-when-starter-p
  (implies (and (starter-p c ver)
                (composed-not-no-p c compat ver))
           (equal (composed-form (append a (cons c b)) compat ver)
                  (b* ((ya (canonical-order (decompose a compat ver) ver))
                       (s0 (car (decomposition c compat ver)))
                       (yo (canonical-order
                            (append (cdr (decomposition c compat ver))
                                    (decompose b compat ver))
                            ver)))
                    (if (compose-crossing ya s0 ver)
                        (append (compose-before-last ya ver)
                                (canonical-compose-from-starter
                                 (compose-crossing ya s0 ver)
                                 nil
                                 0
                                 yo
                                 ver))
                      (append (composed-form a compat ver)
                              (composed-form (cons c b) compat ver))))))
  :enable (composed-form
           decompose
           decomposition-when-composed-not-no-p-and-starter-p
           canonical-order-of-append-of-cons-when-starter-p)
  :use ((:instance canonical-compose-of-append-of-cons-when-starter-p
                   (cps (canonical-order (decompose a compat ver) ver))
                   (w0 (car (decomposition c compat ver)))
                   (rest (canonical-order
                          (append (cdr (decomposition c compat ver))
                                  (decompose b compat ver))
                          ver)))
        (:instance canonical-order-of-append-of-cons-when-starter-p
                   (cps1 nil)
                   (cp (car (decomposition c compat ver)))
                   (cps2 (append (cdr (decomposition c compat ver))
                                 (decompose b compat ver)))))
  :expand ((:free (y) (append (decomposition c compat ver) y))))

;; When the starter composes with what is before it:
;; the lengths of the decompositions.

(defrulel composition-of-compose-last-when-compose-crossing
  (implies (compose-crossing cps w0 ver)
           (composition (compose-last cps ver) w0 ver))
  :use canonical-compose-when-compose-crossing)

(defrulel decomposed-length-of-canonical-compose-when-compose-crossing
  (implies (compose-crossing cps w0 ver)
           (equal (decomposed-length (canonical-compose cps ver) compat ver)
                  (+ (decomposed-length (compose-before-last cps ver)
                                        compat
                                        ver)
                     (len (decomposition (compose-last cps ver)
                                         compat
                                         ver)))))
  :enable (canonical-compose-when-compose-crossing
           fix))

(defrulel len-of-decomposition-of-compose-crossing
  (implies (compose-crossing cps w0 ver)
           (equal (len (decomposition (compose-crossing cps w0 ver)
                                      compat
                                      ver))
                  (+ (len (decomposition (compose-last cps ver) compat ver))
                     (len (decomposition w0 compat ver)))))
  :enable (canonical-compose-when-compose-crossing
           fix))

;; If the result is the list itself, the starter did not compose
;; with what is before it, and the two parts are their own composed forms.

(defruledl composed-form-of-append-of-cons-not-crossing
  (implies (and (equal (composed-form (append a (cons c b)) compat ver)
                       (append (code-point-list-fix a)
                               (cons (code-point-fix c)
                                     (code-point-list-fix b))))
                (starter-p c ver)
                (composed-not-no-p c compat ver))
           (not (compose-crossing (canonical-order (decompose a compat ver)
                                                   ver)
                                  (car (decomposition c compat ver))
                                  ver)))
  :enable (composed-form-of-append-of-cons-when-starter-p
           decomposition-when-composed-not-no-p-and-starter-p
           composed-form)
  :use ((:instance decomposed-length-of-composed-form (cps a))
        (:instance
         not-equal-of-appends-when-decomposed-length-between
         (x (compose-before-last (canonical-order (decompose a compat ver)
                                                  ver)
                                 ver))
         (cp (car (canonical-compose-from-starter
                   (compose-crossing
                    (canonical-order (decompose a compat ver) ver)
                    (car (decomposition c compat ver))
                    ver)
                   nil
                   0
                   (canonical-order
                    (append (cdr (decomposition c compat ver))
                            (decompose b compat ver))
                    ver)
                   ver)))
         (y (cdr (canonical-compose-from-starter
                  (compose-crossing
                   (canonical-order (decompose a compat ver) ver)
                   (car (decomposition c compat ver))
                   ver)
                  nil
                  0
                  (canonical-order
                   (append (cdr (decomposition c compat ver))
                           (decompose b compat ver))
                   ver)
                  ver)))
         (u (code-point-list-fix a))
         (v (cons (code-point-fix c) (code-point-list-fix b))))
        (:instance
         len-of-decomposition-of-car-of-canonical-compose-from-starter
         (starter (compose-crossing
                   (canonical-order (decompose a compat ver) ver)
                   (car (decomposition c compat ver))
                   ver))
         (pending nil)
         (last-ccc 0)
         (cps (canonical-order
               (append (cdr (decomposition c compat ver))
                       (decompose b compat ver))
               ver))))
  :disable (decomposed-length-of-composed-form
            len-of-decomposition-of-car-of-canonical-compose-from-starter))

(defruledl composed-form-of-parts-when-starter-p
  (implies (and (equal (composed-form (append a (cons c b)) compat ver)
                       (append (code-point-list-fix a)
                               (cons (code-point-fix c)
                                     (code-point-list-fix b))))
                (starter-p c ver)
                (composed-not-no-p c compat ver))
           (and (equal (composed-form a compat ver)
                       (code-point-list-fix a))
                (equal (composed-form (cons c b) compat ver)
                       (cons (code-point-fix c)
                             (code-point-list-fix b)))))
  :use (composed-form-of-append-of-cons-not-crossing
        composed-form-of-append-of-cons-when-starter-p
        (:instance equal-of-appends-when-same-decomposed-length
                   (x (composed-form a compat ver))
                   (y (composed-form (cons c b) compat ver))
                   (u (code-point-list-fix a))
                   (v (cons (code-point-fix c) (code-point-list-fix b))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Put a non-starter after a canonically ordered list of non-starters
;; and move it to its place:
;; before the first code point whose class is greater than its own.

(local
 (define snoc-ordered ((cps code-point-listp)
                       (cp code-point-p)
                       (ver versionp))
   :returns (new-cps code-point-listp)
   (b* ((cp (code-point-fix cp))
        ((when (endp cps)) (list cp))
        (next (code-point-fix (car cps))))
     (if (<= (canonical-combining-class next ver)
             (canonical-combining-class cp ver))
         (cons next (snoc-ordered (cdr cps) cp ver))
       (cons cp (code-point-list-fix cps))))
   :measure (len cps)
   :hooks (:fix)))

(defrulel non-starter-listp-of-canonical-order-insert
  (implies (and (non-starter-p cp ver)
                (non-starter-listp cps ver))
           (non-starter-listp (canonical-order-insert cp cps ver) ver))
  :induct (canonical-order-insert cp cps ver)
  :enable (canonical-order-insert
           non-starter-p))

(defrulel non-starter-listp-of-canonical-order
  (implies (non-starter-listp cps ver)
           (non-starter-listp (canonical-order cps ver) ver))
  :induct (canonical-order cps ver)
  :enable (canonical-order
           non-starter-p))

(defruledl canonical-order-insert-of-snoc-ordered
  (implies (and (non-starter-listp cps ver)
                (non-starter-p cp ver))
           (equal (canonical-order-insert x (snoc-ordered cps cp ver) ver)
                  (snoc-ordered (canonical-order-insert x cps ver) cp ver)))
  :induct (snoc-ordered cps cp ver)
  :enable (snoc-ordered
           canonical-order-insert
           non-starter-p
           starter-p))

(defruledl canonical-order-of-append-of-list
  (implies (and (non-starter-listp cps ver)
                (non-starter-p cp ver))
           (equal (canonical-order (append cps (list cp)) ver)
                  (snoc-ordered (canonical-order cps ver) cp ver)))
  :induct (canonical-order cps ver)
  :enable (canonical-order
           canonical-order-insert
           snoc-ordered
           non-starter-p
           starter-p
           canonical-order-insert-of-snoc-ordered))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Code points that have not composed, and that are older than
;; other ones that have not composed, do not change what happens next:
;; they only stay in the result.

(defruledl canonical-compose-from-starter-of-append-pending
  (implies (and (consp q)
                (code-point-listp q)
                (code-point-listp p))
           (equal (canonical-compose-from-starter starter
                                                  (append q p)
                                                  last-ccc
                                                  cps
                                                  ver)
                  (b* ((r (canonical-compose-from-starter starter
                                                          q
                                                          last-ccc
                                                          cps
                                                          ver)))
                    (cons (car r)
                          (append (rev p) (cdr r))))))
  :induct (canonical-compose-from-starter starter q last-ccc cps ver)
  :enable canonical-compose-from-starter)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The last element of a list, and the list without it.

(local
 (define last-element ((x true-listp))
   (if (or (atom x) (atom (cdr x)))
       (car x)
     (last-element (cdr x)))
   :hooks nil

   ///

   (defrule last-element-of-cons
     (equal (last-element (cons a x))
            (if (consp x)
                (last-element x)
              a)))

   (defrule last-element-of-append
     (equal (last-element (append x y))
            (if (consp y)
                (last-element y)
              (last-element x)))
     :induct (len x)
     :enable (len
              append))

   (defrule last-element-of-rev
     (equal (last-element (rev x))
            (car x))
     :enable rev)

   (defrule member-equal-of-last-element
     (implies (consp x)
              (member-equal (last-element x) x))
     :induct t)))

(local
 (define without-last ((x true-listp))
   :returns (y true-listp)
   (if (or (atom x) (atom (cdr x)))
       nil
     (cons (car x) (without-last (cdr x))))
   :hooks nil

   ///

   (defrule without-last-of-cons
     (equal (without-last (cons a x))
            (if (consp x)
                (cons a (without-last x))
              nil)))

   (defrule without-last-of-append-of-list
     (equal (without-last (append x (list a)))
            (true-list-fix x))
     :induct (len x)
     :enable (len
              append
              true-list-fix))

   (defrule append-of-without-last-and-last-element
     (implies (and (consp x)
                   (true-listp x))
              (equal (append (without-last x) (list (last-element x)))
                     x))
     :induct t
     :enable last-element)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Code points whose classes are above a bound.

(local
 (define above-p ((cp code-point-p) (bound natp) (ver versionp))
   :returns (yes/no booleanp)
   (< (lnfix bound) (canonical-combining-class cp ver))
   :hooks (:fix)))

(local
 (std::deflist above-listp (x bound ver)
   :guard (and (code-point-listp x)
               (natp bound)
               (versionp ver))
   (above-p x bound ver)))

(local
 (fty::deffixequiv above-listp
   :args ((x code-point-listp))
   :hints (("Goal"
            :induct (above-listp x bound ver)
            :in-theory (enable above-listp)))))

(defrulel above-listp-when-above-greater
  (implies (and (above-listp x bound1 ver)
                (<= (nfix bound2) (nfix bound1)))
           (above-listp x bound2 ver))
  :induct (above-listp x bound1 ver)
  :enable (above-listp
           above-p
           nfix))

(defrulel above-listp-when-ordered-non-starters
  (implies (and (non-starter-listp x ver)
                (canonically-ordered-p x ver)
                (natp bound)
                (or (not (consp x))
                    (< bound (canonical-combining-class (car x) ver))))
           (above-listp x bound ver))
  :induct (non-starter-listp x ver)
  :enable (non-starter-listp
           above-listp
           canonically-ordered-p
           non-starter-p
           starter-p
           above-p
           nfix))

;; The code points that stay after the starter, from non-starters on.

(defrulel above-listp-of-cdr-of-canonical-compose-from-starter
  (implies (and (code-point-listp pending)
                (non-starter-listp cps ver)
                (above-listp pending bound ver)
                (above-listp cps bound ver))
           (above-listp (cdr (canonical-compose-from-starter starter
                                                             pending
                                                             last-ccc
                                                             cps
                                                             ver))
                        bound
                        ver))
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable (canonical-compose-from-starter
           non-starter-p
           starter-p
           above-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Code points that have not composed do not change what happens next
;; if the class of the last one of them is below the classes
;; of the non-starters that follow: they only stay in the result.

(defruledl canonical-compose-from-starter-of-cons-pending
  (implies (and (syntaxp (not (equal p ''nil)))
                (code-point-listp p))
           (equal (canonical-compose-from-starter starter
                                                  (cons x p)
                                                  last-ccc
                                                  cps
                                                  ver)
                  (b* ((r (canonical-compose-from-starter starter
                                                          (list x)
                                                          last-ccc
                                                          cps
                                                          ver)))
                    (cons (car r)
                          (append (rev p) (cdr r))))))
  :use (:instance canonical-compose-from-starter-of-append-pending
                  (q (list (code-point-fix x)))))

(defruledl canonical-compose-from-starter-when-pending-below
  (implies (and (syntaxp (not (equal pending ''nil)))
                (code-point-listp pending)
                (natp last-ccc)
                (non-starter-listp cps ver)
                (or (not (consp pending))
                    (above-listp cps last-ccc ver)))
           (equal (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)
                  (b* ((r (canonical-compose-from-starter starter
                                                          nil
                                                          0
                                                          cps
                                                          ver)))
                    (cons (car r)
                          (append (rev pending) (cdr r))))))
  :induct (compose-all-induct starter cps ver)
  :enable (compose-all-induct
           canonical-compose-from-starter-of-cons-pending
           non-starter-p
           starter-p
           above-p
           nfix)
  :expand ((:free (pending last-ccc)
            (canonical-compose-from-starter starter
                                            pending
                                            last-ccc
                                            cps
                                            ver))))

;; From here on, the fixing functions of numbers are enabled.

(local (in-theory (enable nfix fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A non-starter E is put in its place after a canonically ordered list
;; of non-starters, and the whole is composed from a starter on.
;; If the result ends with E,
;; then the result without E is what the list alone composes to.
;; First when E is at the start of what is left:
;; every code point after it has a class greater than its own.

(defrulel not-above-p-of-self
  (implies (and (equal (canonical-combining-class cp ver) bound))
           (not (above-p cp bound ver)))
  :enable above-p)

(defruledl last-element-of-above-listp-is-not
  (implies (and (above-listp x (canonical-combining-class e ver) ver)
                (consp x))
           (not (equal (last-element x) e)))
  :use ((:instance member-equal-of-last-element)
        (:instance above-p-when-member-equal-of-above-listp
                   (acl2::a (last-element x))
                   (acl2::x x)
                   (bound (canonical-combining-class e ver))))
  :disable (member-equal-of-last-element
            above-p-when-member-equal-of-above-listp))

(defruledl last-element-when-consp
  (implies (consp x)
           (equal (last-element x)
                  (if (consp (cdr x))
                      (last-element (cdr x))
                    (car x))))
  :enable last-element)

(defruledl canonical-compose-from-starter-without-first-non-starter
  (implies (and (code-point-p e)
                (code-point-listp pending)
                (natp last-ccc)
                (starter-p starter ver)
                (non-starter-p e ver)
                (non-starter-listp cps ver)
                (above-listp cps (canonical-combining-class e ver) ver)
                (or (not (consp pending))
                    (and (equal last-ccc
                                (canonical-combining-class (car pending) ver))
                         (<= last-ccc (canonical-combining-class e ver))))
                (equal (last-element
                        (canonical-compose-from-starter starter
                                                        pending
                                                        last-ccc
                                                        (cons e cps)
                                                        ver))
                       e))
           (equal (without-last
                   (canonical-compose-from-starter starter
                                                   pending
                                                   last-ccc
                                                   (cons e cps)
                                                   ver))
                  (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)))
  :enable (canonical-compose-from-starter-when-pending-below
           non-starter-p
           starter-p
           nfix)
  :expand ((:free (pending last-ccc)
            (canonical-compose-from-starter starter
                                            pending
                                            last-ccc
                                            (cons e cps)
                                            ver)))
  :use ((:instance last-element-of-above-listp-is-not
                   (x (cdr (canonical-compose-from-starter starter
                                                           nil
                                                           0
                                                           cps
                                                           ver))))
        (:instance last-element-of-above-listp-is-not
                   (x (cdr (canonical-compose-from-starter
                            (composition starter e ver)
                            nil
                            0
                            cps
                            ver))))
        (:instance starter-p-of-car-of-canonical-compose-from-starter
                   (starter (composition starter e ver))
                   (pending nil)
                   (last-ccc 0))
        (:instance last-element-when-consp
                   (x (canonical-compose-from-starter
                       (composition starter e ver)
                       nil
                       0
                       cps
                       ver)))
        (:instance above-listp-of-cdr-of-canonical-compose-from-starter
                   (pending nil)
                   (last-ccc 0)
                   (bound (canonical-combining-class e ver)))
        (:instance above-listp-of-cdr-of-canonical-compose-from-starter
                   (starter (composition starter e ver))
                   (pending nil)
                   (last-ccc 0)
                   (bound (canonical-combining-class e ver))))
  :disable (starter-p-of-car-of-canonical-compose-from-starter
            above-listp-of-cdr-of-canonical-compose-from-starter))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The same, for E put in its place after the list.
;; The induction goes through the code points
;; whose classes are not above the one of E:
;; what happens to them does not depend on E.

(local
 (define without-last-induct ((starter code-point-p)
                              (pending code-point-listp)
                              (last-ccc natp)
                              (cps code-point-listp)
                              (e code-point-p)
                              (ver versionp))
   (b* (((when (endp cps)) nil)
        (next (code-point-fix (car cps)))
        (ccc (canonical-combining-class next ver))
        ((unless (<= ccc (canonical-combining-class e ver))) nil)
        (blocked (and (consp pending)
                      (>= (lnfix last-ccc) ccc)))
        (composite (and (not blocked)
                        (composition starter next ver))))
     (if composite
         (without-last-induct composite pending last-ccc (cdr cps) e ver)
       (without-last-induct starter (cons next pending) ccc (cdr cps) e ver)))
   :measure (len cps)
   :hooks nil
   :verify-guards nil))

;; One step of canonical composition from a starter on,
;; on a non-starter: for a list, and for a list with E put in its place
;; when the first code point of the list stays before E.

(defruledl canonical-compose-from-starter-when-non-starter-first
  (implies (and (syntaxp (acl2::variablep cps))
                (consp cps)
                (not (starter-p (car cps) ver))
                (code-point-listp pending)
                (natp last-ccc))
           (equal (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)
                  (b* ((next (car cps))
                       (ccc (canonical-combining-class next ver))
                       (composite (and (not (and (consp pending)
                                                 (>= last-ccc ccc)))
                                       (composition starter next ver))))
                    (if composite
                        (canonical-compose-from-starter composite
                                                        pending
                                                        last-ccc
                                                        (cdr cps)
                                                        ver)
                      (canonical-compose-from-starter starter
                                                      (cons next pending)
                                                      ccc
                                                      (cdr cps)
                                                      ver)))))
  :enable starter-p
  :expand (canonical-compose-from-starter starter pending last-ccc cps ver))

(defruledl canonical-compose-from-starter-of-snoc-ordered-when-first-stays
  (implies (and (consp cps)
                (<= (canonical-combining-class (car cps) ver)
                    (canonical-combining-class e ver))
                (not (starter-p (car cps) ver))
                (code-point-listp pending)
                (natp last-ccc))
           (equal (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  (snoc-ordered cps e ver)
                                                  ver)
                  (b* ((next (car cps))
                       (ccc (canonical-combining-class next ver))
                       (composite (and (not (and (consp pending)
                                                 (>= last-ccc ccc)))
                                       (composition starter next ver))))
                    (if composite
                        (canonical-compose-from-starter
                         composite
                         pending
                         last-ccc
                         (snoc-ordered (cdr cps) e ver)
                         ver)
                      (canonical-compose-from-starter
                       starter
                       (cons next pending)
                       ccc
                       (snoc-ordered (cdr cps) e ver)
                       ver)))))
  :enable starter-p
  :expand ((snoc-ordered cps e ver)
           (:free (pending last-ccc a x)
            (canonical-compose-from-starter starter
                                            pending
                                            last-ccc
                                            (cons a x)
                                            ver))))

(defruledl snoc-ordered-when-first-does-not-stay
  (implies (or (not (consp cps))
               (< (canonical-combining-class e ver)
                  (canonical-combining-class (car cps) ver)))
           (equal (snoc-ordered cps e ver)
                  (cons (code-point-fix e)
                        (code-point-list-fix cps))))
  :enable snoc-ordered)

(defrulel not-starter-p-of-car-when-non-starter-listp
  (implies (and (non-starter-listp x ver)
                (consp x))
           (not (starter-p (car x) ver)))
  :enable (non-starter-listp
           non-starter-p))

(defruledl canonical-compose-from-starter-without-last-non-starter
  (implies (and (code-point-p e)
                (code-point-listp pending)
                (natp last-ccc)
                (code-point-listp cps)
                (starter-p starter ver)
                (non-starter-p e ver)
                (non-starter-listp cps ver)
                (canonically-ordered-p cps ver)
                (or (not (consp pending))
                    (and (equal last-ccc
                                (canonical-combining-class (car pending) ver))
                         (<= last-ccc (canonical-combining-class e ver))))
                (equal (last-element
                        (canonical-compose-from-starter
                         starter
                         pending
                         last-ccc
                         (snoc-ordered cps e ver)
                         ver))
                       e))
           (equal (without-last
                   (canonical-compose-from-starter starter
                                                   pending
                                                   last-ccc
                                                   (snoc-ordered cps e ver)
                                                   ver))
                  (canonical-compose-from-starter starter
                                                  pending
                                                  last-ccc
                                                  cps
                                                  ver)))
  :induct (without-last-induct starter pending last-ccc cps e ver)
  :enable (without-last-induct
           canonical-compose-from-starter-when-non-starter-first
           canonical-compose-from-starter-of-snoc-ordered-when-first-stays
           snoc-ordered-when-first-does-not-stay
           canonical-compose-from-starter-without-first-non-starter
           non-starter-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Canonical composition, from a starter on,
;; of the canonical order of non-starters followed by a non-starter E:
;; if the result ends with E,
;; the result without E is what the non-starters alone give.

(defruledl canonical-compose-from-starter-of-order-without-last
  (implies (and (code-point-p e)
                (starter-p starter ver)
                (non-starter-p e ver)
                (non-starter-listp cps ver)
                (equal (last-element
                        (canonical-compose-from-starter
                         starter
                         nil
                         0
                         (canonical-order (append cps (list e)) ver)
                         ver))
                       e))
           (equal (without-last
                   (canonical-compose-from-starter
                    starter
                    nil
                    0
                    (canonical-order (append cps (list e)) ver)
                    ver))
                  (canonical-compose-from-starter starter
                                                  nil
                                                  0
                                                  (canonical-order cps ver)
                                                  ver)))
  :enable (canonical-order-of-append-of-list
           canonical-compose-from-starter-without-last-non-starter))

(defruledl canonical-compose-from-starter-of-order-without-last-two-lists
  (implies (and (code-point-p e)
                (starter-p starter ver)
                (non-starter-p e ver)
                (non-starter-listp x ver)
                (non-starter-listp y ver)
                (equal (last-element
                        (canonical-compose-from-starter
                         starter
                         nil
                         0
                         (canonical-order (append x y (list e)) ver)
                         ver))
                       e))
           (equal (without-last
                   (canonical-compose-from-starter
                    starter
                    nil
                    0
                    (canonical-order (append x y (list e)) ver)
                    ver))
                  (canonical-compose-from-starter
                   starter
                   nil
                   0
                   (canonical-order (append x y) ver)
                   ver)))
  :use (:instance canonical-compose-from-starter-of-order-without-last
                  (cps (append x y))))

;; The same after code points that all compose with the starter:
;; starters, then non-starters in canonical order.

(defruledl canonical-order-of-append-when-starter-first
  (implies (and (consp x)
                (starter-p (car x) ver))
           (equal (canonical-order (append x y) ver)
                  (cons (code-point-fix (car x))
                        (canonical-order (append (cdr x) y) ver))))
  :enable starter-p
  :expand (canonical-order (append x y) ver))

(defruledl canonical-compose-from-starter-of-order-without-last-after-shape
  (implies (and (code-point-p e)
                (starter-p starter ver)
                (starters-then-non-starters-p rest ver)
                (compose-all starter rest ver)
                (non-starter-p e ver)
                (non-starter-listp m ver)
                (equal (last-element
                        (canonical-compose-from-starter
                         starter
                         nil
                         0
                         (canonical-order (append rest m (list e)) ver)
                         ver))
                       e))
           (equal (without-last
                   (canonical-compose-from-starter
                    starter
                    nil
                    0
                    (canonical-order (append rest m (list e)) ver)
                    ver))
                  (canonical-compose-from-starter
                   starter
                   nil
                   0
                   (canonical-order (append rest m) ver)
                   ver)))
  :induct (compose-all starter rest ver)
  :enable (compose-all
           starters-then-non-starters-p
           canonical-compose-from-starter-of-order-without-last-two-lists
           canonical-compose-from-starter-of-order-without-last
           canonical-order-of-append-when-starter-first)
  :expand ((:free (starter a x)
            (canonical-compose-from-starter starter nil 0 (cons a x) ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A list is its own composed form.

(local
 (define composed-form-p ((cps code-point-listp)
                          (compat booleanp)
                          (ver versionp))
   :returns (yes/no booleanp)
   (equal (composed-form cps compat ver)
          (code-point-list-fix cps))
   :hooks (:fix)

   ///

   (defrule canonically-ordered-p-when-composed-form-p
     (implies (composed-form-p cps compat ver)
              (canonically-ordered-p cps ver))
     :use canonically-ordered-p-of-composed-form
     :disable canonically-ordered-p-of-composed-form)

   (defrule composed-not-no-listp-when-composed-form-p
     (implies (composed-form-p cps compat ver)
              (composed-not-no-listp cps compat ver))
     :use composed-not-no-listp-of-composed-form
     :disable composed-not-no-listp-of-composed-form)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The class of a starter.

(defruledl canonical-combining-class-when-starter-p
  (implies (starter-p cp ver)
           (equal (canonical-combining-class cp ver)
                  0))
  :enable starter-p)

;; The composed form of a starter whose value is not `no'
;; followed by code points that have no decomposition.

(defruledl composed-form-of-cons-when-starter-p-and-undecomposable-listp
  (implies (and (starter-p c ver)
                (composed-not-no-p c compat ver)
                (undecomposable-listp x compat ver))
           (equal (composed-form (cons c x) compat ver)
                  (canonical-compose-from-starter
                   (car (decomposition c compat ver))
                   nil
                   0
                   (canonical-order (append (cdr (decomposition c compat ver))
                                            x)
                                    ver)
                   ver)))
  :enable (composed-form
           decompose
           decomposition-when-composed-not-no-p-and-starter-p
           canonical-combining-class-when-starter-p)
  :expand ((:free (y) (append (decomposition c compat ver) y))
           (:free (a y) (canonical-order (cons a y) ver))
           (:free (a y) (canonical-compose (cons a y) ver))))

;; A starter whose value is not `no', followed by non-starters,
;; followed by a non-starter E:
;; if that list is its own composed form,
;; so is the list without E.

(defruledl composed-form-p-of-cons-without-last-non-starter
  (implies (and (code-point-p e)
                (starter-p c ver)
                (composed-not-no-p c compat ver)
                (non-starter-listp m ver)
                (undecomposable-listp m compat ver)
                (non-starter-p e ver)
                (undecomposable-p e compat ver)
                (composed-form-p (cons c (append m (list e))) compat ver))
           (composed-form-p (cons c m) compat ver))
  :enable (composed-form-p
           composed-form-of-cons-when-starter-p-and-undecomposable-listp
           decomposition-when-composed-not-no-p-and-starter-p)
  :use (:instance
        canonical-compose-from-starter-of-order-without-last-after-shape
        (starter (car (decomposition c compat ver)))
        (rest (cdr (decomposition c compat ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The composed form of non-starters in canonical order
;; that have no decomposition, followed by a list that is empty
;; or starts with a starter whose value is not `no'.

(defrulel canonical-compose-of-append-when-non-starter-listp
  (implies (non-starter-listp x ver)
           (equal (canonical-compose (append x y) ver)
                  (append (code-point-list-fix x)
                          (canonical-compose y ver))))
  :induct (non-starter-listp x ver)
  :enable (non-starter-listp
           non-starter-p
           starter-p)
  :expand ((canonical-compose (append x y) ver)
           (canonical-compose y ver)))

(defruledl composed-form-of-append-when-non-starters-first
  (implies (and (non-starter-listp m ver)
                (undecomposable-listp m compat ver)
                (canonically-ordered-p m ver)
                (or (not (consp r))
                    (and (starter-p (car r) ver)
                         (composed-not-no-p (car r) compat ver))))
           (equal (composed-form (append m r) compat ver)
                  (append (code-point-list-fix m)
                          (composed-form r compat ver))))
  :cases ((consp r))
  :enable (composed-form
           decompose
           decomposition-when-composed-not-no-p-and-starter-p
           canonical-order-of-append-of-cons-when-starter-p)
  :expand ((:free (y) (append (decomposition (car r) compat ver) y))
           (decompose r compat ver))
  :use (:instance canonical-order-of-append-of-cons-when-starter-p
                  (cps1 nil)
                  (cp (car (decomposition (car r) compat ver)))
                  (cps2 (append (cdr (decomposition (car r) compat ver))
                                (decompose (cdr r) compat ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The rest of a list in canonical order is in canonical order.

(defrulel canonically-ordered-p-of-rest-when-cons
  (implies (canonically-ordered-p (cons cp cps) ver)
           (canonically-ordered-p cps ver))
  :rule-classes :forward-chaining
  :enable canonically-ordered-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel composed-form-p-when-not-consp
  (implies (not (consp cps))
           (composed-form-p cps compat ver))
  :enable composed-form-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The rest of a list that is its own composed form
;; is its own composed form.

(defrulel composed-not-no-p-of-car-when-composed-form-p
  (implies (and (composed-form-p cps compat ver)
                (consp cps))
           (composed-not-no-p (car cps) compat ver))
  :use composed-not-no-listp-when-composed-form-p
  :disable composed-not-no-listp-when-composed-form-p)

(defruledl composed-form-p-of-rest-when-starter-p
  (implies (and (composed-form-p (cons c r) compat ver)
                (consp r)
                (starter-p (car r) ver))
           (composed-form-p r compat ver))
  :enable composed-form-p
  :use ((:instance composed-form-of-parts-when-starter-p
                   (a (list c))
                   (c (car r))
                   (b (cdr r)))
        (:instance composed-not-no-listp-of-composed-form
                   (cps (cons c r))))
  :disable composed-not-no-listp-of-composed-form)

(defruledl composed-form-p-of-rest-when-not-starter-p
  (implies (and (composed-form-p (cons c r) compat ver)
                (consp r)
                (not (starter-p (car r) ver)))
           (composed-form-p r compat ver))
  :enable composed-form-p
  :cases ((consp (after-non-starters r ver)))
  :use ((:instance composed-form-of-parts-when-starter-p
                   (a (cons c (leading-non-starters r ver)))
                   (c (car (after-non-starters r ver)))
                   (b (cdr (after-non-starters r ver))))
        (:instance composed-form-of-append-when-non-starters-first
                   (m (leading-non-starters r ver))
                   (r (after-non-starters r ver)))
        (:instance append-of-leading-non-starters-and-after-non-starters
                   (cps r))
        (:instance composed-not-no-listp-of-composed-form
                   (cps (cons c r)))
        (:instance canonically-ordered-p-of-composed-form
                   (cps (cons c r))))
  :disable (append-of-leading-non-starters-and-after-non-starters
            composed-not-no-listp-of-composed-form
            canonically-ordered-p-of-composed-form))

(defrulel composed-form-p-of-cdr
  (implies (composed-form-p cps compat ver)
           (composed-form-p (cdr cps) compat ver))
  :cases ((consp cps))
  :enable default-cdr
  :use ((:instance composed-form-p-of-rest-when-starter-p
                   (c (car cps))
                   (r (cdr cps)))
        (:instance composed-form-p-of-rest-when-not-starter-p
                   (c (car cps))
                   (r (cdr cps)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; What is before the last starter of a list,
;; and the list from its last starter on.

(local
 (define before-last-starter ((cps code-point-listp) (ver versionp))
   :returns (before code-point-listp)
   (if (or (endp cps)
           (non-starter-listp (cdr cps) ver))
       nil
     (cons (code-point-fix (car cps))
           (before-last-starter (cdr cps) ver)))
   :measure (len cps)
   :hooks nil))

(local
 (define from-last-starter ((cps code-point-listp) (ver versionp))
   :returns (from code-point-listp)
   (if (or (endp cps)
           (non-starter-listp (cdr cps) ver))
       (code-point-list-fix cps)
     (from-last-starter (cdr cps) ver))
   :measure (len cps)
   :hooks nil

   ///

   (defrule append-of-before-last-starter-and-from-last-starter
     (equal (append (before-last-starter cps ver)
                    (from-last-starter cps ver))
            (code-point-list-fix cps))
     :induct t
     :enable before-last-starter)

   (defrule non-starter-listp-of-cdr-of-from-last-starter
     (non-starter-listp (cdr (from-last-starter cps ver)) ver)
     :induct t)

   (defrule from-last-starter-when-not-non-starter-listp
     (implies (not (non-starter-listp cps ver))
              (and (consp (from-last-starter cps ver))
                   (starter-p (car (from-last-starter cps ver)) ver)))
     :induct t
     :enable non-starter-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A list that is its own composed form, without its last code point,
;; is its own composed form.
;; First when the last code point is a starter.

(defrulel composed-not-no-listp-of-parts-when-composed-form-p-of-append
  (implies (composed-form-p (append a b) compat ver)
           (and (composed-not-no-listp a compat ver)
                (composed-not-no-listp b compat ver)))
  :use (:instance composed-not-no-listp-when-composed-form-p
                  (cps (append a b)))
  :disable composed-not-no-listp-when-composed-form-p)

(defrulel canonically-ordered-p-of-parts-when-composed-form-p-of-append
  (implies (composed-form-p (append a b) compat ver)
           (and (canonically-ordered-p a ver)
                (canonically-ordered-p b ver)))
  :use ((:instance canonically-ordered-p-when-composed-form-p
                   (cps (append a b)))
        (:instance canonically-ordered-p-of-parts-when-append
                   (cps1 a)
                   (cps2 b)))
  :disable canonically-ordered-p-when-composed-form-p)

(defruledl composed-form-p-without-last-when-starter-p
  (implies (and (composed-form-p (append a (list e)) compat ver)
                (starter-p e ver))
           (composed-form-p a compat ver))
  :enable composed-form-p
  :use ((:instance composed-form-of-parts-when-starter-p
                   (c e)
                   (b nil))
        (:instance composed-not-no-listp-of-parts-when-composed-form-p-of-append
                   (b (list e))))
  :disable composed-not-no-listp-of-parts-when-composed-form-p-of-append)

;; When the last code point is a non-starter,
;; and so are all the other ones.

(defruledl composed-form-p-without-last-when-non-starter-listp
  (implies (and (composed-form-p (append a (list e)) compat ver)
                (non-starter-listp a ver))
           (composed-form-p a compat ver))
  :enable composed-form-p
  :use ((:instance composed-form-of-append-when-non-starters-first
                   (m a)
                   (r nil))
        (:instance composed-not-no-listp-of-parts-when-composed-form-p-of-append
                   (b (list e)))
        (:instance canonically-ordered-p-of-parts-when-composed-form-p-of-append
                   (b (list e))))
  :disable (composed-not-no-listp-of-parts-when-composed-form-p-of-append
            canonically-ordered-p-of-parts-when-composed-form-p-of-append))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A list, a starter, non-starters, and a non-starter E:
;; if the whole is its own composed form,
;; so is the whole without E.

(defruledl composed-form-p-of-append-of-cons-without-last-non-starter
  (implies (and (code-point-p e)
                (starter-p c ver)
                (non-starter-listp m ver)
                (non-starter-p e ver)
                (composed-form-p (append a (cons c (append m (list e))))
                                 compat
                                 ver))
           (composed-form-p (append a (cons c m)) compat ver))
  :enable (composed-form-p
           composed-form-of-append-of-cons-when-starter-p
           undecomposable-p-when-composed-not-no-p-and-non-starter-p)
  :use ((:instance composed-form-of-parts-when-starter-p
                   (b (append m (list e))))
        (:instance composed-form-of-append-of-cons-not-crossing
                   (b (append m (list e))))
        (:instance composed-form-p-of-cons-without-last-non-starter)
        (:instance composed-not-no-listp-when-composed-form-p
                   (cps (append a (cons c (append m (list e)))))))
  :disable composed-not-no-listp-when-composed-form-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A list that is its own composed form, without its last code point,
;; is its own composed form: the remaining case,
;; when the last code point is a non-starter and there is a starter before it.

(defrulel append-of-cons-of-car-and-append-of-cdr
  (implies (consp y)
           (equal (append x (cons (car y) (append (cdr y) z)))
                  (append (append x y) z)))
  :rule-classes nil
  :expand (append y z))

(defrulel append-of-before-last-starter-and-more
  (implies (not (non-starter-listp a ver))
           (equal (append (before-last-starter a ver)
                          (cons (car (from-last-starter a ver))
                                (append (cdr (from-last-starter a ver)) z)))
                  (append (code-point-list-fix a) z)))
  :use ((:instance append-of-cons-of-car-and-append-of-cdr
                   (x (before-last-starter a ver))
                   (y (from-last-starter a ver)))
        (:instance from-last-starter-when-not-non-starter-listp
                   (cps a)))
  :disable from-last-starter-when-not-non-starter-listp)

(defruledl composed-form-p-without-last-when-starter-before
  (implies (and (code-point-p e)
                (composed-form-p (append a (list e)) compat ver)
                (not (starter-p e ver))
                (not (non-starter-listp a ver)))
           (composed-form-p a compat ver))
  :use ((:instance composed-form-p-of-append-of-cons-without-last-non-starter
                   (a (before-last-starter a ver))
                   (c (car (from-last-starter a ver)))
                   (m (cdr (from-last-starter a ver))))
        (:instance append-of-cons-of-car-and-append-of-cdr
                   (x (before-last-starter a ver))
                   (y (from-last-starter a ver))
                   (z nil))
        (:instance from-last-starter-when-not-non-starter-listp
                   (cps a)))
  :enable non-starter-p
  :disable from-last-starter-when-not-non-starter-listp)

(defruledl composed-form-p-without-last
  (implies (composed-form-p (append a (list e)) compat ver)
           (composed-form-p a compat ver))
  :use ((:instance composed-form-p-without-last-when-starter-p
                   (e (code-point-fix e)))
        (:instance composed-form-p-without-last-when-non-starter-listp
                   (e (code-point-fix e)))
        (:instance composed-form-p-without-last-when-starter-before
                   (e (code-point-fix e)))
        (:instance composed-form-p-code-point-list-equiv-congruence-on-cps
                   (cps (append a (list e)))
                   (cps-equiv (append a (list (code-point-fix e)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; If two lists, one after the other, make up a list
;; that is its own composed form,
;; each of the two is its own composed form.

(defruledl composed-form-p-of-second-when-append
  (implies (composed-form-p (append a b) compat ver)
           (composed-form-p b compat ver))
  :induct (len a)
  :enable (len
           append)
  :hints ('(:use (:instance composed-form-p-of-cdr
                            (cps (append a b))))))

(defrulel len-of-without-last
  (implies (consp x)
           (equal (len (without-last x))
                  (- (len x) 1)))
  :induct (without-last x)
  :enable (without-last
           len))

(local
 (define without-last-induct-on-list ((x true-listp))
   (if (consp x)
       (without-last-induct-on-list (without-last x))
     nil)
   :measure (len x)
   :hooks nil))

(defruledl composed-form-p-of-first-when-append-and-true-listp
  (implies (and (true-listp b)
                (composed-form-p (append a b) compat ver))
           (composed-form-p a compat ver))
  :induct (without-last-induct-on-list b)
  :enable without-last-induct-on-list
  :hints ('(:use ((:instance composed-form-p-without-last
                             (a (append a (without-last b)))
                             (e (last-element b)))
                  (:instance append-of-without-last-and-last-element
                             (x b)))
            :in-theory (disable append-of-without-last-and-last-element))))

(defruledl composed-form-p-of-first-when-append
  (implies (composed-form-p (append a b) compat ver)
           (composed-form-p a compat ver))
  :use ((:instance composed-form-p-of-first-when-append-and-true-listp
                   (b (code-point-list-fix b)))
        (:instance composed-form-p-code-point-list-equiv-congruence-on-cps
                   (cps (append a b))
                   (cps-equiv (append a (code-point-list-fix b))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A list is in NFC, or in NFKC, when it is its own composed form.

(defruledl nfc-memberp-is-composed-form-p
  (equal (nfc-memberp cps ver)
         (composed-form-p cps nil ver))
  :enable (nfc-memberp
           composed-form-p
           nfc-is-composed-form))

(defruledl nfkc-memberp-is-composed-form-p
  (equal (nfkc-memberp cps ver)
         (composed-form-p cps t ver))
  :enable (nfkc-memberp
           composed-form-p
           nfkc-is-composed-form))

;; The empty list is in each of the four forms.

(defrulel nfd-memberp-when-not-consp
  (implies (not (consp cps))
           (nfd-memberp cps ver))
  :enable (nfd-memberp-alt-def
           canonically-ordered-p))

(defrulel nfkd-memberp-when-not-consp
  (implies (not (consp cps))
           (nfkd-memberp cps ver))
  :enable (nfkd-memberp-alt-def
           canonically-ordered-p))

(defrulel nfc-memberp-when-not-consp
  (implies (not (consp cps))
           (nfc-memberp cps ver))
  :enable nfc-memberp-is-composed-form-p)

(defrulel nfkc-memberp-when-not-consp
  (implies (not (consp cps))
           (nfkc-memberp cps ver))
  :enable nfkc-memberp-is-composed-form-p)

;; A list as its first code points followed by the rest.

(defruledl append-of-take-and-nthcdr-when-within
  (implies (<= (nfix n) (len cps))
           (equal (append (take n cps) (nthcdr n cps))
                  cps))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection normalization-substrings-theorems
  :short "Theorems: every part of a list that is in a normalization form
          is in that form."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see normalization-substrings).
     There are three theorems for each of the four forms:
     for two lists, one after the other, that make up a list in the form;
     for the first code points of a list in the form;
     and for the rest of a list in the form after its first code points.
     The theorems about two lists are stored
     as forward chaining rules."))

  ;; Normalization Form D.

  (defrule nfd-memberp-of-parts-of-append
    (implies (nfd-memberp (append cps1 cps2) ver)
             (and (nfd-memberp cps1 ver)
                  (nfd-memberp cps2 ver)))
    :rule-classes :forward-chaining
    :enable nfd-memberp-alt-def)

  (defrule nfd-memberp-of-take
    (implies (and (nfd-memberp cps ver)
                  (<= (nfix n) (len cps)))
             (nfd-memberp (take n cps) ver))
    :use ((:instance nfd-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfd-memberp-of-parts-of-append)

  (defrule nfd-memberp-of-nthcdr
    (implies (nfd-memberp cps ver)
             (nfd-memberp (nthcdr n cps) ver))
    :cases ((<= (nfix n) (len cps)))
    :use ((:instance nfd-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfd-memberp-of-parts-of-append)

  ;; Normalization Form KD.

  (defrule nfkd-memberp-of-parts-of-append
    (implies (nfkd-memberp (append cps1 cps2) ver)
             (and (nfkd-memberp cps1 ver)
                  (nfkd-memberp cps2 ver)))
    :rule-classes :forward-chaining
    :enable nfkd-memberp-alt-def)

  (defrule nfkd-memberp-of-take
    (implies (and (nfkd-memberp cps ver)
                  (<= (nfix n) (len cps)))
             (nfkd-memberp (take n cps) ver))
    :use ((:instance nfkd-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfkd-memberp-of-parts-of-append)

  (defrule nfkd-memberp-of-nthcdr
    (implies (nfkd-memberp cps ver)
             (nfkd-memberp (nthcdr n cps) ver))
    :cases ((<= (nfix n) (len cps)))
    :use ((:instance nfkd-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfkd-memberp-of-parts-of-append)

  ;; Normalization Form C.

  (defrule nfc-memberp-of-parts-of-append
    (implies (nfc-memberp (append cps1 cps2) ver)
             (and (nfc-memberp cps1 ver)
                  (nfc-memberp cps2 ver)))
    :rule-classes :forward-chaining
    :enable nfc-memberp-is-composed-form-p
    :use ((:instance composed-form-p-of-first-when-append
                     (a cps1)
                     (b cps2)
                     (compat nil))
          (:instance composed-form-p-of-second-when-append
                     (a cps1)
                     (b cps2)
                     (compat nil))))

  (defrule nfc-memberp-of-take
    (implies (and (nfc-memberp cps ver)
                  (<= (nfix n) (len cps)))
             (nfc-memberp (take n cps) ver))
    :use ((:instance nfc-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfc-memberp-of-parts-of-append)

  (defrule nfc-memberp-of-nthcdr
    (implies (nfc-memberp cps ver)
             (nfc-memberp (nthcdr n cps) ver))
    :cases ((<= (nfix n) (len cps)))
    :use ((:instance nfc-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfc-memberp-of-parts-of-append)

  ;; Normalization Form KC.

  (defrule nfkc-memberp-of-parts-of-append
    (implies (nfkc-memberp (append cps1 cps2) ver)
             (and (nfkc-memberp cps1 ver)
                  (nfkc-memberp cps2 ver)))
    :rule-classes :forward-chaining
    :enable nfkc-memberp-is-composed-form-p
    :use ((:instance composed-form-p-of-first-when-append
                     (a cps1)
                     (b cps2)
                     (compat t))
          (:instance composed-form-p-of-second-when-append
                     (a cps1)
                     (b cps2)
                     (compat t))))

  (defrule nfkc-memberp-of-take
    (implies (and (nfkc-memberp cps ver)
                  (<= (nfix n) (len cps)))
             (nfkc-memberp (take n cps) ver))
    :use ((:instance nfkc-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfkc-memberp-of-parts-of-append)

  (defrule nfkc-memberp-of-nthcdr
    (implies (nfkc-memberp cps ver)
             (nfkc-memberp (nthcdr n cps) ver))
    :cases ((<= (nfix n) (len cps)))
    :use ((:instance nfkc-memberp-of-parts-of-append
                     (cps1 (take n cps))
                     (cps2 (nthcdr n cps)))
          append-of-take-and-nthcdr-when-within)
    :disable nfkc-memberp-of-parts-of-append))
