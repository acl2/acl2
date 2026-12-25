; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "expansion-factors")
(include-book "normalization-inert")

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ nfc-text-expansion
  :parents (expansion-factors)
  :short "Normalization Form C makes no text more than three times as long,
          in code points, in UTF-8 and in UTF-16."
  :long
  (xdoc::topstring
   (xdoc::p
    "[Stability, Property Value Stability] promises that
     Normalization Form C (NFC) makes no text
     more than three times as long,
     counted in code units.
     The theorems in @(see normalization-expansion) prove it
     for a text of one code point;
     the theorems here prove it for every text,
     in code points (the code units of UTF-32),
     in the bytes of UTF-8 and in the code units of UTF-16.")
   (xdoc::p
    "Canonical composition replaces two code points by one,
     which is never longer in these three forms than the two together.
     So NFC is never longer than Normalization Form D (NFD),
     which is the canonical decompositions of the code points of the text,
     in canonical order.
     In UTF-8, the canonical decomposition of each code point
     is at most three times as long as the code point.
     In code points and in UTF-16,
     the canonical decompositions of 36 code points
     are four times as long:
     those of U+1F82 GREEK SMALL LETTER ALPHA WITH PSILI AND VARIA
     AND YPOGEGRAMMENI and the like,
     whose decompositions are a Greek vowel and three marks.
     For these, NFC always composes the vowel with the first mark,
     whatever comes after the code point:
     no non-starter of a lower class composes with the vowel,
     and the code points before the vowel do not reach it,
     because it is a starter that does not compose
     with a code point before it.
     So each of them adds at most three to the length of the NFC form.")
   (xdoc::p
    "The facts about each code point and each pair that composes
     are proved by checking them on every code point, for each version;
     so adding a version checks them for that version."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel fix-when-acl2-numberp
  (implies (acl2-numberp x)
           (equal (fix x) x))
  :enable fix)

; The length of a code point in code points, in UTF-8 or in UTF-16,
; and of a list of code points.

(local
 (define weight ((kind keywordp) (cp code-point-p))
   :returns (n natp :rule-classes :type-prescription)
   (case kind
     (:utf-8 (utf-8-length cp))
     (:utf-16 (utf-16-length cp))
     (otherwise 1))
   :hooks nil))

(defrulel weight-of-code-point-fix
  (equal (weight kind (code-point-fix cp))
         (weight kind cp))
  :enable weight)

(defrulel posp-of-weight
  (posp (weight kind cp))
  :rule-classes :type-prescription
  :enable weight)

(local
 (define weights ((kind keywordp) (cps code-point-listp))
   :returns (n natp :rule-classes :type-prescription)
   (if (endp cps)
       0
     (+ (weight kind (car cps))
        (weights kind (cdr cps))))
   :hooks nil))

(defrulel weights-of-cons
  (equal (weights kind (cons cp cps))
         (+ (weight kind cp) (weights kind cps)))
  :enable weights)

(defrulel weights-when-not-consp
  (implies (not (consp cps))
           (equal (weights kind cps) 0))
  :enable weights)

(defrulel weights-of-append
  (equal (weights kind (append cps1 cps2))
         (+ (weights kind cps1) (weights kind cps2)))
  :induct (len cps1)
  :enable len)

(defrulel weights-of-rev
  (equal (weights kind (rev cps))
         (weights kind cps))
  :induct (len cps)
  :enable (len rev))

(defrulel weights-of-code-point-list-fix
  (equal (weights kind (code-point-list-fix cps))
         (weights kind cps))
  :induct (len cps)
  :enable len)

(defrulel weights-of-canonical-order-insert
  (equal (weights kind (canonical-order-insert cp cps ver))
         (+ (weight kind cp) (weights kind cps)))
  :induct (canonical-order-insert cp cps ver)
  :enable canonical-order-insert)

(defrulel weights-of-canonical-order
  (equal (weights kind (canonical-order cps ver))
         (weights kind cps))
  :induct (canonical-order cps ver)
  :enable canonical-order)

(defrulel weights-of-decompose
  (equal (weights kind (decompose (cons cp cps) compat ver))
         (+ (weights kind (decomposition cp compat ver))
            (weights kind (decompose cps compat ver))))
  :expand ((decompose (cons cp cps) compat ver)))

(defrulel weights-is-len
  (equal (weights :code-points cps)
         (len cps))
  :induct (len cps)
  :enable (len weight))

(defrulel weights-is-utf-8-list-length
  (equal (weights :utf-8 cps)
         (utf-8-list-length cps))
  :induct (len cps)
  :enable (len weight utf-8-list-length))

(defrulel weights-is-utf-16-list-length
  (equal (weights :utf-16 cps)
         (utf-16-list-length cps))
  :induct (len cps)
  :enable (len weight utf-16-list-length))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The non-starters, of a list, that compose with some code point before them.

(local
 (define non-starter-seconds ((cps code-point-listp) (ver versionp))
   :returns (seconds code-point-listp)
   (cond ((endp cps) nil)
         ((and (not (starter-p (car cps) ver))
               (composes-with-previous-p (car cps) ver))
          (cons (code-point-fix (car cps))
                (non-starter-seconds (cdr cps) ver)))
         (t (non-starter-seconds (cdr cps) ver)))
   :hooks nil))

(defrulel member-equal-of-non-starter-seconds
  (implies (and (code-point-listp cps)
                (member-equal cp cps)
                (not (starter-p cp ver))
                (composes-with-previous-p cp ver))
           (member-equal cp (non-starter-seconds cps ver)))
  :induct (len cps)
  :enable (non-starter-seconds member-equal len))

; None of the non-starters of a list whose classes are below a bound
; composes with a code point.

(local
 (define no-composition-below-p ((starter code-point-p)
                                 (bound natp)
                                 (marks code-point-listp)
                                 (ver versionp))
   :returns (yes/no booleanp)
   (or (endp marks)
       (and (or (<= (lnfix bound)
                    (canonical-combining-class (car marks) ver))
                (not (composition starter (car marks) ver)))
            (no-composition-below-p starter bound (cdr marks) ver)))
   :hooks nil))

(defrulel not-composition-when-no-composition-below-p
  (implies (and (no-composition-below-p starter bound marks ver)
                (member-equal mark marks)
                (< (canonical-combining-class mark ver) (nfix bound)))
           (not (composition starter mark ver)))
  :induct (len marks)
  :enable (no-composition-below-p member-equal len nfix))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel not-composition-when-no-composition-below-p-of-seconds
  (implies (and (no-composition-below-p starter
                                        bound
                                        (non-starter-seconds
                                         (all-code-points) ver)
                                        ver)
                (not (starter-p mark ver))
                (< (canonical-combining-class mark ver) (nfix bound)))
           (not (composition starter mark ver)))
  :cases ((composes-with-previous-p mark ver))
  :enable composition-when-not-composes-with-previous-p
  :disable not-composition-when-no-composition-below-p
  :use (:instance not-composition-when-no-composition-below-p
                  (marks (non-starter-seconds (all-code-points) ver))
                  (mark (code-point-fix mark))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Whether the canonical decomposition of a code point is more than three
; times as long as the code point.

(local
 (define four-p ((kind keywordp) (cp code-point-p) (ver versionp))
   :returns (yes/no booleanp)
   (> (weights kind (decomposition cp nil ver))
      (* 3 (weight kind cp)))
   :hooks nil))

; What we check on every code point, for each version:
; a code point that is the composition of two code points
; is not longer than the two;
; the canonical decomposition of a code point
; that is more than three times as long as the code point
; is a starter that does not compose with any code point before it,
; and a non-starter that composes with it,
; with which it is at least one shorter,
; and with which no non-starter of a lower class composes,
; and the decomposition is then at most three times as long plus one.

(local
 (define expansion-ok ((cp code-point-p)
                       (kind keywordp)
                       (ver versionp)
                       (marks code-point-listp))
   :returns (yes/no booleanp)
   (b* (((mv canonical mapping) (decomposition-mapping cp ver))
        (cps (decomposition cp nil ver))
        (starter (car cps))
        (mark (if (consp (cdr cps)) (cadr cps) 0))
        (composite (composition starter mark ver)))
     (and (or (not canonical)
              (not (equal (len mapping) 2))
              (<= (weight kind cp)
                  (+ (weight kind (first mapping))
                     (weight kind (second mapping)))))
          (or (not (four-p kind cp ver))
              (and (consp (cdr cps))
                   (starter-p starter ver)
                   (not (composes-with-previous-p starter ver))
                   (not (starter-p mark ver))
                   (if composite
                       (< (weight kind composite)
                          (+ (weight kind starter)
                             (weight kind mark)))
                     nil)
                   (no-composition-below-p
                    starter
                    (canonical-combining-class mark ver)
                    marks
                    ver)
                   (<= (weights kind cps)
                       (+ 1 (* 3 (weight kind cp))))))))
   :hooks nil))

(local
 (define expansions-ok ((cp code-point-p)
                        (ver versionp)
                        (marks code-point-listp))
   :returns (yes/no booleanp)
   (and (expansion-ok cp :code-points ver marks)
        (expansion-ok cp :utf-8 ver marks)
        (expansion-ok cp :utf-16 ver marks)
        (not (four-p :utf-8 cp ver)))
   :hooks nil))

(local
 (std::deflist expansions-ok-listp (x ver marks)
   :guard (and (code-point-listp x)
               (versionp ver)
               (code-point-listp marks))
   (expansions-ok x ver marks)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel expansions-ok-listp-of-all-code-points
  (b* ((ver (version-fix ver)))
    (expansions-ok-listp (all-code-points)
                         ver
                         (non-starter-seconds (all-code-points) ver)))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable expansions-ok-listp-of-cons)

(defrulel expansions-ok-holds
  (b* ((cp (code-point-fix cp))
       (ver (version-fix ver)))
    (expansions-ok cp ver (non-starter-seconds (all-code-points) ver)))
  :rule-classes nil
  :use (:instance
        expansions-ok-when-member-equal-of-expansions-ok-listp
        (acl2::a (code-point-fix cp))
        (x (all-code-points))
        (ver (version-fix ver))
        (marks (non-starter-seconds (all-code-points) (version-fix ver)))))

(defrulel non-starter-seconds-of-version-fix
  (equal (non-starter-seconds cps (version-fix ver))
         (non-starter-seconds cps ver))
  :induct (len cps)
  :enable (non-starter-seconds len))

(defrulel no-composition-below-p-of-version-fix
  (equal (no-composition-below-p starter bound marks (version-fix ver))
         (no-composition-below-p starter bound marks ver))
  :induct (len marks)
  :enable (no-composition-below-p len))

(defrulel four-p-of-code-point-fix-and-version-fix
  (and (equal (four-p kind (code-point-fix cp) ver)
              (four-p kind cp ver))
       (equal (four-p kind cp (version-fix ver))
              (four-p kind cp ver)))
  :enable four-p)

(local
 (define kind-p (kind)
   :returns (yes/no booleanp)
   (and (member-eq kind '(:code-points :utf-8 :utf-16)) t)
   :hooks nil))

(defrulel expansion-ok-holds
  (implies (kind-p kind)
           (b* ((cp (code-point-fix cp))
                (ver (version-fix ver)))
             (expansion-ok cp
                           kind
                           ver
                           (non-starter-seconds (all-code-points) ver))))
  :rule-classes nil
  :use expansions-ok-holds
  :enable (expansions-ok kind-p))

;;;;;;;;;;;;;;;;;;;;

; The facts that the check gives, in forms for the proofs.

(defrulel weight-of-composition
  (implies (and (kind-p kind)
                (composition first second ver))
           (<= (weight kind (composition first second ver))
               (+ (weight kind first) (weight kind second))))
  :rule-classes :linear
  :use (:instance expansion-ok-holds
                  (cp (composition first second ver)))
  :enable expansion-ok)

(defrulel facts-when-four-p
  (b* ((cps (decomposition cp nil ver))
       (starter (car cps))
       (mark (cadr cps)))
    (implies (and (kind-p kind)
                  (four-p kind cp ver))
             (and (consp (cdr cps))
                  (starter-p starter ver)
                  (not (composes-with-previous-p starter ver))
                  (not (starter-p mark ver))
                  (composition starter mark ver)
                  (< (weight kind (composition starter mark ver))
                     (+ (weight kind starter) (weight kind mark)))
                  (no-composition-below-p
                   starter
                   (canonical-combining-class mark ver)
                   (non-starter-seconds (all-code-points) ver)
                   ver)
                  (<= (weights kind cps)
                      (+ 1 (* 3 (weight kind cp)))))))
  :rule-classes nil
  :use expansion-ok-holds
  :enable expansion-ok)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Canonical composition does not make a list longer.

(defrulel weights-of-canonical-compose-from-starter
  (implies (kind-p kind)
           (<= (weights kind (canonical-compose-from-starter starter
                                                            pending
                                                            last-ccc
                                                            cps
                                                            ver))
               (+ (weight kind starter)
                  (weights kind pending)
                  (weights kind cps))))
  :rule-classes :linear
  :induct (canonical-compose-from-starter starter pending last-ccc cps ver)
  :enable canonical-compose-from-starter)

(defrulel weights-of-canonical-compose
  (implies (kind-p kind)
           (<= (weights kind (canonical-compose cps ver))
               (weights kind cps)))
  :rule-classes :linear
  :induct (canonical-compose cps ver)
  :enable canonical-compose)

;;;;;;;;;;;;;;;;;;;;

; A non-starter goes after the non-starters of lower classes
; at the start of a list.

(local
 (define lower-prefix ((cp code-point-p) (cps code-point-listp) (ver versionp))
   :returns (marks code-point-listp)
   (if (or (endp cps)
           (starter-p (car cps) ver)
           (<= (canonical-combining-class cp ver)
               (canonical-combining-class (car cps) ver)))
       nil
     (cons (code-point-fix (car cps))
           (lower-prefix cp (cdr cps) ver)))
   :hooks nil))

(local
 (define lower-rest ((cp code-point-p) (cps code-point-listp) (ver versionp))
   :returns (rest code-point-listp)
   (if (or (endp cps)
           (starter-p (car cps) ver)
           (<= (canonical-combining-class cp ver)
               (canonical-combining-class (car cps) ver)))
       (code-point-list-fix cps)
     (lower-rest cp (cdr cps) ver))
   :hooks nil))

(defrulel lower-prefix-and-rest-of-code-point-fix
  (and (equal (lower-prefix (code-point-fix cp) cps ver)
              (lower-prefix cp cps ver))
       (equal (lower-rest (code-point-fix cp) cps ver)
              (lower-rest cp cps ver)))
  :induct (lower-prefix cp cps ver)
  :enable (lower-prefix lower-rest))

(defrulel canonical-order-insert-in-terms-of-lower-prefix
  (equal (canonical-order-insert cp cps ver)
         (append (lower-prefix cp cps ver)
                 (cons (code-point-fix cp)
                       (lower-rest cp cps ver))))
  :induct (canonical-order-insert cp cps ver)
  :enable (canonical-order-insert lower-prefix lower-rest starter-p))

(defrulel weights-of-lower-prefix-and-rest
  (equal (+ (weights kind (lower-prefix cp cps ver))
            (weights kind (lower-rest cp cps ver)))
         (weights kind cps))
  :induct (lower-prefix cp cps ver)
  :enable (lower-prefix lower-rest))

; The non-starters of a list have classes below a bound.

(local
 (define lower-non-starters-p ((cps code-point-listp)
                               (bound natp)
                               (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (and (not (starter-p (car cps) ver))
            (< (canonical-combining-class (car cps) ver) (lnfix bound))
            (lower-non-starters-p (cdr cps) bound ver)))
   :hooks nil))

(defrulel lower-non-starters-p-of-lower-prefix
  (lower-non-starters-p (lower-prefix cp cps ver)
                        (canonical-combining-class cp ver)
                        ver)
  :induct (lower-prefix cp cps ver)
  :enable (lower-prefix lower-non-starters-p nfix))

;;;;;;;;;;;;;;;;;;;;

; When a starter composes with a non-starter
; after non-starters of lower classes that do not compose with it,
; canonical composition makes the list shorter by at least one.

(local
 (defun shorter-induct (pending last-ccc marks ver)
   (declare (xargs :measure (len marks)
                   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
                   :verify-guards nil))
   (if (endp marks)
       (list pending last-ccc)
     (shorter-induct (cons (car marks) pending)
                     (canonical-combining-class (car marks) ver)
                     (cdr marks)
                     ver))))

(defrulel weights-of-canonical-compose-from-starter-when-composing
  (implies (and (kind-p kind)
                (code-point-listp pending)
                (natp last-ccc)
                (code-point-listp marks)
                (lower-non-starters-p marks
                                      (canonical-combining-class mark ver)
                                      ver)
                (no-composition-below-p
                 starter
                 (canonical-combining-class mark ver)
                 (non-starter-seconds (all-code-points) ver)
                 ver)
                (or (endp pending)
                    (< last-ccc (canonical-combining-class mark ver)))
                (composition starter mark ver)
                (< (weight kind (composition starter mark ver))
                   (+ (weight kind starter) (weight kind mark))))
           (<= (weights kind (canonical-compose-from-starter
                              starter
                              pending
                              last-ccc
                              (append marks (cons mark rest))
                              ver))
               (+ -1
                  (weight kind starter)
                  (weights kind pending)
                  (weights kind marks)
                  (weight kind mark)
                  (weights kind rest))))
  :rule-classes nil
  :induct (shorter-induct pending last-ccc marks ver)
  :enable (lower-non-starters-p starter-p nfix)
  :expand ((:free (pending last-ccc rest)
            (canonical-compose-from-starter starter
                                            pending
                                            last-ccc
                                            (cons mark rest)
                                            ver))
           (:free (pending last-ccc rest)
            (canonical-compose-from-starter starter
                                            pending
                                            last-ccc
                                            (cons (car marks) rest)
                                            ver))
           (append marks (cons mark rest))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; NFC of a list that starts with a code point whose decomposition
; is more than three times as long.

(defrulel canonical-compose-of-canonical-order-of-append-when-two
  (implies (and (consp (cdr cps1))
                (starter-p (car cps1) ver)
                (not (starter-p (cadr cps1) ver)))
           (equal (canonical-compose (canonical-order (append cps1 cps2) ver)
                                     ver)
                  (canonical-compose-from-starter
                   (car cps1)
                   nil
                   0
                   (canonical-order-insert
                    (cadr cps1)
                    (canonical-order (append (cddr cps1) cps2) ver)
                    ver)
                   ver)))
  :enable starter-p
  :disable canonical-order-insert-in-terms-of-lower-prefix
  :expand ((append cps1 cps2)
           (append (cdr cps1) cps2)
           (:free (x y) (canonical-order (cons x y) ver))
           (:free (rest)
            (canonical-compose (cons (code-point-fix (car cps1)) rest) ver))
           (:free (rest)
            (canonical-compose (cons (car cps1) rest) ver))))

(defrulel weights-of-nfc-of-cons-when-four-p
  (implies (and (kind-p kind)
                (four-p kind cp ver))
           (<= (weights kind (nfc (cons cp cps) ver))
               (+ (* 3 (weight kind cp))
                  (weights kind (decompose cps nil ver)))))
  :rule-classes nil
  :enable (nfc nfd)
  :expand ((decompose (cons cp cps) nil ver)
           (weights kind (decomposition cp nil ver))
           (weights kind (cdr (decomposition cp nil ver))))
  :use (facts-when-four-p
        (:instance
         weights-of-canonical-compose-from-starter-when-composing
         (starter (car (decomposition cp nil ver)))
         (pending nil)
         (last-ccc 0)
         (mark (cadr (decomposition cp nil ver)))
         (marks (lower-prefix (cadr (decomposition cp nil ver))
                              (canonical-order
                               (append (cddr (decomposition cp nil ver))
                                       (decompose cps nil ver))
                               ver)
                              ver))
         (rest (lower-rest (cadr (decomposition cp nil ver))
                           (canonical-order
                            (append (cddr (decomposition cp nil ver))
                                    (decompose cps nil ver))
                            ver)
                           ver)))))

;;;;;;;;;;;;;;;;;;;;

; The other code points.

(local
 (define four-free-p ((kind keywordp) (cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (and (not (four-p kind (car cps) ver))
            (four-free-p kind (cdr cps) ver)))
   :hooks nil))

(defrulel weights-of-decompose-when-four-free-p
  (implies (four-free-p kind cps ver)
           (<= (weights kind (decompose cps nil ver))
               (* 3 (weights kind cps))))
  :rule-classes :linear
  :induct (len cps)
  :enable (four-free-p four-p len))

(defrulel weights-of-nfc-upper-bound-decompose
  (implies (kind-p kind)
           (<= (weights kind (nfc cps ver))
               (weights kind (decompose cps nil ver))))
  :rule-classes :linear
  :enable (nfc nfd))

(defrulel weights-of-nfc-when-four-free-p
  (implies (and (kind-p kind)
                (four-free-p kind cps ver))
           (<= (weights kind (nfc cps ver))
               (* 3 (weights kind cps))))
  :rule-classes :linear
  :use (weights-of-nfc-upper-bound-decompose
        weights-of-decompose-when-four-free-p)
  :disable (weights-of-nfc-upper-bound-decompose
            weights-of-decompose-when-four-free-p))

(defrulel weights-of-nfc-of-cons-when-four-p-and-four-free-p
  (implies (and (kind-p kind)
                (four-p kind cp ver)
                (four-free-p kind cps ver))
           (<= (weights kind (nfc (cons cp cps) ver))
               (* 3 (+ (weight kind cp)
                       (weights kind cps)))))
  :rule-classes :linear
  :use (weights-of-nfc-of-cons-when-four-p
        weights-of-decompose-when-four-free-p)
  :disable weights-of-decompose-when-four-free-p)

;;;;;;;;;;;;;;;;;;;;

; NFC splits before a code point whose decomposition
; is more than three times as long.

(defrulel nfc-of-append-of-cons-when-four-p
  (implies (and (kind-p kind)
                (four-p kind cp ver))
           (equal (nfc (append cps1 (cons cp cps2)) ver)
                  (append (nfc cps1 ver)
                          (nfc (cons cp cps2) ver))))
  :rule-classes nil
  :enable (nfc
           nfd
           starter-p
           canonical-order-of-append-of-cons-when-starter-p
           canonical-compose-of-append-when-not-composes-with-previous-p)
  :expand ((decompose (cons cp cps2) nil ver)
           (append (decomposition cp nil ver) (decompose cps2 nil ver))
           (canonical-order (cons (car (decomposition cp nil ver))
                                  (append (cdr (decomposition cp nil ver))
                                          (decompose cps2 nil ver)))
                            ver))
  :use facts-when-four-p)

;;;;;;;;;;;;;;;;;;;;

; Splitting a list at the first code point
; whose decomposition is more than three times as long.

(local
 (define four-split ((kind keywordp) (cps code-point-listp) (ver versionp))
   :returns (mv (found booleanp)
                (prefix code-point-listp)
                (four code-point-p)
                (rest code-point-listp))
   (b* (((when (endp cps)) (mv nil nil 0 nil))
        (cp (code-point-fix (car cps)))
        ((when (four-p kind cp ver))
         (mv t nil cp (code-point-list-fix (cdr cps))))
        ((mv found prefix four rest) (four-split kind (cdr cps) ver)))
     (mv found (cons cp prefix) four rest))
   :hooks nil

   ///

   (defrule four-split-parts
     (b* (((mv found prefix four rest) (four-split kind cps ver)))
       (and (four-free-p kind prefix ver)
            (implies (not found)
                     (four-free-p kind cps ver))
            (implies found
                     (and (four-p kind four ver)
                          (equal (append prefix (cons four rest))
                                 (code-point-list-fix cps))
                          (< (len rest) (len cps))))))
     :induct (four-split kind cps ver)
     :enable (four-free-p len))

   (defrule weights-of-four-split-parts
     (b* (((mv found prefix four rest) (four-split kind cps ver)))
       (implies found
                (equal (+ (weights kind prefix)
                          (weight kind four)
                          (weights kind rest))
                       (weights kind cps))))
     :rule-classes :linear
     :induct (four-split kind cps ver))))

(local
 (defun four-induct (kind cps cp ver)
   (declare (xargs :measure (len cps)
                   :hints (("Goal" :in-theory (enable o-p o-finp o<)))
                   :verify-guards nil))
   (b* (((mv found & four rest) (four-split kind cps ver)))
     (if (mbt (and found (< (len rest) (len cps))))
         (four-induct kind rest four ver)
       (list cps cp)))))

; NFC splits where FOUR-SPLIT does.

(defrulel nfc-when-four-split
  (implies (and (mv-nth 0 (four-split kind cps ver))
                (kind-p kind)
                (code-point-listp cps))
           (equal (nfc cps ver)
                  (append (nfc (mv-nth 1 (four-split kind cps ver)) ver)
                          (nfc (cons (mv-nth 2 (four-split kind cps ver))
                                     (mv-nth 3 (four-split kind cps ver)))
                               ver))))
  :use (four-split-parts
        (:instance nfc-of-append-of-cons-when-four-p
                   (cp (mv-nth 2 (four-split kind cps ver)))
                   (cps1 (mv-nth 1 (four-split kind cps ver)))
                   (cps2 (mv-nth 3 (four-split kind cps ver))))))

(defrulel nfc-of-cons-when-four-split
  (implies (and (mv-nth 0 (four-split kind cps ver))
                (kind-p kind)
                (code-point-listp cps))
           (equal (nfc (cons cp cps) ver)
                  (append (nfc (cons cp (mv-nth 1 (four-split kind cps ver)))
                               ver)
                          (nfc (cons (mv-nth 2 (four-split kind cps ver))
                                     (mv-nth 3 (four-split kind cps ver)))
                               ver))))
  :use (four-split-parts
        (:instance nfc-of-append-of-cons-when-four-p
                   (cp (mv-nth 2 (four-split kind cps ver)))
                   (cps1 (cons cp (mv-nth 1 (four-split kind cps ver))))
                   (cps2 (mv-nth 3 (four-split kind cps ver))))))

(defrulel weights-of-nfc-bounds
  (implies (and (kind-p kind)
                (code-point-listp cps))
           (and (<= (weights kind (nfc cps ver))
                    (* 3 (weights kind cps)))
                (implies (four-p kind cp ver)
                         (<= (weights kind (nfc (cons cp cps) ver))
                             (* 3 (+ (weight kind cp)
                                     (weights kind cps)))))))
  :rule-classes nil
  :induct (four-induct kind cps cp ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection nfc-text-expansion-theorems
  :short "Normalization Form C makes no text more than three times as long."
  :long
  (xdoc::topstring
   (xdoc::p
    "The three theorems count the length in code points,
     in the bytes of UTF-8 (see @(tsee utf-8-list-length))
     and in the code units of UTF-16
     (see @(tsee utf-16-list-length)).
     U+FB2C HEBREW LETTER SHIN WITH DAGESH AND SHIN DOT
     reaches the factor in code points and in UTF-16,
     and U+1D160 MUSICAL SYMBOL EIGHTH NOTE in UTF-8:
     see @(see normalization-expansion)."))

  (defrule len-of-nfc-upper-bound
    (<= (len (nfc cps ver))
        (* 3 (len cps)))
    :rule-classes :linear
    :use (:instance weights-of-nfc-bounds
                    (kind :code-points)
                    (cps (code-point-list-fix cps)))
    :enable kind-p)

  (defrule utf-8-list-length-of-nfc-upper-bound
    (<= (utf-8-list-length (nfc cps ver))
        (* 3 (utf-8-list-length cps)))
    :rule-classes :linear
    :use (:instance weights-of-nfc-bounds
                    (kind :utf-8)
                    (cps (code-point-list-fix cps)))
    :enable kind-p)

  (defrule utf-16-list-length-of-nfc-upper-bound
    (<= (utf-16-list-length (nfc cps ver))
        (* 3 (utf-16-list-length cps)))
    :rule-classes :linear
    :use (:instance weights-of-nfc-bounds
                    (kind :utf-16)
                    (cps (code-point-list-fix cps)))
    :enable kind-p))
