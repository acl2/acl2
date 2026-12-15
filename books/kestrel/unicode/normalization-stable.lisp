; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "normalization-form-inert")

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ normalization-stable-code-points
  :parents (normalization)
  :short "The code points that are stable under each normalization form
          [UAX #15, Section 9.1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #15, Section 9.1] calls a code point stable
     under a normalization form
     if the form never affects it,
     so that an implementation can skip over it
     when it normalizes a text or checks whether a text is normalized.
     It lists conditions:
     the code point is a starter,
     and the form does not change it on its own;
     for NFC and NFKC, also,
     it never composes with a character before it or after it,
     and it never changes when another character is added.")
   (xdoc::p
    "We define stability by what it is for:
     a code point is stable under a form if,
     for any two lists of code points,
     the form of the first list, followed by the code point,
     followed by the second list,
     is the form of the first list, followed by the code point,
     followed by the form of the second list
     (see @(tsee nfd-stable-p) and the three functions after it).
     These are four predicates with quantifiers,
     which cannot be executed.
     The theorems in @(see normalization-stable-code-points-theorems)
     say that the stable code points
     are exactly those that are inert under the form
     in the sense of [ICU]
     (see @(see inert-under-normalization-forms)),
     whose definitions are executable.")
   (xdoc::p
    "A code point can be unstable under NFC
     without being the second code point of any pair that composes.
     For example,
     the decomposition of U+16D68 KIRAT RAI VOWEL SIGN AI
     is two times U+16D67 KIRAT RAI VOWEL SIGN E,
     two code points that compose to U+16D68.
     After a U+16D67, the first U+16D67 of the decomposition
     composes with it,
     and the second one is left alone:
     the NFC form of U+16D67 U+16D68 is U+16D68 U+16D67
     (see @(see normalization-stable-code-points-examples))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel code-point-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (code-point-list-fix x) nil))
  :enable code-point-list-fix)

(defrulel canonical-order-insert-when-not-consp
  (implies (not (consp cps))
           (equal (canonical-order-insert cp cps ver)
                  (list (code-point-fix cp))))
  :enable canonical-order-insert)

; Lists of starters and of non-starters.

(local
 (define non-starters-p ((cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (and (not (starter-p (car cps) ver))
            (non-starters-p (cdr cps) ver)))
   :hooks nil))

(defrulel non-starters-p-of-code-point-list-fix
  (equal (non-starters-p (code-point-list-fix cps) ver)
         (non-starters-p cps ver))
  :induct (len cps)
  :enable (non-starters-p len))

; Starters, then non-starters.

(local
 (define starters-then-non-starters-p ((cps code-point-listp) (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (if (starter-p (car cps) ver)
           (starters-then-non-starters-p (cdr cps) ver)
         (non-starters-p (cdr cps) ver)))
   :hooks nil))

(defrulel starters-then-non-starters-p-when-non-starters-p
  (implies (non-starters-p cps ver)
           (starters-then-non-starters-p cps ver))
  :expand ((starters-then-non-starters-p cps ver))
  :enable non-starters-p)

; The classes of the code points of a list are at least a bound.

(local
 (define classes-at-least-p ((cps code-point-listp)
                             (bound natp)
                             (ver versionp))
   :returns (yes/no booleanp)
   (or (endp cps)
       (and (<= (lnfix bound) (canonical-combining-class (car cps) ver))
            (classes-at-least-p (cdr cps) bound ver)))
   :hooks nil))

(defrulel classes-at-least-p-when-canonically-ordered-p
  (implies (and (non-starters-p cps ver)
                (canonically-ordered-p cps ver)
                (or (endp cps)
                    (<= (nfix bound)
                        (canonical-combining-class (car cps) ver))))
           (classes-at-least-p cps bound ver))
  :induct (classes-at-least-p cps bound ver)
  :enable (classes-at-least-p non-starters-p canonically-ordered-p
                              starter-p nfix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Merging two lists by class, the first list first among equal classes.

(local
 (define marks-merge ((cps1 code-point-listp)
                      (cps2 code-point-listp)
                      (ver versionp))
   :returns (cps code-point-listp)
   :measure (+ (len cps1) (len cps2))
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   (b* (((when (endp cps1)) (code-point-list-fix cps2))
        ((when (endp cps2)) (code-point-list-fix cps1))
        ((when (< (canonical-combining-class (car cps2) ver)
                  (canonical-combining-class (car cps1) ver)))
         (cons (code-point-fix (car cps2))
               (marks-merge cps1 (cdr cps2) ver))))
     (cons (code-point-fix (car cps1))
           (marks-merge (cdr cps1) cps2 ver)))
   :hooks nil))

; Canonical ordering of a list depends on its tail only through the
; canonical order of the tail.

(defrulel canonical-order-of-append-of-canonical-order
  (equal (canonical-order (append cps1 (canonical-order cps2 ver)) ver)
         (canonical-order (append cps1 cps2) ver))
  :induct (len cps1)
  :enable (canonical-order len))

; Inserting a non-starter in front of a merge.

(defrulel canonical-order-insert-of-marks-merge
  (implies (and (not (starter-p cp ver))
                (non-starters-p cps2 ver)
                (classes-at-least-p cps1
                                    (canonical-combining-class cp ver)
                                    ver))
           (equal (canonical-order-insert cp (marks-merge cps1 cps2 ver) ver)
                  (marks-merge (cons cp cps1) cps2 ver)))
  :induct (len cps2)
  :enable (canonical-order-insert marks-merge non-starters-p
                                  classes-at-least-p starter-p len nfix)
  :expand ((marks-merge (cons cp cps1) cps2 ver)
           (marks-merge cps1 cps2 ver)
           (canonical-order-insert cp cps1 ver)
           (canonical-order-insert cp (code-point-list-fix cps2) ver)
           (classes-at-least-p cps1 (canonical-combining-class cp ver) ver)))

(defrulel marks-merge-of-cons-of-code-point-fix
  (equal (marks-merge (cons (code-point-fix cp) cps1) cps2 ver)
         (marks-merge (cons cp cps1) cps2 ver))
  :induct (len cps2)
  :enable len
  :expand ((marks-merge (cons (code-point-fix cp) cps1) cps2 ver)
           (marks-merge (cons cp cps1) cps2 ver)))

(defrulel marks-merge-when-not-consp-of-cdr
  (implies (and (syntaxp (symbolp cps1))
                (consp cps1)
                (not (consp (cdr cps1))))
           (equal (marks-merge cps1 cps2 ver)
                  (marks-merge (list (car cps1)) cps2 ver)))
  :induct (len cps2)
  :enable len
  :expand ((marks-merge cps1 cps2 ver)
           (marks-merge (list (car cps1)) cps2 ver)
           (marks-merge (cdr cps1) cps2 ver)
           (marks-merge nil cps2 ver)))

(defrulel canonical-order-insert-of-car-when-not-consp-of-cdr
  (implies (and (consp cps1)
                (not (consp (cdr cps1)))
                (not (starter-p (car cps1) ver))
                (non-starters-p cps2 ver))
           (equal (canonical-order-insert (car cps1) cps2 ver)
                  (marks-merge cps1 cps2 ver)))
  :use (:instance canonical-order-insert-of-marks-merge
                  (cp (car cps1))
                  (cps1 nil))
  :disable canonical-order-insert-of-marks-merge
  :enable classes-at-least-p
  :expand ((marks-merge nil cps2 ver)))

(defrulel canonical-order-of-append-when-merge
  (implies (and (starters-then-non-starters-p cps1 ver)
                (canonically-ordered-p cps1 ver)
                (non-starters-p cps2 ver)
                (canonically-ordered-p cps2 ver))
           (equal (canonical-order (append cps1 cps2) ver)
                  (marks-merge cps1 cps2 ver)))
  :induct (len cps1)
  :enable (canonical-order starters-then-non-starters-p
                           canonically-ordered-p-of-cdr
                           starter-p
                           acl2::cons-car-cdr
                           nfix
                           len)
  :expand ((marks-merge cps1 cps2 ver)
           (:free (x) (marks-merge (cons x (cdr cps1)) cps2 ver))
           (marks-merge (list (car cps1)) cps2 ver)
           (marks-merge nil cps2 ver)
           (canonically-ordered-p cps1 ver)
           (non-starters-p (cdr cps1) ver)
           (canonical-order-insert (car cps1) (cdr cps1) ver)
           (code-point-list-fix cps1)))

(defrulel non-starters-p-of-canonical-order-insert
  (implies (and (not (starter-p cp ver))
                (non-starters-p cps ver))
           (non-starters-p (canonical-order-insert cp cps ver) ver))
  :induct (canonical-order-insert cp cps ver)
  :enable (canonical-order-insert non-starters-p starter-p))

(defrulel non-starters-p-of-canonical-order
  (implies (non-starters-p cps ver)
           (non-starters-p (canonical-order cps ver) ver))
  :induct (canonical-order cps ver)
  :enable (canonical-order non-starters-p))

(defrulel non-starters-p-of-append
  (equal (non-starters-p (append cps1 cps2) ver)
         (and (non-starters-p cps1 ver)
              (non-starters-p cps2 ver)))
  :induct (len cps1)
  :enable (non-starters-p len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The non-starters at the start of a list, and the rest of the list,
; which is empty or starts with a starter.

(local
 (define leading-non-starters ((cps code-point-listp) (ver versionp))
   :returns (marks code-point-listp)
   (if (or (endp cps)
           (starter-p (car cps) ver))
       nil
     (cons (code-point-fix (car cps))
           (leading-non-starters (cdr cps) ver)))
   :hooks nil))

(local
 (define after-leading-non-starters ((cps code-point-listp) (ver versionp))
   :returns (rest code-point-listp)
   (if (or (endp cps)
           (starter-p (car cps) ver))
       (code-point-list-fix cps)
     (after-leading-non-starters (cdr cps) ver))
   :hooks nil))

(defrulel append-of-leading-non-starters-and-after
  (equal (append (leading-non-starters cps ver)
                 (after-leading-non-starters cps ver))
         (code-point-list-fix cps))
  :induct (leading-non-starters cps ver)
  :enable (leading-non-starters after-leading-non-starters))

(defrulel non-starters-p-of-leading-non-starters
  (non-starters-p (leading-non-starters cps ver) ver)
  :induct (leading-non-starters cps ver)
  :enable (leading-non-starters non-starters-p))

(defrulel starter-p-of-car-of-after-leading-non-starters
  (implies (consp (after-leading-non-starters cps ver))
           (starter-p (car (after-leading-non-starters cps ver)) ver))
  :induct (after-leading-non-starters cps ver)
  :enable after-leading-non-starters)

; Canonical ordering of a list that starts with non-starters
; and whose rest is empty or starts with a starter.

(defrulel canonical-order-of-append-when-not-consp
  (implies (not (consp rest))
           (equal (canonical-order (append cps rest) ver)
                  (canonical-order cps ver)))
  :induct (len cps)
  :enable (canonical-order len))

(defrulel canonical-order-of-append-when-rest-starts-with-starter
  (implies (or (not (consp rest))
               (starter-p (car rest) ver))
           (equal (canonical-order (append cps rest) ver)
                  (append (canonical-order cps ver)
                          (canonical-order rest ver))))
  :cases ((consp rest))
  :enable (canonical-order
           starter-p
           canonical-order-of-append-of-cons-when-starter-p)
  :expand ((canonical-order rest ver)))

; Canonical composition leaves the non-starters at the start of a list.

(defrulel canonical-compose-of-append-when-non-starters-p
  (implies (non-starters-p marks ver)
           (equal (canonical-compose (append marks rest) ver)
                  (append (code-point-list-fix marks)
                          (canonical-compose rest ver))))
  :induct (len marks)
  :enable (canonical-compose non-starters-p starter-p len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Composing a starter with each code point of a list in turn.

(local
 (define composes-chain-p ((starter code-point-p)
                           (cps code-point-listp)
                           (ver versionp))
   :returns (yes/no booleanp)
   (b* (((when (endp cps)) t)
        (composite (composition starter (car cps) ver)))
     (and (if composite t nil)
          (composes-chain-p composite (cdr cps) ver)))
   :measure (len cps)
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   :hooks nil))

(local
 (define compose-all ((starter code-point-p)
                      (cps code-point-listp)
                      (ver versionp))
   :returns (composite code-point-p)
   (b* ((starter (code-point-fix starter))
        ((when (endp cps)) starter)
        (composite (composition starter (car cps) ver)))
     (if composite
         (compose-all composite (cdr cps) ver)
       starter))
   :measure (len cps)
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   :hooks nil))

; The same, for the code points of the list whose classes are at most a bound,
; which are a prefix of the list if it is in canonical order
; and its starters come first.

(local
 (define compose-upto ((starter code-point-p)
                       (cps code-point-listp)
                       (bound natp)
                       (ver versionp))
   :returns (composite code-point-p)
   (b* ((starter (code-point-fix starter))
        ((when (endp cps)) starter)
        ((when (< (lnfix bound) (canonical-combining-class (car cps) ver)))
         starter)
        (composite (composition starter (car cps) ver)))
     (if composite
         (compose-upto composite (cdr cps) bound ver)
       starter))
   :measure (len cps)
   :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
   :hooks nil))

; No code point of a list composes with what the starter has become
; when the code points of the other list of a class at most its own
; have composed with it.

(local
 (define chain-avoids-p ((starter code-point-p)
                         (cps code-point-listp)
                         (marks code-point-listp)
                         (ver versionp))
   :returns (yes/no booleanp)
   (or (endp marks)
       (and (not (composition
                  (compose-upto starter
                                cps
                                (canonical-combining-class (car marks) ver)
                                ver)
                  (car marks)
                  ver))
            (chain-avoids-p starter cps (cdr marks) ver)))
   :hooks nil))

(defrulel chain-avoids-p-of-composition
  (implies (and (consp cps)
                (composition starter (car cps) ver)
                (classes-at-least-p marks
                                    (canonical-combining-class (car cps) ver)
                                    ver))
           (equal (chain-avoids-p (composition starter (car cps) ver)
                                  (cdr cps)
                                  marks
                                  ver)
                  (chain-avoids-p starter cps marks ver)))
  :induct (len marks)
  :enable (chain-avoids-p classes-at-least-p len nfix)
  :expand ((:free (bound) (compose-upto starter cps bound ver))))

;;;;;;;;;;;;;;;;;;;;

; Canonical composition from a starter on, through the merge of
; the code points that compose with it one after the other
; and of non-starters that compose with none of the starters it becomes,
; when the composite at the end composes with no code point after it.

(local
 (defun merge-induct (starter pending last-ccc cps marks ver)
   (declare (xargs :measure (+ (len cps) (len marks))
                   :hints (("Goal" :in-theory (enable len fix o-p o-finp o<)))
                   :verify-guards nil))
   (cond ((endp cps) (list starter pending last-ccc marks))
         ((and (consp marks)
               (< (canonical-combining-class (car marks) ver)
                  (canonical-combining-class (car cps) ver)))
          (merge-induct starter
                        (cons (car marks) pending)
                        (canonical-combining-class (car marks) ver)
                        cps
                        (cdr marks)
                        ver))
         (t (merge-induct (composition starter (car cps) ver)
                          pending
                          last-ccc
                          (cdr cps)
                          marks
                          ver)))))

(defrulel canonical-compose-from-starter-of-append-of-marks-merge
  (implies (and (code-point-listp pending)
                (natp last-ccc)
                (code-point-listp marks)
                (starters-then-non-starters-p cps ver)
                (canonically-ordered-p cps ver)
                (non-starters-p marks ver)
                (canonically-ordered-p marks ver)
                (composes-chain-p starter cps ver)
                (chain-avoids-p starter cps marks ver)
                (or (endp pending)
                    (endp cps)
                    (< (nfix last-ccc)
                       (canonical-combining-class (car cps) ver)))
                (not (composes-with-following-p
                      (compose-all starter cps ver) ver)))
           (equal (canonical-compose-from-starter
                   starter
                   pending
                   last-ccc
                   (append (marks-merge cps marks ver) rest)
                   ver)
                  (cons (compose-all starter cps ver)
                        (append (rev (code-point-list-fix pending))
                                (append (code-point-list-fix marks)
                                        (canonical-compose rest ver))))))
  :induct (merge-induct starter pending last-ccc cps marks ver)
  :enable (marks-merge
           compose-all
           composes-chain-p
           chain-avoids-p
           compose-upto
           starters-then-non-starters-p
           non-starters-p
           canonically-ordered-p-of-cdr
           canonical-compose-from-starter-when-not-composes-with-following-p
           starter-p
           nfix)
  :expand ((:free (starter pending last-ccc rest)
            (canonical-compose-from-starter starter pending last-ccc
                                            (cons (code-point-fix (car cps))
                                                  rest)
                                            ver))
           (:free (starter pending last-ccc rest)
            (canonical-compose-from-starter starter pending last-ccc
                                            (cons (code-point-fix (car marks))
                                                  rest)
                                            ver))
           (:free (starter pending last-ccc rest)
            (canonical-compose-from-starter starter pending last-ccc
                                            (cons (car cps) rest)
                                            ver))
           (:free (starter pending last-ccc rest)
            (canonical-compose-from-starter starter pending last-ccc
                                            (cons (car marks) rest)
                                            ver))
           (append cps rest)
           (canonically-ordered-p cps ver)
           (non-starters-p (cdr cps) ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Canonical ordering of a list of code points after a list,
; split where the non-starters at its start end.

(defruledl canonical-order-of-append-split
  (implies (code-point-listp cps)
           (equal (canonical-order (append cps1 cps) ver)
                  (append (canonical-order
                           (append cps1 (leading-non-starters cps ver))
                           ver)
                          (canonical-order (after-leading-non-starters cps ver)
                                           ver))))
  :use ((:instance canonical-order-of-append-when-rest-starts-with-starter
                   (cps (append cps1 (leading-non-starters cps ver)))
                   (rest (after-leading-non-starters cps ver)))
        append-of-leading-non-starters-and-after)
  :disable (canonical-order-of-append-when-rest-starts-with-starter
            append-of-leading-non-starters-and-after))

(defruledl canonical-order-split
  (implies (code-point-listp cps)
           (equal (canonical-order cps ver)
                  (append (canonical-order (leading-non-starters cps ver)
                                           ver)
                          (canonical-order (after-leading-non-starters cps ver)
                                           ver))))
  :use (:instance canonical-order-of-append-split (cps1 nil)))

; Canonical ordering of a list of starters followed by non-starters
; in canonical order, followed by non-starters.

(defrulel canonical-order-of-append-when-merge-of-unordered
  (implies (and (starters-then-non-starters-p cps1 ver)
                (canonically-ordered-p cps1 ver)
                (non-starters-p cps2 ver))
           (equal (canonical-order (append cps1 cps2) ver)
                  (marks-merge cps1 (canonical-order cps2 ver) ver)))
  :use ((:instance canonical-order-of-append-of-canonical-order)
        (:instance canonical-order-of-append-when-merge
                   (cps2 (canonical-order cps2 ver))))
  :disable (canonical-order-of-append-of-canonical-order
            canonical-order-of-append-when-merge))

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

(defrulel not-composition-when-member-equal-and-chain-avoids-p
  (implies (and (chain-avoids-p starter cps seconds ver)
                (member-equal mark seconds))
           (not (composition (compose-upto starter
                                           cps
                                           (canonical-combining-class mark ver)
                                           ver)
                             mark
                             ver)))
  :induct (len seconds)
  :enable (chain-avoids-p member-equal len))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel not-composition-when-chain-avoids-p-of-seconds
  (implies (and (chain-avoids-p starter
                                cps
                                (non-starter-seconds (all-code-points) ver)
                                ver)
                (not (starter-p mark ver)))
           (not (composition (compose-upto starter
                                           cps
                                           (canonical-combining-class mark ver)
                                           ver)
                             mark
                             ver)))
  :cases ((composes-with-previous-p mark ver))
  :enable composition-when-not-composes-with-previous-p
  :disable not-composition-when-member-equal-and-chain-avoids-p
  :use (:instance not-composition-when-member-equal-and-chain-avoids-p
                  (seconds (non-starter-seconds (all-code-points) ver))
                  (mark (code-point-fix mark))))

(defrulel chain-avoids-p-when-chain-avoids-p-of-seconds
  (implies (and (chain-avoids-p starter
                                cps
                                (non-starter-seconds (all-code-points) ver)
                                ver)
                (non-starters-p marks ver))
           (chain-avoids-p starter cps marks ver))
  :induct (len marks)
  :enable (chain-avoids-p non-starters-p len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The decomposition of a code point that is inert under NFC or NFKC
; composes back to it when other non-starters are put among its own.

(local
 (define inert-shape-ok ((cp code-point-p)
                         (compat booleanp)
                         (ver versionp)
                         (seconds code-point-listp))
   :returns (yes/no booleanp)
   (b* ((cps (decomposition cp compat ver)))
     (and (starter-p (car cps) ver)
          (canonically-ordered-p cps ver)
          (starters-then-non-starters-p (cdr cps) ver)
          (composes-chain-p (car cps) (cdr cps) ver)
          (equal (compose-all (car cps) (cdr cps) ver)
                 (code-point-fix cp))
          (not (composes-with-following-p cp ver))
          (chain-avoids-p (car cps) (cdr cps) seconds ver)))
   :hooks nil))

(defrulel composed-form-of-cons-when-inert-shape-ok
  (implies (inert-shape-ok cp
                           compat
                           ver
                           (non-starter-seconds (all-code-points) ver))
           (equal (canonical-compose
                   (canonical-order (decompose (cons cp cps) compat ver) ver)
                   ver)
                  (cons (code-point-fix cp)
                        (canonical-compose
                         (canonical-order (decompose cps compat ver) ver)
                         ver))))
  :enable (inert-shape-ok
           decompose
           canonical-order
           canonical-compose
           canonically-ordered-p-of-cdr
           starter-p)
  :expand ((decompose (cons cp cps) compat ver))
  :use ((:instance canonical-order-split
                   (cps (decompose cps compat ver)))
        (:instance canonical-order-of-append-split
                   (cps1 (cdr (decomposition cp compat ver)))
                   (cps (decompose cps compat ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The four forms, and whether a form of a list, followed by a code point,
; followed by a list, is the form of the first list, followed by the code
; point, followed by the form of the second list.

(local
 (define normal-form ((form keywordp) (cps code-point-listp) (ver versionp))
   :returns (new-cps code-point-listp)
   (case form
     (:nfd (nfd cps ver))
     (:nfc (nfc cps ver))
     (:nfkd (nfkd cps ver))
     (otherwise (nfkc cps ver)))
   :hooks nil))

(local
 (define splits-p ((form keywordp)
                   (cps1 code-point-listp)
                   (cp code-point-p)
                   (cps2 code-point-listp)
                   (ver versionp))
   :returns (yes/no booleanp)
   (equal (normal-form form (append cps1 (cons cp cps2)) ver)
          (append (normal-form form cps1 ver)
                  (cons (code-point-fix cp)
                        (normal-form form cps2 ver))))
   :hooks nil))

; The code points of a list that compose with some code point after them.

(local
 (define composing-firsts ((cps code-point-listp) (ver versionp))
   :returns (firsts code-point-listp)
   (cond ((endp cps) nil)
         ((composes-with-following-p (car cps) ver)
          (cons (code-point-fix (car cps))
                (composing-firsts (cdr cps) ver)))
         (t (composing-firsts (cdr cps) ver)))
   :hooks nil))

; A code point that composes with the first code point of the decomposition
; of a code point, and before which the form does not split.

(local
 (define not-splitting-before ((form keywordp)
                               (cp code-point-p)
                               (firsts code-point-listp)
                               (ver versionp))
   :returns (cps1 code-point-listp)
   (b* (((when (endp firsts)) nil)
        (first (code-point-fix (car firsts)))
        ((when (and (composition first
                                 (car (decomposition cp
                                                     (and (member-eq
                                                           form
                                                           '(:nfkd :nfkc))
                                                          t)
                                                     ver))
                                 ver)
                    (not (splits-p form (list first) cp nil ver))))
         (list first)))
     (not-splitting-before form cp (cdr firsts) ver))
   :hooks nil))

; A code point after which the form does not split.

(local
 (define not-splitting-after ((form keywordp)
                              (cp code-point-p)
                              (seconds code-point-listp)
                              (ver versionp))
   :returns (cps2 code-point-listp)
   (b* (((when (endp seconds)) nil)
        (second (code-point-fix (car seconds)))
        ((when (not (splits-p form nil cp (list second) ver)))
         (list second)))
     (not-splitting-after form cp (cdr seconds) ver))
   :hooks nil))

; Two lists around a code point, where the form may not split.

(local
 (define stability-counterexample ((form keywordp)
                                   (cp code-point-p)
                                   (firsts code-point-listp)
                                   (seconds code-point-listp)
                                   (ver versionp))
   :returns (mv (cps1 code-point-listp) (cps2 code-point-listp))
   (cond ((not (splits-p form nil cp nil ver)) (mv nil nil))
         ((not (splits-p form nil cp '(#x0334) ver)) (mv nil '(#x0334)))
         ((not (splits-p form '(#x0301) cp nil ver)) (mv '(#x0301) nil))
         (t (b* ((cps1 (not-splitting-before form cp firsts ver)))
              (if cps1
                  (mv cps1 nil)
                (mv nil (not-splitting-after form cp seconds ver))))))
   :hooks nil))

(local
 (define not-splits-at-counterexample-p ((form keywordp)
                                         (cp code-point-p)
                                         (firsts code-point-listp)
                                         (seconds code-point-listp)
                                         (ver versionp))
   :returns (yes/no booleanp)
   (b* (((mv cps1 cps2)
         (stability-counterexample form cp firsts seconds ver)))
     (not (splits-p form cps1 cp cps2 ver)))
   :hooks nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What we check on every code point, for each version:
; the decompositions of the code points that are inert under NFC or NFKC,
; and not under NFD or NFKD, are as INERT-SHAPE-OK requires,
; and each form fails to split around each code point that is not inert
; under it, at the lists that STABILITY-COUNTEREXAMPLE finds.

(local
 (define stable-ok ((cp code-point-p)
                    (ver versionp)
                    (marks code-point-listp)
                    (firsts code-point-listp))
   :returns (yes/no booleanp)
   (and (or (not (nfc-inert-p cp ver))
            (nfd-inert-p cp ver)
            (inert-shape-ok cp nil ver marks))
        (or (not (nfkc-inert-p cp ver))
            (nfkd-inert-p cp ver)
            (inert-shape-ok cp t ver marks))
        (or (nfd-inert-p cp ver)
            (not-splits-at-counterexample-p
             :nfd cp firsts nil ver))
        (or (nfkd-inert-p cp ver)
            (not-splits-at-counterexample-p
             :nfkd cp firsts nil ver))
        (or (nfc-inert-p cp ver)
            (not-splits-at-counterexample-p
             :nfc cp firsts (nfc-quick-check-maybe-code-points ver) ver))
        (or (nfkc-inert-p cp ver)
            (not-splits-at-counterexample-p
             :nfkc cp firsts (nfkc-quick-check-maybe-code-points ver) ver)))
   :hooks nil))

(local
 (std::deflist stable-ok-listp (x ver marks firsts)
   :guard (and (code-point-listp x)
               (versionp ver)
               (code-point-listp marks)
               (code-point-listp firsts))
   (stable-ok x ver marks firsts)))

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

(defrulel stable-ok-listp-of-all-code-points
  (b* ((ver (version-fix ver)))
    (stable-ok-listp (all-code-points)
                     ver
                     (non-starter-seconds (all-code-points) ver)
                     (composing-firsts (all-code-points) ver)))
  :enable (version-fix-in-terms-of-version-case
           (:e all-code-points))
  :disable stable-ok-listp-of-cons)

(defrulel stable-ok-holds
  (b* ((cp (code-point-fix cp))
       (ver (version-fix ver)))
    (stable-ok cp
               ver
               (non-starter-seconds (all-code-points) ver)
               (composing-firsts (all-code-points) ver)))
  :rule-classes nil
  :use (:instance
        stable-ok-when-member-equal-of-stable-ok-listp
        (acl2::a (code-point-fix cp))
        (x (all-code-points))
        (ver (version-fix ver))
        (marks (non-starter-seconds (all-code-points) (version-fix ver)))
        (firsts (composing-firsts (all-code-points) (version-fix ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection normalization-after-inert-code-point
  :short "NFC and NFKC normalize separately
          a code point that is inert under the form in the sense of [ICU]
          and what is after it, and leave the code point as it is."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see inert-under-normalization-forms).
     Together with
     @('nfc-of-append-of-cons-when-nfc-inert-p') and
     @('nfkc-of-append-of-cons-when-nfkc-inert-p') there,
     these theorems say that the form of a list,
     followed by such a code point, followed by another list,
     is the form of the first list, followed by the code point,
     followed by the form of the second list.")
   (xdoc::p
    "The decomposition of such a code point is a starter,
     possibly followed by more starters and then by non-starters
     in canonical order,
     and it composes back to the code point.
     The non-starters at the start of what follows
     go among the non-starters of the decomposition
     when the list is put in canonical order;
     none of them composes with what the starter has become
     when it gets to it,
     and the code point composes with nothing after it.
     These facts about each such code point
     are proved by checking them on every code point, for each version.
     From them, a proof by induction on the two lists of non-starters
     follows canonical composition through the merged list."))

  (defrule nfc-of-cons-when-nfc-inert-p
    (implies (nfc-inert-p cp ver)
             (equal (nfc (cons cp cps) ver)
                    (cons (code-point-fix cp)
                          (nfc cps ver))))
    :cases ((nfd-inert-p cp ver))
    :enable (nfc nfd stable-ok)
    :use (stable-ok-holds
          (:instance composed-form-of-cons-when-inert-shape-ok
                     (cp (code-point-fix cp))
                     (ver (version-fix ver))
                     (compat nil))
          (:instance nfc-of-append-of-cons-when-nfc-inert-p-and-nfd-inert-p
                     (cps1 nil)
                     (cps2 cps)))
    :disable nfc-of-append-of-cons-when-nfc-inert-p-and-nfd-inert-p)

  (defrule nfkc-of-cons-when-nfkc-inert-p
    (implies (nfkc-inert-p cp ver)
             (equal (nfkc (cons cp cps) ver)
                    (cons (code-point-fix cp)
                          (nfkc cps ver))))
    :cases ((nfkd-inert-p cp ver))
    :enable (nfkc nfkd stable-ok normalization-inert-p-in-terms-of-forms)
    :use (stable-ok-holds
          (:instance composed-form-of-cons-when-inert-shape-ok
                     (cp (code-point-fix cp))
                     (ver (version-fix ver))
                     (compat t))
          nfkc-of-cons-when-normalization-inert-p)
    :disable (nfkc-of-cons-when-normalization-inert-p
              normalization-inert-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::define-sk nfd-stable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is stable under NFD [UAX #15, Section 9.1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if, for any two lists of code points,
     the NFD form of the first list, followed by the code point,
     followed by the second list,
     is the NFD form of the first list, followed by the code point,
     followed by the NFD form of the second list:
     see @(see normalization-stable-code-points)."))
  (forall (cps1 cps2)
          (implies (and (code-point-listp cps1)
                        (code-point-listp cps2))
                   (equal (nfd (append cps1 (cons cp cps2)) ver)
                          (append (nfd cps1 ver)
                                  (cons (code-point-fix cp)
                                        (nfd cps2 ver)))))))

(std::define-sk nfc-stable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is stable under NFC [UAX #15, Section 9.1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee nfd-stable-p) with NFC."))
  (forall (cps1 cps2)
          (implies (and (code-point-listp cps1)
                        (code-point-listp cps2))
                   (equal (nfc (append cps1 (cons cp cps2)) ver)
                          (append (nfc cps1 ver)
                                  (cons (code-point-fix cp)
                                        (nfc cps2 ver)))))))

(std::define-sk nfkd-stable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is stable under NFKD [UAX #15, Section 9.1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee nfd-stable-p) with NFKD."))
  (forall (cps1 cps2)
          (implies (and (code-point-listp cps1)
                        (code-point-listp cps2))
                   (equal (nfkd (append cps1 (cons cp cps2)) ver)
                          (append (nfkd cps1 ver)
                                  (cons (code-point-fix cp)
                                        (nfkd cps2 ver)))))))

(std::define-sk nfkc-stable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is stable under NFKC [UAX #15, Section 9.1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee nfd-stable-p) with NFKC."))
  (forall (cps1 cps2)
          (implies (and (code-point-listp cps1)
                        (code-point-listp cps2))
                   (equal (nfkc (append cps1 (cons cp cps2)) ver)
                          (append (nfkc cps1 ver)
                                  (cons (code-point-fix cp)
                                        (nfkc cps2 ver)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection normalization-stable-code-points-theorems
  :short "The code points that are stable under each normalization form
          are those that are inert under it in the sense of [ICU]."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a code point is inert under a form,
     the theorems of @(see inert-under-normalization-forms)
     and of @(see normalization-after-inert-code-point)
     say that it is stable under the form.
     If it is not inert under the form,
     there are two lists of code points around it
     where the form does not split:
     no lists at all, if the form changes the code point;
     a non-starter of a lower class after it, or of a higher class
     before it, if the code point is a non-starter;
     a code point before it that composes with
     the first code point of its decomposition;
     or a code point after it with which the form changes it.
     We find such lists for every code point
     that is not inert under a form, for each version."))

  (defrule nfd-stable-p-is-nfd-inert-p
    (equal (nfd-stable-p cp ver)
           (nfd-inert-p cp ver))
    :use ((:instance stable-ok-holds)
          (:instance nfd-stable-p-necc
                     (cps1 (mv-nth 0 (stability-counterexample
                                      :nfd
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      nil
                                      (version-fix ver))))
                     (cps2 (mv-nth 1 (stability-counterexample
                                      :nfd
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      nil
                                      (version-fix ver))))))
    :enable (nfd-stable-p
             stable-ok
             not-splits-at-counterexample-p
             splits-p
             normal-form)
    :disable nfd-stable-p-necc)

  (defrule nfkd-stable-p-is-nfkd-inert-p
    (equal (nfkd-stable-p cp ver)
           (nfkd-inert-p cp ver))
    :use ((:instance stable-ok-holds)
          (:instance nfkd-stable-p-necc
                     (cps1 (mv-nth 0 (stability-counterexample
                                      :nfkd
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      nil
                                      (version-fix ver))))
                     (cps2 (mv-nth 1 (stability-counterexample
                                      :nfkd
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      nil
                                      (version-fix ver))))))
    :enable (nfkd-stable-p
             stable-ok
             not-splits-at-counterexample-p
             splits-p
             normal-form)
    :disable nfkd-stable-p-necc)

  (defrule nfc-stable-p-is-nfc-inert-p
    (equal (nfc-stable-p cp ver)
           (nfc-inert-p cp ver))
    :use ((:instance stable-ok-holds)
          (:instance nfc-stable-p-necc
                     (cps1 (mv-nth 0 (stability-counterexample
                                      :nfc
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      (nfc-quick-check-maybe-code-points
                                       (version-fix ver))
                                      (version-fix ver))))
                     (cps2 (mv-nth 1 (stability-counterexample
                                      :nfc
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      (nfc-quick-check-maybe-code-points
                                       (version-fix ver))
                                      (version-fix ver))))))
    :enable (nfc-stable-p
             stable-ok
             not-splits-at-counterexample-p
             splits-p
             normal-form)
    :disable nfc-stable-p-necc)

  (defrule nfkc-stable-p-is-nfkc-inert-p
    (equal (nfkc-stable-p cp ver)
           (nfkc-inert-p cp ver))
    :use ((:instance stable-ok-holds)
          (:instance nfkc-stable-p-necc
                     (cps1 (mv-nth 0 (stability-counterexample
                                      :nfkc
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      (nfkc-quick-check-maybe-code-points
                                       (version-fix ver))
                                      (version-fix ver))))
                     (cps2 (mv-nth 1 (stability-counterexample
                                      :nfkc
                                      (code-point-fix cp)
                                      (composing-firsts (all-code-points)
                                                        (version-fix ver))
                                      (nfkc-quick-check-maybe-code-points
                                       (version-fix ver))
                                      (version-fix ver))))))
    :enable (nfkc-stable-p
             stable-ok
             not-splits-at-counterexample-p
             splits-p
             normal-form)
    :disable nfkc-stable-p-necc))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection normalization-stable-code-points-examples
  :short "Examples of code points that are stable
          under some normalization forms and not under others."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+0105 LATIN SMALL LETTER A WITH OGONEK
     is stable under NFC and NFKC,
     and not under NFD and NFKD, which change it;
     NFC leaves it as it is between a U+0061 LATIN SMALL LETTER A
     and a U+0301 COMBINING ACUTE ACCENT;
     and U+16D68 KIRAT RAI VOWEL SIGN AI is not stable under NFC,
     as @(see normalization-stable-code-points) explains."))

  (defrulel normalization-stable-code-points-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (nfc-stable-p #x0105 ver)
           (nfkc-stable-p #x0105 ver)
           (not (nfd-stable-p #x0105 ver))
           (not (nfkd-stable-p #x0105 ver))
           (equal (nfc '(#x0061 #x0105 #x0301) ver)
                  '(#x0061 #x0105 #x0301))
           (not (nfc-stable-p #x16D68 ver))
           (equal (nfc '(#x16D67 #x16D68) ver)
                  '(#x16D68 #x16D67))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule normalization-stable-code-points-example
    (and (nfc-stable-p #x0105 ver)
         (nfkc-stable-p #x0105 ver)
         (not (nfd-stable-p #x0105 ver))
         (not (nfkd-stable-p #x0105 ver))
         (equal (nfc '(#x0061 #x0105 #x0301) ver)
                '(#x0061 #x0105 #x0301))
         (not (nfc-stable-p #x16D68 ver))
         (equal (nfc '(#x16D67 #x16D68) ver)
                '(#x16D68 #x16D67)))
    :rule-classes nil
    :use normalization-stable-code-points-example-at-version-fix))
