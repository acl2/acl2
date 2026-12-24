; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "regular-expressions")

(local (include-book "std/lists/top" :dir :system)) ; for the rules about sets
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regular-expression-match-orders
  :parents (regular-expressions unspecified-behavior)
  :short "Two orders in which a matcher of regular expressions
          finds the matches, with a name for each."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18] does not say which match a matcher finds
     when a regular expression matches several stretches of a text
     (see @(see unspecified-behavior)).
     This book gives a name to each of two orders.
     Both try the first alternative of a choice before the second,
     and one more repetition before none, or after none if it is lazy.
     They differ only for a repetition
     whose repeated part can match the empty stretch
     (see @(tsee regular-expression-repetitions-nonempty-p)),
     in what such a match does:")
   (xdoc::ul
    (xdoc::li
     "In the @(':passing') order, such a match ends the repetition
      if it is the first match of the repeated part,
      and is passed over if it is a later one.
      This is the order of @(tsee regular-expression-match-ends):
      see @(see regular-expression-match-order).")
    (xdoc::li
     "In the @(':ending') order, such a match ends the repetition,
      wherever it comes.
      This is the order
      of @(tsee regular-expression-ending-match-ends)."))
   (xdoc::p
    "The two orders have the same matches
     (see @(see regular-expression-ending-match-theorems)),
     and they are the same order when no repetition repeats
     a part that can match the empty stretch.
     For example, let @('X') be a choice between a position
     that is not a boundary of a class and the letter a of that class.
     In the text of two letters a, the first match of @('X+')
     is the whole text in the @(':passing') order
     and the first letter in the @(':ending') order;
     the first match of @('X') followed by @('X*')
     is the first letter in both.
     So, for this @('X') and this text,
     @('X+') and @('X') followed by @('X*') have the same first match
     in the @(':ending') order, and not in the @(':passing') order.")
   (xdoc::p
    "A third order is known, in which,
     once the least number of repetitions is made,
     a repetition that matches the empty stretch is not taken,
     and this holds of an optional part too.
     It is not defined here:
     the optional part and the repetitions with numbers of this library
     are made of choices and of copies
     (see @(see regular-expression-repetitions)),
     and that order needs them as forms of their own.")
   (xdoc::p
    "See @(see unicode-coverage), under the programming languages,
     for the implementations that have each order.
     @(tsee regular-expression-ordered-match-ends)
     and @(tsee regular-expression-ordered-search)
     take the name of an order."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum match-order
  :short "Fixtype of the names of the orders of the matches
          of a regular expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see regular-expression-match-orders)."))
  (:passing ())
  (:ending ())
  :pred match-order-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel nat-listp-of-append
  (implies (and (nat-listp x)
                (nat-listp y))
           (nat-listp (append x y)))
  :induct (len x)
  :enable (nat-listp append len))

(defrulel nfix-of-len
  (equal (nfix (len x))
         (len x))
  :enable nfix)

(defines regular-expression-ending-match-ends
  :short "The ends of the matches of a regular expression
          that start at a position of a text, in the @(':ending') order,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has the positions @('end') for which
     the regular expression matches the stretch
     from @('start') to @('end')
     (see @(tsee regular-expression-match-p)
     and @(see regular-expression-ending-match-theorems)).
     A position can be in the result more than once.")
   (xdoc::p
    "The order is that of @(tsee regular-expression-match-ends)
     but for the repetition.
     The ends for @('X+') are, for each end for @('X') in order,
     that end itself if it is the start,
     and otherwise the ends for @('X+') from that end
     and then that end.
     So a match of @('X') that is the empty stretch ends the repetition,
     whether it is the first match of @('X') or a later one.
     For the lazy repetition, @('X+?'), each end comes
     before the ends for @('X+?') from it.
     See @(see regular-expression-match-orders)."))

  (define regular-expression-ending-match-ends ((regex regular-expression-p)
                                                (cps code-point-listp)
                                                (start natp)
                                                (ver versionp))
    :returns (ends nat-listp)
    (b* ((start (lnfix start))
         ((unless (<= start (len cps))) nil))
      (regular-expression-case
       regex
       :concat (regular-expression-ending-match-ends-after
                (regular-expression-ending-match-ends regex.left cps start
                                                      ver)
                regex.right
                cps
                ver)
       :alt (append (regular-expression-ending-match-ends regex.left cps
                                                          start ver)
                    (regular-expression-ending-match-ends regex.right cps
                                                          start ver))
       :plus (regular-expression-ending-plus-match-ends-after
              (regular-expression-ending-match-ends regex.sub cps start ver)
              regex
              cps
              start
              ver)
       :group (regular-expression-ending-match-ends regex.sub cps start ver)
       :otherwise (regular-expression-match-ends regex cps start ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    3
                    0)))

  (define regular-expression-ending-match-ends-after
    ((mids nat-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (ver versionp))
    :returns (ends nat-listp)
    :parents nil
    ;; The ends of the matches of REGEX that start at each position
    ;; in MIDS, in order.
    (b* (((when (endp mids)) nil)
         (mid (lnfix (car mids))))
      (append (regular-expression-ending-match-ends regex cps mid ver)
              (regular-expression-ending-match-ends-after (cdr mids) regex
                                                          cps ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-count regex)
                    (+ 1 (len cps))
                    0
                    (len mids))))

  (define regular-expression-ending-plus-match-ends-after
    ((mids nat-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (ends nat-listp)
    :parents nil
    ;; For each position in MIDS, in order: START, if the position is START;
    ;; and, if the position is after START, the ends of the matches
    ;; of the repetition REGEX from it, and the position itself,
    ;; which is last if REGEX is greedy and first if it is lazy.
    (b* (((when (endp mids)) nil)
         (start (lnfix start))
         (mid (lnfix (car mids)))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start mid)
                       (<= mid (len cps))))
          (regular-expression-ending-plus-match-ends-after
           (cdr mids) regex cps start ver))
         ((when (equal mid start))
          (cons start
                (regular-expression-ending-plus-match-ends-after
                 (cdr mids) regex cps start ver)))
         (further (regular-expression-ending-match-ends regex cps mid ver)))
      (append (if (regular-expression-plus->greedy regex)
                  (append further (list mid))
                (cons mid further))
              (regular-expression-ending-plus-match-ends-after
               (cdr mids) regex cps start ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    2
                    (len mids))))

  :hints (("Goal" :in-theory (enable nfix fix len)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-ending-match-ends
    :hints (("Goal" :in-theory (enable natp nfix))))

  (fty::deffixequiv-mutual regular-expression-ending-match-ends))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ends of the two orders are the same sets of positions.
; The proof goes through the functions of the :passing order,
; whose ends are the ends of the matches.

; The helper of the concatenation gives more ends for more positions.

(defrulel subsetp-equal-of-match-ends-and-match-ends-after
  (implies (member-equal mid mids)
           (subsetp-equal
            (regular-expression-match-ends regex cps mid ver)
            (regular-expression-match-ends-after mids regex cps ver)))
  :induct (len mids)
  :enable (regular-expression-match-ends-after len member-equal))

(defrulel subsetp-equal-of-match-ends-after
  (implies (subsetp-equal mids1 mids2)
           (subsetp-equal
            (regular-expression-match-ends-after mids1 regex cps ver)
            (regular-expression-match-ends-after mids2 regex cps ver)))
  :induct (len mids1)
  :enable (regular-expression-match-ends-after len subsetp-equal))

(defrulel set-equiv-of-match-ends-after
  (implies (acl2::set-equiv mids1 mids2)
           (acl2::set-equiv
            (regular-expression-match-ends-after mids1 regex cps ver)
            (regular-expression-match-ends-after mids2 regex cps ver)))
  :rule-classes :congruence
  :enable acl2::set-equiv)

; The same for the helper of the repetition.
; PLUS-ENDS-AT is what one position gives to the result of that helper.

(defrulel regular-expression-plus-match-ends-after-when-not-consp
  (implies (not (consp mids))
           (equal (regular-expression-plus-match-ends-after mids regex cps
                                                            start ver)
                  nil))
  :expand ((regular-expression-plus-match-ends-after mids regex cps start
                                                     ver)))

(local
 (define plus-ends-at (mid regex cps start ver)
   :verify-guards nil
   (regular-expression-plus-match-ends-after (list mid) regex cps start
                                             ver)))

(defruledl plus-match-ends-after-split-when-natp
  (implies (and (consp mids)
                (natp start))
           (equal (regular-expression-plus-match-ends-after mids regex cps
                                                            start ver)
                  (append (plus-ends-at (car mids) regex cps start ver)
                          (regular-expression-plus-match-ends-after
                           (cdr mids) regex cps start ver))))
  :enable plus-ends-at
  :expand ((regular-expression-plus-match-ends-after mids regex cps start
                                                     ver)
           (regular-expression-plus-match-ends-after (list (car mids)) regex
                                                     cps start ver)))

(defruledl plus-match-ends-after-split
  (implies (consp mids)
           (equal (regular-expression-plus-match-ends-after mids regex cps
                                                            start ver)
                  (append (plus-ends-at (car mids) regex cps start ver)
                          (regular-expression-plus-match-ends-after
                           (cdr mids) regex cps start ver))))
  :use (:instance plus-match-ends-after-split-when-natp
                  (start (nfix start)))
  :enable plus-ends-at)

(defrulel subsetp-equal-of-plus-ends-at
  (implies (member-equal mid mids)
           (subsetp-equal
            (plus-ends-at mid regex cps start ver)
            (regular-expression-plus-match-ends-after mids regex cps start
                                                      ver)))
  :induct (len mids)
  :enable (len member-equal plus-match-ends-after-split))

(defrulel subsetp-equal-of-plus-match-ends-after
  (implies (subsetp-equal mids1 mids2)
           (subsetp-equal
            (regular-expression-plus-match-ends-after mids1 regex cps start
                                                      ver)
            (regular-expression-plus-match-ends-after mids2 regex cps start
                                                      ver)))
  :induct (len mids1)
  :enable (len subsetp-equal plus-match-ends-after-split)
  :restrict ((plus-match-ends-after-split ((mids mids1)))))

(defrulel set-equiv-of-plus-match-ends-after
  (implies (acl2::set-equiv mids1 mids2)
           (acl2::set-equiv
            (regular-expression-plus-match-ends-after mids1 regex cps start
                                                      ver)
            (regular-expression-plus-match-ends-after mids2 regex cps start
                                                      ver)))
  :rule-classes :congruence
  :enable acl2::set-equiv)

; The two helpers of the :passing order for the positions
; after one match of the repeated part differ only in the start.

(defrulel member-equal-of-plus-match-ends-after-when-loop
  (implies (member-equal
            end
            (regular-expression-loop-match-ends-after mids regex cps start
                                                      ver))
           (member-equal
            end
            (regular-expression-plus-match-ends-after mids regex cps start
                                                      ver)))
  :induct (len mids)
  :enable len
  :expand ((regular-expression-loop-match-ends-after mids regex cps start
                                                     ver)
           (regular-expression-plus-match-ends-after mids regex cps start
                                                     ver)))

(defrulel member-equal-of-loop-match-ends-after-when-plus
  (implies (and (member-equal
                 end
                 (regular-expression-plus-match-ends-after mids regex cps
                                                           start ver))
                (not (equal end (nfix start))))
           (member-equal
            end
            (regular-expression-loop-match-ends-after mids regex cps start
                                                      ver)))
  :induct (len mids)
  :enable len
  :expand ((regular-expression-loop-match-ends-after mids regex cps start
                                                     ver)
           (regular-expression-plus-match-ends-after mids regex cps start
                                                     ver)))

; So the further repetitions from a position end at that position
; and at the ends of the matches of the repetition from it.

(defrulel regular-expression-loop-match-ends-under-set-equiv
  (implies (and (regular-expression-case regex :plus)
                (<= (nfix start) (len cps)))
           (acl2::set-equiv
            (regular-expression-loop-match-ends regex cps start ver)
            (cons (nfix start)
                  (regular-expression-match-ends regex cps start ver))))
  :enable acl2::set-unequal-witness-rw
  :expand ((regular-expression-loop-match-ends regex cps start ver)
           (regular-expression-match-ends regex cps start ver)))

(local
 (defthm-regular-expression-ending-match-ends-flag
   (defthm set-equiv-of-regular-expression-ending-match-ends
     (acl2::set-equiv
      (regular-expression-ending-match-ends regex cps start ver)
      (regular-expression-match-ends regex cps start ver))
     :flag regular-expression-ending-match-ends)
   (defthm set-equiv-of-regular-expression-ending-match-ends-after
     (acl2::set-equiv
      (regular-expression-ending-match-ends-after mids regex cps ver)
      (regular-expression-match-ends-after mids regex cps ver))
     :flag regular-expression-ending-match-ends-after)
   (defthm set-equiv-of-regular-expression-ending-plus-match-ends-after
     (acl2::set-equiv
      (regular-expression-ending-plus-match-ends-after mids regex cps start
                                                       ver)
      (regular-expression-plus-match-ends-after mids regex cps start ver))
     :flag regular-expression-ending-plus-match-ends-after)
   :hints (("Goal"
            :expand ((regular-expression-ending-match-ends regex cps start
                                                           ver)
                     (regular-expression-match-ends regex cps start ver)
                     (regular-expression-ending-match-ends-after mids regex
                                                                 cps ver)
                     (regular-expression-match-ends-after mids regex cps ver)
                     (regular-expression-ending-plus-match-ends-after
                      mids regex cps start ver)
                     (regular-expression-plus-match-ends-after
                      mids regex cps start ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection regular-expression-ending-match-theorems
  :short "The ends that @(tsee regular-expression-ending-match-ends) gives
          are the ends of the matches
          of @(tsee regular-expression-match-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "A position is in the list of the ends
     exactly when the regular expression matches
     from the start to that position.
     @(tsee regular-expression-match-ends) has the same theorem
     (see @(see regular-expression-match-theorems)),
     so the two orders list the same positions."))

  (defrule member-equal-of-regular-expression-ending-match-ends
    (iff (member-equal end
                       (regular-expression-ending-match-ends regex cps start
                                                             ver))
         (and (natp end)
              (regular-expression-match-p regex cps start end ver)))))

;;;;;;;;;;;;;;;;;;;;

; Where what a repetition repeats matches no empty stretch,
; the two orders are the same order.

(defrulel regular-expression-loop-match-ends-after-when-not-consp
  (implies (not (consp mids))
           (equal (regular-expression-loop-match-ends-after mids regex cps
                                                            start ver)
                  nil))
  :expand ((regular-expression-loop-match-ends-after mids regex cps start
                                                     ver)))

(defrulel nfix-when-natp
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

(defrulel regular-expression-plus-match-ends-after-when-start-not-member
  (implies (and (nat-listp mids)
                (not (member-equal (nfix start) mids)))
           (equal (regular-expression-plus-match-ends-after mids regex cps
                                                            start ver)
                  (regular-expression-loop-match-ends-after mids regex cps
                                                            start ver)))
  :induct (len mids)
  :enable (len member-equal nat-listp)
  :expand ((regular-expression-loop-match-ends-after mids regex cps start
                                                     ver)
           (regular-expression-plus-match-ends-after mids regex cps start
                                                     ver)))

(defrulel regular-expression-loop-match-ends-when-not-nullable
  (implies (and (regular-expression-case regex :plus)
                (not (regular-expression-nullable-p
                      (regular-expression-plus->sub regex)))
                (<= (nfix start) (len cps)))
           (equal (regular-expression-loop-match-ends regex cps start ver)
                  (if (regular-expression-plus->greedy regex)
                      (append (regular-expression-match-ends regex cps start
                                                             ver)
                              (list (nfix start)))
                    (cons (nfix start)
                          (regular-expression-match-ends regex cps start
                                                         ver)))))
  :expand ((regular-expression-loop-match-ends regex cps start ver)
           (regular-expression-match-ends regex cps start ver)))

(local
 (defthm-regular-expression-ending-match-ends-flag
   (defthm regular-expression-ending-match-ends-when-nonempty-lemma
     (implies (regular-expression-repetitions-nonempty-p regex)
              (equal (regular-expression-ending-match-ends regex cps start
                                                           ver)
                     (regular-expression-match-ends regex cps start ver)))
     :flag regular-expression-ending-match-ends)
   (defthm regular-expression-ending-match-ends-after-when-nonempty-lemma
     (implies (regular-expression-repetitions-nonempty-p regex)
              (equal (regular-expression-ending-match-ends-after mids regex
                                                                 cps ver)
                     (regular-expression-match-ends-after mids regex cps
                                                          ver)))
     :flag regular-expression-ending-match-ends-after)
   (defthm regular-expression-ending-plus-match-ends-after-when-nonempty-lemma
     (implies (regular-expression-repetitions-nonempty-p regex)
              (equal (regular-expression-ending-plus-match-ends-after
                      mids regex cps start ver)
                     (regular-expression-plus-match-ends-after
                      mids regex cps start ver)))
     :flag regular-expression-ending-plus-match-ends-after)
   :hints (("Goal"
            :expand ((regular-expression-repetitions-nonempty-p regex)
                     (regular-expression-ending-match-ends regex cps start
                                                           ver)
                     (regular-expression-match-ends regex cps start ver)
                     (regular-expression-ending-match-ends-after mids regex
                                                                 cps ver)
                     (regular-expression-match-ends-after mids regex cps ver)
                     (regular-expression-ending-plus-match-ends-after
                      mids regex cps start ver)
                     (regular-expression-plus-match-ends-after
                      mids regex cps start ver))))))

(defrule regular-expression-ending-match-ends-when-repetitions-nonempty
  :parents (regular-expression-ending-match-theorems
            regular-expression-repetitions-nonempty-p)
  :short "The @(':ending') order is the @(':passing') order
          for a regular expression in which what a repetition repeats
          cannot match an empty stretch, as far as its form says."
  (implies (regular-expression-repetitions-nonempty-p regex)
           (equal (regular-expression-ending-match-ends regex cps start ver)
                  (regular-expression-match-ends regex cps start ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regular-expression-ordered-match-ends ((order match-order-p)
                                               (regex regular-expression-p)
                                               (cps code-point-listp)
                                               (start natp)
                                               (ver versionp))
  :returns (ends nat-listp)
  :short "The ends of the matches of a regular expression
          that start at a position of a text,
          in the order that has a name, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee regular-expression-match-ends)
     for the @(':passing') order
     and @(tsee regular-expression-ending-match-ends)
     for the @(':ending') order.
     The theorems say that the positions of the result
     are the ends of the matches, whatever the order,
     and that the order makes no difference
     where what a repetition repeats cannot match an empty stretch,
     as far as its form says."))
  (match-order-case
   order
   :passing (regular-expression-match-ends regex cps start ver)
   :ending (regular-expression-ending-match-ends regex cps start ver))
  :hooks (:fix)

  ///

  (defrule member-equal-of-regular-expression-ordered-match-ends
    (iff (member-equal end
                       (regular-expression-ordered-match-ends order regex cps
                                                              start ver))
         (and (natp end)
              (regular-expression-match-p regex cps start end ver))))

  (defrule regular-expression-ordered-match-ends-when-repetitions-nonempty
    (implies (regular-expression-repetitions-nonempty-p regex)
             (equal (regular-expression-ordered-match-ends order regex cps
                                                           start ver)
                    (regular-expression-match-ends regex cps start ver)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel car-of-regular-expression-ordered-match-ends
  (implies (regular-expression-ordered-match-ends order regex cps start ver)
           (and (equal (nfix (car (regular-expression-ordered-match-ends
                                   order regex cps start ver)))
                       (car (regular-expression-ordered-match-ends
                             order regex cps start ver)))
                (member-equal
                 (car (regular-expression-ordered-match-ends
                       order regex cps start ver))
                 (regular-expression-ordered-match-ends
                  order regex cps start ver))))
  :use (:instance lemma
                  (x (regular-expression-ordered-match-ends
                      order regex cps start ver)))
  :disable member-equal-of-regular-expression-ordered-match-ends
  :prep-lemmas
  ((defrule lemma
     (implies (and (nat-listp x)
                   x)
              (and (equal (nfix (car x)) (car x))
                   (member-equal (car x) x)))
     :rule-classes nil
     :enable (nat-listp member-equal nfix))))

(defrulel regular-expression-match-p-of-car-of-ordered-match-ends
  (implies (regular-expression-ordered-match-ends order regex cps start ver)
           (regular-expression-match-p
            regex
            cps
            start
            (car (regular-expression-ordered-match-ends order regex cps start
                                                        ver))
            ver))
  :use (:instance member-equal-of-regular-expression-ordered-match-ends
                  (end (car (regular-expression-ordered-match-ends
                             order regex cps start ver))))
  :disable member-equal-of-regular-expression-ordered-match-ends)

(defruledl nfix-of-1+-nfix
  (equal (nfix (+ 1 (nfix i)))
         (+ 1 (nfix i)))
  :enable nfix)

(define regular-expression-ordered-search-from ((order match-order-p)
                                                (regex regular-expression-p)
                                                (cps code-point-listp)
                                                (start natp)
                                                (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription)))
  :short "The first match of a regular expression in a text
          that starts at a position or after it,
          in the order that has a name, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-ordered-search),
     which is this from the position 0."))
  (b* ((start (lnfix start))
       ((unless (<= start (len cps))) (mv nil 0 0))
       (ends (regular-expression-ordered-match-ends order regex cps start
                                                    ver))
       ((when ends) (mv t start (lnfix (car ends)))))
    (regular-expression-ordered-search-from order regex cps (+ 1 start)
                                            ver))
  :measure (nfix (- (+ 1 (len cps)) (nfix start)))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defret regular-expression-match-p-of-regular-expression-ordered-search-from
    (implies found
             (regular-expression-match-p regex cps match-start match-end ver))
    :hints (("Goal" :induct t)))

  (defret regular-expression-ordered-search-from-lower-bound
    (implies found
             (<= (nfix start) match-start))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable nfix))))

  (defruledl regular-expression-ordered-search-from-when-member-equal
    (b* (((mv found match-start &)
          (regular-expression-ordered-search-from order regex cps start
                                                  ver)))
      (implies (and (member-equal
                     end1
                     (regular-expression-ordered-match-ends order regex cps
                                                            start1 ver))
                    (natp start1)
                    (<= (nfix start) start1)
                    (<= start1 (len cps)))
               (and found
                    (<= match-start start1))))
    :induct (regular-expression-ordered-search-from order regex cps start
                                                    ver)
    :enable (regular-expression-ordered-search-from
             nfix-of-1+-nfix)
    :disable member-equal-of-regular-expression-ordered-match-ends)

  (defret regular-expression-ordered-search-from-when-match-p
    (implies (and (regular-expression-match-p regex cps start1 end1 ver)
                  (<= (nfix start) (nfix start1)))
             (and found
                  (<= match-start (nfix start1))))
    :hints (("Goal"
             :use ((:instance bounds-when-regular-expression-match-p
                              (start start1)
                              (end end1))
                   (:instance
                    regular-expression-ordered-search-from-when-member-equal
                    (start1 (nfix start1))
                    (end1 (nfix end1)))
                   (:instance
                    member-equal-of-regular-expression-ordered-match-ends
                    (start (nfix start1))
                    (end (nfix end1))))
             :in-theory
             (disable
              member-equal-of-regular-expression-ordered-match-ends))))

  (defruled regular-expression-ordered-search-from-when-passing
    (implies (match-order-case order :passing)
             (equal (regular-expression-ordered-search-from order regex cps
                                                            start ver)
                    (regular-expression-search-from regex cps start ver)))
    :induct (regular-expression-search-from regex cps start ver)
    :enable (regular-expression-search-from
             regular-expression-ordered-match-ends))

  (defruled regular-expression-ordered-search-from-when-repetitions-nonempty
    (implies (regular-expression-repetitions-nonempty-p regex)
             (equal (regular-expression-ordered-search-from order regex cps
                                                            start ver)
                    (regular-expression-search-from regex cps start ver)))
    :induct (regular-expression-search-from regex cps start ver)
    :enable regular-expression-search-from))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-ordered-search ((order match-order-p)
                                           (regex regular-expression-p)
                                           (cps code-point-listp)
                                           (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription)))
  :short "The first match of a regular expression in a text,
          in the order that has a name, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the regular expression matches
     some stretch of the text.
     If it does, the other two results are the start and the end
     of the first match:
     the one that starts at the least position,
     and among those the first in the order
     of @(tsee regular-expression-ordered-match-ends).
     The order has no part in the first two results:
     it decides the end.")
   (xdoc::p
    "The theorems say that the result is a match,
     that no match starts before it,
     that this is @(tsee regular-expression-search)
     for the @(':passing') order,
     and that it is the same for every order
     where what a repetition repeats cannot match an empty stretch,
     as far as its form says."))
  (regular-expression-ordered-search-from order regex cps 0 ver)
  :hooks (:fix)

  ///

  (defret regular-expression-match-p-of-regular-expression-ordered-search
    (implies found
             (regular-expression-match-p regex cps match-start match-end
                                         ver)))

  (defret regular-expression-ordered-search-when-match-p
    (implies (regular-expression-match-p regex cps start end ver)
             (and found
                  (<= match-start (nfix start))))
    :hints (("Goal"
             :use (:instance
                   regular-expression-ordered-search-from-when-match-p
                   (start 0)
                   (start1 start)
                   (end1 end))
             :in-theory
             (disable
              regular-expression-ordered-search-from-when-match-p))))

  (defrule regular-expression-ordered-search-when-passing
    (implies (match-order-case order :passing)
             (equal (regular-expression-ordered-search order regex cps ver)
                    (regular-expression-search regex cps ver)))
    :enable (regular-expression-search
             regular-expression-ordered-search-from-when-passing))

  (defrule regular-expression-ordered-search-when-repetitions-nonempty
    (implies (regular-expression-repetitions-nonempty-p regex)
             (equal (regular-expression-ordered-search order regex cps ver)
                    (regular-expression-search regex cps ver)))
    :enable
    (regular-expression-search
     regular-expression-ordered-search-from-when-repetitions-nonempty)))
