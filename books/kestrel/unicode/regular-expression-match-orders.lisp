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
  :short "Three orders in which a matcher of regular expressions
          finds the matches, with a name for each."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18] does not say which match a matcher finds
     when a regular expression matches several stretches of a text
     (see @(see unspecified-behavior)).
     This book gives a name to each of three orders.
     All try the first alternative of a choice before the second,
     and one more repetition before none, or after none if it is lazy.
     They differ only for a repetition
     whose repeated part can match the empty stretch,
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
      of @(tsee regular-expression-ending-match-ends).")
    (xdoc::li
     "In the @(':rejecting') order, such a match is taken
      while repetitions are still to be made
      to reach the least number of the repetition,
      and is rejected once that number is reached:
      the repetition goes on with the next match of the repeated part,
      or ends before that match.
      This is the order
      of @(tsee regular-expression-rejecting-match-ends).
      Its rule for a repetition is that
      of the operation @('RepeatMatcher') of [ECMA-262]."))
   (xdoc::p
    "The first two orders take a repetition with numbers
     as the regular expression that it stands for,
     which is made of copies, of choices and of @('X+')
     (see @(tsee regular-expression-repeat-expansion)).
     So an optional part @('X?') is for them a choice
     between @('X') and the empty regular expression,
     and they take a match of the empty stretch by @('X').
     The @(':rejecting') order has a rule of its own
     for the repetition with numbers, by counts:
     for it @('X?') does not take such a match,
     and neither does a repetition with a greatest number,
     such as @('X{2,5}'), after its least number.
     For @('X+') it is the repetition with the least number 1.")
   (xdoc::p
    "The three orders have the same matches
     (see @(see regular-expression-ending-match-theorems)
     and @(see regular-expression-rejecting-match-theorems)).
     The first two are the same order when no @('X+') repeats
     a part that can match the empty stretch,
     in the regular expression whose repetitions with numbers
     are taken as what they stand for
     (see @(tsee regular-expression-repetitions-nonempty-p)).
     The three are the same order when no repetition,
     with numbers or not, repeats such a part
     (see @(tsee regular-expression-repeated-parts-nonempty-p)):
     then the ends are the same list in the three,
     and a search finds the same match.
     For example, let @('X') be a choice between a position
     that is not a boundary of a class and the letter a of that class.
     In the text of two letters a, the first match of @('X+')
     is the whole text in the @(':passing') order
     and in the @(':rejecting') order,
     and the first letter in the @(':ending') order;
     the first match of @('X') followed by @('X*')
     is the first letter in the first two orders,
     and the whole text in the @(':rejecting') order,
     where @('X*') is the repetition with the numbers 0 and none.
     And let @('Y') be a choice between the empty regular expression
     and the letter a.
     In the text of one letter a, the first match of @('Y?')
     is the empty stretch at the start in the first two orders,
     and the letter in the @(':rejecting') order.")
   (xdoc::p
    "See @(see unicode-coverage), under the programming languages,
     for the implementations that have each order.
     @(tsee regular-expression-ordered-match-ends)
     and @(tsee regular-expression-ordered-search)
     take the name of an order."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The implementations whose first match was compared with each order,
; on the 320,000 texts of the comparison that the file README.md describes
; (section "Validation"):
;
;   :ending     Perl, PCRE2 and Python (the module re), on every text;
;               Java and Ruby are the nearest to it,
;               and differ from it on 79 and on 66 texts
;   :rejecting  JavaScript, on every text
;               (the operation RepeatMatcher of ECMA-262)
;   :passing    Go (the package regexp) and the Rust crate regex
;               are the nearest to it, and differ from it on 78 texts
;
; The eight have the same first match where no quantifier is on a part
; that can match the empty stretch.

(fty::deftagsum match-order
  :short "Fixtype of the names of the orders of the matches
          of a regular expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see regular-expression-match-orders)."))
  (:passing ())
  (:ending ())
  (:rejecting ())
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
       :repeat (regular-expression-ending-match-ends
                (regular-expression-repeat-expansion regex)
                cps start ver)
       :group (regular-expression-ending-match-ends regex.sub cps start ver)
       :otherwise (regular-expression-match-ends regex cps start ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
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
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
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
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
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

; The ends of the :passing order and those of the :ending order
; are the same sets of positions.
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
     so the @(':passing') order and the @(':ending') order
     list the same positions."))

  (defrule member-equal-of-regular-expression-ending-match-ends
    (iff (member-equal end
                       (regular-expression-ending-match-ends regex cps start
                                                             ver))
         (and (natp end)
              (regular-expression-match-p regex cps start end ver)))))

;;;;;;;;;;;;;;;;;;;;

; Where what a repetition repeats matches no empty stretch,
; the :passing order and the :ending order are the same order.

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

(defines regular-expression-rejecting-match-ends
  :short "The ends of the matches of a regular expression
          that start at a position of a text, in the @(':rejecting') order,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has the positions @('end') for which
     the regular expression matches the stretch
     from @('start') to @('end')
     (see @(tsee regular-expression-match-p)
     and @(see regular-expression-rejecting-match-theorems)).
     A position can be in the result more than once.")
   (xdoc::p
    "The order is that of @(tsee regular-expression-match-ends)
     but for the repetitions.
     A repetition with numbers is not taken
     as the regular expression that it stands for:
     it has a count of the repetitions that are still to be made
     and of those that can still be made.
     While some are still to be made,
     the ends are, for each end for @('X') in order,
     the ends of the rest of the repetition from that end.
     When none is still to be made and one more can be made,
     the same holds for the ends for @('X') after the start,
     and an end for @('X') that is the start is left out:
     a repetition that is not needed
     and matches the empty stretch is rejected.
     Then the start itself is an end, which comes last,
     or first if the repetition is lazy.
     When no more can be made, the start is the only end.
     @('X+') is the repetition with the least number 1
     and no greatest number.
     This is the operation @('RepeatMatcher') of [ECMA-262],
     with a list of the ends in the place of its continuations:
     the list has, in order, the ends at which
     that operation calls the continuation of the repetition.
     [ECMA-262] has no repetition
     whose least number is above the greatest;
     here such a repetition is made the greatest number of times.
     See @(see regular-expression-match-orders)."))

  (define regular-expression-rejecting-match-ends
    ((regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (ver versionp))
    :returns (ends nat-listp)
    (b* ((start (lnfix start))
         ((unless (<= start (len cps))) nil))
      (regular-expression-case
       regex
       :concat (regular-expression-rejecting-match-ends-after
                (regular-expression-rejecting-match-ends regex.left cps
                                                         start ver)
                regex.right
                cps
                ver)
       :alt (append (regular-expression-rejecting-match-ends regex.left cps
                                                             start ver)
                    (regular-expression-rejecting-match-ends regex.right
                                                             cps start
                                                             ver))
       :plus (regular-expression-rejecting-repeat-match-ends
              regex cps start 1 nil ver)
       :repeat (regular-expression-rejecting-repeat-match-ends
                regex cps start regex.min regex.max ver)
       :group (regular-expression-rejecting-match-ends regex.sub cps start
                                                       ver)
       :otherwise (regular-expression-match-ends regex cps start ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    (regular-expression-case
                     regex
                     :plus 5
                     :repeat (+ 3 (* 2 regex.min))
                     :otherwise 0)
                    0)))

  (define regular-expression-rejecting-match-ends-after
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
      (append (regular-expression-rejecting-match-ends regex cps mid ver)
              (regular-expression-rejecting-match-ends-after (cdr mids)
                                                             regex cps
                                                             ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (+ 1 (len cps))
                    0
                    (len mids))))

  (define regular-expression-rejecting-repeat-match-ends
    ((regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (min natp)
     (max acl2::maybe-natp)
     (ver versionp))
    :returns (ends nat-listp)
    :parents nil
    ;; The ends of the repetitions, from START, of what the repetition
    ;; REGEX repeats, when MIN repetitions are still to be made
    ;; and MAX can still be made, or any number if MAX is NIL.
    (b* ((start (lnfix start))
         (min (lnfix min))
         (max (acl2::maybe-natp-fix max))
         ((unless (<= start (len cps))) nil)
         ((mv ok sub greedy)
          (regular-expression-case
           regex
           :plus (mv t regex.sub regex.greedy)
           :repeat (mv t regex.sub regex.greedy)
           :otherwise (mv nil regex nil)))
         ((unless ok) nil)
         ((when (equal max 0)) (list start))
         (more (regular-expression-rejecting-repeat-match-ends-after
                (regular-expression-rejecting-match-ends sub cps start ver)
                regex cps start min max ver))
         ((unless (equal min 0)) more))
      (if greedy
          (append more (list start))
        (cons start more)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    (+ 2 (* 2 (nfix min)))
                    0)))

  (define regular-expression-rejecting-repeat-match-ends-after
    ((mids nat-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (min natp)
     (max acl2::maybe-natp)
     (ver versionp))
    :returns (ends nat-listp)
    :parents nil
    ;; For each position in MIDS, in order, the ends of the rest
    ;; of the repetition from it, with one repetition fewer to be made
    ;; and one fewer that can be made.
    ;; A position that is not after START is left out when no repetition
    ;; is still to be made: the one that led to it matched
    ;; the empty stretch.
    (b* (((when (endp mids)) nil)
         (start (lnfix start))
         (min (lnfix min))
         (max (acl2::maybe-natp-fix max))
         (mid (lnfix (car mids)))
         (rest (regular-expression-rejecting-repeat-match-ends-after
                (cdr mids) regex cps start min max ver))
         ((unless (and (if (equal min 0)
                           (< start mid)
                         (<= start mid))
                       (<= mid (len cps))))
          rest))
      (append (regular-expression-rejecting-repeat-match-ends
               regex
               cps
               mid
               (if (equal min 0) 0 (- min 1))
               (and max (if (equal max 0) 0 (- max 1)))
               ver)
              rest))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    (+ 1 (* 2 (nfix min)))
                    (len mids))))

  :hints (("Goal" :in-theory (enable nfix fix len)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-rejecting-match-ends
    :hints (("Goal" :in-theory (enable natp nfix acl2::maybe-natp))))

  (fty::deffixequiv-mutual regular-expression-rejecting-match-ends))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ends of the :rejecting order are the ends of the matches.
; The proof shows that they are the ends of the :passing order, as a set.

(local
 (defun-sk rejecting-correct-p (regex cps ver)
   (forall (start)
           (acl2::set-equiv
            (regular-expression-rejecting-match-ends regex cps start ver)
            (regular-expression-match-ends regex cps start ver)))
   :rewrite :direct))

(local (in-theory (disable rejecting-correct-p)))

; The helper of the concatenation.

(defrulel regular-expression-rejecting-match-ends-after-when-correct
  (implies (rejecting-correct-p regex cps ver)
           (acl2::set-equiv
            (regular-expression-rejecting-match-ends-after mids regex cps
                                                           ver)
            (regular-expression-match-ends-after mids regex cps ver)))
  :induct (len mids)
  :enable len
  :expand ((regular-expression-rejecting-match-ends-after mids regex cps
                                                          ver)
           (regular-expression-match-ends-after mids regex cps ver)))

; A repetition that can be made one more time has no fewer ends.

(local
 (defthm-regular-expression-rejecting-match-ends-flag
   (defthm rejecting-match-ends-one-more-lemma
     t
     :rule-classes nil
     :flag regular-expression-rejecting-match-ends)
   (defthm rejecting-match-ends-after-one-more-lemma
     t
     :rule-classes nil
     :flag regular-expression-rejecting-match-ends-after)
   (defthm rejecting-repeat-match-ends-one-more-lemma
     (implies (and (equal min 0)
                   (posp max))
              (subsetp-equal
               (regular-expression-rejecting-repeat-match-ends
                regex cps start min (- max 1) ver)
               (regular-expression-rejecting-repeat-match-ends
                regex cps start min max ver)))
     :rule-classes nil
     :flag regular-expression-rejecting-repeat-match-ends)
   (defthm rejecting-repeat-match-ends-after-one-more-lemma
     (implies (and (equal min 0)
                   (posp max))
              (subsetp-equal
               (regular-expression-rejecting-repeat-match-ends-after
                mids regex cps start min (- max 1) ver)
               (regular-expression-rejecting-repeat-match-ends-after
                mids regex cps start min max ver)))
     :rule-classes nil
     :flag regular-expression-rejecting-repeat-match-ends-after)
   :hints (("Goal"
            :in-theory (enable posp)
            :expand ((regular-expression-rejecting-repeat-match-ends
                      regex cps start 0 max ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start 0 (+ -1 max) ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start 0 0 ver)
                     (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start 0 max ver)
                     (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start 0 (+ -1 max) ver)
                     (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start 0 0 ver))))))

; The ends of the :passing order for a concatenation, a choice
; and the empty regular expression, at every start.

(defrulel regular-expression-match-ends-when-start-above-len
  (implies (< (len cps) (nfix start))
           (equal (regular-expression-match-ends regex cps start ver)
                  nil))
  :expand ((regular-expression-match-ends regex cps start ver)))

(defrulel regular-expression-match-ends-of-regular-expression-concat
  (equal (regular-expression-match-ends
          (regular-expression-concat left right) cps start ver)
         (regular-expression-match-ends-after
          (regular-expression-match-ends left cps start ver)
          right cps ver))
  :cases ((<= (nfix start) (len cps))))

(defrulel regular-expression-match-ends-of-regular-expression-alt
  (equal (regular-expression-match-ends
          (regular-expression-alt left right) cps start ver)
         (append (regular-expression-match-ends left cps start ver)
                 (regular-expression-match-ends right cps start ver)))
  :cases ((<= (nfix start) (len cps))))

(defrulel regular-expression-match-ends-when-empty-at-every-start
  (implies (regular-expression-case regex :empty)
           (equal (regular-expression-match-ends regex cps start ver)
                  (if (<= (nfix start) (len cps))
                      (list (nfix start))
                    nil))))

(defrulel true-listp-of-regular-expression-match-ends
  (true-listp (regular-expression-match-ends regex cps start ver))
  :rule-classes :type-prescription
  :use (:instance lemma
                  (x (regular-expression-match-ends regex cps start ver)))
  :prep-lemmas
  ((defrule lemma
     (implies (nat-listp x)
              (true-listp x))
     :rule-classes nil
     :induct (len x)
     :enable (nat-listp len))))

(defrulel regular-expression-match-ends-of-concat-of-empty
  (implies (regular-expression-case left :empty)
           (equal (regular-expression-match-ends
                   (regular-expression-concat left right) cps start ver)
                  (regular-expression-match-ends right cps start ver))))

(defrulel regular-expression-match-ends-after-of-match-ends-after
  (equal (regular-expression-match-ends-after
          (regular-expression-match-ends-after mids left cps ver)
          right cps ver)
         (regular-expression-match-ends-after
          mids (regular-expression-concat left right) cps ver))
  :induct (len mids)
  :enable len
  :expand ((regular-expression-match-ends-after mids left cps ver)
           (regular-expression-match-ends-after
            mids (regular-expression-concat left right) cps ver)))

(defrulel regular-expression-match-ends-after-of-concat-of-empty
  (implies (regular-expression-case left :empty)
           (equal (regular-expression-match-ends-after
                   mids (regular-expression-concat left right) cps ver)
                  (regular-expression-match-ends-after mids right cps ver)))
  :induct (len mids)
  :enable len
  :expand ((regular-expression-match-ends-after
            mids (regular-expression-concat left right) cps ver)
           (regular-expression-match-ends-after mids right cps ver)))

; The regular expression that a repetition stands for
; when MIN repetitions are still to be made and MAX can still be made.

(local
 (define rep-exp ((regex regular-expression-p) min max)
   :verify-guards nil
   (regular-expression-case
    regex
    :plus (regular-expression-repeat-expansion
           (regular-expression-repeat regex.sub min max regex.greedy))
    :repeat (regular-expression-repeat-expansion
             (regular-expression-repeat regex.sub min max regex.greedy))
    :otherwise (regular-expression-empty))))

(local
 (define rep-sub ((regex regular-expression-p))
   :verify-guards nil
   (regular-expression-case
    regex
    :plus regex.sub
    :repeat regex.sub
    :otherwise (regular-expression-empty))))

; When no repetition can still be made.

(defrulel regular-expression-match-ends-of-rep-exp-when-max-0
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (equal max 0))
           (equal (regular-expression-match-ends (rep-exp regex min max)
                                                 cps start ver)
                  (if (<= (nfix start) (len cps))
                      (list (nfix start))
                    nil)))
  :enable (rep-exp
           regular-expression-repeat-expansion
           regular-expression-repeat-between
           regular-expression-repeat-exactly
           regular-expression-repeat-at-most
           nfix))

; When one repetition is still to be made.

(defrulel regular-expression-match-ends-of-rep-exp-when-min-not-0
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (posp min)
                (or (posp max)
                    (and (not max)
                         (< 1 min))))
           (equal (regular-expression-match-ends (rep-exp regex min max)
                                                 cps start ver)
                  (regular-expression-match-ends-after
                   (regular-expression-match-ends (rep-sub regex)
                                                  cps start ver)
                   (rep-exp regex (- min 1) (and max (- max 1)))
                   cps ver)))
  :enable (rep-exp
           rep-sub
           regular-expression-repeat-expansion
           regular-expression-repeat-between
           regular-expression-repeat-at-least
           nfix
           fix
           posp)
  :expand ((:free (sub) (regular-expression-repeat-exactly sub min))
           (:free (sub) (regular-expression-repeat-exactly sub max))
           (:free (sub) (regular-expression-repeat-exactly sub (+ -1 min)))))

; The positions of a list from a start, or after it, up to a bound,
; and whether the start is one of them.

(local
 (define mids-from (mids start strict bound)
   :verify-guards nil
   (cond ((atom mids) nil)
         ((and (if strict
                   (< (nfix start) (nfix (car mids)))
                 (<= (nfix start) (nfix (car mids))))
               (<= (nfix (car mids)) (nfix bound)))
          (cons (nfix (car mids))
                (mids-from (cdr mids) start strict bound)))
         (t (mids-from (cdr mids) start strict bound)))))

(local
 (define has-mid (mids start bound)
   :verify-guards nil
   (and (consp mids)
        (or (and (equal (nfix (car mids)) (nfix start))
                 (<= (nfix start) (nfix bound)))
            (has-mid (cdr mids) start bound)))))

(defrulel mids-from-when-not-consp
  (implies (not (consp mids))
           (equal (mids-from mids start strict bound)
                  nil))
  :enable mids-from)

(defrulel has-mid-when-not-consp
  (implies (not (consp mids))
           (not (has-mid mids start bound)))
  :enable has-mid)

(defrulel member-equal-of-nfix-and-mids-from
  (implies (and (member-equal mid mids)
                (if strict
                    (< (nfix start) (nfix mid))
                  (<= (nfix start) (nfix mid)))
                (<= (nfix mid) (nfix bound)))
           (member-equal (nfix mid) (mids-from mids start strict bound)))
  :induct (len mids)
  :enable (len member-equal)
  :expand ((:free (strict) (mids-from mids start strict bound))))

(defrulel subsetp-equal-of-mids-from
  (implies (subsetp-equal mids1 mids2)
           (subsetp-equal (mids-from mids1 start strict bound)
                          (mids-from mids2 start strict bound)))
  :induct (len mids1)
  :enable (len subsetp-equal)
  :expand ((:free (strict) (mids-from mids1 start strict bound))))

(defrulel set-equiv-of-mids-from
  (implies (acl2::set-equiv mids1 mids2)
           (acl2::set-equiv (mids-from mids1 start strict bound)
                            (mids-from mids2 start strict bound)))
  :rule-classes :congruence
  :enable acl2::set-equiv)

(defrulel has-mid-when-member-equal
  (implies (and (member-equal mid mids)
                (equal (nfix mid) (nfix start))
                (<= (nfix start) (nfix bound)))
           (has-mid mids start bound))
  :induct (len mids)
  :enable (len member-equal)
  :expand ((has-mid mids start bound)))

(defrulel has-mid-when-subsetp-equal
  (implies (and (subsetp-equal mids1 mids2)
                (has-mid mids1 start bound))
           (has-mid mids2 start bound))
  :induct (len mids1)
  :enable (len subsetp-equal)
  :expand ((has-mid mids1 start bound)))

(defrulel set-equiv-of-has-mid
  (implies (acl2::set-equiv mids1 mids2)
           (equal (has-mid mids1 start bound)
                  (has-mid mids2 start bound)))
  :rule-classes :congruence
  :enable acl2::set-equiv
  :cases ((has-mid mids1 start bound))
  :prep-lemmas
  ((defrule booleanp-of-has-mid
     (booleanp (has-mid mids start bound))
     :rule-classes :type-prescription
     :induct (len mids)
     :enable (len has-mid))))

(defrulel member-equal-of-mids-from-when-nat-listp
  (implies (nat-listp mids)
           (iff (member-equal a (mids-from mids start strict bound))
                (and (member-equal a mids)
                     (if strict
                         (< (nfix start) a)
                       (<= (nfix start) a))
                     (<= a (nfix bound)))))
  :induct (len mids)
  :enable (len member-equal nat-listp nfix)
  :expand ((:free (strict) (mids-from mids start strict bound))))

; The ends of the matches from a start are from that start.

(defrulel mids-from-of-regular-expression-match-ends
  (acl2::set-equiv
   (mids-from (regular-expression-match-ends regex cps start ver)
              start nil (len cps))
   (regular-expression-match-ends regex cps start ver))
  :enable (acl2::set-unequal-witness-rw nfix)
  :use (:instance
        bounds-when-regular-expression-match-p
        (end (acl2::set-unequal-witness
              (mids-from (regular-expression-match-ends regex cps start ver)
                         start nil (len cps))
              (regular-expression-match-ends regex cps start ver)))))

; The ends after the positions from a start are the ends
; after the positions after the start, and those from the start
; if it is one of the positions.

(defrulel member-equal-of-match-ends-after-of-mids-from
  (implies (natp start)
           (iff (member-equal a
                              (regular-expression-match-ends-after
                               (mids-from mids start nil bound)
                               regex cps ver))
                (or (and (has-mid mids start bound)
                         (member-equal a
                                       (regular-expression-match-ends
                                        regex cps start ver)))
                    (member-equal a
                                  (regular-expression-match-ends-after
                                   (mids-from mids start t bound)
                                   regex cps ver)))))
  :induct (len mids)
  :enable len
  :disable member-equal-of-regular-expression-match-ends
  :expand ((mids-from mids start nil bound)
           (mids-from mids start t bound)
           (has-mid mids start bound)))

; The ends of X+ are the start, if what is repeated matches
; the empty stretch there, and the ends of X* from the ends
; of what is repeated that are after the start.

(defrulel member-equal-of-plus-match-ends-after-of-greedy-plus
  (implies (natp start)
           (iff (member-equal a
                              (regular-expression-plus-match-ends-after
                               mids (regular-expression-plus sub t)
                               cps start ver))
                (or (and (has-mid mids start (len cps))
                         (equal a start))
                    (member-equal a
                                  (regular-expression-match-ends-after
                                   (mids-from mids start t (len cps))
                                   (regular-expression-star sub)
                                   cps ver)))))
  :induct (len mids)
  :enable (len regular-expression-star)
  :disable member-equal-of-regular-expression-match-ends
  :expand ((:free (start) (mids-from mids start t (len cps)))
           (:free (start) (has-mid mids start (len cps)))
           (:free (start)
                  (regular-expression-plus-match-ends-after
                   mids (regular-expression-plus sub t) cps start ver))))

(defrulel member-equal-of-plus-match-ends-after-of-lazy-plus
  (implies (natp start)
           (iff (member-equal a
                              (regular-expression-plus-match-ends-after
                               mids (regular-expression-plus sub nil)
                               cps start ver))
                (or (and (has-mid mids start (len cps))
                         (equal a start))
                    (member-equal a
                                  (regular-expression-match-ends-after
                                   (mids-from mids start t (len cps))
                                   (regular-expression-lazy-star sub)
                                   cps ver)))))
  :induct (len mids)
  :enable (len regular-expression-lazy-star)
  :disable member-equal-of-regular-expression-match-ends
  :expand ((:free (start) (mids-from mids start t (len cps)))
           (:free (start) (has-mid mids start (len cps)))
           (:free (start)
                  (regular-expression-plus-match-ends-after
                   mids (regular-expression-plus sub nil) cps start ver))))

; When no repetition is still to be made, and some can be made.

(defrulel member-equal-of-match-ends-of-rep-exp-when-min-0-and-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (posp max)
                (natp start))
           (iff (member-equal a
                              (regular-expression-match-ends
                               (rep-exp regex 0 max) cps start ver))
                (and (<= start (len cps))
                     (or (equal a start)
                         (member-equal
                          a
                          (regular-expression-match-ends-after
                           (regular-expression-match-ends (rep-sub regex)
                                                          cps start ver)
                           (rep-exp regex 0 (- max 1))
                           cps ver))))))
  :enable (rep-exp
           rep-sub
           regular-expression-repeat-expansion
           regular-expression-repeat-between
           regular-expression-optional
           regular-expression-lazy-optional
           nfix
           fix
           posp)
  :disable member-equal-of-regular-expression-match-ends
  :expand ((:free (sub) (regular-expression-repeat-exactly sub 0))
           (:free (sub greedy)
                  (regular-expression-repeat-at-most sub max greedy))))

(defrulel member-equal-of-match-ends-of-rep-exp-when-min-0-and-no-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (natp start))
           (iff (member-equal a
                              (regular-expression-match-ends
                               (rep-exp regex 0 nil) cps start ver))
                (and (<= start (len cps))
                     (or (equal a start)
                         (member-equal
                          a
                          (regular-expression-match-ends-after
                           (mids-from
                            (regular-expression-match-ends (rep-sub regex)
                                                           cps start ver)
                            start t (len cps))
                           (rep-exp regex 0 nil)
                           cps ver))))))
  :enable (rep-exp
           rep-sub
           regular-expression-repeat-expansion
           regular-expression-repeat-at-least
           regular-expression-star
           regular-expression-lazy-star)
  :disable (member-equal-of-regular-expression-match-ends
            member-equal-of-plus-match-ends-after-of-greedy-plus
            member-equal-of-plus-match-ends-after-of-lazy-plus)
  :expand ((:free (sub greedy start)
                  (regular-expression-match-ends
                   (regular-expression-plus sub greedy) cps start ver)))
  :use ((:instance member-equal-of-plus-match-ends-after-of-greedy-plus
                   (sub (rep-sub regex))
                   (mids (regular-expression-match-ends (rep-sub regex)
                                                        cps start ver)))
        (:instance member-equal-of-plus-match-ends-after-of-lazy-plus
                   (sub (rep-sub regex))
                   (mids (regular-expression-match-ends (rep-sub regex)
                                                        cps start ver)))))

; When one repetition is still to be made and any number can be made:
; first in a closed form, then in the form of the other counts.

(defruledl member-equal-of-match-ends-of-rep-exp-when-min-1-and-no-max-lemma
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (natp start))
           (iff (member-equal a
                              (regular-expression-match-ends
                               (rep-exp regex 1 nil) cps start ver))
                (or (and (has-mid
                          (regular-expression-match-ends (rep-sub regex)
                                                         cps start ver)
                          start (len cps))
                         (equal a start))
                    (member-equal
                     a
                     (regular-expression-match-ends-after
                      (mids-from
                       (regular-expression-match-ends (rep-sub regex)
                                                      cps start ver)
                       start t (len cps))
                      (rep-exp regex 0 nil)
                      cps ver)))))
  :enable (rep-exp
           rep-sub
           regular-expression-repeat-expansion
           regular-expression-repeat-at-least)
  :disable (member-equal-of-regular-expression-match-ends
            member-equal-of-plus-match-ends-after-of-greedy-plus
            member-equal-of-plus-match-ends-after-of-lazy-plus
            member-equal-of-match-ends-of-rep-exp-when-min-0-and-no-max
            regular-expression-plus-of-fields)
  :expand ((:free (sub) (regular-expression-repeat-exactly sub 0))
           (:free (sub greedy start)
                  (regular-expression-match-ends
                   (regular-expression-plus sub greedy) cps start ver)))
  :cases ((if (regular-expression-case regex :plus)
              (regular-expression-plus->greedy regex)
            (regular-expression-repeat->greedy regex)))
  :use ((:instance member-equal-of-plus-match-ends-after-of-greedy-plus
                   (sub (rep-sub regex))
                   (mids (regular-expression-match-ends (rep-sub regex)
                                                        cps start ver)))
        (:instance member-equal-of-plus-match-ends-after-of-lazy-plus
                   (sub (rep-sub regex))
                   (mids (regular-expression-match-ends (rep-sub regex)
                                                        cps start ver)))))

(defrulel member-equal-of-match-ends-of-rep-exp-when-min-1-and-no-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (natp start))
           (iff (member-equal a
                              (regular-expression-match-ends
                               (rep-exp regex 1 nil) cps start ver))
                (member-equal
                 a
                 (regular-expression-match-ends-after
                  (regular-expression-match-ends (rep-sub regex)
                                                 cps start ver)
                  (rep-exp regex 0 nil)
                  cps ver))))
  :disable (member-equal-of-regular-expression-match-ends
            member-equal-of-match-ends-after-of-mids-from)
  :use (member-equal-of-match-ends-of-rep-exp-when-min-1-and-no-max-lemma
        (:instance member-equal-of-match-ends-after-of-mids-from
                   (mids (regular-expression-match-ends (rep-sub regex)
                                                        cps start ver))
                   (regex (rep-exp regex 0 nil))
                   (bound (len cps)))))

(defrulel member-equal-of-match-ends-of-rep-exp-when-min-and-no-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (posp min)
                (natp start))
           (iff (member-equal a
                              (regular-expression-match-ends
                               (rep-exp regex min nil) cps start ver))
                (member-equal
                 a
                 (regular-expression-match-ends-after
                  (regular-expression-match-ends (rep-sub regex)
                                                 cps start ver)
                  (rep-exp regex (- min 1) nil)
                  cps ver))))
  :enable posp
  :disable member-equal-of-regular-expression-match-ends
  :cases ((equal min 1)))

; The helper of the repetitions, when the ends for what is repeated
; are the ends of the matches.
; The induction is that of the helper, and from no repetition
; still to be made and a greatest number to one fewer at the same start.

(local
 (defun rej-ind (flag regex cps start min max mids ver)
   (declare (xargs :measure (acl2::nat-list-measure
                             (list (nfix (- (len cps) (nfix start)))
                                   (nfix min)
                                   (nfix max)
                                   (if (equal flag 'after) 0 1)
                                   (len mids)))
                   :hints (("Goal" :in-theory (enable nfix fix posp)))
                   :ruler-extenders :all
                   :verify-guards nil))
   (if (equal flag 'after)
       (if (atom mids)
           nil
         (list (rej-ind 'after regex cps start min max (cdr mids) ver)
               (if (and (if (zp min)
                            (< (nfix start) (nfix (car mids)))
                          (<= (nfix start) (nfix (car mids))))
                        (<= (nfix (car mids)) (len cps)))
                   (rej-ind 'repeat regex cps (nfix (car mids))
                            (if (zp min) 0 (- min 1))
                            (and max (- max 1))
                            nil ver)
                 nil)))
     (if (or (< (len cps) (nfix start))
             (equal max 0))
         nil
       (list (rej-ind 'after regex cps start min max
                      (regular-expression-rejecting-match-ends
                       (rep-sub regex) cps start ver)
                      ver)
             (if (and (zp min)
                      (posp max))
                 (rej-ind 'repeat regex cps start 0 (- max 1) nil ver)
               nil))))))

(defruledl rejecting-repeat-match-ends-correct-when-min-0-and-max
  (implies
   (and (or (regular-expression-case regex :plus)
            (regular-expression-case regex :repeat))
        (rejecting-correct-p (rep-sub regex) cps ver)
        (natp start)
        (<= start (len cps))
        (posp max)
        (iff (member-equal
              a
              (regular-expression-rejecting-repeat-match-ends-after
               (regular-expression-rejecting-match-ends (rep-sub regex)
                                                        cps start ver)
               regex cps start 0 max ver))
             (member-equal
              a
              (regular-expression-match-ends-after
               (mids-from (regular-expression-rejecting-match-ends
                           (rep-sub regex) cps start ver)
                          start t (len cps))
               (rep-exp regex 0 (- max 1))
               cps ver)))
        (iff (member-equal
              a
              (regular-expression-rejecting-repeat-match-ends
               regex cps start 0 (- max 1) ver))
             (member-equal
              a
              (regular-expression-match-ends (rep-exp regex 0 (- max 1))
                                             cps start ver))))
   (iff (member-equal
         a
         (regular-expression-rejecting-repeat-match-ends
          regex cps start 0 max ver))
        (member-equal
         a
         (regular-expression-match-ends (rep-exp regex 0 max)
                                        cps start ver))))
  :enable (rep-sub posp)
  :disable (member-equal-of-regular-expression-match-ends
            member-equal-of-match-ends-after-of-mids-from)
  :expand ((:free (start)
                  (regular-expression-rejecting-repeat-match-ends
                   regex cps start 0 max ver)))
  :use ((:instance rejecting-repeat-match-ends-one-more-lemma
                   (min 0))
        (:instance acl2::subsetp-member
                   (acl2::a a)
                   (acl2::x (regular-expression-rejecting-repeat-match-ends
                             regex cps start 0 (- max 1) ver))
                   (acl2::y (regular-expression-rejecting-repeat-match-ends
                             regex cps start 0 max ver)))
        (:instance member-equal-of-match-ends-after-of-mids-from
                   (mids (regular-expression-match-ends (rep-sub regex)
                                                        cps start ver))
                   (regex (rep-exp regex 0 (- max 1)))
                   (bound (len cps)))))

(local
 (defthm rejecting-repeat-match-ends-correct-lemma
   (implies
    (and (or (regular-expression-case regex :plus)
             (regular-expression-case regex :repeat))
         (rejecting-correct-p (rep-sub regex) cps ver)
         (natp start)
         (natp min)
         (acl2::maybe-natp max))
    (if (equal flag 'after)
        (implies
         (not (equal max 0))
         (iff (member-equal
               a
               (regular-expression-rejecting-repeat-match-ends-after
                mids regex cps start min max ver))
              (member-equal
               a
               (regular-expression-match-ends-after
                (mids-from mids start (equal min 0) (len cps))
                (rep-exp regex
                         (if (equal min 0) 0 (- min 1))
                         (and max (- max 1)))
                cps ver))))
      (iff (member-equal
            a
            (regular-expression-rejecting-repeat-match-ends
             regex cps start min max ver))
           (member-equal
            a
            (regular-expression-match-ends (rep-exp regex min max)
                                           cps start ver)))))
   :rule-classes nil
   :hints (("Goal"
            :induct (rej-ind flag regex cps start min max mids ver)
            :in-theory (e/d (rep-sub posp acl2::maybe-natp)
                            (member-equal-of-regular-expression-match-ends
                             member-equal-of-match-ends-after-of-mids-from))
            :expand ((regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start min max ver)
                     (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start min nil ver)
                     (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start 0 max ver)
                     (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start 0 nil ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start min max ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start min nil ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start min 0 ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start 0 max ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start 0 nil ver)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start 0 0 ver)
                     (:free (strict)
                            (mids-from mids start strict (len cps)))))
           (and stable-under-simplificationp
                '(:use
                  (rejecting-repeat-match-ends-correct-when-min-0-and-max))))))

; The helper of the repetitions for X+ and for a repetition with numbers.

(defrulel regular-expression-match-ends-of-rep-exp-of-plus
  (implies (regular-expression-case regex :plus)
           (equal (regular-expression-match-ends (rep-exp regex 1 nil)
                                                 cps start ver)
                  (regular-expression-match-ends regex cps start ver)))
  :enable (rep-exp
           regular-expression-repeat-expansion
           regular-expression-repeat-at-least)
  :expand ((:free (sub) (regular-expression-repeat-exactly sub 0))))

(defrulel regular-expression-match-ends-of-rep-exp-of-repeat
  (implies (regular-expression-case regex :repeat)
           (equal (regular-expression-match-ends
                   (rep-exp regex
                            (regular-expression-repeat->min regex)
                            (regular-expression-repeat->max regex))
                   cps start ver)
                  (regular-expression-match-ends regex cps start ver)))
  :enable rep-exp
  :expand ((regular-expression-match-ends regex cps start ver))
  :cases ((<= (nfix start) (len cps))))

(defrulel regular-expression-rejecting-repeat-match-ends-of-plus
  (implies (and (regular-expression-case regex :plus)
                (rejecting-correct-p (regular-expression-plus->sub regex)
                                     cps ver))
           (acl2::set-equiv
            (regular-expression-rejecting-repeat-match-ends
             regex cps start 1 nil ver)
            (regular-expression-match-ends regex cps start ver)))
  :enable (acl2::set-unequal-witness-rw rep-sub)
  :disable (member-equal-of-regular-expression-match-ends
            member-equal-of-match-ends-of-rep-exp-when-min-and-no-max
            member-equal-of-match-ends-of-rep-exp-when-min-1-and-no-max)
  :use (:instance
        rejecting-repeat-match-ends-correct-lemma
        (flag 'repeat)
        (start (nfix start))
        (min 1)
        (max nil)
        (a (acl2::set-unequal-witness
            (regular-expression-rejecting-repeat-match-ends
             regex cps start 1 nil ver)
            (regular-expression-match-ends regex cps start ver)))))

(defrulel regular-expression-rejecting-repeat-match-ends-of-repeat
  (implies (and (regular-expression-case regex :repeat)
                (rejecting-correct-p (regular-expression-repeat->sub regex)
                                     cps ver))
           (acl2::set-equiv
            (regular-expression-rejecting-repeat-match-ends
             regex cps start
             (regular-expression-repeat->min regex)
             (regular-expression-repeat->max regex)
             ver)
            (regular-expression-match-ends regex cps start ver)))
  :enable (acl2::set-unequal-witness-rw rep-sub)
  :disable (member-equal-of-regular-expression-match-ends
            member-equal-of-match-ends-of-rep-exp-when-min-and-no-max
            member-equal-of-match-ends-of-rep-exp-when-min-1-and-no-max
            member-equal-of-match-ends-of-rep-exp-when-min-0-and-max
            member-equal-of-match-ends-of-rep-exp-when-min-0-and-no-max
            regular-expression-match-ends-of-rep-exp-when-max-0
            regular-expression-match-ends-of-rep-exp-when-min-not-0)
  :use (:instance
        rejecting-repeat-match-ends-correct-lemma
        (flag 'repeat)
        (start (nfix start))
        (min (regular-expression-repeat->min regex))
        (max (regular-expression-repeat->max regex))
        (a (acl2::set-unequal-witness
            (regular-expression-rejecting-repeat-match-ends
             regex cps start
             (regular-expression-repeat->min regex)
             (regular-expression-repeat->max regex)
             ver)
            (regular-expression-match-ends regex cps start ver)))))

; The ends of the :rejecting order are those of the :passing order,
; as a set, by induction on the regular expression.

(local
 (defun regex-ind (regex)
   (declare (xargs :measure (regular-expression-count regex)
                   :hints (("Goal" :in-theory (enable o-p o-finp o<)))
                   :verify-guards nil))
   (regular-expression-case
    regex
    :concat (list (regex-ind regex.left) (regex-ind regex.right))
    :alt (list (regex-ind regex.left) (regex-ind regex.right))
    :plus (regex-ind regex.sub)
    :repeat (regex-ind regex.sub)
    :group (regex-ind regex.sub)
    :otherwise nil)))

(defrulel rejecting-correct-p-holds
  (rejecting-correct-p regex cps ver)
  :induct (regex-ind regex)
  :expand ((rejecting-correct-p regex cps ver)
           (:free (start)
                  (regular-expression-rejecting-match-ends regex cps start
                                                           ver))
           (:free (start)
                  (regular-expression-match-ends regex cps start ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection regular-expression-rejecting-match-theorems
  :short "The ends that @(tsee regular-expression-rejecting-match-ends) gives
          are the ends of the matches
          of @(tsee regular-expression-match-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "A position is in the list of the ends
     exactly when the regular expression matches
     from the start to that position.
     So the @(':rejecting') order lists the positions
     that the two other orders list
     (see @(see regular-expression-match-theorems)
     and @(see regular-expression-ending-match-theorems)):
     an end that it leaves out,
     after a repetition that matched the empty stretch,
     is an end that it has without that repetition.")
   (xdoc::p
    "For a repetition with numbers,
     @(tsee regular-expression-match-p) is defined
     by the regular expression that the repetition stands for
     (see @(tsee regular-expression-repeat-expansion)),
     and the @(':rejecting') order by counts.
     So the theorem also says that the two agree."))

  (defrule member-equal-of-regular-expression-rejecting-match-ends
    (iff (member-equal end
                       (regular-expression-rejecting-match-ends regex cps
                                                                start ver))
         (and (natp end)
              (regular-expression-match-p regex cps start end ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where no repetition, with numbers or not, repeats a part
; that can match an empty stretch,
; the :rejecting order is the :passing order.
; The proof shows that the ends that the counts give are, as a list,
; the ends for the regular expression that the repetition stands for.

; The ends of the matches from a start are from the start,
; and after it for a regular expression that matches no empty stretch.

(local
 (define mid-outside (mids start strict bound)
   :verify-guards nil
   ;; A list of one position of MIDS that MIDS-FROM leaves out, if any.
   (cond ((atom mids) nil)
         ((and (if strict
                   (< (nfix start) (nfix (car mids)))
                 (<= (nfix start) (nfix (car mids))))
               (<= (nfix (car mids)) (nfix bound)))
          (mid-outside (cdr mids) start strict bound))
         (t (list (car mids))))))

(defrulel mids-from-of-nfix-start
  (equal (mids-from mids (nfix start) strict bound)
         (mids-from mids start strict bound))
  :induct (len mids)
  :enable len
  :expand ((:free (start strict) (mids-from mids start strict bound))))

(defrulel mids-from-when-not-mid-outside
  (implies (and (nat-listp mids)
                (not (mid-outside mids start strict bound)))
           (equal (mids-from mids start strict bound)
                  mids))
  :induct (len mids)
  :enable (len nat-listp)
  :expand ((:free (strict) (mids-from mids start strict bound))
           (:free (strict) (mid-outside mids start strict bound))))

(defruledl mid-outside-is-member-and-outside
  (b* ((outside (mid-outside mids start strict bound))
       (mid (car outside)))
    (implies outside
             (and (member-equal mid mids)
                  (or (< (nfix mid) (nfix start))
                      (and strict
                           (equal (nfix mid) (nfix start)))
                      (< (nfix bound) (nfix mid))))))
  :induct (len mids)
  :enable (len member-equal)
  :expand ((:free (strict) (mid-outside mids start strict bound))))

(defruledl bounds-when-member-equal-of-regular-expression-match-ends
  (implies (and (member-equal mid
                              (regular-expression-match-ends regex cps start
                                                             ver))
                (or (not strict)
                    (not (regular-expression-nullable-p regex))))
           (and (not (< (nfix mid) (nfix start)))
                (not (and strict
                          (equal (nfix mid) (nfix start))))
                (not (< (len cps) (nfix mid)))))
  :use (:instance bounds-when-regular-expression-match-p (end mid)))

(defrulel mids-from-of-regular-expression-match-ends-when-inside
  (implies (or (not strict)
               (not (regular-expression-nullable-p regex)))
           (equal (mids-from (regular-expression-match-ends regex cps start
                                                            ver)
                             start strict (len cps))
                  (regular-expression-match-ends regex cps start ver)))
  :disable member-equal-of-regular-expression-match-ends
  :use ((:instance mid-outside-is-member-and-outside
                   (mids (regular-expression-match-ends regex cps start ver))
                   (bound (len cps)))
        (:instance bounds-when-member-equal-of-regular-expression-match-ends
                   (mid (car (mid-outside
                              (regular-expression-match-ends regex cps start
                                                             ver)
                              start strict (len cps)))))))

; The ends of X+, when X matches no empty stretch,
; are the ends of X* from the ends of X.

(defrulel regular-expression-loop-match-ends-after-when-not-nullable
  (implies (and (not (regular-expression-nullable-p sub))
                (booleanp greedy))
           (equal (regular-expression-loop-match-ends-after
                   mids (regular-expression-plus sub greedy) cps start ver)
                  (regular-expression-match-ends-after
                   (mids-from mids start t (len cps))
                   (if greedy
                       (regular-expression-star sub)
                     (regular-expression-lazy-star sub))
                   cps ver)))
  :induct (len mids)
  :enable (len
           regular-expression-star
           regular-expression-lazy-star)
  :expand ((mids-from mids start t (len cps))
           (:free (greedy)
                  (regular-expression-loop-match-ends-after
                   mids (regular-expression-plus sub greedy) cps start ver))
           (:free (mid mids regex)
                  (regular-expression-match-ends-after (cons mid mids)
                                                       regex cps ver))))

(defruledl regular-expression-match-ends-of-plus-when-not-nullable
  (implies (and (not (regular-expression-nullable-p sub))
                (booleanp greedy)
                (<= (nfix start) (len cps)))
           (equal (regular-expression-match-ends
                   (regular-expression-plus sub greedy) cps start ver)
                  (regular-expression-match-ends-after
                   (regular-expression-match-ends sub cps start ver)
                   (if greedy
                       (regular-expression-star sub)
                     (regular-expression-lazy-star sub))
                   cps ver)))
  :expand ((regular-expression-match-ends
            (regular-expression-plus sub greedy) cps start ver)))

; The ends for the regular expression that a repetition stands for,
; in the form of the counts, when what is repeated
; matches no empty stretch.

(local
 (define rep-greedy ((regex regular-expression-p))
   :verify-guards nil
   (regular-expression-case
    regex
    :plus regex.greedy
    :repeat regex.greedy
    :otherwise nil)))

(defruledl regular-expression-match-ends-of-rep-exp-when-min-0-and-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (posp max)
                (<= (nfix start) (len cps)))
           (equal (regular-expression-match-ends (rep-exp regex 0 max)
                                                 cps start ver)
                  (b* ((more (regular-expression-match-ends-after
                              (regular-expression-match-ends (rep-sub regex)
                                                             cps start ver)
                              (rep-exp regex 0 (- max 1))
                              cps ver)))
                    (if (rep-greedy regex)
                        (append more (list (nfix start)))
                      (cons (nfix start) more)))))
  :enable (rep-exp
           rep-sub
           rep-greedy
           regular-expression-repeat-expansion
           regular-expression-repeat-between
           regular-expression-optional
           regular-expression-lazy-optional
           nfix
           fix
           posp)
  :expand ((:free (sub) (regular-expression-repeat-exactly sub 0))
           (:free (sub greedy)
                  (regular-expression-repeat-at-most sub max greedy))))

(defruledl regular-expression-match-ends-of-rep-exp-when-min-0-and-no-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (not (regular-expression-nullable-p (rep-sub regex)))
                (<= (nfix start) (len cps)))
           (equal (regular-expression-match-ends (rep-exp regex 0 nil)
                                                 cps start ver)
                  (b* ((more (regular-expression-match-ends-after
                              (regular-expression-match-ends (rep-sub regex)
                                                             cps start ver)
                              (rep-exp regex 0 nil)
                              cps ver)))
                    (if (rep-greedy regex)
                        (append more (list (nfix start)))
                      (cons (nfix start) more)))))
  :enable (rep-exp
           rep-sub
           rep-greedy
           regular-expression-repeat-expansion
           regular-expression-repeat-at-least
           regular-expression-star
           regular-expression-lazy-star
           regular-expression-match-ends-of-plus-when-not-nullable)
  :disable regular-expression-plus-of-fields)

(defruledl regular-expression-match-ends-of-rep-exp-when-min-1-and-no-max
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (not (regular-expression-nullable-p (rep-sub regex)))
                (<= (nfix start) (len cps)))
           (equal (regular-expression-match-ends (rep-exp regex 1 nil)
                                                 cps start ver)
                  (regular-expression-match-ends-after
                   (regular-expression-match-ends (rep-sub regex)
                                                  cps start ver)
                   (rep-exp regex 0 nil)
                   cps ver)))
  :enable (rep-exp
           rep-sub
           regular-expression-repeat-expansion
           regular-expression-repeat-at-least
           regular-expression-match-ends-of-plus-when-not-nullable)
  :disable regular-expression-plus-of-fields
  :expand ((:free (sub) (regular-expression-repeat-exactly sub 0))))

(defruledl regular-expression-match-ends-of-rep-exp-when-not-nullable
  (implies (and (or (regular-expression-case regex :plus)
                    (regular-expression-case regex :repeat))
                (not (regular-expression-nullable-p (rep-sub regex)))
                (natp min)
                (acl2::maybe-natp max)
                (<= (nfix start) (len cps)))
           (equal (regular-expression-match-ends (rep-exp regex min max)
                                                 cps start ver)
                  (b* (((when (equal max 0)) (list (nfix start)))
                       (more (regular-expression-match-ends-after
                              (regular-expression-match-ends (rep-sub regex)
                                                             cps start ver)
                              (rep-exp regex
                                       (if (equal min 0) 0 (- min 1))
                                       (and max (- max 1)))
                              cps ver))
                       ((unless (equal min 0)) more))
                    (if (rep-greedy regex)
                        (append more (list (nfix start)))
                      (cons (nfix start) more)))))
  :enable (regular-expression-match-ends-of-rep-exp-when-min-0-and-max
           regular-expression-match-ends-of-rep-exp-when-min-0-and-no-max
           regular-expression-match-ends-of-rep-exp-when-min-1-and-no-max
           natp
           posp
           acl2::maybe-natp)
  :disable (regular-expression-match-ends-of-rep-exp-of-plus
            regular-expression-match-ends-of-rep-exp-of-repeat)
  :cases ((equal max 0)
          (and (posp max) (posp min))
          (and (posp max) (equal min 0))
          (and (not max) (equal min 0))
          (and (not max) (equal min 1))
          (and (not max) (< 1 min))))

; The helper of the repetitions, when the ends for what is repeated
; are those of the :passing order, as a list,
; and what is repeated matches no empty stretch.

(local
 (defun-sk rejecting-same-p (regex cps ver)
   (forall (start)
           (equal (regular-expression-rejecting-match-ends regex cps start
                                                           ver)
                  (regular-expression-match-ends regex cps start ver)))
   :rewrite :direct))

(local (in-theory (disable rejecting-same-p)))

(local
 (defthm-regular-expression-rejecting-match-ends-flag
   (defthm rejecting-match-ends-same-lemma
     t
     :rule-classes nil
     :flag regular-expression-rejecting-match-ends)
   (defthm rejecting-match-ends-after-same-lemma
     t
     :rule-classes nil
     :flag regular-expression-rejecting-match-ends-after)
   (defthm rejecting-repeat-match-ends-same-lemma
     (implies (and (or (regular-expression-case regex :plus)
                       (regular-expression-case regex :repeat))
                   (rejecting-same-p (rep-sub regex) cps ver)
                   (not (regular-expression-nullable-p (rep-sub regex)))
                   (natp min)
                   (acl2::maybe-natp max))
              (equal (regular-expression-rejecting-repeat-match-ends
                      regex cps start min max ver)
                     (regular-expression-match-ends (rep-exp regex min max)
                                                    cps start ver)))
     :flag regular-expression-rejecting-repeat-match-ends)
   (defthm rejecting-repeat-match-ends-after-same-lemma
     (implies (and (or (regular-expression-case regex :plus)
                       (regular-expression-case regex :repeat))
                   (rejecting-same-p (rep-sub regex) cps ver)
                   (not (regular-expression-nullable-p (rep-sub regex)))
                   (natp min)
                   (acl2::maybe-natp max))
              (equal (regular-expression-rejecting-repeat-match-ends-after
                      mids regex cps start min max ver)
                     (regular-expression-match-ends-after
                      (mids-from mids start (equal min 0) (len cps))
                      (rep-exp regex
                               (if (equal min 0) 0 (- min 1))
                               (and max (if (equal max 0) 0 (- max 1))))
                      cps ver)))
     :rule-classes nil
     :flag regular-expression-rejecting-repeat-match-ends-after)
   :hints (("Goal"
            :in-theory
            (e/d (rep-sub
                  rep-greedy
                  natp
                  acl2::maybe-natp
                  regular-expression-match-ends-of-rep-exp-when-not-nullable)
                 (regular-expression-match-ends-of-rep-exp-of-plus
                  regular-expression-match-ends-of-rep-exp-of-repeat
                  regular-expression-match-ends-of-rep-exp-when-max-0
                  regular-expression-match-ends-of-rep-exp-when-min-not-0))
            :expand ((:free (min max)
                            (regular-expression-rejecting-repeat-match-ends
                             regex cps start min max ver))
                     (:free
                      (min max)
                      (regular-expression-rejecting-repeat-match-ends-after
                       mids regex cps start min max ver))
                     (:free (strict)
                            (mids-from mids start strict (len cps)))
                     (:free (mid mids regex)
                            (regular-expression-match-ends-after
                             (cons mid mids) regex cps ver)))))))

(defrulel regular-expression-rejecting-repeat-match-ends-of-plus-when-same
  (implies (and (regular-expression-case regex :plus)
                (rejecting-same-p (regular-expression-plus->sub regex)
                                  cps ver)
                (not (regular-expression-nullable-p
                      (regular-expression-plus->sub regex))))
           (equal (regular-expression-rejecting-repeat-match-ends
                   regex cps start 1 nil ver)
                  (regular-expression-match-ends regex cps start ver)))
  :enable rep-sub)

(defrulel regular-expression-rejecting-repeat-match-ends-of-repeat-when-same
  (implies (and (regular-expression-case regex :repeat)
                (rejecting-same-p (regular-expression-repeat->sub regex)
                                  cps ver)
                (not (regular-expression-nullable-p
                      (regular-expression-repeat->sub regex))))
           (equal (regular-expression-rejecting-repeat-match-ends
                   regex cps start
                   (regular-expression-repeat->min regex)
                   (regular-expression-repeat->max regex)
                   ver)
                  (regular-expression-match-ends regex cps start ver)))
  :enable rep-sub
  :disable (regular-expression-match-ends-of-rep-exp-when-max-0
            regular-expression-match-ends-of-rep-exp-when-min-not-0))

; The helper of the concatenation.

(defrulel regular-expression-rejecting-match-ends-after-when-same
  (implies (rejecting-same-p regex cps ver)
           (equal (regular-expression-rejecting-match-ends-after mids regex
                                                                 cps ver)
                  (regular-expression-match-ends-after mids regex cps ver)))
  :induct (len mids)
  :enable len
  :expand ((regular-expression-rejecting-match-ends-after mids regex cps
                                                          ver)
           (regular-expression-match-ends-after mids regex cps ver)))

; By induction on the regular expression.

(defrulel rejecting-same-p-when-repeated-parts-nonempty
  (implies (regular-expression-repeated-parts-nonempty-p regex)
           (rejecting-same-p regex cps ver))
  :induct (regex-ind regex)
  :expand ((rejecting-same-p regex cps ver)
           (regular-expression-repeated-parts-nonempty-p regex)
           (:free (start)
                  (regular-expression-rejecting-match-ends regex cps start
                                                           ver))
           (:free (start)
                  (regular-expression-match-ends regex cps start ver))))

(defrule regular-expression-rejecting-match-ends-when-repeated-parts-nonempty
  :parents (regular-expression-rejecting-match-theorems
            regular-expression-repeated-parts-nonempty-p)
  :short "The @(':rejecting') order is the @(':passing') order
          for a regular expression in which no repetition,
          with numbers or not, repeats a part that can match
          an empty stretch, as far as its form says."
  (implies (regular-expression-repeated-parts-nonempty-p regex)
           (equal (regular-expression-rejecting-match-ends regex cps start
                                                           ver)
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
     for the @(':passing') order,
     @(tsee regular-expression-ending-match-ends)
     for the @(':ending') order,
     and @(tsee regular-expression-rejecting-match-ends)
     for the @(':rejecting') order.
     The theorems say that the positions of the result
     are the ends of the matches, whatever the order;
     that the @(':passing') order and the @(':ending') order
     are the same where what an @('X+') repeats
     cannot match an empty stretch, as far as its form says
     (see @(tsee regular-expression-repetitions-nonempty-p));
     and that the three orders are the same
     where this holds of the repetitions with numbers too
     (see @(tsee regular-expression-repeated-parts-nonempty-p))."))
  (match-order-case
   order
   :passing (regular-expression-match-ends regex cps start ver)
   :ending (regular-expression-ending-match-ends regex cps start ver)
   :rejecting (regular-expression-rejecting-match-ends regex cps start ver))
  :hooks (:fix)

  ///

  (defrule member-equal-of-regular-expression-ordered-match-ends
    (iff (member-equal end
                       (regular-expression-ordered-match-ends order regex cps
                                                              start ver))
         (and (natp end)
              (regular-expression-match-p regex cps start end ver))))

  (defrule regular-expression-ordered-match-ends-when-repetitions-nonempty
    (implies (and (regular-expression-repetitions-nonempty-p regex)
                  (not (match-order-case order :rejecting)))
             (equal (regular-expression-ordered-match-ends order regex cps
                                                           start ver)
                    (regular-expression-match-ends regex cps start ver))))

  (defrule regular-expression-ordered-match-ends-when-repeated-parts-nonempty
    (implies (regular-expression-repeated-parts-nonempty-p regex)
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
    (implies (and (regular-expression-repetitions-nonempty-p regex)
                  (not (match-order-case order :rejecting)))
             (equal (regular-expression-ordered-search-from order regex cps
                                                            start ver)
                    (regular-expression-search-from regex cps start ver)))
    :induct (regular-expression-search-from regex cps start ver)
    :enable regular-expression-search-from)

  (defruled
    regular-expression-ordered-search-from-when-repeated-parts-nonempty
    (implies (regular-expression-repeated-parts-nonempty-p regex)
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
     for the @(':passing') order;
     that it is the same for the @(':ending') order
     where what an @('X+') repeats cannot match an empty stretch,
     as far as its form says
     (see @(tsee regular-expression-repetitions-nonempty-p));
     and that it is the same for the three orders
     where this holds of the repetitions with numbers too
     (see @(tsee regular-expression-repeated-parts-nonempty-p))."))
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
    (implies (and (regular-expression-repetitions-nonempty-p regex)
                  (not (match-order-case order :rejecting)))
             (equal (regular-expression-ordered-search order regex cps ver)
                    (regular-expression-search regex cps ver)))
    :enable
    (regular-expression-search
     regular-expression-ordered-search-from-when-repetitions-nonempty))

  (defrule regular-expression-ordered-search-when-repeated-parts-nonempty
    (implies (regular-expression-repeated-parts-nonempty-p regex)
             (equal (regular-expression-ordered-search order regex cps ver)
                    (regular-expression-search regex cps ver)))
    :enable
    (regular-expression-search
     regular-expression-ordered-search-from-when-repeated-parts-nonempty)))
