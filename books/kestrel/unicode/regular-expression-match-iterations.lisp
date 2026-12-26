; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "regular-expression-match-orders")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regular-expression-match-iterations
  :parents (regular-expressions unspecified-behavior)
  :short "Three ways in which a matcher of regular expressions
          goes from a match to the next one in a text,
          with a name for each."
  :long
  (xdoc::topstring
   (xdoc::p
    "A matcher can list the matches of a regular expression in a text,
     one after the other: it finds the first match
     (see @(tsee regular-expression-ordered-search)),
     then the first match from the end of that one, and so on.
     [UTS #18] does not say how
     (see @(see unspecified-behavior)).
     A match of the empty stretch needs a rule,
     because the search from its end would find it again;
     and the matchers do not have the same rule.
     This book gives a name to each of three.
     In all three, the first search is from the start of the text,
     and each of the other searches is from the end of the match before.
     At that position the empty stretch can be <i>barred</i>:
     the next match is not that stretch.
     The three differ in when it is barred,
     and in what the search then does at that position:")
   (xdoc::ul
    (xdoc::li
     "In the @(':retrying') iteration,
      it is barred after an empty match.
      The next match is then the first match at that position
      that is not empty, in the order of the matches;
      if there is none, the search goes on from the next position.")
    (xdoc::li
     "In the @(':advancing') iteration,
      it is barred after an empty match.
      The search then goes on from the next position:
      no match at that position is looked for.")
    (xdoc::li
     "In the @(':skipping') iteration,
      it is barred after every match.
      The next match is then the first match at that position,
      if it is not empty;
      if it is empty, or there is none,
      the search goes on from the next position."))
   (xdoc::p
    "For example, let @('X') be the letter a,
     in the text of the letter b, three letters a and the letter c.
     The matches of @('X*') in the first two iterations
     are the empty stretch at the position 0,
     the three letters a, the empty stretch at the position 4,
     after them, and the empty stretch at the position 5.
     The @(':skipping') iteration does not have the one at the position 4,
     which is where the match before it ends.
     And let @('Y') be a choice between the empty regular expression
     and the letter a, in the text of one letter a.
     The first match is the empty stretch at the position 0.
     The @(':retrying') iteration then has the letter,
     which is the first match at that position that is not empty,
     and the empty stretch at the position 1.
     The two others have that empty stretch and not the letter.")
   (xdoc::p
    "The matches of each search are in one of the orders
     of @(see regular-expression-match-orders),
     so @(tsee regular-expression-all-matches) takes
     the name of an iteration and the name of an order.
     The theorems (see @(see regular-expression-all-matches-theorems))
     say that each element of the list is a match;
     that the matches are in order and do not overlap,
     and that the match after an empty match ends after it;
     that the list of the @(':skipping') iteration
     is that of the @(':advancing') iteration
     without each empty match that starts where the match before it ends;
     and that the three iterations give the same list
     for a regular expression that cannot match the empty stretch,
     as far as its form says
     (see @(tsee regular-expression-nullable-p)).")
   (xdoc::p
    "The next position is one code point later.
     A matcher whose positions count the code units of an encoding form
     can go one code unit later instead,
     into the middle of the code units of a code point;
     that is not modeled here.")
   (xdoc::p
    "See @(see unicode-coverage), under the programming languages,
     for the implementations that have each iteration."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The implementations that are known to have each iteration,
; from the comparison of 2026-12-26 that the file README.md describes
; (section "Validation"):
;
;   :retrying   Perl (the modifier g),
;               PCRE2 (through preg_match_all of PHP),
;               Python (re.finditer)
;   :advancing  Java (Matcher.find), Ruby (String#scan),
;               JavaScript (matchAll, with the flags g and u)
;   :skipping   Go (FindAllStringIndex of the package regexp),
;               the Rust crate regex (find_iter)
;
; Each has the list of its iteration on every text of that comparison
; whose regular expression has no quantifier on a part
; that can match the empty stretch.

(fty::deftagsum match-iteration
  :short "Fixtype of the names of the ways of going
          from a match of a regular expression to the next one."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see regular-expression-match-iterations)."))
  (:retrying ())
  (:advancing ())
  (:skipping ())
  :pred match-iteration-p)

;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp))) ; for the type with fields of naturals

(fty::defprod match-stretch
  :short "Fixtype of the stretches of a text that are matches."
  :long
  (xdoc::topstring
   (xdoc::p
    "A stretch is given by its start and its end,
     which are positions in the text:
     the numbers of the code points before its first code point
     and before the code point after its last one.
     It is empty if the two are equal."))
  ((start nat)
   (end nat))
  :pred match-stretch-p)

(local (in-theory (disable nfix natp)))

;;;;;;;;;;;;;;;;;;;;

(fty::deflist match-stretch-list
  :short "Fixtype of lists of stretches of a text that are matches."
  :elt-type match-stretch
  :true-listp t
  :elementp-of-nil nil
  :pred match-stretch-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define first-position-other-than ((positions nat-listp) (position natp))
  :returns (mv (found booleanp)
               (other natp :rule-classes (:rewrite :type-prescription)))
  :short "The first position of a list that is not a given position."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether there is one.
     For the list of the ends of the matches that start at a position
     and that position, it is the end of the first match there
     that is not empty.
     This function is this library's own."))
  (b* (((when (endp positions)) (mv nil 0))
       (first (lnfix (car positions)))
       ((unless (equal first (lnfix position))) (mv t first)))
    (first-position-other-than (cdr positions) position))
  :hooks (:fix)

  ///

  (defret member-equal-of-first-position-other-than
    (implies (and found
                  (nat-listp positions))
             (member-equal other positions))
    :hints (("Goal" :induct t :in-theory (enable nfix))))

  (defret first-position-other-than-is-other
    (implies found
             (not (equal other (nfix position))))
    :hints (("Goal" :induct t))))

;;;;;;;;;;;;;;;;;;;;

(defrulel nfix-of-1+-nfix
  (equal (nfix (+ 1 (nfix i)))
         (+ 1 (nfix i)))
  :enable nfix)

(defrulel nfix-when-natp-of-position
  (implies (natp x)
           (equal (nfix x)
                  x))
  :enable (nfix natp))

; The bounds of a match.
; The lemma that gives them, in the book regular-expressions.lisp,
; is not a rule, and its hypothesis is not a term of the goals below.
; So it is brought in with a hint, in the lemmas up to the definition
; of REGULAR-EXPRESSION-NEXT-MATCH, which make rules
; for the terms that the definitions of this book have:
; an end of a list of ends, the first end,
; and the first end that is not the position.

(defrulel bounds-when-member-equal-of-regular-expression-ordered-match-ends
  (implies (member-equal end
                         (regular-expression-ordered-match-ends order
                                                                regex
                                                                cps
                                                                start
                                                                ver))
           (and (<= (nfix start) end)
                (<= end (len cps))))
  :rule-classes :forward-chaining
  :use bounds-when-regular-expression-match-p
  :enable nfix)

(defrulel first-position-other-than-of-ordered-match-ends-bounds
  (b* ((ends (regular-expression-ordered-match-ends order
                                                    regex
                                                    cps
                                                    position
                                                    ver))
       ((mv found other) (first-position-other-than ends position)))
    (implies found
             (and (< (nfix position) other)
                  (<= other (len cps)))))
  :rule-classes :linear
  :use ((:instance member-equal-of-first-position-other-than
                   (positions (regular-expression-ordered-match-ends
                               order regex cps position ver)))
        (:instance first-position-other-than-is-other
                   (positions (regular-expression-ordered-match-ends
                               order regex cps position ver))))
  :disable (member-equal-of-first-position-other-than
            first-position-other-than-is-other
            member-equal-of-regular-expression-ordered-match-ends))

(defrulel regular-expression-match-p-of-first-position-other-than
  (b* ((ends (regular-expression-ordered-match-ends order
                                                    regex
                                                    cps
                                                    position
                                                    ver))
       ((mv found other) (first-position-other-than ends position)))
    (implies found
             (regular-expression-match-p regex cps position other ver)))
  :use (:instance member-equal-of-first-position-other-than
                  (positions (regular-expression-ordered-match-ends
                              order regex cps position ver)))
  :disable member-equal-of-first-position-other-than)

(defrulel natp-of-car-of-regular-expression-ordered-match-ends
  (implies (consp (regular-expression-ordered-match-ends order
                                                         regex
                                                         cps
                                                         position
                                                         ver))
           (natp (car (regular-expression-ordered-match-ends order
                                                             regex
                                                             cps
                                                             position
                                                             ver))))
  :rule-classes :type-prescription)

(defrulel car-of-regular-expression-ordered-match-ends-bounds
  (b* ((ends (regular-expression-ordered-match-ends order
                                                    regex
                                                    cps
                                                    position
                                                    ver)))
    (implies (consp ends)
             (and (<= (nfix position) (car ends))
                  (<= (car ends) (len cps))
                  (regular-expression-match-p regex
                                              cps
                                              position
                                              (car ends)
                                              ver))))
  :rule-classes ((:linear
                  :corollary
                  (b* ((ends (regular-expression-ordered-match-ends order
                                                                    regex
                                                                    cps
                                                                    position
                                                                    ver)))
                    (implies (consp ends)
                             (and (<= (nfix position) (car ends))
                                  (<= (car ends) (len cps))))))
                 (:rewrite
                  :corollary
                  (b* ((ends (regular-expression-ordered-match-ends order
                                                                    regex
                                                                    cps
                                                                    position
                                                                    ver)))
                    (implies (consp ends)
                             (regular-expression-match-p regex
                                                         cps
                                                         position
                                                         (car ends)
                                                         ver))))
                 (:forward-chaining
                  :corollary
                  (implies (and (regular-expression-ordered-match-ends
                                 order regex cps position ver)
                                (natp position))
                           (<= position (len cps)))))
  :use ((:instance member-equal-of-regular-expression-ordered-match-ends
                   (start position)
                   (end (car (regular-expression-ordered-match-ends
                              order regex cps position ver))))
        (:instance bounds-when-regular-expression-match-p
                   (start position)
                   (end (car (regular-expression-ordered-match-ends
                              order regex cps position ver)))))
  :disable member-equal-of-regular-expression-ordered-match-ends)

(defrulel regular-expression-ordered-search-from-bounds
  (b* (((mv found match-start match-end)
        (regular-expression-ordered-search-from order regex cps start ver)))
    (implies found
             (and (<= match-start match-end)
                  (<= match-end (len cps)))))
  :rule-classes :linear
  :induct (regular-expression-ordered-search-from order regex cps start ver)
  :enable regular-expression-ordered-search-from)

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-next-match ((iteration match-iteration-p)
                                       (order match-order-p)
                                       (regex regular-expression-p)
                                       (cps code-point-listp)
                                       (position natp)
                                       (barred booleanp)
                                       (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription)))
  :short "The next match of a regular expression in a text,
          from a position, in the iteration and the order that have a name,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is the end of the match before, or 0,
     and @('barred') says whether the empty stretch at that position
     is barred (see @(see regular-expression-match-iterations)).
     If it is not, the match is that of
     @(tsee regular-expression-ordered-search-from).
     If it is, the match is at the position
     in the cases that the name of the iteration gives,
     and otherwise the result of that search from the next position.
     The first result says whether there is a match,
     and the two others are its start and its end.")
   (xdoc::p
    "[UTS #18] does not define this function,
     which is this library's own.
     The theorems say that the result is a match,
     that it starts at the position or after it,
     and that it ends after the position
     when the empty stretch there is barred."))
  (b* ((position (lnfix position))
       ((unless barred)
        (regular-expression-ordered-search-from order regex cps position ver))
       (ends (regular-expression-ordered-match-ends order
                                                    regex
                                                    cps
                                                    position
                                                    ver))
       ((mv found end)
        (match-iteration-case
         iteration
         :retrying (first-position-other-than ends position)
         :advancing (mv nil 0)
         :skipping (if (and (consp ends)
                            (not (equal (lnfix (car ends)) position)))
                       (mv t (lnfix (car ends)))
                     (mv nil 0))))
       ((when found) (mv t position end)))
    (regular-expression-ordered-search-from order
                                            regex
                                            cps
                                            (+ 1 position)
                                            ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

; The match that a search finds is the first match at its start.

(defruledl ends-at-start-of-regular-expression-ordered-search-from
  (b* (((mv found match-start match-end)
        (regular-expression-ordered-search-from order regex cps start ver))
       (ends (regular-expression-ordered-match-ends order
                                                    regex
                                                    cps
                                                    match-start
                                                    ver)))
    (implies found
             (and (consp ends)
                  (equal (car ends) match-end))))
  :induct (regular-expression-ordered-search-from order regex cps start ver)
  :enable regular-expression-ordered-search-from)

(defrulel regular-expression-ordered-search-from-beyond-the-text
  (implies (< (len cps) (nfix start))
           (equal (regular-expression-ordered-search-from order
                                                          regex
                                                          cps
                                                          start
                                                          ver)
                  (mv nil 0 0)))
  :expand (regular-expression-ordered-search-from order regex cps start ver))

;;;;;;;;;;;;;;;;;;;;

(defsection regular-expression-next-match-bounds
  :parents (regular-expression-next-match)
  :short "The next match starts at the position or after it,
          ends in the text, and, when the empty stretch at the position
          is barred, ends after the position."

  (defret regular-expression-next-match-bounds
    (implies found
             (and (<= (nfix position) match-start)
                  (<= match-start match-end)
                  (<= match-end (len cps))))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable regular-expression-next-match)))
    :fn regular-expression-next-match)

  (defret regular-expression-next-match-ends-after-when-barred
    (implies (and found
                  barred)
             (< (nfix position) match-end))
    :rule-classes :linear
    :hints (("Goal" :in-theory (enable regular-expression-next-match)))
    :fn regular-expression-next-match)

  (defret regular-expression-match-p-of-regular-expression-next-match
    (implies found
             (regular-expression-match-p regex cps match-start match-end ver))
    :hints (("Goal" :in-theory (enable regular-expression-next-match)))
    :fn regular-expression-next-match))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-matches-from ((iteration match-iteration-p)
                                         (order match-order-p)
                                         (regex regular-expression-p)
                                         (cps code-point-listp)
                                         (position natp)
                                         (barred booleanp)
                                         (ver versionp))
  :returns (matches match-stretch-listp)
  :short "The matches of a regular expression in a text, one after the other
          from a position, in the iteration and the order that have a name,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee regular-expression-next-match),
     which gives the first match of the list.
     The others are the matches from the end of that one,
     where the empty stretch is barred
     after every match in the @(':skipping') iteration,
     and after an empty match in the two others.
     See @(tsee regular-expression-all-matches),
     which is this from the position 0 with nothing barred.
     This function is this library's own."))
  (b* (((mv found start end)
        (regular-expression-next-match iteration
                                       order
                                       regex
                                       cps
                                       position
                                       barred
                                       ver))
       ((unless found) nil)
       (barred (match-iteration-case iteration
                                     :skipping t
                                     :otherwise (equal start end))))
    (cons (make-match-stretch :start start :end end)
          (regular-expression-matches-from iteration
                                           order
                                           regex
                                           cps
                                           end
                                           barred
                                           ver)))
  :measure (+ (* 2 (nfix (- (+ 1 (len cps)) (nfix position))))
              (if barred 0 1))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv regular-expression-matches-from
    :hints (("Goal"
             :in-theory (disable match-iteration-fix-when-retrying
                                 match-iteration-fix-when-advancing
                                 match-iteration-fix-when-skipping)
             :induct (regular-expression-matches-from iteration
                                                      order
                                                      regex
                                                      cps
                                                      position
                                                      barred
                                                      ver)
             :expand ((:free (iteration)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver))
                      (:free (order)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver))
                      (:free (regex)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver))
                      (:free (cps)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver))
                      (:free (position)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver))
                      (:free (barred)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver))
                      (:free (ver)
                       (regular-expression-matches-from iteration
                                                        order
                                                        regex
                                                        cps
                                                        position
                                                        barred
                                                        ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-all-matches ((iteration match-iteration-p)
                                        (order match-order-p)
                                        (regex regular-expression-p)
                                        (cps code-point-listp)
                                        (ver versionp))
  :returns (matches match-stretch-listp)
  :short "The matches of a regular expression in a text, one after the other,
          in the iteration and the order that have a name,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see regular-expression-match-iterations)
     for the three iterations, and
     @(see regular-expression-match-orders) for the three orders.
     The result is the list of the matches,
     each by its start and its end,
     in the order in which they are found.
     [UTS #18] does not define this function,
     which is this library's own:
     see @(see regular-expression-all-matches-theorems)
     for what is proved of it."))
  (regular-expression-matches-from iteration order regex cps 0 nil ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define match-stretches-in-order-p ((matches match-stretch-listp)
                                    (position natp)
                                    (barred booleanp))
  :returns (yes/no booleanp)
  :short "Check that the stretches of a list come one after the other
          from a position, and that none is the empty stretch
          at a position where one is barred."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each stretch starts at the position or after it,
     and the others come one after the other from its end.
     If @('barred') is true, the first stretch ends after the position;
     and for the stretches after an empty stretch
     the check is made in the same way from its position.
     So the stretches do not overlap,
     and the stretch that follows an empty one is not that one again.
     This function is this library's own."))
  (b* (((when (endp matches)) t)
       ((match-stretch match) (car matches)))
    (and (<= (lnfix position) match.start)
         (<= match.start match.end)
         (or (not barred)
             (< (lnfix position) match.end))
         (match-stretches-in-order-p (cdr matches)
                                     match.end
                                     (equal match.start match.end))))
  :hooks (:fix))

(defrulel match-stretches-in-order-p-when-barred
  (implies (match-stretches-in-order-p matches position t)
           (match-stretches-in-order-p matches position barred))
  :expand ((:free (barred)
            (match-stretches-in-order-p matches position barred))))

;;;;;;;;;;;;;;;;;;;;

(define match-stretches-without-adjacent-empty ((matches match-stretch-listp)
                                                (position natp)
                                                (barred booleanp))
  :returns (new-matches match-stretch-listp)
  :short "A list of stretches without each empty stretch
          that starts where the stretch before it ends."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two other arguments are for the first stretch of the list:
     it is left out if @('barred') is true
     and it is the empty stretch at the position.
     With @('barred') false, the first stretch is kept.
     A stretch that is left out counts as the stretch before the next one.
     This function is this library's own."))
  (b* (((when (endp matches)) nil)
       ((match-stretch match) (car matches))
       (rest (match-stretches-without-adjacent-empty (cdr matches)
                                                     match.end
                                                     t)))
    (if (and barred
             (equal match.start match.end)
             (equal match.start (lnfix position)))
        rest
      (cons (match-stretch-fix match) rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Each match of the list is a match, and the matches are in order.

(defruledl regular-expression-match-p-when-member-equal-of-matches-from
  (implies (member-equal match
                         (regular-expression-matches-from iteration
                                                          order
                                                          regex
                                                          cps
                                                          position
                                                          barred
                                                          ver))
           (regular-expression-match-p regex
                                       cps
                                       (match-stretch->start match)
                                       (match-stretch->end match)
                                       ver))
  :induct (regular-expression-matches-from iteration
                                           order
                                           regex
                                           cps
                                           position
                                           barred
                                           ver)
  :enable regular-expression-matches-from)

(defruledl match-stretches-in-order-p-of-regular-expression-matches-from
  (match-stretches-in-order-p
   (regular-expression-matches-from iteration
                                    order
                                    regex
                                    cps
                                    position
                                    barred
                                    ver)
   position
   barred)
  :induct (regular-expression-matches-from iteration
                                           order
                                           regex
                                           cps
                                           position
                                           barred
                                           ver)
  :enable (regular-expression-matches-from
           match-stretches-in-order-p
           nfix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The :skipping iteration and the :advancing iteration.
;
; After a match that is the first match at its start,
; the :advancing iteration goes on from the end of the match,
; with the empty stretch there barred if the match is empty.
; If it is, the iteration from that position with nothing barred
; gives that match again and then the same matches.
; So, without that match, the two lists are the same.

(defrulel without-adjacent-empty-of-advancing-matches-from-after-match
  (implies (and (match-iteration-case advancing :advancing)
                (natp start)
                (natp end)
                (implies (equal start end)
                         (b* ((ends (regular-expression-ordered-match-ends
                                     order regex cps start ver)))
                           (and (consp ends)
                                (equal (car ends) end)))))
           (equal (match-stretches-without-adjacent-empty
                   (regular-expression-matches-from advancing
                                                    order
                                                    regex
                                                    cps
                                                    end
                                                    (equal start end)
                                                    ver)
                   end
                   t)
                  (match-stretches-without-adjacent-empty
                   (regular-expression-matches-from advancing
                                                    order
                                                    regex
                                                    cps
                                                    end
                                                    nil
                                                    ver)
                   end
                   t)))
  :cases ((equal start end))
  :expand ((regular-expression-matches-from advancing
                                            order
                                            regex
                                            cps
                                            end
                                            nil
                                            ver)
           (regular-expression-ordered-search-from order
                                                   regex
                                                   cps
                                                   end
                                                   ver)
           (:free (match rest position barred)
            (match-stretches-without-adjacent-empty (cons match rest)
                                                    position
                                                    barred)))
  :enable regular-expression-next-match)

(defruledl skipping-matches-from-in-terms-of-advancing
  (implies (and (match-iteration-case skipping :skipping)
                (natp position))
           (equal (regular-expression-matches-from skipping
                                                   order
                                                   regex
                                                   cps
                                                   position
                                                   barred
                                                   ver)
                  (match-stretches-without-adjacent-empty
                   (regular-expression-matches-from (match-iteration-advancing)
                                                    order
                                                    regex
                                                    cps
                                                    position
                                                    nil
                                                    ver)
                   position
                   barred)))
  :induct (regular-expression-matches-from skipping
                                           order
                                           regex
                                           cps
                                           position
                                           barred
                                           ver)
  :expand ((:free (barred)
            (regular-expression-matches-from skipping
                                             order
                                             regex
                                             cps
                                             position
                                             barred
                                             ver))
           (:free (position barred)
            (match-stretches-without-adjacent-empty nil position barred))
           (:free (barred)
            (regular-expression-matches-from '(:advancing)
                                             order
                                             regex
                                             cps
                                             position
                                             barred
                                             ver))
           (regular-expression-ordered-search-from order
                                                   regex
                                                   cps
                                                   position
                                                   ver)
           (:free (match rest position barred)
            (match-stretches-without-adjacent-empty (cons match rest)
                                                    position
                                                    barred)))
  :enable ((:induction regular-expression-matches-from)
           regular-expression-next-match
           ends-at-start-of-regular-expression-ordered-search-from))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A regular expression that cannot match the empty stretch.
; Every search is then a plain one from the end of the match before:
; the function below, in which the test of the end is for the termination.

(local
 (define plain-matches-from ((order match-order-p)
                             (regex regular-expression-p)
                             (cps code-point-listp)
                             (position natp)
                             (ver versionp))
   :returns (matches match-stretch-listp)
   (b* (((mv found start end)
         (regular-expression-ordered-search-from order regex cps position
                                                 ver))
        ((unless (and found
                      (< (lnfix position) end)))
         nil))
     (cons (make-match-stretch :start start :end end)
           (plain-matches-from order regex cps end ver)))
   :measure (nfix (- (+ 1 (len cps)) (nfix position)))
   :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
   :hooks nil))

(defrulel car-is-not-position-when-not-member-equal
  (implies (and (not (member-equal position positions))
                (consp positions))
           (not (equal (car positions) position))))

(defrulel regular-expression-ordered-search-from-not-empty-when-not-nullable
  (b* (((mv found match-start match-end)
        (regular-expression-ordered-search-from order regex cps start ver)))
    (implies (and found
                  (not (regular-expression-nullable-p regex)))
             (< match-start match-end)))
  :rule-classes :linear
  :induct (regular-expression-ordered-search-from order regex cps start ver)
  :enable regular-expression-ordered-search-from)

(defrulel first-position-other-than-when-not-member-equal
  (implies (and (not (member-equal position positions))
                (natp position)
                (nat-listp positions))
           (equal (first-position-other-than positions position)
                  (mv (consp positions)
                      (nfix (car positions)))))
  :expand (first-position-other-than positions position))

(defruledl regular-expression-matches-from-when-not-nullable
  (implies (and (not (regular-expression-nullable-p regex))
                (natp position)
                (or (not barred)
                    (not (match-iteration-case iteration :advancing))))
           (equal (regular-expression-matches-from iteration
                                                   order
                                                   regex
                                                   cps
                                                   position
                                                   barred
                                                   ver)
                  (plain-matches-from order regex cps position ver)))
  :induct (regular-expression-matches-from iteration
                                           order
                                           regex
                                           cps
                                           position
                                           barred
                                           ver)
  :expand ((:free (barred)
            (regular-expression-matches-from iteration
                                             order
                                             regex
                                             cps
                                             position
                                             barred
                                             ver))
           (plain-matches-from order regex cps position ver)
           (regular-expression-ordered-search-from order
                                                   regex
                                                   cps
                                                   position
                                                   ver))
  :enable ((:induction regular-expression-matches-from)
           regular-expression-next-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection regular-expression-all-matches-theorems
  :parents (regular-expression-all-matches)
  :short "Theorems about the matches of a regular expression in a text,
          one after the other."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@('regular-expression-match-p-when-member-equal-of-all-matches'):
      each stretch of the list is a match of the regular expression
      (see @(tsee regular-expression-match-p)), in each iteration.")
    (xdoc::li
     "@('match-stretches-in-order-p-of-regular-expression-all-matches'):
      the matches come one after the other from the start of the text,
      and the match that follows an empty match
      ends after it (see @(tsee match-stretches-in-order-p)).")
    (xdoc::li
     "@('regular-expression-all-matches-when-skipping'):
      the list of the @(':skipping') iteration
      is that of the @(':advancing') iteration
      without each empty match that starts where the match before it ends
      (see @(tsee match-stretches-without-adjacent-empty)).
      It is disabled.")
    (xdoc::li
     "@('regular-expression-all-matches-when-not-nullable'):
      for a regular expression that cannot match the empty stretch,
      as far as its form says
      (see @(tsee regular-expression-nullable-p)),
      any two iterations give the same list.
      It is not a rule: it has a variable for each of the two."))
   (xdoc::p
    "The @(':retrying') iteration has no such relation to the two others:
     after an empty match it can take a match at the same position,
     and go on from the end of that one,
     past matches that the two others list.
     The proof of the third theorem goes along the @(':skipping') iteration.
     A match that a search finds is the first match at its start;
     so, after an empty match, the @(':advancing') iteration
     from the same position with nothing barred
     would give that match again and then go on as it does:
     the two lists are the same once that match is left out."))

  (defrule regular-expression-match-p-when-member-equal-of-all-matches
    (implies (member-equal match
                           (regular-expression-all-matches iteration
                                                           order
                                                           regex
                                                           cps
                                                           ver))
             (regular-expression-match-p regex
                                         cps
                                         (match-stretch->start match)
                                         (match-stretch->end match)
                                         ver))
    :enable (regular-expression-all-matches
             regular-expression-match-p-when-member-equal-of-matches-from))

  (defrule match-stretches-in-order-p-of-regular-expression-all-matches
    (match-stretches-in-order-p
     (regular-expression-all-matches iteration order regex cps ver)
     0
     nil)
    :enable (regular-expression-all-matches
             match-stretches-in-order-p-of-regular-expression-matches-from))

  (defruled regular-expression-all-matches-when-skipping
    (implies (match-iteration-case iteration :skipping)
             (equal (regular-expression-all-matches iteration
                                                    order
                                                    regex
                                                    cps
                                                    ver)
                    (match-stretches-without-adjacent-empty
                     (regular-expression-all-matches
                      (match-iteration-advancing)
                      order
                      regex
                      cps
                      ver)
                     0
                     nil)))
    :enable (regular-expression-all-matches
             skipping-matches-from-in-terms-of-advancing))

  (defrule regular-expression-all-matches-when-not-nullable
    (implies (not (regular-expression-nullable-p regex))
             (equal (regular-expression-all-matches iteration1
                                                    order
                                                    regex
                                                    cps
                                                    ver)
                    (regular-expression-all-matches iteration2
                                                    order
                                                    regex
                                                    cps
                                                    ver)))
    :rule-classes nil
    :enable (regular-expression-all-matches
             regular-expression-matches-from-when-not-nullable)))
