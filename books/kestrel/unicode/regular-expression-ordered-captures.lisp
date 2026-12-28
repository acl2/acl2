; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "regular-expression-captures")
(include-book "regular-expression-match-orders")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regular-expression-ordered-captures
  :parents (regular-expression-captures
            regular-expression-match-orders
            unspecified-behavior)
  :short "The stretches that the groups of a regular expression match,
          in each of the three named orders of the matches."
  :long
  (xdoc::topstring
   (xdoc::p
    "@(tsee regular-expression-capture-matches) gives the matches
     of a regular expression from a position, each with its captures,
     in the @(':passing') order
     (see @(see regular-expression-match-orders)).
     This book has the same for the two other orders,
     and the functions that take the name of an order:
     @(tsee regular-expression-ordered-capture-matches)
     and @(tsee regular-expression-ordered-search-captures).
     These definitions are of a behavior
     that the Unicode specifications do not address
     (see @(see unspecified-behavior)):
     [UTS #18] says nothing about groups.")
   (xdoc::p
    "The orders do not keep the captures in the same way.")
   (xdoc::ul
    (xdoc::li
     "In the @(':passing') order and in the @(':ending') order
      a capture stays until the group matches again.
      After the two repetitions of a choice between a group
      with the letter a and the letter b, in the text of a and b,
      the group has the letter a.")
    (xdoc::li
     "In the @(':rejecting') order,
      each repetition of a repeated part starts
      without the captures of the groups of that part:
      this is step 4 of the operation @('RepeatMatcher') of [ECMA-262].
      In the example the group has no capture,
      because it did not match in the second repetition.
      When a repetition is not made, or is rejected,
      the captures are those after the repetition before it."))
   (xdoc::p
    "For each order, the ends of the matches with captures
     are the ends of the matches, in the same order:
     see @('capture-match-list-ends-of-ending-capture-matches')
     and @('capture-match-list-ends-of-rejecting-capture-matches').
     So the search with captures finds the match
     of @(tsee regular-expression-ordered-search).")
   (xdoc::p
    "See @(see unicode-coverage), under the programming languages,
     for the implementations that were compared with each."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel nfix-of-len
  (equal (nfix (len x))
         (len x))
  :enable nfix)

(defrulel nfix-of-capture-match->end
  (equal (nfix (capture-match->end x))
         (capture-match->end x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The :ending order.

(defines regular-expression-ending-capture-matches
  :short "The matches of a regular expression that start at a position
          of a text, each with its end and its captures,
          in the @(':ending') order."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee regular-expression-ending-match-ends)
     with the captures.
     The captures are kept as in
     @(tsee regular-expression-capture-matches):
     a group that matches sets its capture,
     and a capture stays until the group matches again.
     The theorem
     @('capture-match-list-ends-of-ending-capture-matches')
     says that the ends of the result
     are the result of @(tsee regular-expression-ending-match-ends)."))

  (define regular-expression-ending-capture-matches
    ((regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (captures group-capture-listp)
     (ver versionp))
    :returns (matches capture-match-listp)
    (b* ((start (lnfix start))
         ((unless (<= start (len cps))) nil))
      (regular-expression-case
       regex
       :concat (regular-expression-ending-capture-matches-after
                (regular-expression-ending-capture-matches
                 regex.left cps start captures ver)
                regex.right
                cps
                ver)
       :alt (append (regular-expression-ending-capture-matches
                     regex.left cps start captures ver)
                    (regular-expression-ending-capture-matches
                     regex.right cps start captures ver))
       :plus (regular-expression-ending-plus-capture-matches-after
              (regular-expression-ending-capture-matches
               regex.sub cps start captures ver)
              regex
              cps
              start
              ver)
       :repeat (regular-expression-ending-capture-matches
                (regular-expression-repeat-expansion regex)
                cps start captures ver)
       :group (capture-matches-of-group
               (regular-expression-ending-capture-matches
                regex.sub cps start captures ver)
               regex.index
               start)
       :otherwise (capture-matches-with-ends
                   (regular-expression-match-ends regex cps start ver)
                   captures)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    3
                    0)))

  (define regular-expression-ending-capture-matches-after
    ((matches capture-match-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (ver versionp))
    :returns (new-matches capture-match-listp)
    :parents nil
    ;; The matches of REGEX that start at the end of each match in MATCHES,
    ;; with the captures of that match, in order.
    (b* (((when (endp matches)) nil)
         ((capture-match match) (car matches)))
      (append (regular-expression-ending-capture-matches
               regex cps match.end match.captures ver)
              (regular-expression-ending-capture-matches-after
               (cdr matches) regex cps ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (+ 1 (len cps))
                    0
                    (len matches))))

  (define regular-expression-ending-plus-capture-matches-after
    ((matches capture-match-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (new-matches capture-match-listp)
    :parents nil
    ;; For each match in MATCHES, in order: the match itself,
    ;; if its end is START; and, if its end is after START,
    ;; the matches of the repetition REGEX from that end
    ;; and the match itself, which is last if REGEX is greedy
    ;; and first if it is lazy.
    (b* (((when (endp matches)) nil)
         (start (lnfix start))
         ((capture-match match) (car matches))
         (rest (regular-expression-ending-plus-capture-matches-after
                (cdr matches) regex cps start ver))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start match.end)
                       (<= match.end (len cps))))
          rest)
         (here (capture-match match.end match.captures))
         ((when (equal match.end start)) (cons here rest))
         (further (regular-expression-ending-capture-matches
                   regex cps match.end match.captures ver)))
      (append (if (regular-expression-plus->greedy regex)
                  (append further (list here))
                (cons here further))
              rest))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    2
                    (len matches))))

  :hints (("Goal" :in-theory (enable nfix fix len)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-ending-capture-matches
    :hints (("Goal" :in-theory (enable nfix))))

  (fty::deffixequiv-mutual regular-expression-ending-capture-matches))

;;;;;;;;;;;;;;;;;;;;

(defthm-regular-expression-ending-capture-matches-flag
  (defthm capture-match-list-ends-of-ending-capture-matches
    (equal (capture-match-list-ends
            (regular-expression-ending-capture-matches regex cps start
                                                       captures ver))
           (regular-expression-ending-match-ends regex cps start ver))
    :flag regular-expression-ending-capture-matches)
  (defthm capture-match-list-ends-of-ending-capture-matches-after
    (equal (capture-match-list-ends
            (regular-expression-ending-capture-matches-after matches regex
                                                             cps ver))
           (regular-expression-ending-match-ends-after
            (capture-match-list-ends matches)
            regex
            cps
            ver))
    :flag regular-expression-ending-capture-matches-after)
  (defthm capture-match-list-ends-of-ending-plus-capture-matches-after
    (equal (capture-match-list-ends
            (regular-expression-ending-plus-capture-matches-after
             matches regex cps start ver))
           (regular-expression-ending-plus-match-ends-after
            (capture-match-list-ends matches)
            regex
            cps
            start
            ver))
    :flag regular-expression-ending-plus-capture-matches-after)
  :hints (("Goal"
           :expand ((regular-expression-ending-capture-matches
                     regex cps start captures ver)
                    (regular-expression-ending-capture-matches-after
                     matches regex cps ver)
                    (regular-expression-ending-plus-capture-matches-after
                     matches regex cps start ver)
                    (regular-expression-ending-match-ends regex cps start ver)
                    (regular-expression-ending-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     ver)
                    (regular-expression-ending-plus-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     start
                     ver)
                    (regular-expression-ending-match-ends-after
                     nil regex cps ver)
                    (regular-expression-ending-plus-match-ends-after
                     nil regex cps start ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The :rejecting order.

(define regular-expression-group-indices ((regex regular-expression-p))
  :returns (indices nat-listp)
  :short "The numbers of the groups of a regular expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "A number is in the list once for each group that has it."))
  (regular-expression-case
   regex
   :concat (append (regular-expression-group-indices regex.left)
                   (regular-expression-group-indices regex.right))
   :alt (append (regular-expression-group-indices regex.left)
                (regular-expression-group-indices regex.right))
   :plus (regular-expression-group-indices regex.sub)
   :repeat (regular-expression-group-indices regex.sub)
   :group (cons regex.index (regular-expression-group-indices regex.sub))
   :otherwise nil)
  :measure (regular-expression-count regex)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define group-captures-without ((indices nat-listp)
                                (captures group-capture-listp))
  :returns (new-captures group-capture-listp)
  :short "A list of captures without those of the groups
          whose numbers are in a list."
  (b* (((when (endp captures)) nil)
       ((group-capture capture) (car captures))
       (rest (group-captures-without indices (cdr captures))))
    (if (member-equal capture.index (nat-list-fix indices))
        rest
      (cons (group-capture-fix capture) rest)))
  :hooks (:fix)

  ///

  (defrule group-capture-with-index-of-group-captures-without
    (equal (group-capture-with-index index
                                     (group-captures-without indices
                                                             captures))
           (if (member-equal (nfix index) (nat-list-fix indices))
               nil
             (group-capture-with-index index captures)))
    :induct (len captures)
    :enable (len group-capture-with-index)))

;;;;;;;;;;;;;;;;;;;;

(defines regular-expression-rejecting-capture-matches
  :short "The matches of a regular expression that start at a position
          of a text, each with its end and its captures,
          in the @(':rejecting') order."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee regular-expression-rejecting-match-ends)
     with the captures, which are kept as [ECMA-262] says.
     A group that matches sets its capture.
     Each time the part that a repetition repeats is tried,
     it starts without the captures of the groups of that part
     (see @(tsee regular-expression-group-indices)
     and @(tsee group-captures-without)):
     step 4 of the operation @('RepeatMatcher').
     The match that makes no more repetition
     has the captures as they are after the repetitions made so far.
     The theorem
     @('capture-match-list-ends-of-rejecting-capture-matches')
     says that the ends of the result
     are the result of @(tsee regular-expression-rejecting-match-ends)."))

  (define regular-expression-rejecting-capture-matches
    ((regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (captures group-capture-listp)
     (ver versionp))
    :returns (matches capture-match-listp)
    (b* ((start (lnfix start))
         ((unless (<= start (len cps))) nil))
      (regular-expression-case
       regex
       :concat (regular-expression-rejecting-capture-matches-after
                (regular-expression-rejecting-capture-matches
                 regex.left cps start captures ver)
                regex.right
                cps
                ver)
       :alt (append (regular-expression-rejecting-capture-matches
                     regex.left cps start captures ver)
                    (regular-expression-rejecting-capture-matches
                     regex.right cps start captures ver))
       :plus (regular-expression-rejecting-repeat-capture-matches
              regex cps start captures 1 nil ver)
       :repeat (regular-expression-rejecting-repeat-capture-matches
                regex cps start captures regex.min regex.max ver)
       :group (capture-matches-of-group
               (regular-expression-rejecting-capture-matches
                regex.sub cps start captures ver)
               regex.index
               start)
       :otherwise (capture-matches-with-ends
                   (regular-expression-match-ends regex cps start ver)
                   captures)))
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

  (define regular-expression-rejecting-capture-matches-after
    ((matches capture-match-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (ver versionp))
    :returns (new-matches capture-match-listp)
    :parents nil
    ;; The matches of REGEX that start at the end of each match in MATCHES,
    ;; with the captures of that match, in order.
    (b* (((when (endp matches)) nil)
         ((capture-match match) (car matches)))
      (append (regular-expression-rejecting-capture-matches
               regex cps match.end match.captures ver)
              (regular-expression-rejecting-capture-matches-after
               (cdr matches) regex cps ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (+ 1 (len cps))
                    0
                    (len matches))))

  (define regular-expression-rejecting-repeat-capture-matches
    ((regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (captures group-capture-listp)
     (min natp)
     (max acl2::maybe-natp)
     (ver versionp))
    :returns (matches capture-match-listp)
    :parents nil
    ;; The matches of the repetitions, from START and with CAPTURES,
    ;; of what the repetition REGEX repeats, when MIN repetitions
    ;; are still to be made and MAX can still be made,
    ;; or any number if MAX is NIL.
    ;; The repeated part is tried without the captures of its groups.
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
         (here (capture-match start captures))
         ((when (equal max 0)) (list here))
         (more (regular-expression-rejecting-repeat-capture-matches-after
                (regular-expression-rejecting-capture-matches
                 sub
                 cps
                 start
                 (group-captures-without
                  (regular-expression-group-indices sub)
                  captures)
                 ver)
                regex cps start min max ver))
         ((unless (equal min 0)) more))
      (if greedy
          (append more (list here))
        (cons here more)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    (+ 2 (* 2 (nfix min)))
                    0)))

  (define regular-expression-rejecting-repeat-capture-matches-after
    ((matches capture-match-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (min natp)
     (max acl2::maybe-natp)
     (ver versionp))
    :returns (new-matches capture-match-listp)
    :parents nil
    ;; For each match in MATCHES, in order, the matches of the rest
    ;; of the repetition from its end and with its captures,
    ;; with one repetition fewer to be made and one fewer
    ;; that can be made.  A match whose end is not after START
    ;; is left out when no repetition is still to be made:
    ;; it is a match of the empty stretch.
    (b* (((when (endp matches)) nil)
         (start (lnfix start))
         (min (lnfix min))
         (max (acl2::maybe-natp-fix max))
         ((capture-match match) (car matches))
         (rest (regular-expression-rejecting-repeat-capture-matches-after
                (cdr matches) regex cps start min max ver))
         ((unless (and (if (equal min 0)
                           (< start match.end)
                         (<= start match.end))
                       (<= match.end (len cps))))
          rest))
      (append (regular-expression-rejecting-repeat-capture-matches
               regex
               cps
               match.end
               match.captures
               (if (equal min 0) 0 (- min 1))
               (and max (if (equal max 0) 0 (- max 1)))
               ver)
              rest))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    (+ 1 (* 2 (nfix min)))
                    (len matches))))

  :hints (("Goal" :in-theory (enable nfix fix len)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-rejecting-capture-matches
    :hints (("Goal" :in-theory (enable natp nfix acl2::maybe-natp))))

  (fty::deffixequiv-mutual regular-expression-rejecting-capture-matches))

;;;;;;;;;;;;;;;;;;;;

(defrulel nfix-when-natp-for-the-counts
  (implies (natp x)
           (equal (nfix x) x))
  :enable (nfix natp))

(defrulel maybe-natp-fix-when-maybe-natp-for-the-counts
  (implies (acl2::maybe-natp x)
           (equal (acl2::maybe-natp-fix x) x))
  :enable (acl2::maybe-natp-fix acl2::maybe-natp nfix natp))

(defthm-regular-expression-rejecting-capture-matches-flag
  (defthm capture-match-list-ends-of-rejecting-capture-matches
    (equal (capture-match-list-ends
            (regular-expression-rejecting-capture-matches regex cps start
                                                          captures ver))
           (regular-expression-rejecting-match-ends regex cps start ver))
    :flag regular-expression-rejecting-capture-matches)
  (defthm capture-match-list-ends-of-rejecting-capture-matches-after
    (equal (capture-match-list-ends
            (regular-expression-rejecting-capture-matches-after
             matches regex cps ver))
           (regular-expression-rejecting-match-ends-after
            (capture-match-list-ends matches)
            regex
            cps
            ver))
    :flag regular-expression-rejecting-capture-matches-after)
  (defthm capture-match-list-ends-of-rejecting-repeat-capture-matches
    (implies (and (natp start)
                  (natp min)
                  (acl2::maybe-natp max))
             (equal (capture-match-list-ends
                     (regular-expression-rejecting-repeat-capture-matches
                      regex cps start captures min max ver))
                    (regular-expression-rejecting-repeat-match-ends
                     regex cps start min max ver)))
    :flag regular-expression-rejecting-repeat-capture-matches)
  (defthm capture-match-list-ends-of-rejecting-repeat-capture-matches-after
    (implies (and (natp start)
                  (natp min)
                  (acl2::maybe-natp max))
             (equal (capture-match-list-ends
                     (regular-expression-rejecting-repeat-capture-matches-after
                      matches regex cps start min max ver))
                    (regular-expression-rejecting-repeat-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     start
                     min
                     max
                     ver)))
    :flag regular-expression-rejecting-repeat-capture-matches-after)
  :hints (("Goal"
           :in-theory (enable acl2::maybe-natp natp)
           :expand ((regular-expression-rejecting-capture-matches
                     regex cps start captures ver)
                    (regular-expression-rejecting-capture-matches-after
                     matches regex cps ver)
                    (:free (min max)
                     (regular-expression-rejecting-repeat-capture-matches
                      regex cps start captures min max ver))
                    (:free (min max)
                     (regular-expression-rejecting-repeat-capture-matches-after
                      matches regex cps start min max ver))
                    (regular-expression-rejecting-match-ends regex cps start
                                                             ver)
                    (regular-expression-rejecting-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     ver)
                    (:free (min max)
                     (regular-expression-rejecting-repeat-match-ends
                      regex cps start min max ver))
                    (:free (min max)
                     (regular-expression-rejecting-repeat-match-ends-after
                      (capture-match-list-ends matches)
                      regex
                      cps
                      start
                      min
                      max
                      ver))
                    (regular-expression-rejecting-match-ends-after
                     nil regex cps ver)
                    (:free (min max)
                     (regular-expression-rejecting-repeat-match-ends-after
                      nil regex cps start min max ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The implementations whose captures were compared with each order,
; in the comparisons that the file README.md describes
; (section "Validation"):
;
;   :rejecting  JavaScript, on every text
;   :ending     PCRE2, on all the texts but two;
;               Python (the module re), on all but seven
;   :passing    the Rust crate regex, on every text
;               whose regular expression has no repetition of a part
;               that can match the empty stretch
;
; Perl has the match of the :ending order, and other stretches
; of the groups on some texts: no order here has the captures of Perl.

; The order that has a name.

(define regular-expression-ordered-capture-matches
  ((order match-order-p)
   (regex regular-expression-p)
   (cps code-point-listp)
   (start natp)
   (captures group-capture-listp)
   (ver versionp))
  :returns (matches capture-match-listp)
  :short "The matches of a regular expression that start at a position
          of a text, each with its end and its captures,
          in the order that has a name."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee regular-expression-capture-matches)
     for the @(':passing') order,
     @(tsee regular-expression-ending-capture-matches)
     for the @(':ending') order,
     and @(tsee regular-expression-rejecting-capture-matches)
     for the @(':rejecting') order.
     The theorem says that the ends of the result are the result
     of @(tsee regular-expression-ordered-match-ends)."))
  (match-order-case
   order
   :passing (regular-expression-capture-matches regex cps start captures
                                                ver)
   :ending (regular-expression-ending-capture-matches regex cps start
                                                      captures ver)
   :rejecting (regular-expression-rejecting-capture-matches regex cps start
                                                            captures ver))
  :hooks (:fix)

  ///

  (defrule capture-match-list-ends-of-ordered-capture-matches
    (equal (capture-match-list-ends
            (regular-expression-ordered-capture-matches
             order regex cps start captures ver))
           (regular-expression-ordered-match-ends order regex cps start
                                                  ver))
    :enable regular-expression-ordered-match-ends))

;;;;;;;;;;;;;;;;;;;;

(defruledl first-of-regular-expression-ordered-capture-matches
  (b* ((matches (regular-expression-ordered-capture-matches
                 order regex cps start captures ver))
       (ends (regular-expression-ordered-match-ends order regex cps start
                                                    ver)))
    (and (iff (consp matches) ends)
         (equal (capture-match->end (car matches))
                (nfix (car ends)))))
  :use capture-match-list-ends-of-ordered-capture-matches
  :disable capture-match-list-ends-of-ordered-capture-matches
  :expand ((capture-match-list-ends
            (regular-expression-ordered-capture-matches
             order regex cps start captures ver))))

(define regular-expression-ordered-search-captures-from
  ((order match-order-p)
   (regex regular-expression-p)
   (cps code-point-listp)
   (start natp)
   (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription))
               (captures group-capture-listp))
  :short "The first match of a regular expression in a text
          that starts at a position or after it, with its captures,
          in the order that has a name."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-ordered-search-captures),
     which is this from the position 0."))
  (b* ((start (lnfix start))
       ((unless (<= start (len cps))) (mv nil 0 0 nil))
       (matches (regular-expression-ordered-capture-matches
                 order regex cps start nil ver))
       ((when (consp matches))
        (b* (((capture-match match) (car matches)))
          (mv t start match.end match.captures))))
    (regular-expression-ordered-search-captures-from order regex cps
                                                     (+ 1 start) ver))
  :measure (nfix (- (+ 1 (len cps)) (nfix start)))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defrule regular-expression-ordered-search-captures-from-and-search-from
    (b* (((mv found match-start match-end &)
          (regular-expression-ordered-search-captures-from order regex cps
                                                           start ver))
         ((mv found1 match-start1 match-end1)
          (regular-expression-ordered-search-from order regex cps start
                                                  ver)))
      (and (equal found found1)
           (equal match-start match-start1)
           (equal match-end match-end1)))
    :induct (regular-expression-ordered-search-captures-from order regex cps
                                                             start ver)
    :enable (regular-expression-ordered-search-captures-from
             regular-expression-ordered-search-from
             first-of-regular-expression-ordered-capture-matches)))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-ordered-search-captures
  ((order match-order-p)
   (regex regular-expression-p)
   (cps code-point-listp)
   (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription))
               (captures group-capture-listp))
  :short "The first match of a regular expression in a text,
          with its captures, in the order that has a name."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first three results are those of
     @(tsee regular-expression-ordered-search), as the theorem says.
     The fourth is the list of the captures of that match
     (see @(tsee group-capture-with-index))."))
  (regular-expression-ordered-search-captures-from order regex cps 0 ver)
  :hooks (:fix)

  ///

  (defrule regular-expression-ordered-search-captures-and-search
    (b* (((mv found match-start match-end &)
          (regular-expression-ordered-search-captures order regex cps ver))
         ((mv found1 match-start1 match-end1)
          (regular-expression-ordered-search order regex cps ver)))
      (and (equal found found1)
           (equal match-start match-start1)
           (equal match-end match-end1)))
    :enable regular-expression-ordered-search)

  (defrule regular-expression-ordered-search-captures-when-passing
    (implies (match-order-case order :passing)
             (equal (regular-expression-ordered-search-captures order regex
                                                                cps ver)
                    (regular-expression-search-captures regex cps ver)))
    :enable (regular-expression-search-captures
             search-captures-from-when-passing)
    :prep-lemmas
    ((defruled search-captures-from-when-passing
       (implies (match-order-case order :passing)
                (equal (regular-expression-ordered-search-captures-from
                        order regex cps start ver)
                       (regular-expression-search-captures-from regex cps
                                                                start ver)))
       :induct (regular-expression-search-captures-from regex cps start ver)
       :enable (regular-expression-ordered-search-captures-from
                regular-expression-search-captures-from
                regular-expression-ordered-capture-matches)))))
