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

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regular-expression-captures
  :parents (regular-expressions unspecified-behavior)
  :short "The stretches that the groups of a regular expression match."
  :long
  (xdoc::topstring
   (xdoc::p
    "A regular expression engine can say, for a match,
     which stretch of the text each group of the regular expression
     matched: these are the captures of the match.
     A group is a regular expression with a number
     (see @(tsee regular-expression)).
     These definitions are of a behavior
     that the Unicode specifications do not address
     (see @(see unspecified-behavior)):
     [UTS #18] says nothing about groups.
     They are here because a model of an engine needs them.
     They follow the order of
     @(see regular-expression-match-order),
     and are no more a model of one engine than that order is.")
   (xdoc::p
    "@(tsee regular-expression-capture-matches) is
     @(tsee regular-expression-match-ends) with the captures:
     for a regular expression, a text and a start,
     it gives the matches in the same order,
     each with its end and the captures of the groups.
     The theorem
     @('capture-match-list-ends-of-regular-expression-capture-matches')
     says that the ends are the same, in the same order.
     @(tsee regular-expression-search-captures) gives the first match
     of @(tsee regular-expression-search) with its captures.")
   (xdoc::p
    "The captures are kept along one way of matching:
     a group that matches sets its capture,
     and a capture stays until the group matches again.
     So a group inside a repetition has the stretch of its last match,
     which need not be in the last repetition,
     and a group that did not match has no capture."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp))) ; for the types with fields of naturals

(fty::defprod group-capture
  :short "Fixtype of the captures of groups."
  :long
  (xdoc::topstring
   (xdoc::p
    "A capture is the number of a group
     and the start and the end of a stretch of the text
     that the group matched."))
  ((index nat)
   (start nat)
   (end nat))
  :pred group-capture-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist group-capture-list
  :short "Fixtype of lists of captures of groups."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the lists of this library a newer capture is before an older one:
     the capture of a group is the first one with its number
     (see @(tsee group-capture-with-index))."))
  :elt-type group-capture
  :true-listp t
  :elementp-of-nil nil
  :pred group-capture-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defoption group-capture-option
  group-capture
  :short "Fixtype of optional captures of groups."
  :pred group-capture-option-p)

;;;;;;;;;;;;;;;;;;;;

(define group-capture-with-index ((index natp)
                                  (captures group-capture-listp))
  :returns (capture? group-capture-option-p)
  :short "The capture of the group with a number, in a list of captures."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the first capture of the list with that number,
     and @('nil') if there is none: the group did not match."))
  (b* (((when (endp captures)) nil)
       ((group-capture capture) (car captures)))
    (if (equal capture.index (lnfix index))
        (group-capture-fix capture)
      (group-capture-with-index index (cdr captures))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod capture-match
  :short "Fixtype of the matches with captures."
  :long
  (xdoc::topstring
   (xdoc::p
    "A match with captures is the end of a match
     and the captures of the groups for it."))
  ((end nat)
   (captures group-capture-list))
  :pred capture-match-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist capture-match-list
  :short "Fixtype of lists of matches with captures."
  :elt-type capture-match
  :true-listp t
  :elementp-of-nil nil
  :pred capture-match-listp)

(local (in-theory (disable nfix natp)))

(defrulel nfix-of-capture-match->end
  (equal (nfix (capture-match->end x))
         (capture-match->end x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;;

(define capture-match-list-ends ((matches capture-match-listp))
  :returns (ends nat-listp)
  :short "The ends of a list of matches with captures."
  (if (endp matches)
      nil
    (cons (capture-match->end (car matches))
          (capture-match-list-ends (cdr matches))))
  :hooks (:fix)

  ///

  (defrule capture-match-list-ends-of-append
    (equal (capture-match-list-ends (append x y))
           (append (capture-match-list-ends x)
                   (capture-match-list-ends y)))
    :induct (len x)
    :enable (capture-match-list-ends len append))

  (defrule capture-match-list-ends-of-cons
    (equal (capture-match-list-ends (cons x y))
           (cons (capture-match->end x)
                 (capture-match-list-ends y)))
    :enable capture-match-list-ends)

  (defrule capture-match-list-ends-when-not-consp
    (implies (not (consp x))
             (equal (capture-match-list-ends x)
                    nil))
    :enable capture-match-list-ends)

  (defrule consp-of-capture-match-list-ends
    (equal (consp (capture-match-list-ends x))
           (consp x))
    :expand ((capture-match-list-ends x)))

  (defrule cdr-of-capture-match-list-ends
    (equal (cdr (capture-match-list-ends x))
           (capture-match-list-ends (cdr x)))
    :expand ((capture-match-list-ends x)))

  (defrule car-of-capture-match-list-ends
    (implies (consp x)
             (equal (car (capture-match-list-ends x))
                    (capture-match->end (car x))))
    :expand ((capture-match-list-ends x))))

;;;;;;;;;;;;;;;;;;;;

(define capture-matches-with-ends ((ends nat-listp)
                                   (captures group-capture-listp))
  :returns (matches capture-match-listp)
  :short "The matches with some ends and the same captures."
  (if (endp ends)
      nil
    (cons (capture-match (car ends) captures)
          (capture-matches-with-ends (cdr ends) captures)))
  :hooks (:fix)

  ///

  (defrule capture-match-list-ends-of-capture-matches-with-ends
    (equal (capture-match-list-ends (capture-matches-with-ends ends captures))
           (nat-list-fix ends))
    :induct (len ends)
    :enable (capture-matches-with-ends len)))

;;;;;;;;;;;;;;;;;;;;

(define capture-matches-of-group ((matches capture-match-listp)
                                  (index natp)
                                  (start natp))
  :returns (new-matches capture-match-listp)
  :short "Add to each match of a list the capture of a group
          that matched from a start to the end of the match."
  (b* (((when (endp matches)) nil)
       ((capture-match match) (car matches)))
    (cons (capture-match match.end
                         (cons (group-capture index start match.end)
                               match.captures))
          (capture-matches-of-group (cdr matches) index start)))
  :hooks (:fix)

  ///

  (defrule capture-match-list-ends-of-capture-matches-of-group
    (equal (capture-match-list-ends
            (capture-matches-of-group matches index start))
           (capture-match-list-ends matches))
    :induct (len matches)
    :enable (capture-matches-of-group capture-match-list-ends len)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel nfix-of-len
  (equal (nfix (len x))
         (len x))
  :enable nfix)

(defines regular-expression-capture-matches
  :short "The matches of a regular expression that start at a position
          of a text, each with its end and its captures,
          in the order of @(tsee regular-expression-match-ends)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The captures in the arguments are those before the match.
     A concatenation gives the captures after its first part
     to its second part;
     the two alternatives of a choice start from the same captures;
     a repetition gives the captures after one match
     of what it repeats to the next;
     and a group adds its capture after the regular expression in it,
     so that it is before the captures of the groups inside it
     and replaces an older capture of the same group
     (see @(tsee group-capture-with-index)).
     The other regular expressions keep the captures.")
   (xdoc::p
    "The recursion is that of @(tsee regular-expression-match-ends),
     with the same rules for a repetition.
     The theorem
     @('capture-match-list-ends-of-regular-expression-capture-matches')
     says that the ends of the result are the result of that function."))

  (define regular-expression-capture-matches ((regex regular-expression-p)
                                              (cps code-point-listp)
                                              (start natp)
                                              (captures group-capture-listp)
                                              (ver versionp))
    :returns (matches capture-match-listp)
    :parents (regular-expression-captures)
    (b* ((start (lnfix start))
         ((unless (<= start (len cps))) nil))
      (regular-expression-case
       regex
       :concat (regular-expression-capture-matches-after
                (regular-expression-capture-matches regex.left cps start
                                                    captures ver)
                regex.right
                cps
                ver)
       :alt (append (regular-expression-capture-matches regex.left cps start
                                                        captures ver)
                    (regular-expression-capture-matches regex.right cps start
                                                        captures ver))
       :plus (regular-expression-plus-capture-matches-after
              (regular-expression-capture-matches regex.sub cps start
                                                  captures ver)
              regex
              cps
              start
              ver)
       :repeat (regular-expression-capture-matches
                (regular-expression-repeat-expansion regex)
                cps start captures ver)
       :group (capture-matches-of-group
               (regular-expression-capture-matches regex.sub cps start
                                                   captures ver)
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

  (define regular-expression-capture-matches-after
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
      (append (regular-expression-capture-matches regex cps match.end
                                                  match.captures ver)
              (regular-expression-capture-matches-after (cdr matches) regex
                                                        cps ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (+ 1 (len cps))
                    0
                    (len matches))))

  (define regular-expression-plus-capture-matches-after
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
    ;; the further repetitions of the repetition REGEX from that end.
    (b* (((when (endp matches)) nil)
         (start (lnfix start))
         ((capture-match match) (car matches))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start match.end)
                       (<= match.end (len cps))))
          (regular-expression-plus-capture-matches-after (cdr matches) regex
                                                         cps start ver))
         ((when (equal match.end start))
          (cons (capture-match start match.captures)
                (regular-expression-plus-capture-matches-after
                 (cdr matches) regex cps start ver))))
      (append (regular-expression-loop-capture-matches regex cps match.end
                                                       match.captures ver)
              (regular-expression-plus-capture-matches-after (cdr matches)
                                                             regex cps start
                                                             ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    2
                    (len matches))))

  (define regular-expression-loop-capture-matches
    ((regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (captures group-capture-listp)
     (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (matches capture-match-listp)
    :parents nil
    ;; The further repetitions of the repetition REGEX from START:
    ;; zero or more matches of what REGEX repeats, one after the other,
    ;; none of the empty stretch.  The match that ends at START,
    ;; for no further match, is last if REGEX is greedy
    ;; and first if it is lazy.
    (b* ((start (lnfix start))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start (len cps))))
          nil)
         (further (regular-expression-loop-capture-matches-after
                   (regular-expression-capture-matches
                    (regular-expression-plus->sub regex)
                    cps start captures ver)
                   regex
                   cps
                   start
                   ver))
         (here (capture-match start captures)))
      (if (regular-expression-plus->greedy regex)
          (append further (list here))
        (cons here further)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    1
                    0)))

  (define regular-expression-loop-capture-matches-after
    ((matches capture-match-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (new-matches capture-match-listp)
    :parents nil
    ;; For each match in MATCHES whose end is after START, in order:
    ;; the further repetitions of the repetition REGEX from that end.
    (b* (((when (endp matches)) nil)
         (start (lnfix start))
         ((capture-match match) (car matches))
         ((unless (and (regular-expression-case regex :plus)
                       (< start match.end)
                       (<= match.end (len cps))))
          (regular-expression-loop-capture-matches-after (cdr matches) regex
                                                         cps start ver)))
      (append (regular-expression-loop-capture-matches regex cps match.end
                                                       match.captures ver)
              (regular-expression-loop-capture-matches-after (cdr matches)
                                                             regex cps start
                                                             ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    0
                    (len matches))))

  :hints (("Goal" :in-theory (enable nfix fix len)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-capture-matches
    :hints (("Goal" :in-theory (enable nfix))))

  (fty::deffixequiv-mutual regular-expression-capture-matches))

;;;;;;;;;;;;;;;;;;;;

(defruledl nfix-of-1+-nfix
  (equal (nfix (+ 1 (nfix i)))
         (+ 1 (nfix i)))
  :enable nfix)

(defthm-regular-expression-capture-matches-flag
  (defthm capture-match-list-ends-of-regular-expression-capture-matches
    (equal (capture-match-list-ends
            (regular-expression-capture-matches regex cps start captures
                                                ver))
           (regular-expression-match-ends regex cps start ver))
    :flag regular-expression-capture-matches)
  (defthm capture-match-list-ends-of-regular-expression-capture-matches-after
    (equal (capture-match-list-ends
            (regular-expression-capture-matches-after matches regex cps ver))
           (regular-expression-match-ends-after
            (capture-match-list-ends matches)
            regex
            cps
            ver))
    :flag regular-expression-capture-matches-after)
  (defthm capture-match-list-ends-of-plus-capture-matches-after
    (equal (capture-match-list-ends
            (regular-expression-plus-capture-matches-after
             matches regex cps start ver))
           (regular-expression-plus-match-ends-after
            (capture-match-list-ends matches)
            regex
            cps
            start
            ver))
    :flag regular-expression-plus-capture-matches-after)
  (defthm capture-match-list-ends-of-loop-capture-matches
    (equal (capture-match-list-ends
            (regular-expression-loop-capture-matches
             regex cps start captures ver))
           (regular-expression-loop-match-ends regex cps start ver))
    :flag regular-expression-loop-capture-matches)
  (defthm capture-match-list-ends-of-loop-capture-matches-after
    (equal (capture-match-list-ends
            (regular-expression-loop-capture-matches-after
             matches regex cps start ver))
           (regular-expression-loop-match-ends-after
            (capture-match-list-ends matches)
            regex
            cps
            start
            ver))
    :flag regular-expression-loop-capture-matches-after)
  :hints (("Goal"
           :in-theory (enable regular-expression-capture-matches
                              regular-expression-capture-matches-after
                              regular-expression-plus-capture-matches-after
                              regular-expression-loop-capture-matches
                              regular-expression-loop-capture-matches-after
                              nfix-of-1+-nfix)
           :expand ((regular-expression-capture-matches regex cps start
                                                        captures ver)
                    (regular-expression-capture-matches-after matches regex
                                                              cps ver)
                    (regular-expression-plus-capture-matches-after
                     matches regex cps start ver)
                    (regular-expression-loop-capture-matches
                     regex cps start captures ver)
                    (regular-expression-loop-capture-matches-after
                     matches regex cps start ver)
                    (regular-expression-match-ends regex cps start ver)
                    (regular-expression-loop-match-ends regex cps start ver)
                    (regular-expression-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     ver)
                    (regular-expression-plus-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     start
                     ver)
                    (regular-expression-loop-match-ends-after
                     (capture-match-list-ends matches)
                     regex
                     cps
                     start
                     ver)
                    (regular-expression-plus-match-ends-after
                     nil regex cps start ver)
                    (regular-expression-loop-match-ends-after
                     nil regex cps start ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel first-of-regular-expression-match-ends
  (implies (regular-expression-match-ends regex cps start ver)
           (and (consp (regular-expression-match-ends regex cps start ver))
                (equal (nfix (car (regular-expression-match-ends
                                   regex cps start ver)))
                       (car (regular-expression-match-ends
                             regex cps start ver)))))
  :use (:instance lemma
                  (x (regular-expression-match-ends regex cps start ver)))
  :prep-lemmas
  ((defrule lemma
     (implies (and (nat-listp x)
                   x)
              (and (consp x)
                   (equal (nfix (car x)) (car x))))
     :rule-classes nil
     :enable (nat-listp nfix))))

(defrulel first-of-regular-expression-capture-matches
  (and (iff (consp (regular-expression-capture-matches
                    regex cps start captures ver))
            (regular-expression-match-ends regex cps start ver))
       (implies (regular-expression-match-ends regex cps start ver)
                (equal (capture-match->end
                        (car (regular-expression-capture-matches
                              regex cps start captures ver)))
                       (car (regular-expression-match-ends
                             regex cps start ver)))))
  :use ((:instance consp-of-capture-match-list-ends
                   (x (regular-expression-capture-matches
                       regex cps start captures ver)))
        (:instance car-of-capture-match-list-ends
                   (x (regular-expression-capture-matches
                       regex cps start captures ver))))
  :disable (consp-of-capture-match-list-ends
            car-of-capture-match-list-ends))

(define regular-expression-search-captures-from ((regex regular-expression-p)
                                                 (cps code-point-listp)
                                                 (start natp)
                                                 (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription))
               (captures group-capture-listp))
  :short "The first match of a regular expression in a text
          that starts at a position or after it, with its captures."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-search-captures),
     which is this from the position 0."))
  (b* ((start (lnfix start))
       ((unless (<= start (len cps))) (mv nil 0 0 nil))
       (matches (regular-expression-capture-matches regex cps start nil ver))
       ((when (consp matches))
        (b* (((capture-match match) (car matches)))
          (mv t start match.end match.captures))))
    (regular-expression-search-captures-from regex cps (+ 1 start) ver))
  :measure (nfix (- (+ 1 (len cps)) (nfix start)))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defrule regular-expression-search-captures-from-and-search-from
    (b* (((mv found match-start match-end &)
          (regular-expression-search-captures-from regex cps start ver))
         ((mv found1 match-start1 match-end1)
          (regular-expression-search-from regex cps start ver)))
      (and (equal found found1)
           (equal match-start match-start1)
           (equal match-end match-end1)))
    :induct (regular-expression-search-captures-from regex cps start ver)
    :enable (regular-expression-search-captures-from
             regular-expression-search-from)))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-search-captures ((regex regular-expression-p)
                                            (cps code-point-listp)
                                            (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription))
               (captures group-capture-listp))
  :short "The first match of a regular expression in a text,
          with its captures."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first three results are those of
     @(tsee regular-expression-search), as the theorem says.
     The fourth is the list of the captures of that match
     (see @(tsee group-capture-with-index))."))
  (regular-expression-search-captures-from regex cps 0 ver)
  :hooks (:fix)

  ///

  (defrule regular-expression-search-captures-and-search
    (b* (((mv found match-start match-end &)
          (regular-expression-search-captures regex cps ver))
         ((mv found1 match-start1 match-end1)
          (regular-expression-search regex cps ver)))
      (and (equal found found1)
           (equal match-start match-start1)
           (equal match-end match-end1)))
    :enable regular-expression-search))
