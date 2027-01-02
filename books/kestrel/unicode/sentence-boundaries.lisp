; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "sentence-break")

(include-book "std/lists/flatten" :dir :system)
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ sentence-boundaries
  :parents (unicode)
  :short "The sentences of a list of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 5] defines the default boundaries
     of sentences in a text
     by the rules of its Section 5.1.1,
     from the @('Sentence_Break') property of the characters
     (see @(see sentence-break-property)).
     It names their uses:
     selecting a sentence by a triple click,
     going through a text by sentences,
     and finding out whether two words are in the same sentence.
     It says that plain text is not enough to find good boundaries,
     because a full stop can end a sentence,
     be part of an abbreviation, or be a decimal point;
     the rules are a mechanism that works in most cases,
     and an implementation can tailor them for a language.
     Here we have the default rules, without tailoring.")
   (xdoc::p
    "As for the grapheme clusters (see @(see grapheme-cluster-boundaries))
     and the words (see @(see word-boundaries)),
     a position between two characters is given
     by the code points before it, in reverse order,
     so that the nearest one is first,
     and by the code points after it, in order.
     There is a boundary at the start and at the end of a text
     that is not empty (rules SB1 and SB2).
     At a position inside a text,
     the first of the rules SB3 to SB998 that applies decides:
     see @(tsee sentence-boundary-rule-at),
     and @(tsee sentence-boundary-rule) for the rules.
     The sentences are the pieces into which the boundaries cut the text:
     see @(tsee sentences).")
   (xdoc::p
    "Only two rules make a boundary inside a text:
     SB4, after a paragraph separator,
     and SB11, after a terminator of sentences
     with the closing punctuation and the spaces that follow it.
     So a text without paragraph separators and without terminators
     is one sentence:
     see @(see sentences-without-enders).")
   (xdoc::p
    "Rule SB5 is @('X (Extend | Format)*') &rarr; @('X'):
     the rules after it ignore the code points
     whose @('Sentence_Break') is @('Extend') or @('Format'),
     except after the start of the text
     and after a paragraph separator.
     See @(tsee sb5-skip-before).")
   (xdoc::p
    "The sentence boundaries are not always
     boundaries of grapheme clusters,
     although [UAX #29, Section 6.1] says that they are,
     and a word can go across a sentence boundary,
     as [UAX #29, Section 5.1.1] notes:
     see @(see sentence-boundaries-and-other-segments).")
   (xdoc::p
    "The rules are the same in the three supported versions of Unicode
     [UAX #29, revisions 45, 47 and 49].
     The data of the property differs between the versions.")
   (xdoc::p
    "The tests in @('tests/sentence-break-test.lisp') check
     every line of the file @('auxiliary/SentenceBreakTest.txt')
     of each supported version:
     for each position inside the string of a line,
     the rule here is the rule that the comment of the line gives,
     and the sentences here are the pieces between the breaks of the line."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum sentence-boundary-rule
  :short "Fixtype of the rules of [UAX #29, Section 5.1.1]
          that decide the positions inside a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the rules SB3 to SB998, in order.
     Rules SB1 and SB2 are about the start and the end of the text,
     where there is always a boundary,
     so they are not here.
     The rules are written with the values of @('Sentence_Break'),
     where @('ParaSep') is @('Sep'), @('CR') or @('LF'),
     and @('SATerm') is @('STerm') or @('ATerm')
     [UAX #29, Table 4a];
     see @(tsee sentence-break) for the values.
     A star is for any number of code points, also none.
     The rules after SB5 apply to the text
     without the code points that SB5 ignores.")
   (xdoc::ul
    (xdoc::li "SB3: no boundary between @('CR') and @('LF').")
    (xdoc::li "SB4: a boundary after @('ParaSep').")
    (xdoc::li "SB5: no boundary before @('Extend') or @('Format');
               the rules after this one ignore these code points,
               except after the start of the text and after @('ParaSep').")
    (xdoc::li "SB6: no boundary between @('ATerm') and @('Numeric').")
    (xdoc::li "SB7: no boundary between @('(Upper | Lower) ATerm')
               and @('Upper').")
    (xdoc::li "SB8: no boundary between @('ATerm Close* Sp*')
               and code points that are not
               @('OLetter'), @('Upper'), @('Lower'),
               @('ParaSep') or @('SATerm'),
               any number of them, followed by @('Lower').")
    (xdoc::li "SB8a: no boundary between @('SATerm Close* Sp*')
               and @('SContinue') or @('SATerm').")
    (xdoc::li "SB9: no boundary between @('SATerm Close*')
               and @('Close'), @('Sp') or @('ParaSep').")
    (xdoc::li "SB10: no boundary between @('SATerm Close* Sp*')
               and @('Sp') or @('ParaSep').")
    (xdoc::li "SB11: a boundary after @('SATerm Close* Sp* ParaSep?'),
               where the paragraph separator can be there or not.")
    (xdoc::li "SB998: no boundary everywhere else."))
   (xdoc::p
    "So SB4 and SB11 are the rules that make a boundary:
     see @(tsee sentence-boundary-rule-breaks-p).
     The rules SB6, SB7 and SB8 are for the full stop
     where it does not end a sentence:
     before a digit, between capital letters,
     and where a small letter follows.
     The rules SB8a, SB9 and SB10 keep with a sentence
     what follows its terminator:
     more punctuation, the closing punctuation,
     the spaces and one paragraph separator.")
   (xdoc::p
    "Because the first rule that applies decides,
     rule SB4 has made the boundary after a paragraph separator
     before rule SB11 is looked at.
     So where SB11 decides,
     no paragraph separator is just before the position.")
   (xdoc::p
    "The comments of the file @('SentenceBreakTest.txt') number
     SB8a as 8.1 [UAX #29, Table 5]."))
  (:sb3 ())
  (:sb4 ())
  (:sb5 ())
  (:sb6 ())
  (:sb7 ())
  (:sb8 ())
  (:sb8a ())
  (:sb9 ())
  (:sb10 ())
  (:sb11 ())
  (:sb998 ())
  :pred sentence-boundary-rule-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist sentence-boundary-rule-list
  :short "Fixtype of lists of rules for the sentence boundaries."
  :elt-type sentence-boundary-rule
  :true-listp t
  :elementp-of-nil nil
  :pred sentence-boundary-rule-listp)

;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-rule-breaks-p ((rule sentence-boundary-rule-p))
  :returns (yes/no booleanp)
  :short "Check if a rule for the sentence boundaries makes a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are SB4 and SB11;
     the other rules say that there is no boundary."))
  (sentence-boundary-rule-case rule
                               :sb4 t
                               :sb11 t
                               :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentence-break-parasep-p ((value sentence-break-p))
  :returns (yes/no booleanp)
  :short "Check if a value of @('Sentence_Break') is
          @('Sep'), @('CR') or @('LF')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the macro @('ParaSep') of [UAX #29, Table 4a]:
     the values of the characters that separate paragraphs."))
  (sentence-break-case value
                       :sep t
                       :cr t
                       :lf t
                       :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sentence-break-saterm-p ((value sentence-break-p))
  :returns (yes/no booleanp)
  :short "Check if a value of @('Sentence_Break') is
          @('STerm') or @('ATerm')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the macro @('SATerm') of [UAX #29, Table 4a]:
     the values of the characters that can end a sentence."))
  (sentence-break-case value
                       :sterm t
                       :aterm t
                       :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sb5-ignorable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Sentence_Break') of a code point is
          @('Extend') or @('Format'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that rule SB5 ignores,
     except after the start of the text
     and after a paragraph separator."))
  (b* ((value (code-point-sentence-break cp ver)))
    (sentence-break-case value
                         :extend t
                         :format t
                         :otherwise nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sb5-skip-before ((before code-point-listp) (ver versionp))
  :returns (new-before code-point-listp)
  :short "The code points before a position,
          from the nearest one that rule SB5 does not ignore,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the code points before the position,
     the nearest first.
     Rule SB5, @('X (Extend | Format)*') &rarr; @('X'),
     ignores a code point that @(tsee sb5-ignorable-p) recognizes
     when it is not the first code point of the text
     and the code point just before it
     is not a paragraph separator
     (see @(tsee sentence-break-parasep-p)).
     So we drop the code points at the start of the list
     that the rule ignores.
     The result is empty only if the list is:
     its first code point is the one
     that the rules after SB5 see before the position."))
  (b* (((when (endp before)) nil)
       ((unless (and (sb5-ignorable-p (car before) ver)
                     (consp (cdr before))
                     (not (sentence-break-parasep-p
                           (code-point-sentence-break (cadr before) ver)))))
        (code-point-list-fix before)))
    (sb5-skip-before (cdr before) ver))
  :hooks (:fix)

  ///

  (defret consp-of-sb5-skip-before
    (equal (consp new-before)
           (consp before))
    :hints (("Goal" :induct t)))

  (defrule sb5-skip-before-when-not-consp
    (implies (not (consp before))
             (equal (sb5-skip-before before ver)
                    nil))
    :expand ((sb5-skip-before before ver)))

  (defret len-of-sb5-skip-before
    (<= (len new-before) (len before))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len))))

  (defret len-of-cdr-of-sb5-skip-before
    (implies (consp before)
             (< (len (cdr new-before)) (len before)))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len))))

  (defruled sb5-skip-before-when-not-sb5-ignorable-p
    (implies (not (sb5-ignorable-p (car before) ver))
             (equal (sb5-skip-before before ver)
                    (code-point-list-fix before))))

  (defrule sb5-skip-before-of-sb5-skip-before
    (equal (sb5-skip-before (sb5-skip-before before ver) ver)
           (sb5-skip-before before ver))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define sentence-break-run-before ((value sentence-break-p)
                                   (before code-point-listp)
                                   (ver versionp))
  :returns (mv (n natp :rule-classes :type-prescription)
               (rest code-point-listp))
  :short "The number of code points with a given @('Sentence_Break')
          just before a position,
          in the text without the code points that rule SB5 ignores,
          and the code points before them,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the code points before the position,
     the nearest first.
     We count the code points whose @('Sentence_Break') is the given value,
     going back over the code points that rule SB5 ignores
     (see @(tsee sb5-skip-before)).
     The second result is the list of the code points before them,
     from the nearest one that rule SB5 does not ignore.
     The rules SB8 to SB11 have @('Close*') and @('Sp*')
     on their left side:
     this function goes back over such a run."))
  (b* ((before (sb5-skip-before before ver))
       ((unless (and (consp before)
                     (equal (code-point-sentence-break (car before) ver)
                            (sentence-break-fix value))))
        (mv 0 before))
       ((mv n rest) (sentence-break-run-before value (cdr before) ver)))
    (mv (1+ n) rest))
  :measure (len before)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defruled sentence-break-run-before-when-not-value
    (implies (not (equal (sentence-break-kind
                          (code-point-sentence-break
                           (car (sb5-skip-before before ver)) ver))
                         (sentence-break-kind value)))
             (equal (sentence-break-run-before value before ver)
                    (mv 0 (sb5-skip-before before ver))))
    :expand ((sentence-break-run-before value before ver))))

;;;;;;;;;;;;;;;;;;;;

(define sb8-lower-ahead-p ((after code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the code points after a position match
          the right side of rule SB8,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The right side of the rule is
     @('( &not;(OLetter | Upper | Lower | ParaSep | SATerm) )* Lower'):
     a code point whose @('Sentence_Break') is @('Lower'),
     after any number of code points that have none of the values
     @('OLetter'), @('Upper'), @('Lower'),
     @('Sep'), @('CR'), @('LF'), @('STerm') and @('ATerm').
     So we go over the code points after the position, in order,
     to the first one that has one of those eight values,
     and check that it is @('Lower').
     The code points that rule SB5 ignores have none of the eight values,
     so they are gone over like the others
     [UAX #29, Section 6.2]."))
  (b* (((when (endp after)) nil)
       (value (code-point-sentence-break (car after) ver)))
    (sentence-break-case value
                         :lower t
                         :oletter nil
                         :upper nil
                         :sep nil
                         :cr nil
                         :lf nil
                         :sterm nil
                         :aterm nil
                         :otherwise (sb8-lower-ahead-p (cdr after) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-rule-at ((before code-point-listp)
                                   (after code-point-listp)
                                   (ver versionp))
  :guard (and (consp before) (consp after))
  :returns (rule sentence-boundary-rule-p)
  :short "The rule that decides a position inside a list of code points,
          for the sentence boundaries, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is given by the code points before it,
     in reverse order, and by the code points after it, in order;
     there is at least one of each.
     The result is the first of the rules SB3 to SB998
     of [UAX #29, Section 5.1.1] that applies:
     see @(tsee sentence-boundary-rule) for the rules.")
   (xdoc::p
    "Below, @('a') is the code point just before the position,
     and @('b') the one just after it;
     the rules up to SB5 look at them.
     The rules after SB5 look at the text
     without the code points that SB5 ignores.
     There, @('x') is the code point before the position
     and @('w') the one before @('x'), if any:
     see @(tsee sb5-skip-before).
     SB5 does not ignore @('b'),
     because SB5 decides the position otherwise.
     The variables whose names start with @('sb-')
     are the values of @('Sentence_Break') of these code points;
     @('sb-w') is @('nil') if there is no code point @('w').")
   (xdoc::p
    "The left sides of the rules SB8 to SB11
     are @('SATerm Close* Sp*'), or a part of it.
     So we go back from the position over the code points
     that are @('Sp'), whose number is @('sps'),
     and then over those that are @('Close')
     (see @(tsee sentence-break-run-before)).
     The code point before those, if any, is the terminator
     if its value, @('sb-term'), is @('STerm') or @('ATerm').
     In rule SB9 there is no @('Sp') between
     the terminator and the position.
     Rule SB11 is written with @('ParaSep?') at the end of its left side;
     it is looked at only where rule SB4 has not made a boundary,
     that is, where @('a') is not a paragraph separator."))
  (b* ((a (car before))
       (b (car after))
       (sb-a (code-point-sentence-break a ver))
       (sb-b (code-point-sentence-break b ver))
       ((when (and (sentence-break-case sb-a :cr)
                   (sentence-break-case sb-b :lf)))
        (sentence-boundary-rule-sb3))
       ((when (sentence-break-parasep-p sb-a))
        (sentence-boundary-rule-sb4))
       ((when (or (sentence-break-case sb-b :extend)
                  (sentence-break-case sb-b :format)))
        (sentence-boundary-rule-sb5))
       (x-and-before (sb5-skip-before before ver))
       (sb-x (code-point-sentence-break (car x-and-before) ver))
       (w-and-before (sb5-skip-before (cdr x-and-before) ver))
       (sb-w (and (consp w-and-before)
                  (code-point-sentence-break (car w-and-before) ver)))
       ((when (and (sentence-break-case sb-x :aterm)
                   (sentence-break-case sb-b :numeric)))
        (sentence-boundary-rule-sb6))
       ((when (and sb-w
                   (or (sentence-break-case sb-w :upper)
                       (sentence-break-case sb-w :lower))
                   (sentence-break-case sb-x :aterm)
                   (sentence-break-case sb-b :upper)))
        (sentence-boundary-rule-sb7))
       ((mv sps before-sps)
        (sentence-break-run-before (sentence-break-sp) before ver))
       ((mv & before-closes)
        (sentence-break-run-before (sentence-break-close) before-sps ver))
       ((unless (consp before-closes))
        (sentence-boundary-rule-sb998))
       (sb-term (code-point-sentence-break (car before-closes) ver))
       ((unless (sentence-break-saterm-p sb-term))
        (sentence-boundary-rule-sb998))
       ((when (and (sentence-break-case sb-term :aterm)
                   (sb8-lower-ahead-p after ver)))
        (sentence-boundary-rule-sb8))
       ((when (or (sentence-break-case sb-b :scontinue)
                  (sentence-break-saterm-p sb-b)))
        (sentence-boundary-rule-sb8a))
       ((when (and (equal sps 0)
                   (or (sentence-break-case sb-b :close)
                       (sentence-break-case sb-b :sp)
                       (sentence-break-parasep-p sb-b))))
        (sentence-boundary-rule-sb9))
       ((when (or (sentence-break-case sb-b :sp)
                  (sentence-break-parasep-p sb-b)))
        (sentence-boundary-rule-sb10)))
    (sentence-boundary-rule-sb11))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-p ((before code-point-listp)
                             (after code-point-listp)
                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if there is a sentence boundary
          at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee sentence-boundary-rule-at),
     but either list can be empty:
     the position is then the start or the end of the text.
     There is a boundary at the start of a text that is not empty
     (rule SB1) and at its end (rule SB2),
     and none in the empty text.
     At a position inside the text,
     the rule that applies decides."))
  (cond ((endp before) (consp after))
        ((endp after) t)
        (t (sentence-boundary-rule-breaks-p
            (sentence-boundary-rule-at before after ver))))
  :hooks (:fix)

  ///

  (defruled sentence-boundary-p-when-sentence-break-parasep-p
    (implies (and (consp before)
                  (consp after)
                  (sentence-break-parasep-p
                   (code-point-sentence-break (car before) ver))
                  (not (and (equal (sentence-break-kind
                                    (code-point-sentence-break (car before)
                                                               ver))
                                   :cr)
                            (equal (sentence-break-kind
                                    (code-point-sentence-break (car after)
                                                               ver))
                                   :lf))))
             (sentence-boundary-p before after ver))
    :enable (sentence-boundary-p
             sentence-boundary-rule-at
             sentence-boundary-rule-breaks-p))

  (defruled not-sentence-boundary-p-when-cr-before-lf
    (implies (and (consp before)
                  (consp after)
                  (equal (sentence-break-kind
                          (code-point-sentence-break (car before) ver))
                         :cr)
                  (equal (sentence-break-kind
                          (code-point-sentence-break (car after) ver))
                         :lf))
             (not (sentence-boundary-p before after ver)))
    :enable (sentence-boundary-p
             sentence-boundary-rule-at
             sentence-boundary-rule-breaks-p))

  (defruled not-sentence-boundary-p-when-not-after-ender-close-or-sp
    (implies (and (consp before)
                  (consp after)
                  (not (member-eq (sentence-break-kind
                                   (code-point-sentence-break
                                    (car (sb5-skip-before before ver)) ver))
                                  '(:sep :cr :lf :sterm :aterm :close :sp))))
             (not (sentence-boundary-p before after ver)))
    :enable (sentence-boundary-p
             sentence-boundary-rule-at
             sentence-boundary-rule-breaks-p
             sentence-break-parasep-p
             sentence-break-saterm-p
             sb5-ignorable-p
             sb5-skip-before-when-not-sb5-ignorable-p
             sentence-break-run-before-when-not-value
             member-equal))

  (defruled not-sentence-boundary-p-when-sb5-ignorable-p
    (implies (and (consp before)
                  (consp after)
                  (sb5-ignorable-p (car after) ver)
                  (not (sentence-break-parasep-p
                        (code-point-sentence-break (car before) ver))))
             (not (sentence-boundary-p before after ver)))
    :enable (sentence-boundary-p
             sentence-boundary-rule-at
             sentence-boundary-rule-breaks-p
             sb5-ignorable-p
             sentence-break-parasep-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The sentences and the rules of all the positions,
; with what the rules SB8 to SB11 look back and ahead for
; kept from each position to the next.
; This is what is executed for SENTENCES and SENTENCE-BOUNDARY-RULES.

(define sentence-left-context ((before code-point-listp) (ver versionp))
  :returns (mv (sps natp :rule-classes :type-prescription)
               (before-closes code-point-listp)
               (before-closes-only code-point-listp))
  :short "What the rules SB8 to SB11 look back for
          from a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The left sides of those rules are @('SATerm Close* Sp*'),
     or a part of it.
     The first result is the number of the code points
     whose @('Sentence_Break') is @('Sp') just before the position,
     and the second one has the code points
     before them and before the @('Close') ones that precede them,
     as @(tsee sentence-boundary-rule-at) finds them
     (see @(tsee sentence-break-run-before)).
     The third result has the code points before the @('Close') ones
     that are just before the position:
     it is what the second result becomes
     after one more @('Close').")
   (xdoc::p
    "The three results at the next position
     come from those at a position
     without going back over the text:
     see @(tsee sentence-left-context-next)."))
  (b* (((mv sps before-sps)
        (sentence-break-run-before (sentence-break-sp) before ver))
       ((mv & before-closes)
        (sentence-break-run-before (sentence-break-close) before-sps ver))
       ((mv & before-closes-only)
        (sentence-break-run-before (sentence-break-close) before ver)))
    (mv sps before-closes before-closes-only))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sentence-left-context-next ((cp code-point-p)
                                    (before code-point-listp)
                                    (sps natp)
                                    (before-closes code-point-listp)
                                    (before-closes-only code-point-listp)
                                    (ver versionp))
  :returns (mv (new-sps natp :rule-classes :type-prescription)
               (new-before-closes code-point-listp)
               (new-before-closes-only code-point-listp))
  :short "The results of @(tsee sentence-left-context)
          at the next position, from those at a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the code point just after the position,
     the second one has the code points before the position,
     in reverse order,
     and the next three are the results
     of @(tsee sentence-left-context) at the position.
     A code point that rule SB5 ignores changes nothing
     (see @(tsee sb5-skip-before)).
     One more @('Sp') is counted.
     A @('Close') starts again with no @('Sp'),
     and the code points before the @('Close') ones are those
     of the third result.
     After any other code point,
     no @('Sp') and no @('Close') is just before the next position.")
   (xdoc::p
    "The theorem
     @('sentence-left-context-next-of-sentence-left-context')
     says that these are the results at the next position."))
  (b* ((cp (code-point-fix cp))
       (before (code-point-list-fix before))
       (sps (lnfix sps))
       (before-closes (code-point-list-fix before-closes))
       (before-closes-only (code-point-list-fix before-closes-only))
       ((when (and (sb5-ignorable-p cp ver)
                   (consp before)
                   (not (sentence-break-parasep-p
                         (code-point-sentence-break (car before) ver)))))
        (mv sps before-closes before-closes-only))
       (value (code-point-sentence-break cp ver))
       (new-before (cons cp before)))
    (cond ((equal value (sentence-break-sp))
           (mv (+ 1 sps) before-closes new-before))
          ((equal value (sentence-break-close))
           (mv 0 before-closes-only before-closes-only))
          (t (mv 0 new-before new-before))))
  :hooks (:fix)

  ///

  (defruledl sentence-break-run-before-of-cons-when-ignored
    (implies (and (sb5-ignorable-p cp ver)
                  (consp before)
                  (not (sentence-break-parasep-p
                        (code-point-sentence-break (car before) ver))))
             (equal (sentence-break-run-before value (cons cp before) ver)
                    (sentence-break-run-before value before ver)))
    :expand ((sentence-break-run-before value (cons cp before) ver)
             (sentence-break-run-before value before ver)
             (sb5-skip-before (cons cp before) ver)))

  (defruledl sb5-skip-before-of-cons-when-not-ignored
    (implies (not (and (sb5-ignorable-p cp ver)
                       (consp before)
                       (not (sentence-break-parasep-p
                             (code-point-sentence-break (car before) ver)))))
             (equal (sb5-skip-before (cons cp before) ver)
                    (cons (code-point-fix cp)
                          (code-point-list-fix before))))
    :expand (sb5-skip-before (cons cp before) ver))

  (defruledl sentence-break-run-before-of-cons-when-not-ignored
    (implies (not (and (sb5-ignorable-p cp ver)
                       (consp before)
                       (not (sentence-break-parasep-p
                             (code-point-sentence-break (car before) ver)))))
             (equal (sentence-break-run-before value (cons cp before) ver)
                    (if (equal (code-point-sentence-break cp ver)
                               (sentence-break-fix value))
                        (mv (+ 1 (mv-nth 0 (sentence-break-run-before
                                            value before ver)))
                            (mv-nth 1 (sentence-break-run-before
                                       value before ver)))
                      (mv 0 (cons (code-point-fix cp)
                                  (code-point-list-fix before))))))
    :enable sb5-skip-before-of-cons-when-not-ignored
    :expand (sentence-break-run-before value (cons cp before) ver))

  (defruled sentence-left-context-next-of-sentence-left-context
    (equal (sentence-left-context-next
            cp
            before
            (mv-nth 0 (sentence-left-context before ver))
            (mv-nth 1 (sentence-left-context before ver))
            (mv-nth 2 (sentence-left-context before ver))
            ver)
           (sentence-left-context (cons cp before) ver))
    :enable (sentence-left-context
             sentence-break-run-before-of-cons-when-ignored
             sentence-break-run-before-of-cons-when-not-ignored
             (:e sentence-break-sp)
             (:e sentence-break-close)
             (:e sentence-break-fix)
             nfix)))

;;;;;;;;;;;;;;;;;;;;

(define sb8-lower-ahead-all ((after code-point-listp) (ver versionp))
  :returns (all boolean-listp)
  :short "The result of @(tsee sb8-lower-ahead-p)
          for a list of code points,
          for the list without its first code point, and so on
          to the list of its last code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the results after each position of a text,
     from left to right.
     They are made from the end of the text,
     each from the one after it,
     in a time that grows with the length of the text.
     The theorems @('car-of-sb8-lower-ahead-all')
     and @('cdr-of-sb8-lower-ahead-all')
     say that the list has those results."))
  (b* (((when (endp after)) nil)
       (rest (sb8-lower-ahead-all (cdr after) ver))
       (value (code-point-sentence-break (car after) ver)))
    (cons (sentence-break-case value
                               :lower t
                               :oletter nil
                               :upper nil
                               :sep nil
                               :cr nil
                               :lf nil
                               :sterm nil
                               :aterm nil
                               :otherwise (and (car rest) t))
          rest))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule cdr-of-sb8-lower-ahead-all
    (equal (cdr (sb8-lower-ahead-all after ver))
           (sb8-lower-ahead-all (cdr after) ver))
    :expand ((sb8-lower-ahead-all after ver)
             (sb8-lower-ahead-all (cdr after) ver)))

  (defrule car-of-sb8-lower-ahead-all
    (equal (car (sb8-lower-ahead-all after ver))
           (sb8-lower-ahead-p after ver))
    :induct t
    :expand (sb8-lower-ahead-p after ver)))

;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-rule-with-context ((before code-point-listp)
                                             (after code-point-listp)
                                             (sps natp)
                                             (before-closes code-point-listp)
                                             (lower-ahead booleanp)
                                             (ver versionp))
  :guard (and (consp before)
              (consp after)
              (b* (((mv sps1 before-closes1 &)
                    (sentence-left-context before ver)))
                (and (equal sps sps1)
                     (equal before-closes before-closes1)))
              (equal lower-ahead (sb8-lower-ahead-p after ver)))
  :returns (rule sentence-boundary-rule-p)
  :short "The rule of @(tsee sentence-boundary-rule-at),
          given what the rules SB8 to SB11 look back and ahead for."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is @(tsee sentence-boundary-rule-at):
     its guard says that the third and fourth arguments
     are the first two results of @(tsee sentence-left-context),
     and the fifth one the result of @(tsee sb8-lower-ahead-p),
     and what is executed uses them."))
  (mbe :logic (sentence-boundary-rule-at before after ver)
       :exec
       (b* ((a (car before))
            (b (car after))
            (sb-a (code-point-sentence-break a ver))
            (sb-b (code-point-sentence-break b ver))
            ((when (and (sentence-break-case sb-a :cr)
                        (sentence-break-case sb-b :lf)))
             (sentence-boundary-rule-sb3))
            ((when (sentence-break-parasep-p sb-a))
             (sentence-boundary-rule-sb4))
            ((when (or (sentence-break-case sb-b :extend)
                       (sentence-break-case sb-b :format)))
             (sentence-boundary-rule-sb5))
            (x-and-before (sb5-skip-before before ver))
            (sb-x (code-point-sentence-break (car x-and-before) ver))
            (w-and-before (sb5-skip-before (cdr x-and-before) ver))
            (sb-w (and (consp w-and-before)
                       (code-point-sentence-break (car w-and-before) ver)))
            ((when (and (sentence-break-case sb-x :aterm)
                        (sentence-break-case sb-b :numeric)))
             (sentence-boundary-rule-sb6))
            ((when (and sb-w
                        (or (sentence-break-case sb-w :upper)
                            (sentence-break-case sb-w :lower))
                        (sentence-break-case sb-x :aterm)
                        (sentence-break-case sb-b :upper)))
             (sentence-boundary-rule-sb7))
            ((unless (consp before-closes))
             (sentence-boundary-rule-sb998))
            (sb-term (code-point-sentence-break (car before-closes) ver))
            ((unless (sentence-break-saterm-p sb-term))
             (sentence-boundary-rule-sb998))
            ((when (and (sentence-break-case sb-term :aterm)
                        lower-ahead))
             (sentence-boundary-rule-sb8))
            ((when (or (sentence-break-case sb-b :scontinue)
                       (sentence-break-saterm-p sb-b)))
             (sentence-boundary-rule-sb8a))
            ((when (and (equal sps 0)
                        (or (sentence-break-case sb-b :close)
                            (sentence-break-case sb-b :sp)
                            (sentence-break-parasep-p sb-b))))
             (sentence-boundary-rule-sb9))
            ((when (or (sentence-break-case sb-b :sp)
                       (sentence-break-parasep-p sb-b)))
             (sentence-boundary-rule-sb10)))
         (sentence-boundary-rule-sb11)))
  :guard-hints (("Goal" :in-theory (enable sentence-boundary-rule-at
                                           sentence-left-context)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentences-from ((before code-point-listp)
                        (after code-point-listp)
                        (ver versionp))
  :returns (sentences code-point-list-listp)
  :short "The sentences of the part of a list of code points
          that is after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee sentence-boundary-p).
     The first sentence starts at the position,
     whether there is a boundary there or not.
     The code points before the position matter
     because the rules look back over several code points."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       (before (cons cp (code-point-list-fix before)))
       (sentences (sentences-from before (cdr after) ver))
       ((when (or (endp sentences)
                  (sentence-boundary-p before (cdr after) ver)))
        (cons (list cp) sentences)))
    (cons (cons cp (car sentences))
          (cdr sentences)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule consp-of-sentences-from
    (equal (consp (sentences-from before after ver))
           (consp after))
    :induct t)

  (defrule sentences-from-under-iff
    (iff (sentences-from before after ver)
         (consp after))
    :use consp-of-sentences-from
    :disable consp-of-sentences-from)

  (defrule flatten-of-sentences-from
    (equal (acl2::flatten (sentences-from before after ver))
           (code-point-list-fix after))
    :induct t
    :enable acl2::flatten)

  (defrule not-member-equal-of-nil-and-sentences-from
    (not (member-equal nil (sentences-from before after ver)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define sentences-exec ((before code-point-listp)
                        (after code-point-listp)
                        (sps natp)
                        (before-closes code-point-listp)
                        (before-closes-only code-point-listp)
                        (lower-ahead-all boolean-listp)
                        (ver versionp))
  :guard (and (b* (((mv sps1 before-closes1 before-closes-only1)
                    (sentence-left-context before ver)))
                (and (equal sps sps1)
                     (equal before-closes before-closes1)
                     (equal before-closes-only before-closes-only1)))
              (equal lower-ahead-all (sb8-lower-ahead-all after ver)))
  :returns (sentences code-point-list-listp)
  :short "The sentences of @(tsee sentences-from),
          given what the rules SB8 to SB11 look back and ahead for."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed in place of @(tsee sentences-from),
     which goes back over the @('Sp') and the @('Close') code points
     before each position, and forward from it for rule SB8,
     in a time that grows with the square of the length
     of a sequence of such code points.
     This function keeps the results of @(tsee sentence-left-context)
     from each position to the next
     (see @(tsee sentence-left-context-next)),
     and it is given the results of @(tsee sb8-lower-ahead-p)
     for all the positions (see @(tsee sb8-lower-ahead-all)):
     its guard says that its arguments are those results.
     The theorem @('sentences-exec-is-sentences-from')
     says that the two functions give the same sentences."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       ((mv sps before-closes before-closes-only)
        (sentence-left-context-next cp
                                    before
                                    sps
                                    before-closes
                                    before-closes-only
                                    ver))
       (before (cons cp (code-point-list-fix before)))
       (sentences (sentences-exec before
                                  (cdr after)
                                  sps
                                  before-closes
                                  before-closes-only
                                  (cdr lower-ahead-all)
                                  ver))
       ((when (or (endp sentences)
                  (sentence-boundary-rule-breaks-p
                   (sentence-boundary-rule-with-context
                    before
                    (cdr after)
                    sps
                    before-closes
                    (cadr lower-ahead-all)
                    ver))))
        (cons (list cp) sentences)))
    (cons (cons cp (car sentences))
          (cdr sentences)))
  :verify-guards nil ; done below
  :hooks nil ; done below

  ///

  (defruled sentences-exec-is-sentences-from
    (equal (sentences-exec before
                           after
                           sps
                           before-closes
                           before-closes-only
                           lower-ahead-all
                           ver)
           (sentences-from before after ver))
    :induct t
    :enable (sentences-from
             sentence-boundary-p
             sentence-boundary-rule-with-context))

  (verify-guards sentences-exec
    :hints
    (("Goal"
      :in-theory
      (enable sentences-exec-is-sentences-from
              sentence-left-context-next-of-sentence-left-context))))

  (fty::deffixequiv sentences-exec
    :hints (("Goal" :in-theory (enable sentences-exec-is-sentences-from)))))

;;;;;;;;;;;;;;;;;;;;

(define sentences ((cps code-point-listp) (ver versionp))
  :returns (sentences code-point-list-listp)
  :short "The sentences of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the pieces into which the boundaries
     of [UAX #29, Section 5.1.1] cut the list:
     see @(tsee sentence-boundary-p).
     No sentence is empty,
     and the sentences put together are the list."))
  (mbe :logic (sentences-from nil cps ver)
       :exec (b* (((mv sps before-closes before-closes-only)
                   (sentence-left-context nil ver)))
               (sentences-exec nil
                               cps
                               sps
                               before-closes
                               before-closes-only
                               (sb8-lower-ahead-all cps ver)
                               ver)))
  :guard-hints
  (("Goal" :in-theory (enable sentences-exec-is-sentences-from)))
  :hooks (:fix)

  ///

  (defrule consp-of-sentences
    (equal (consp (sentences cps ver))
           (consp cps)))

  (defrule sentences-under-iff
    (iff (sentences cps ver)
         (consp cps)))

  (defrule flatten-of-sentences
    (equal (acl2::flatten (sentences cps ver))
           (code-point-list-fix cps)))

  (defrule not-member-equal-of-nil-and-sentences
    (not (member-equal nil (sentences cps ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-rules-from ((before code-point-listp)
                                      (after code-point-listp)
                                      (ver versionp))
  :returns (rules sentence-boundary-rule-listp)
  :short "The rules that decide the positions inside a list of code points
          that are after the first code point after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee sentence-boundary-p).
     There is one rule for each position
     between two code points of @('after'), from left to right."))
  (b* (((when (or (endp after) (endp (cdr after)))) nil)
       (before (cons (code-point-fix (car after))
                     (code-point-list-fix before))))
    (cons (sentence-boundary-rule-at before (cdr after) ver)
          (sentence-boundary-rules-from before (cdr after) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-rules-exec ((before code-point-listp)
                                      (after code-point-listp)
                                      (sps natp)
                                      (before-closes code-point-listp)
                                      (before-closes-only code-point-listp)
                                      (lower-ahead-all boolean-listp)
                                      (ver versionp))
  :guard (and (b* (((mv sps1 before-closes1 before-closes-only1)
                    (sentence-left-context before ver)))
                (and (equal sps sps1)
                     (equal before-closes before-closes1)
                     (equal before-closes-only before-closes-only1)))
              (equal lower-ahead-all (sb8-lower-ahead-all after ver)))
  :returns (rules sentence-boundary-rule-listp)
  :short "The rules of @(tsee sentence-boundary-rules-from),
          given what the rules SB8 to SB11 look back and ahead for."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee sentence-boundary-rules-from),
     as @(tsee sentences-exec) is in place of @(tsee sentences-from).
     The theorem
     @('sentence-boundary-rules-exec-is-sentence-boundary-rules-from')
     says that the two functions give the same rules."))
  (b* (((when (or (endp after) (endp (cdr after)))) nil)
       (cp (code-point-fix (car after)))
       ((mv sps before-closes before-closes-only)
        (sentence-left-context-next cp
                                    before
                                    sps
                                    before-closes
                                    before-closes-only
                                    ver))
       (before (cons cp (code-point-list-fix before))))
    (cons (sentence-boundary-rule-with-context before
                                               (cdr after)
                                               sps
                                               before-closes
                                               (cadr lower-ahead-all)
                                               ver)
          (sentence-boundary-rules-exec before
                                        (cdr after)
                                        sps
                                        before-closes
                                        before-closes-only
                                        (cdr lower-ahead-all)
                                        ver)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable sentence-left-context-next-of-sentence-left-context)))
  :hooks nil ; done below

  ///

  (defruled sentence-boundary-rules-exec-is-sentence-boundary-rules-from
    (equal (sentence-boundary-rules-exec before
                                         after
                                         sps
                                         before-closes
                                         before-closes-only
                                         lower-ahead-all
                                         ver)
           (sentence-boundary-rules-from before after ver))
    :induct t
    :enable (sentence-boundary-rules-from
             sentence-boundary-rule-with-context))

  (fty::deffixequiv sentence-boundary-rules-exec
    :hints
    (("Goal"
      :in-theory
      (enable
       sentence-boundary-rules-exec-is-sentence-boundary-rules-from)))))

;;;;;;;;;;;;;;;;;;;;

(define sentence-boundary-rules ((cps code-point-listp) (ver versionp))
  :returns (rules sentence-boundary-rule-listp)
  :short "The rules that decide the positions inside a list of code points,
          for the sentence boundaries,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one rule for each position between two code points,
     from left to right:
     see @(tsee sentence-boundary-rule-at).
     These are the rules that the comments of
     the file @('SentenceBreakTest.txt') give."))
  (mbe :logic (sentence-boundary-rules-from nil cps ver)
       :exec (b* (((mv sps before-closes before-closes-only)
                   (sentence-left-context nil ver)))
               (sentence-boundary-rules-exec nil
                                             cps
                                             sps
                                             before-closes
                                             before-closes-only
                                             (sb8-lower-ahead-all cps ver)
                                             ver)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable sentence-boundary-rules-exec-is-sentence-boundary-rules-from)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sentence-pieces ((cps code-point-listp)
                         (rules sentence-boundary-rule-listp))
  :returns (pieces code-point-list-listp)
  :short "The pieces of a list of code points
          between the positions whose rules make a sentence boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list of rules has the rule of each position
     between two code points, from left to right,
     as @(tsee sentence-boundary-rules) returns it.
     The list of code points is cut at each position
     whose rule makes a boundary
     (see @(tsee sentence-boundary-rule-breaks-p));
     the positions that have no rule in the list are not cut.
     The theorem @('sentences-in-terms-of-sentence-pieces')
     says that the sentences of a list
     are the pieces between the positions
     whose rules make a boundary."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((when (endp (cdr cps))) (list (list cp)))
       (pieces (sentence-pieces (cdr cps) (cdr rules))))
    (if (and (consp rules)
             (sentence-boundary-rule-breaks-p (car rules)))
        (cons (list cp) pieces)
      (cons (cons cp (car pieces)) (cdr pieces))))
  :verify-guards :after-returns
  :hooks ((:fix :omit (rules)))

  ///

  (defrule sentence-pieces-of-sentence-boundary-rule-list-fix-rules
    (equal (sentence-pieces cps (sentence-boundary-rule-list-fix rules))
           (sentence-pieces cps rules))
    :induct (sentence-pieces cps rules)
    :enable (sentence-pieces default-cdr))

  (defrule consp-of-sentence-pieces
    (equal (consp (sentence-pieces cps rules))
           (consp cps))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(defsection sentences-in-terms-of-sentence-pieces
  :short "The sentences of a list
          are the pieces between the positions
          whose rules make a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the sentences are determined by the rules
     that @(tsee sentence-boundary-rules) gives
     for the positions inside the list."))

  (defrule sentences-from-in-terms-of-sentence-pieces
    (equal (sentences-from before after ver)
           (sentence-pieces after
                            (sentence-boundary-rules-from before after ver)))
    :induct (sentences-from before after ver)
    :enable (sentences-from
             sentence-pieces
             sentence-boundary-rules-from
             sentence-boundary-p))

  (defrule sentences-in-terms-of-sentence-pieces
    (equal (sentences cps ver)
           (sentence-pieces cps (sentence-boundary-rules cps ver)))
    :enable (sentences
             sentence-boundary-rules)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ sentences-without-enders
  :parents (sentence-boundaries)
  :short "A text without paragraph separators and sentence terminators
          is one sentence."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two rules that make a boundary inside a text, SB4 and SB11,
     have on their left side a code point whose @('Sentence_Break')
     is one of the values of @('ParaSep') or of @('SATerm')
     [UAX #29, Table 4a]:
     @('Sep'), @('CR'), @('LF'), @('STerm') or @('ATerm').
     We call such a code point a sentence ender;
     this name is this library's own.
     So there is a sentence boundary at a position inside a text
     only if a sentence ender is before the position,
     and a text that is not empty and has no sentence ender
     is one sentence."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(define sentence-ender-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Sentence_Break') of a code point is
          @('Sep'), @('CR'), @('LF'), @('STerm') or @('ATerm'),
          in a version of Unicode."
  (b* ((value (code-point-sentence-break cp ver)))
    (or (sentence-break-parasep-p value)
        (sentence-break-saterm-p value)))
  :hooks (:fix)

  ///

  (defrule not-sentence-break-parasep-p-when-not-sentence-ender-p
    (implies (not (sentence-ender-p cp ver))
             (not (sentence-break-parasep-p
                   (code-point-sentence-break cp ver)))))

  (defrule not-sentence-break-saterm-p-when-not-sentence-ender-p
    (implies (not (sentence-ender-p cp ver))
             (not (sentence-break-saterm-p
                   (code-point-sentence-break cp ver))))))

;;;;;;;;;;;;;;;;;;;;

(define has-sentence-ender-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has a sentence ender,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee sentence-ender-p)."))
  (and (consp cps)
       (or (sentence-ender-p (car cps) ver)
           (has-sentence-ender-p (cdr cps) ver)))
  :hooks (:fix)

  ///

  (defrule not-has-sentence-ender-p-when-not-consp
    (implies (not (consp cps))
             (not (has-sentence-ender-p cps ver))))

  (defrule has-sentence-ender-p-of-cons
    (equal (has-sentence-ender-p (cons cp cps) ver)
           (or (sentence-ender-p cp ver)
               (has-sentence-ender-p cps ver))))

  (defrule not-has-sentence-ender-p-of-cdr
    (implies (not (has-sentence-ender-p cps ver))
             (not (has-sentence-ender-p (cdr cps) ver))))

  (defrule not-sentence-ender-p-of-car
    (implies (and (not (has-sentence-ender-p cps ver))
                  (consp cps))
             (not (sentence-ender-p (car cps) ver)))))

;;;;;;;;;;;;;;;;;;;;

(defsection sentences-without-enders-theorems
  :short "Theorems about the sentence boundaries
          of texts without sentence enders."

  (defrule not-has-sentence-ender-p-of-sb5-skip-before
    (implies (not (has-sentence-ender-p before ver))
             (not (has-sentence-ender-p (sb5-skip-before before ver) ver)))
    :induct (sb5-skip-before before ver)
    :enable sb5-skip-before)

  (defrule not-has-sentence-ender-p-of-sentence-break-run-before
    (implies (not (has-sentence-ender-p before ver))
             (not (has-sentence-ender-p
                   (mv-nth 1 (sentence-break-run-before value before ver))
                   ver)))
    :induct (sentence-break-run-before value before ver)
    :enable sentence-break-run-before
    :disable has-sentence-ender-p)

  (defrulel not-sentence-boundary-rule-breaks-p-when-not-has-sentence-ender-p
    (implies (and (consp before)
                  (not (has-sentence-ender-p before ver)))
             (not (sentence-boundary-rule-breaks-p
                   (sentence-boundary-rule-at before after ver))))
    :enable (sentence-boundary-rule-at
             sentence-boundary-rule-breaks-p))

  (defrule not-sentence-boundary-p-when-not-has-sentence-ender-p
    (implies (and (consp before)
                  (consp after)
                  (not (has-sentence-ender-p before ver)))
             (not (sentence-boundary-p before after ver)))
    :enable sentence-boundary-p)

  (defrule sentences-from-when-not-has-sentence-ender-p
    (implies (and (consp after)
                  (not (has-sentence-ender-p before ver))
                  (not (has-sentence-ender-p after ver)))
             (equal (sentences-from before after ver)
                    (list (code-point-list-fix after))))
    :induct (sentences-from before after ver)
    :enable sentences-from
    :disable sentences-from-in-terms-of-sentence-pieces)

  (defrule sentences-when-not-has-sentence-ender-p
    (implies (and (consp cps)
                  (not (has-sentence-ender-p cps ver)))
             (equal (sentences cps ver)
                    (list (code-point-list-fix cps))))
    :enable sentences
    :disable sentences-in-terms-of-sentence-pieces))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection sentence-boundaries-examples
  :parents (sentence-boundaries)
  :short "Examples of sentences: the texts of [UAX #29, Section 5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Figure 3] has five texts
     in which the rules SB6, SB7 and SB8
     do not break after U+002E FULL STOP:
     before a digit, between uppercase letters,
     and before a lowercase letter,
     also when spaces and closing punctuation are between them.
     Each is one sentence.")
   (xdoc::p
    "[UAX #29, Figure 4] has three texts
     in which the rules break after a full stop.
     The first is two sentences,
     and the boundary is after the space that follows
     U+201D RIGHT DOUBLE QUOTATION MARK:
     by the rules SB9 and SB10,
     the closing punctuation and the spaces after a full stop
     stay in its sentence.
     The figure divides this text before that space.
     In the two others, ideographs follow the full stop,
     and the boundary is just after it.")
   (xdoc::p
    "The section says of two more texts
     that the rules do not treat them as a reader would.
     In the text that starts with a question in quotation marks,
     the question mark does not end the sentence for a reader;
     the rules make a boundary after the space that follows
     the closing quotation mark.
     In the text with the title of a person before a name,
     the rules make a boundary after the space that follows the full stop.")
   (xdoc::p
    "The examples are proved in every supported version."))

  (defrulel sentence-boundaries-examples-at-version-fix
    (b* ((ver (version-fix ver))
         ;; c.d
         (letters (list #x0063 #x002E #x0064))
         ;; 3.4
         (digits (list #x0033 #x002E #x0034))
         ;; U.S.
         (initials (list #x0055 #x002E #x0053 #x002E))
         ;; the resp. leaders are
         (abbreviation (list #x0074 #x0068 #x0065 #x0020 #x0072 #x0065
                             #x0073 #x0070 #x002E #x0020 #x006C #x0065
                             #x0061 #x0064 #x0065 #x0072 #x0073 #x0020
                             #x0061 #x0072 #x0065))
         ;; etc.)' '(the (U+2019, U+2018)
         (quoted (list #x0065 #x0074 #x0063 #x002E #x0029 #x2019 #x0020
                       #x2018 #x0028 #x0074 #x0068 #x0065))
         ;; She said "See spot run." John shook his head. (U+201C, U+201D)
         (spot (list #x0053 #x0068 #x0065 #x0020 #x0073 #x0061 #x0069 #x0064
                     #x0020 #x201C #x0053 #x0065 #x0065 #x0020 #x0073 #x0070
                     #x006F #x0074 #x0020 #x0072 #x0075 #x006E #x002E #x201D
                     #x0020 #x004A #x006F #x0068 #x006E #x0020 #x0073 #x0068
                     #x006F #x006F #x006B #x0020 #x0068 #x0069 #x0073 #x0020
                     #x0068 #x0065 #x0061 #x0064 #x002E))
         ;; etc. and three ideographs
         (ideographs (list #x0065 #x0074 #x0063 #x002E #x5B83 #x4EEC #x6307))
         ;; three ideographs, a full stop and three ideographs
         (ideographs-only (list #x7406 #x6570 #x5B57 #x002E #x5B83 #x4EEC
                                #x6307))
         ;; "Are you going?" John asked. (U+201C, U+201D)
         (asked (list #x201C #x0041 #x0072 #x0065 #x0020 #x0079 #x006F
                      #x0075 #x0020 #x0067 #x006F #x0069 #x006E #x0067
                      #x003F #x201D #x0020 #x004A #x006F #x0068 #x006E
                      #x0020 #x0061 #x0073 #x006B #x0065 #x0064 #x002E))
         ;; Mr. Jones
         (title (list #x004D #x0072 #x002E #x0020 #x004A #x006F #x006E
                      #x0065 #x0073)))
      (and (equal (sentences letters ver)
                  '((#x0063 #x002E #x0064)))
           (equal (sentences digits ver)
                  '((#x0033 #x002E #x0034)))
           (equal (sentences initials ver)
                  '((#x0055 #x002E #x0053 #x002E)))
           (equal (sentences abbreviation ver)
                  '((#x0074 #x0068 #x0065 #x0020 #x0072 #x0065 #x0073 #x0070
                     #x002E #x0020 #x006C #x0065 #x0061 #x0064 #x0065 #x0072
                     #x0073 #x0020 #x0061 #x0072 #x0065)))
           (equal (sentences quoted ver)
                  '((#x0065 #x0074 #x0063 #x002E #x0029 #x2019 #x0020 #x2018
                     #x0028 #x0074 #x0068 #x0065)))
           (equal (sentences spot ver)
                  '((#x0053 #x0068 #x0065 #x0020 #x0073 #x0061 #x0069 #x0064
                     #x0020 #x201C #x0053 #x0065 #x0065 #x0020 #x0073 #x0070
                     #x006F #x0074 #x0020 #x0072 #x0075 #x006E #x002E #x201D
                     #x0020)
                    (#x004A #x006F #x0068 #x006E #x0020 #x0073 #x0068 #x006F
                     #x006F #x006B #x0020 #x0068 #x0069 #x0073 #x0020 #x0068
                     #x0065 #x0061 #x0064 #x002E)))
           (equal (sentences ideographs ver)
                  '((#x0065 #x0074 #x0063 #x002E)
                    (#x5B83 #x4EEC #x6307)))
           (equal (sentences ideographs-only ver)
                  '((#x7406 #x6570 #x5B57 #x002E)
                    (#x5B83 #x4EEC #x6307)))
           (equal (sentences asked ver)
                  '((#x201C #x0041 #x0072 #x0065 #x0020 #x0079 #x006F #x0075
                     #x0020 #x0067 #x006F #x0069 #x006E #x0067 #x003F #x201D
                     #x0020)
                    (#x004A #x006F #x0068 #x006E #x0020 #x0061 #x0073 #x006B
                     #x0065 #x0064 #x002E)))
           (equal (sentences title ver)
                  '((#x004D #x0072 #x002E #x0020)
                    (#x004A #x006F #x006E #x0065 #x0073)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule sentence-boundaries-examples
    (b* (;; c.d
         (letters (list #x0063 #x002E #x0064))
         ;; 3.4
         (digits (list #x0033 #x002E #x0034))
         ;; U.S.
         (initials (list #x0055 #x002E #x0053 #x002E))
         ;; the resp. leaders are
         (abbreviation (list #x0074 #x0068 #x0065 #x0020 #x0072 #x0065
                             #x0073 #x0070 #x002E #x0020 #x006C #x0065
                             #x0061 #x0064 #x0065 #x0072 #x0073 #x0020
                             #x0061 #x0072 #x0065))
         ;; etc.)' '(the (U+2019, U+2018)
         (quoted (list #x0065 #x0074 #x0063 #x002E #x0029 #x2019 #x0020
                       #x2018 #x0028 #x0074 #x0068 #x0065))
         ;; She said "See spot run." John shook his head. (U+201C, U+201D)
         (spot (list #x0053 #x0068 #x0065 #x0020 #x0073 #x0061 #x0069 #x0064
                     #x0020 #x201C #x0053 #x0065 #x0065 #x0020 #x0073 #x0070
                     #x006F #x0074 #x0020 #x0072 #x0075 #x006E #x002E #x201D
                     #x0020 #x004A #x006F #x0068 #x006E #x0020 #x0073 #x0068
                     #x006F #x006F #x006B #x0020 #x0068 #x0069 #x0073 #x0020
                     #x0068 #x0065 #x0061 #x0064 #x002E))
         ;; etc. and three ideographs
         (ideographs (list #x0065 #x0074 #x0063 #x002E #x5B83 #x4EEC #x6307))
         ;; three ideographs, a full stop and three ideographs
         (ideographs-only (list #x7406 #x6570 #x5B57 #x002E #x5B83 #x4EEC
                                #x6307))
         ;; "Are you going?" John asked. (U+201C, U+201D)
         (asked (list #x201C #x0041 #x0072 #x0065 #x0020 #x0079 #x006F
                      #x0075 #x0020 #x0067 #x006F #x0069 #x006E #x0067
                      #x003F #x201D #x0020 #x004A #x006F #x0068 #x006E
                      #x0020 #x0061 #x0073 #x006B #x0065 #x0064 #x002E))
         ;; Mr. Jones
         (title (list #x004D #x0072 #x002E #x0020 #x004A #x006F #x006E
                      #x0065 #x0073)))
      (and (equal (sentences letters ver)
                  '((#x0063 #x002E #x0064)))
           (equal (sentences digits ver)
                  '((#x0033 #x002E #x0034)))
           (equal (sentences initials ver)
                  '((#x0055 #x002E #x0053 #x002E)))
           (equal (sentences abbreviation ver)
                  '((#x0074 #x0068 #x0065 #x0020 #x0072 #x0065 #x0073 #x0070
                     #x002E #x0020 #x006C #x0065 #x0061 #x0064 #x0065 #x0072
                     #x0073 #x0020 #x0061 #x0072 #x0065)))
           (equal (sentences quoted ver)
                  '((#x0065 #x0074 #x0063 #x002E #x0029 #x2019 #x0020 #x2018
                     #x0028 #x0074 #x0068 #x0065)))
           (equal (sentences spot ver)
                  '((#x0053 #x0068 #x0065 #x0020 #x0073 #x0061 #x0069 #x0064
                     #x0020 #x201C #x0053 #x0065 #x0065 #x0020 #x0073 #x0070
                     #x006F #x0074 #x0020 #x0072 #x0075 #x006E #x002E #x201D
                     #x0020)
                    (#x004A #x006F #x0068 #x006E #x0020 #x0073 #x0068 #x006F
                     #x006F #x006B #x0020 #x0068 #x0069 #x0073 #x0020 #x0068
                     #x0065 #x0061 #x0064 #x002E)))
           (equal (sentences ideographs ver)
                  '((#x0065 #x0074 #x0063 #x002E)
                    (#x5B83 #x4EEC #x6307)))
           (equal (sentences ideographs-only ver)
                  '((#x7406 #x6570 #x5B57 #x002E)
                    (#x5B83 #x4EEC #x6307)))
           (equal (sentences asked ver)
                  '((#x201C #x0041 #x0072 #x0065 #x0020 #x0079 #x006F #x0075
                     #x0020 #x0067 #x006F #x0069 #x006E #x0067 #x003F #x201D
                     #x0020)
                    (#x004A #x006F #x0068 #x006E #x0020 #x0061 #x0073 #x006B
                     #x0065 #x0064 #x002E)))
           (equal (sentences title ver)
                  '((#x004D #x0072 #x002E #x0020)
                    (#x004A #x006F #x006E #x0065 #x0073)))))
    :use sentence-boundaries-examples-at-version-fix))
