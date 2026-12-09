; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "word-break")
(include-book "emoji")

(include-book "std/lists/flatten" :dir :system)
(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ word-boundaries
  :parents (unicode)
  :short "The words of a list of code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #29, Section 4] defines the default boundaries of words in a text
     by the rules of its Section 4.1.1,
     from the @('Word_Break') property of the characters
     (see @(see word-break-property))
     and, for rule WB3c,
     from the @('Extended_Pictographic') property
     (see @(tsee extended-pictographic-p)).
     It names their uses:
     selecting a word by a double click,
     moving the cursor by words,
     and searching for whole words.
     The conversion toTitlecase(X) of the Unicode Standard
     finds them too (see @(tsee to-titlecase)).
     [UAX #29, Section 4] calls the pieces between two boundaries words,
     also those that are only spaces or punctuation:
     by default there is a boundary between most characters
     that are not letters or digits.")
   (xdoc::p
    "As for the grapheme clusters (see @(see grapheme-cluster-boundaries)),
     a position between two characters is given
     by the code points before it, in reverse order,
     so that the nearest one is first,
     and by the code points after it, in order.
     There is a boundary at the start and at the end of a text
     that is not empty (rules WB1 and WB2).
     At a position inside a text,
     the first of the rules WB3 to WB999 that applies decides:
     see @(tsee word-boundary-rule-at),
     and @(tsee word-boundary-rule) for the rules.
     The words are the pieces into which the boundaries cut the text:
     see @(tsee words).")
   (xdoc::p
    "Rule WB4 is @('X (Extend | Format | ZWJ)*') &rarr; @('X'):
     the rules after it ignore the code points
     whose @('Word_Break') is @('Extend'), @('Format') or @('ZWJ'),
     except after the start of the text
     and after @('Newline'), @('CR') and @('LF').
     See @(tsee wb4-skip-before) and @(tsee wb4-skip-after).")
   (xdoc::p
    "The word boundaries are not always boundaries of grapheme clusters,
     although [UAX #29, Section 6.1] says that they are:
     see @(see word-boundaries-and-grapheme-clusters).")
   (xdoc::p
    "The rules are the same in the three supported versions of Unicode
     [UAX #29, revisions 45, 47 and 49].
     The data of the property differs between the versions:
     for example, U+00B8 CEDILLA is @('ALetter')
     from Unicode 17.0.0 on, and @('Other') in 16.0.0
     (see @(see word-boundaries-examples)).")
   (xdoc::p
    "The tests in @('tests/word-break-test.lisp') check
     every line of the file @('auxiliary/WordBreakTest.txt')
     of each supported version:
     for each position inside the string of a line,
     the rule here is the rule that the comment of the line gives,
     and the words here are the pieces between the breaks of the line."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum word-boundary-rule
   (:wb3 ())
   (:wb3a ())
   (:wb3b ())
   (:wb3c ())
   (:wb3d ())
   (:wb4 ())
   (:wb5 ())
   (:wb6 ())
   (:wb7 ())
   (:wb7a ())
   (:wb7b ())
   (:wb7c ())
   (:wb8 ())
   (:wb9 ())
   (:wb10 ())
   (:wb11 ())
   (:wb12 ())
   (:wb13 ())
   (:wb13a ())
   (:wb13b ())
   (:wb15 ())
   (:wb16 ())
   (:wb999 ())
   :pred word-boundary-rule-p))

(defxdoc word-boundary-rule
  :parents (word-boundaries)
  :short "Fixtype of the rules of [UAX #29, Section 4.1.1]
          that decide the positions inside a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the rules WB3 to WB999, in order.
     Rules WB1 and WB2 are about the start and the end of the text,
     where there is always a boundary,
     so they are not here.
     There is no rule WB14 in the current versions of [UAX #29].
     The rules are written with the values of @('Word_Break'),
     where @('AHLetter') is @('ALetter') or @('Hebrew_Letter'),
     @('MidNumLetQ') is @('MidNumLet') or @('Single_Quote')
     [UAX #29, Table 3a],
     and @('RI') is @('Regional_Indicator').
     The rules after WB4 apply to the text
     without the code points that WB4 ignores.")
   (xdoc::ul
    (xdoc::li "WB3: no boundary between @('CR') and @('LF').")
    (xdoc::li "WB3a: a boundary after @('Newline'), @('CR') or @('LF').")
    (xdoc::li "WB3b: a boundary before @('Newline'), @('CR') or @('LF').")
    (xdoc::li "WB3c: no boundary between @('ZWJ')
               and @('\\p{Extended_Pictographic}').")
    (xdoc::li "WB3d: no boundary between two @('WSegSpace').")
    (xdoc::li "WB4: no boundary before @('Extend'), @('Format') or @('ZWJ');
               the rules after this one ignore these code points,
               except after the start of the text
               and after @('Newline'), @('CR') and @('LF').")
    (xdoc::li "WB5: no boundary between two @('AHLetter').")
    (xdoc::li "WB6: no boundary between @('AHLetter')
               and @('(MidLetter | MidNumLetQ) AHLetter').")
    (xdoc::li "WB7: no boundary between
               @('AHLetter (MidLetter | MidNumLetQ)')
               and @('AHLetter').")
    (xdoc::li "WB7a: no boundary between @('Hebrew_Letter')
               and @('Single_Quote').")
    (xdoc::li "WB7b: no boundary between @('Hebrew_Letter')
               and @('Double_Quote Hebrew_Letter').")
    (xdoc::li "WB7c: no boundary between @('Hebrew_Letter Double_Quote')
               and @('Hebrew_Letter').")
    (xdoc::li "WB8: no boundary between two @('Numeric').")
    (xdoc::li "WB9: no boundary between @('AHLetter') and @('Numeric').")
    (xdoc::li "WB10: no boundary between @('Numeric') and @('AHLetter').")
    (xdoc::li "WB11: no boundary between
               @('Numeric (MidNum | MidNumLetQ)') and @('Numeric').")
    (xdoc::li "WB12: no boundary between @('Numeric')
               and @('(MidNum | MidNumLetQ) Numeric').")
    (xdoc::li "WB13: no boundary between two @('Katakana').")
    (xdoc::li "WB13a: no boundary between
               @('AHLetter'), @('Numeric'), @('Katakana')
               or @('ExtendNumLet')
               and @('ExtendNumLet').")
    (xdoc::li "WB13b: no boundary between @('ExtendNumLet')
               and @('AHLetter'), @('Numeric') or @('Katakana').")
    (xdoc::li "WB15: no boundary between @('sot (RI RI)* RI') and @('RI'),
               where @('sot') is the start of the text:
               regional indicators are paired from the start.")
    (xdoc::li "WB16: no boundary between @('[^RI] (RI RI)* RI') and @('RI'),
               where @('[^RI]') is a code point that is not @('RI').")
    (xdoc::li "WB999: a boundary everywhere else."))
   (xdoc::p
    "So WB3a, WB3b and WB999 are the rules that make a boundary:
     see @(tsee word-boundary-rule-breaks-p).
     The comments of the file @('WordBreakTest.txt') number
     WB3a to WB3d as 3.1 to 3.4,
     WB7a to WB7c as 7.1 to 7.3,
     and WB13a and WB13b as 13.1 and 13.2.")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each rule has a constructor without arguments,
     named @('word-boundary-rule-') followed by the number of the rule
     in lower case:
     for example, @('(word-boundary-rule-wb3a)').
     The recognizer of the type is @('word-boundary-rule-p'),
     its fixer is @('word-boundary-rule-fix'),
     and its equivalence is @('word-boundary-rule-equiv').
     The function @('word-boundary-rule-kind')
     returns the keyword of a rule, such as @(':wb3a'),
     and the macro @('word-boundary-rule-case')
     distinguishes the rules by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 75 topics for this type,
     three of them for each rule,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc word-boundary-rule-p
  :parents (word-boundary-rule)
  :short "Recognizer of the rules of the type @(tsee word-boundary-rule).")

;;;;;;;;;;;;;;;;;;;;

(fty::deflist word-boundary-rule-list
  :short "Fixtype of lists of rules for the word boundaries."
  :elt-type word-boundary-rule
  :true-listp t
  :elementp-of-nil nil
  :pred word-boundary-rule-listp)

;;;;;;;;;;;;;;;;;;;;

(define word-boundary-rule-breaks-p ((rule word-boundary-rule-p))
  :returns (yes/no booleanp)
  :short "Check if a rule for the word boundaries makes a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are WB3a, WB3b and WB999;
     the other rules say that there is no boundary."))
  (word-boundary-rule-case rule
                           :wb3a t
                           :wb3b t
                           :wb999 t
                           :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define wb4-ignorable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the @('Word_Break') of a code point is
          @('Extend'), @('Format') or @('ZWJ'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that rule WB4 ignores,
     except after the start of the text
     and after @('Newline'), @('CR') and @('LF')."))
  (and (member-eq (word-break-kind (code-point-word-break cp ver))
                  '(:extend :format :zwj))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define wb4-skip-before ((before code-point-listp) (ver versionp))
  :returns (new-before code-point-listp)
  :short "The code points before a position,
          from the nearest one that rule WB4 does not ignore,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the code points before the position,
     the nearest first.
     Rule WB4, @('X (Extend | Format | ZWJ)*') &rarr; @('X'),
     ignores a code point that @(tsee wb4-ignorable-p) recognizes
     when it is not the first code point of the text
     and the code point just before it
     is not @('Newline'), @('CR') or @('LF').
     So we drop the code points at the start of the list
     that the rule ignores.
     The result is empty only if the list is:
     its first code point is the one
     that the rules after WB4 see before the position."))
  (b* (((when (endp before)) nil)
       ((unless (and (wb4-ignorable-p (car before) ver)
                     (consp (cdr before))
                     (not (member-eq (word-break-kind
                                      (code-point-word-break (cadr before)
                                                             ver))
                                     '(:newline :cr :lf)))))
        (code-point-list-fix before)))
    (wb4-skip-before (cdr before) ver))
  :hooks (:fix)

  ///

  (defret consp-of-wb4-skip-before
    (equal (consp new-before)
           (consp before))
    :hints (("Goal" :induct t)))

  (defret len-of-wb4-skip-before
    (<= (len new-before) (len before))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len))))

  (defret len-of-cdr-of-wb4-skip-before
    (implies (consp before)
             (< (len (cdr new-before)) (len before)))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len))))

  (defruled wb4-skip-before-when-not-wb4-ignorable-p
    (implies (not (wb4-ignorable-p (car before) ver))
             (equal (wb4-skip-before before ver)
                    (code-point-list-fix before)))))

;;;;;;;;;;;;;;;;;;;;

(define wb4-skip-after ((after code-point-listp) (ver versionp))
  :returns (new-after code-point-listp)
  :short "The code points after a code point that is not
          @('Newline'), @('CR'), @('LF'), @('Extend'), @('Format')
          or @('ZWJ'),
          from the nearest one that rule WB4 does not ignore,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('after') has the code points after the code point,
     in order.
     A code point at the start of the list
     that @(tsee wb4-ignorable-p) recognizes
     comes after the code point or after another such code point,
     and neither is @('Newline'), @('CR') or @('LF');
     so rule WB4 ignores it.
     We drop those code points;
     the first code point of the result, if any,
     is the one that the rules after WB4 see
     after the code point."))
  (b* (((when (endp after)) nil)
       ((when (wb4-ignorable-p (car after) ver))
        (wb4-skip-after (cdr after) ver)))
    (code-point-list-fix after))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define word-regional-indicators-before ((before code-point-listp)
                                         (ver versionp))
  :returns (mv (n natp :rule-classes :type-prescription)
               (rest code-point-listp))
  :short "The number of regional indicators just before a position,
          in the text without the code points that rule WB4 ignores,
          and the code points before them,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the code points before the position,
     the nearest first.
     We count the code points whose @('Word_Break') is
     @('Regional_Indicator'),
     going back over the code points that rule WB4 ignores
     (see @(tsee wb4-skip-before)).
     The second result is the list of the code points before them,
     from the nearest one that rule WB4 does not ignore;
     it is empty when the regional indicators
     go back to the start of the text.
     Rules WB15 and WB16 keep two regional indicators together
     when the number of those before the second one is odd."))
  (b* ((before (wb4-skip-before before ver))
       ((unless (and (consp before)
                     (equal (code-point-word-break (car before) ver)
                            (word-break-regional-indicator))))
        (mv 0 before))
       ((mv n rest) (word-regional-indicators-before (cdr before) ver)))
    (mv (1+ n) rest))
  :measure (len before)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define word-boundary-rule-at ((before code-point-listp)
                               (after code-point-listp)
                               (ver versionp))
  :guard (and (consp before) (consp after))
  :returns (rule word-boundary-rule-p)
  :short "The rule that decides a position inside a list of code points,
          for the word boundaries, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is given by the code points before it,
     in reverse order, and by the code points after it, in order;
     there is at least one of each.
     The result is the first of the rules WB3 to WB999
     of [UAX #29, Section 4.1.1] that applies:
     see @(tsee word-boundary-rule) for the rules.")
   (xdoc::p
    "Below, @('a') is the code point just before the position,
     and @('b') the one just after it;
     the rules up to WB4 look at them.
     The rules after WB4 look at the text
     without the code points that WB4 ignores.
     There, @('x') is the code point before the position,
     @('w') the one before @('x'), if any,
     and @('y') the one after @('b'), if any:
     see @(tsee wb4-skip-before) and @(tsee wb4-skip-after).
     WB4 does not ignore @('b'),
     because WB4 decides the position otherwise.
     The variables whose names start with @('wb-')
     are the keywords of the values of @('Word_Break')
     of these code points, or @('nil') if there is no code point."))
  (b* ((a (car before))
       (b (car after))
       (wb-a (word-break-kind (code-point-word-break a ver)))
       (wb-b (word-break-kind (code-point-word-break b ver)))
       ((when (and (eq wb-a :cr) (eq wb-b :lf)))
        (word-boundary-rule-wb3))
       ((when (member-eq wb-a '(:newline :cr :lf)))
        (word-boundary-rule-wb3a))
       ((when (member-eq wb-b '(:newline :cr :lf)))
        (word-boundary-rule-wb3b))
       ((when (and (eq wb-a :zwj) (extended-pictographic-p b ver)))
        (word-boundary-rule-wb3c))
       ((when (and (eq wb-a :wseg-space) (eq wb-b :wseg-space)))
        (word-boundary-rule-wb3d))
       ((when (member-eq wb-b '(:extend :format :zwj)))
        (word-boundary-rule-wb4))
       (x-and-before (wb4-skip-before before ver))
       (wb-x (word-break-kind (code-point-word-break (car x-and-before) ver)))
       (w-and-before (wb4-skip-before (cdr x-and-before) ver))
       (wb-w (and (consp w-and-before)
                  (word-break-kind
                   (code-point-word-break (car w-and-before) ver))))
       (y-and-after (wb4-skip-after (cdr after) ver))
       (wb-y (and (consp y-and-after)
                  (word-break-kind
                   (code-point-word-break (car y-and-after) ver))))
       ;; AHLetter is (:aletter :hebrew-letter),
       ;; MidNumLetQ is (:mid-num-let :single-quote).
       ((when (and (member-eq wb-x '(:aletter :hebrew-letter))
                   (member-eq wb-b '(:aletter :hebrew-letter))))
        (word-boundary-rule-wb5))
       ((when (and (member-eq wb-x '(:aletter :hebrew-letter))
                   (member-eq wb-b '(:mid-letter :mid-num-let :single-quote))
                   (member-eq wb-y '(:aletter :hebrew-letter))))
        (word-boundary-rule-wb6))
       ((when (and (member-eq wb-w '(:aletter :hebrew-letter))
                   (member-eq wb-x '(:mid-letter :mid-num-let :single-quote))
                   (member-eq wb-b '(:aletter :hebrew-letter))))
        (word-boundary-rule-wb7))
       ((when (and (eq wb-x :hebrew-letter)
                   (eq wb-b :single-quote)))
        (word-boundary-rule-wb7a))
       ((when (and (eq wb-x :hebrew-letter)
                   (eq wb-b :double-quote)
                   (eq wb-y :hebrew-letter)))
        (word-boundary-rule-wb7b))
       ((when (and (eq wb-w :hebrew-letter)
                   (eq wb-x :double-quote)
                   (eq wb-b :hebrew-letter)))
        (word-boundary-rule-wb7c))
       ((when (and (eq wb-x :numeric)
                   (eq wb-b :numeric)))
        (word-boundary-rule-wb8))
       ((when (and (member-eq wb-x '(:aletter :hebrew-letter))
                   (eq wb-b :numeric)))
        (word-boundary-rule-wb9))
       ((when (and (eq wb-x :numeric)
                   (member-eq wb-b '(:aletter :hebrew-letter))))
        (word-boundary-rule-wb10))
       ((when (and (eq wb-w :numeric)
                   (member-eq wb-x '(:mid-num :mid-num-let :single-quote))
                   (eq wb-b :numeric)))
        (word-boundary-rule-wb11))
       ((when (and (eq wb-x :numeric)
                   (member-eq wb-b '(:mid-num :mid-num-let :single-quote))
                   (eq wb-y :numeric)))
        (word-boundary-rule-wb12))
       ((when (and (eq wb-x :katakana)
                   (eq wb-b :katakana)))
        (word-boundary-rule-wb13))
       ((when (and (member-eq wb-x '(:aletter :hebrew-letter
                                     :numeric :katakana :extend-num-let))
                   (eq wb-b :extend-num-let)))
        (word-boundary-rule-wb13a))
       ((when (and (eq wb-x :extend-num-let)
                   (member-eq wb-b '(:aletter :hebrew-letter
                                     :numeric :katakana))))
        (word-boundary-rule-wb13b))
       ((mv ris rest) (word-regional-indicators-before before ver))
       ((when (and (eq wb-b :regional-indicator)
                   (oddp ris)))
        ;; WB15 if the regional indicators go back to the start of the text
        (if (consp rest)
            (word-boundary-rule-wb16)
          (word-boundary-rule-wb15))))
    (word-boundary-rule-wb999))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define word-boundary-p ((before code-point-listp)
                         (after code-point-listp)
                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if there is a word boundary
          at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee word-boundary-rule-at),
     but either list can be empty:
     the position is then the start or the end of the text.
     There is a boundary at the start of a text that is not empty
     (rule WB1) and at its end (rule WB2),
     and none in the empty text.
     At a position inside the text,
     the rule that applies decides."))
  (cond ((endp before) (consp after))
        ((endp after) t)
        (t (word-boundary-rule-breaks-p
            (word-boundary-rule-at before after ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define words-from ((before code-point-listp)
                    (after code-point-listp)
                    (ver versionp))
  :returns (words code-point-list-listp)
  :short "The words of the part of a list of code points
          that is after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee word-boundary-p).
     The first word starts at the position,
     whether there is a boundary there or not.
     The code points before the position matter
     because some rules look back over several code points."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       (before (cons cp (code-point-list-fix before)))
       (words (words-from before (cdr after) ver))
       ((when (or (endp words)
                  (word-boundary-p before (cdr after) ver)))
        (cons (list cp) words)))
    (cons (cons cp (car words))
          (cdr words)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defrule consp-of-words-from
    (equal (consp (words-from before after ver))
           (consp after))
    :induct t)

  (defrule words-from-under-iff
    (iff (words-from before after ver)
         (consp after))
    :use consp-of-words-from
    :disable consp-of-words-from)

  (defrule flatten-of-words-from
    (equal (acl2::flatten (words-from before after ver))
           (code-point-list-fix after))
    :induct t
    :enable acl2::flatten)

  (defrule not-member-equal-of-nil-and-words-from
    (not (member-equal nil (words-from before after ver)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define words ((cps code-point-listp) (ver versionp))
  :returns (words code-point-list-listp)
  :short "The words of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the pieces into which the boundaries
     of [UAX #29, Section 4.1.1] cut the list:
     see @(tsee word-boundary-p).
     No word is empty,
     and the words put together are the list."))
  (words-from nil cps ver)
  :hooks (:fix)

  ///

  (defrule consp-of-words
    (equal (consp (words cps ver))
           (consp cps)))

  (defrule words-under-iff
    (iff (words cps ver)
         (consp cps)))

  (defrule flatten-of-words
    (equal (acl2::flatten (words cps ver))
           (code-point-list-fix cps)))

  (defrule not-member-equal-of-nil-and-words
    (not (member-equal nil (words cps ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define word-boundary-rules-from ((before code-point-listp)
                                  (after code-point-listp)
                                  (ver versionp))
  :returns (rules word-boundary-rule-listp)
  :short "The rules that decide the positions inside a list of code points
          that are after the first code point after a position,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee word-boundary-p).
     There is one rule for each position
     between two code points of @('after'), from left to right."))
  (b* (((when (or (endp after) (endp (cdr after)))) nil)
       (before (cons (code-point-fix (car after))
                     (code-point-list-fix before))))
    (cons (word-boundary-rule-at before (cdr after) ver)
          (word-boundary-rules-from before (cdr after) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define word-boundary-rules ((cps code-point-listp) (ver versionp))
  :returns (rules word-boundary-rule-listp)
  :short "The rules that decide the positions inside a list of code points,
          for the word boundaries,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one rule for each position between two code points,
     from left to right:
     see @(tsee word-boundary-rule-at).
     These are the rules that the comments of
     the file @('WordBreakTest.txt') give."))
  (word-boundary-rules-from nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define word-pieces ((cps code-point-listp)
                     (rules word-boundary-rule-listp))
  :returns (pieces code-point-list-listp)
  :short "The pieces of a list of code points
          between the positions whose rules make a word boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list of rules has the rule of each position
     between two code points, from left to right,
     as @(tsee word-boundary-rules) returns it.
     The list of code points is cut at each position
     whose rule makes a boundary
     (see @(tsee word-boundary-rule-breaks-p));
     the positions that have no rule in the list are not cut.
     The theorem @('words-in-terms-of-word-pieces')
     says that the words of a list
     are the pieces between the positions
     whose rules make a boundary."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((when (endp (cdr cps))) (list (list cp)))
       (pieces (word-pieces (cdr cps) (cdr rules))))
    (if (and (consp rules)
             (word-boundary-rule-breaks-p (car rules)))
        (cons (list cp) pieces)
      (cons (cons cp (car pieces)) (cdr pieces))))
  :verify-guards :after-returns
  :hooks ((:fix :omit (rules)))

  ///

  (defrule word-pieces-of-word-boundary-rule-list-fix-rules
    (equal (word-pieces cps (word-boundary-rule-list-fix rules))
           (word-pieces cps rules))
    :induct (word-pieces cps rules)
    :enable (word-pieces default-cdr))

  (defrule consp-of-word-pieces
    (equal (consp (word-pieces cps rules))
           (consp cps))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(defsection words-in-terms-of-word-pieces
  :short "The words of a list
          are the pieces between the positions
          whose rules make a boundary."
  :long
  (xdoc::topstring
   (xdoc::p
    "So the words are determined by the rules
     that @(tsee word-boundary-rules) gives
     for the positions inside the list."))

  (defrule words-from-in-terms-of-word-pieces
    (equal (words-from before after ver)
           (word-pieces after
                        (word-boundary-rules-from before after ver)))
    :induct (words-from before after ver)
    :enable (words-from
             word-pieces
             word-boundary-rules-from
             word-boundary-p))

  (defrule words-in-terms-of-word-pieces
    (equal (words cps ver)
           (word-pieces cps (word-boundary-rules cps ver)))
    :enable (words
             word-boundary-rules)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection word-boundaries-examples
  :short "Examples of words."
  :long
  (xdoc::topstring
   (xdoc::p
    "The sample sentence of [UAX #29, Figure 1] is")
   (xdoc::blockquote
    "The quick (&ldquo;brown&rdquo;) fox can&rsquo;t jump 32.3 feet, right?")
   (xdoc::p
    "with U+201C LEFT DOUBLE QUOTATION MARK,
     U+201D RIGHT DOUBLE QUOTATION MARK
     and U+2019 RIGHT SINGLE QUOTATION MARK.
     It has the 23 words that the figure shows, in every supported version:
     @('The'), a space, @('quick'), a space, @('('),
     U+201C, @('brown'), U+201D, @(')'), a space,
     @('fox'), a space, can&rsquo;t, a space,
     @('jump'), a space, @('32.3'), a space,
     @('feet'), @(','), a space, @('right') and @('?').
     U+2019 is @('MidNumLet'), so rules WB6 and WB7 keep can&rsquo;t
     together;
     the full stop is @('MidNumLet') too, so rules WB11 and WB12 keep
     @('32.3') together.")
   (xdoc::p
    "U+0061 LATIN SMALL LETTER A, U+00B8 CEDILLA,
     U+0062 LATIN SMALL LETTER B
     is one word in Unicode 17.0.0 and 18.0.0,
     where U+00B8 is @('ALetter'),
     and three words in Unicode 16.0.0,
     where it is @('Other')."))

  (defrulel word-boundaries-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (words (list #x0054 #x0068 #x0065 #x0020
                               #x0071 #x0075 #x0069 #x0063 #x006B #x0020
                               #x0028 #x201C #x0062 #x0072 #x006F #x0077
                               #x006E #x201D #x0029 #x0020
                               #x0066 #x006F #x0078 #x0020
                               #x0063 #x0061 #x006E #x2019 #x0074 #x0020
                               #x006A #x0075 #x006D #x0070 #x0020
                               #x0033 #x0032 #x002E #x0033 #x0020
                               #x0066 #x0065 #x0065 #x0074 #x002C #x0020
                               #x0072 #x0069 #x0067 #x0068 #x0074 #x003F)
                         ver)
                  '((#x0054 #x0068 #x0065)
                    (#x0020)
                    (#x0071 #x0075 #x0069 #x0063 #x006B)
                    (#x0020)
                    (#x0028)
                    (#x201C)
                    (#x0062 #x0072 #x006F #x0077 #x006E)
                    (#x201D)
                    (#x0029)
                    (#x0020)
                    (#x0066 #x006F #x0078)
                    (#x0020)
                    (#x0063 #x0061 #x006E #x2019 #x0074)
                    (#x0020)
                    (#x006A #x0075 #x006D #x0070)
                    (#x0020)
                    (#x0033 #x0032 #x002E #x0033)
                    (#x0020)
                    (#x0066 #x0065 #x0065 #x0074)
                    (#x002C)
                    (#x0020)
                    (#x0072 #x0069 #x0067 #x0068 #x0074)
                    (#x003F)))
           (equal (words (list #x0061 #x00B8 #x0062) ver)
                  (if (version<= (version-v17.0.0) ver)
                      '((#x0061 #x00B8 #x0062))
                    '((#x0061) (#x00B8) (#x0062))))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule word-boundaries-examples
    (and (equal (words (list #x0054 #x0068 #x0065 #x0020
                             #x0071 #x0075 #x0069 #x0063 #x006B #x0020
                             #x0028 #x201C #x0062 #x0072 #x006F #x0077
                             #x006E #x201D #x0029 #x0020
                             #x0066 #x006F #x0078 #x0020
                             #x0063 #x0061 #x006E #x2019 #x0074 #x0020
                             #x006A #x0075 #x006D #x0070 #x0020
                             #x0033 #x0032 #x002E #x0033 #x0020
                             #x0066 #x0065 #x0065 #x0074 #x002C #x0020
                             #x0072 #x0069 #x0067 #x0068 #x0074 #x003F)
                       ver)
                '((#x0054 #x0068 #x0065)
                  (#x0020)
                  (#x0071 #x0075 #x0069 #x0063 #x006B)
                  (#x0020)
                  (#x0028)
                  (#x201C)
                  (#x0062 #x0072 #x006F #x0077 #x006E)
                  (#x201D)
                  (#x0029)
                  (#x0020)
                  (#x0066 #x006F #x0078)
                  (#x0020)
                  (#x0063 #x0061 #x006E #x2019 #x0074)
                  (#x0020)
                  (#x006A #x0075 #x006D #x0070)
                  (#x0020)
                  (#x0033 #x0032 #x002E #x0033)
                  (#x0020)
                  (#x0066 #x0065 #x0065 #x0074)
                  (#x002C)
                  (#x0020)
                  (#x0072 #x0069 #x0067 #x0068 #x0074)
                  (#x003F)))
         (equal (words (list #x0061 #x00B8 #x0062) ver)
                (if (version<= (version-v17.0.0) ver)
                    '((#x0061 #x00B8 #x0062))
                  '((#x0061) (#x00B8) (#x0062)))))
    :rule-classes nil
    :use word-boundaries-examples-at-version-fix))
