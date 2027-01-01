; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "line-break")
(include-book "east-asian-width")

(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ line-breaking
  :parents (unicode)
  :short "The line break opportunities of a list of code points
          [UAX #14]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Line Breaking Algorithm [UAX #14]
     finds the positions in a text where a line may end:
     the break opportunities.
     Choosing among them where the lines actually end,
     for the width of a page or a window,
     is left to other software [UAX #14, Section 1].
     [UAX #14, Section 6] gives the algorithm as rules,
     numbered LB1 to LB31,
     that look at the line breaking classes of the characters,
     which are the values of the @('Line_Break') property
     (see @(see line-break-property)).
     At each position the rules say one of three things:
     a break is mandatory, a break is allowed, or no break is allowed;
     see @(tsee line-break-action).
     Here we have the rules without tailoring.")
   (xdoc::p
    "As for the grapheme clusters, the words and the sentences
     (see @(see grapheme-cluster-boundaries), @(see word-boundaries)
     and @(see sentence-boundaries)),
     a position between two characters is given
     by the code points before it, in reverse order,
     so that the nearest one is first,
     and by the code points after it, in order.
     Rule LB1 first resolves some classes into others:
     see @(tsee line-break-resolved-class).
     There is no break at the start of a text (rule LB2)
     and a mandatory break at its end (rule LB3),
     and no break in the empty text.
     At a position inside a text,
     the first of the rules LB4 to LB31 that applies decides:
     see @(tsee line-break-decision-at),
     and @(tsee line-break-rule) for the rules.
     The break opportunities of a text are given by
     @(tsee line-break-opportunities),
     and its mandatory breaks by @(tsee mandatory-line-breaks).")
   (xdoc::p
    "Rule LB9 keeps a combining mark, or a zero width joiner,
     with the code point before it,
     and the rules after it treat such a code point
     and the marks and joiners that follow it
     as one unit with the class of the code point.
     Rule LB10 treats a mark or a joiner that is left alone
     as U+0041 LATIN CAPITAL LETTER A.
     See @(tsee line-break-units-before)
     and @(tsee line-break-units-after);
     the theorems in @(see line-break-marks-theorems)
     state what the two rules say.")
   (xdoc::p
    "Besides @('Line_Break'), the rules look at
     the @('General_Category') of some code points
     (rules LB1, LB15a, LB15b, LB19 and LB30b),
     at their @('East_Asian_Width')
     (see @(tsee line-break-east-asian-p)),
     at @('Extended_Pictographic') (rule LB30b),
     and at two code points by themselves:
     U+2010 HYPHEN in rule LB20a of Unicode 16.0.0,
     and U+25CC DOTTED CIRCLE in rule LB28a.")
   (xdoc::p
    "The rules are not the same in the three supported versions of Unicode
     [UAX #14, revisions 53, 55 and 57].
     Unicode 17.0.0 has the new class @('HH'), for hyphens,
     which rules LB12a, LB20a, LB21 and LB21a mention,
     and rule LB20a also applies before @('HL').
     In Unicode 18.0.0, rule LB12a no longer allows a break
     between @('BA') and @('GL').
     See @(tsee line-break-rule) for the rules,
     and @(see line-breaking-examples) for texts
     that are broken differently in different versions.")
   (xdoc::p
    "The rules from LB12a on can be tailored
     [UAX #14, Sections 6.2 and 8],
     for example to keep the grapheme clusters together,
     some of which the rules break:
     see @(see line-breaks-and-grapheme-clusters).
     Rule LB1 leaves to the implementation
     the scripts of the class @('SA'), such as Thai,
     whose lines are broken well only with a dictionary:
     here they are broken as rule LB1 says
     when there is no other criterion.")
   (xdoc::p
    "The tests in @('tests/line-break-test.lisp') check
     every line of the file @('auxiliary/LineBreakTest.txt')
     of each supported version:
     for each position inside the string of a line,
     the rule here is the rule that the comment of the line gives,
     and the break opportunities here are the breaks of the line."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum line-break-action
  :short "Fixtype of what a rule of [UAX #14, Section 6]
          says about a position in a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "A rule says that a line must end at the position
     (a mandatory break),
     that it may end there (a break opportunity),
     or that it may not.
     [UAX #14, Section 6] writes them
     with an exclamation mark, a division sign
     and a multiplication sign.
     A mandatory break is also a break opportunity:
     see @(tsee line-break-opportunity-p)."))
  (:mandatory ())
  (:allowed ())
  (:no-break ())
  :pred line-break-action-p)

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum line-break-rule
   (:lb4 ())
   (:lb5 ())
   (:lb6 ())
   (:lb7 ())
   (:lb8 ())
   (:lb8a ())
   (:lb9 ())
   (:lb11 ())
   (:lb12 ())
   (:lb12a ())
   (:lb13 ())
   (:lb14 ())
   (:lb15a ())
   (:lb15b ())
   (:lb15c ())
   (:lb15d ())
   (:lb16 ())
   (:lb17 ())
   (:lb18 ())
   (:lb19 ())
   (:lb19a ())
   (:lb20 ())
   (:lb20a ())
   (:lb21 ())
   (:lb21a ())
   (:lb21b ())
   (:lb22 ())
   (:lb23 ())
   (:lb23a ())
   (:lb24 ())
   (:lb25 ())
   (:lb26 ())
   (:lb27 ())
   (:lb28 ())
   (:lb28a ())
   (:lb29 ())
   (:lb30 ())
   (:lb30a ())
   (:lb30b ())
   (:lb31 ())
   :pred line-break-rule-p))

(defxdoc line-break-rule
  :parents (line-breaking)
  :short "Fixtype of the rules of [UAX #14, Section 6]
          that decide the positions inside a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the rules LB4 to LB31, in order,
     without LB10, which says how to treat some code points
     and does not decide a position.
     Rule LB1 resolves some classes into others,
     and rules LB2 and LB3 are about the start and the end of the text.
     The rules after LB9 look at units
     made of a code point and the marks after it:
     see @(tsee line-break-units-before).
     Below, the classes are those of the units;
     a star is for any number of units, also none;
     and a unit is East Asian if it is in the set @('$EastAsian')
     (see @(tsee line-break-east-asian-p)).
     The start and the end of the text are not East Asian.
     Where a rule is not the same in all the supported versions,
     its form in Unicode 16.0.0 comes first.")
   (xdoc::ul
    (xdoc::li "LB4: a mandatory break after @('BK').")
    (xdoc::li "LB5: no break between @('CR') and @('LF');
               a mandatory break after @('CR'), @('LF') and @('NL').")
    (xdoc::li "LB6: no break before @('BK'), @('CR'), @('LF')
               and @('NL').")
    (xdoc::li "LB7: no break before @('SP') and @('ZW').")
    (xdoc::li "LB8: a break allowed after @('ZW SP*'),
               with the code points as they are.")
    (xdoc::li "LB8a: no break after @('ZWJ').")
    (xdoc::li "LB9: no break before @('CM') and @('ZWJ'),
               except after @('BK'), @('CR'), @('LF'), @('NL'),
               @('SP') and @('ZW').")
    (xdoc::li "LB11: no break before and after @('WJ').")
    (xdoc::li "LB12: no break after @('GL').")
    (xdoc::li "LB12a: no break before @('GL'),
               except after @('SP'), @('BA') and @('HY');
               in Unicode 17.0.0, also except after @('HH');
               from Unicode 18.0.0 on,
               except after @('SP'), @('HY') and @('HH').")
    (xdoc::li "LB13: no break before @('CL'), @('CP'), @('EX')
               and @('SY').")
    (xdoc::li "LB14: no break after @('OP SP*').")
    (xdoc::li "LB15a: no break after a @('QU') of the general category
               @('Pi') and the @('SP*') that follow it,
               if it is at the start of the text
               or after @('BK'), @('CR'), @('LF'), @('NL'), @('OP'),
               @('QU'), @('GL'), @('SP') or @('ZW').")
    (xdoc::li "LB15b: no break before a @('QU')
               of the general category @('Pf'),
               if it is at the end of the text
               or before @('SP'), @('GL'), @('WJ'), @('CL'), @('QU'),
               @('CP'), @('EX'), @('IS'), @('SY'), @('BK'), @('CR'),
               @('LF'), @('NL') or @('ZW').")
    (xdoc::li "LB15c: a break allowed between @('SP') and @('IS NU').")
    (xdoc::li "LB15d: no break before @('IS').")
    (xdoc::li "LB16: no break between @('(CL | CP) SP*') and @('NS').")
    (xdoc::li "LB17: no break between @('B2 SP*') and @('B2').")
    (xdoc::li "LB18: a break allowed after @('SP').")
    (xdoc::li "LB19: no break before a @('QU')
               that is not of the general category @('Pi'),
               and no break after a @('QU')
               that is not of the general category @('Pf').")
    (xdoc::li "LB19a: no break before a @('QU')
               unless the units before and after the @('QU')
               are East Asian,
               and no break after a @('QU')
               unless the units after and before the @('QU')
               are East Asian.")
    (xdoc::li "LB20: a break allowed before and after @('CB').")
    (xdoc::li "LB20a: no break between @('HY'), or U+2010 HYPHEN,
               and @('AL'), if the hyphen is at the start of the text
               or after @('BK'), @('CR'), @('LF'), @('NL'), @('SP'),
               @('ZW'), @('CB') or @('GL');
               from Unicode 17.0.0 on,
               between @('HY') or @('HH') and @('AL') or @('HL').")
    (xdoc::li "LB21: no break before @('BA'), @('HY') and @('NS'),
               and after @('BB');
               from Unicode 17.0.0 on, also before @('HH').")
    (xdoc::li "LB21a: no break after @('HL HY'),
               or @('HL') and a @('BA') that is not East Asian,
               except before @('HL');
               from Unicode 17.0.0 on,
               after @('HL HY') and @('HL HH'),
               except before @('HL').")
    (xdoc::li "LB21b: no break between @('SY') and @('HL').")
    (xdoc::li "LB22: no break before @('IN').")
    (xdoc::li "LB23: no break between @('AL') or @('HL') and @('NU'),
               in either order.")
    (xdoc::li "LB23a: no break between @('PR') and
               @('ID'), @('EB') or @('EM'),
               and between these three and @('PO').")
    (xdoc::li "LB24: no break between @('PR') or @('PO')
               and @('AL') or @('HL'), in either order.")
    (xdoc::li "LB25: no break inside numbers:
               between @('NU (SY | IS)* (CL | CP)')
               and @('PO') or @('PR');
               between @('NU (SY | IS)*') and @('PO'), @('PR') or @('NU');
               between @('PO') or @('PR') and @('OP NU'), @('OP IS NU')
               or @('NU');
               and between @('HY') or @('IS') and @('NU').")
    (xdoc::li "LB26: no break between @('JL')
               and @('JL'), @('JV'), @('H2') or @('H3');
               between @('JV') or @('H2') and @('JV') or @('JT');
               and between @('JT') or @('H3') and @('JT').")
    (xdoc::li "LB27: no break between @('JL'), @('JV'), @('JT'),
               @('H2') or @('H3') and @('PO'),
               and between @('PR') and those five.")
    (xdoc::li "LB28: no break between @('AL') or @('HL')
               and @('AL') or @('HL').")
    (xdoc::li "LB28a: no break inside the orthographic syllables
               of Brahmic scripts:
               between @('AP') and an aksara;
               between an aksara and @('VF') or @('VI');
               between an aksara and @('VI')
               and an aksara that is not @('AS');
               and between two aksaras followed by @('VF');
               where an aksara is @('AK'), @('AS')
               or U+25CC DOTTED CIRCLE.")
    (xdoc::li "LB29: no break between @('IS') and @('AL') or @('HL').")
    (xdoc::li "LB30: no break between @('AL'), @('HL') or @('NU')
               and an @('OP') that is not East Asian,
               and between a @('CP') that is not East Asian
               and @('AL'), @('HL') or @('NU').")
    (xdoc::li "LB30a: between two @('RI'),
               a break allowed if an even number of @('RI') are
               before the position, and otherwise no break.")
    (xdoc::li "LB30b: no break between @('EB') and @('EM'),
               and between an unassigned code point
               that is @('Extended_Pictographic') and @('EM').")
    (xdoc::li "LB31: a break allowed everywhere else."))
   (xdoc::p
    "So rules LB4 and LB5 make the mandatory breaks,
     and rules LB8, LB15c, LB18, LB20, LB30a and LB31
     allow the other breaks.
     [UAX #14, rule LB30a] says that it decides both ways;
     the comments of the file @('LineBreakTest.txt')
     also give it for the positions where it allows a break.
     The comments number the rules with tenths for the letters,
     so that LB21a is 21.1, and with hundredths for the lines of a rule:
     see @(see line-breaking).")
   (xdoc::p
    "The type is introduced with @(tsee fty::deftagsum).
     Each rule has a constructor without arguments,
     named @('line-break-rule-') followed by the number of the rule
     in lower case:
     for example, @('(line-break-rule-lb21a)').
     The recognizer of the type is @('line-break-rule-p'),
     its fixer is @('line-break-rule-fix'),
     and its equivalence is @('line-break-rule-equiv').
     The function @('line-break-rule-kind')
     returns the keyword of a rule, such as @(':lb21a'),
     and the macro @('line-break-rule-case')
     distinguishes the rules by their keywords.")
   (xdoc::p
    "Apart from the recognizer, which has a topic of one line
     so that the signatures of functions link to this type,
     these functions and macros have no documentation topics of their own.
     @(tsee fty::deftagsum) generates 126 topics for this type,
     three of them for each rule,
     and none of them would say more than this topic does.
     So we turn them off, with @('xdoc::without-xdoc').")))

(defxdoc line-break-rule-p
  :parents (line-break-rule)
  :short "Recognizer of the rules of the type @(tsee line-break-rule).")

;;;;;;;;;;;;;;;;;;;;

(fty::defprod line-break-decision
  :short "Fixtype of the decision of the rules of [UAX #14, Section 6]
          at a position inside a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the rule that decides the position,
     and what it says about the position.
     Most rules say always the same thing,
     but rule LB5 makes a mandatory break or no break,
     and rule LB30a allows a break or not:
     see @(tsee line-break-rule)."))
  ((rule line-break-rule)
   (action line-break-action))
  :pred line-break-decision-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist line-break-decision-list
  :short "Fixtype of lists of decisions of the line breaking rules."
  :elt-type line-break-decision
  :true-listp t
  :elementp-of-nil nil
  :pred line-break-decision-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-resolved-class ((cp code-point-p) (ver versionp))
  :returns (class line-break-p)
  :short "The line breaking class of a code point,
          resolved by rule LB1 [UAX #14, Section 6.1],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rule LB1 resolves the classes
     @('AI'), @('CB'), @('CJ'), @('SA'), @('SG') and @('XX')
     by criteria that it leaves to the implementation,
     and gives what to do without such criteria:
     @('AI'), @('SG') and @('XX') become @('AL');
     @('SA') becomes @('CM') for the code points
     whose general category is @('Mn') or @('Mc'),
     and @('AL') for the others;
     and @('CJ') becomes @('NS').
     That is what we do.
     A @('CB') stays as it is, for rule LB20.")
   (xdoc::p
    "The code points of the class @('SA') are in scripts
     such as Thai, which are written without spaces between the words;
     breaking their lines well needs a dictionary
     [UAX #14, Section 5.2],
     which is the kind of criterion that rule LB1 leaves
     to the implementation."))
  (b* ((class (code-point-line-break cp ver)))
    (line-break-case
     class
     :ai (line-break-al)
     :sg (line-break-al)
     :xx (line-break-al)
     :sa (if (member-eq (general-category-kind
                         (code-point-general-category cp ver))
                        '(:nonspacing-mark :spacing-mark))
             (line-break-cm)
           (line-break-al))
     :cj (line-break-ns)
     :otherwise class))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-first-kind ((cps code-point-listp) (ver versionp))
  :returns (kind symbolp)
  :short "The keyword of the resolved line breaking class
          of the first code point of a list,
          in a version of Unicode,
          or @('nil') if the list is empty."
  :long
  (xdoc::topstring
   (xdoc::p
    "The keyword is that of @(tsee line-break-resolved-class),
     such as @(':op').
     The list may be a list of units
     (see @(tsee line-break-units-before)):
     the result is then the class of its first unit.
     The result @('nil') stands for the start or the end of the text."))
  (if (consp cps)
      (line-break-kind (line-break-resolved-class (car cps) ver))
    nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-east-asian-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the set @('$EastAsian')
          of [UAX #14, Section 6], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points whose @('East_Asian_Width')
     is @('F') (fullwidth), @('W') (wide) or @('H') (halfwidth)
     (see @(see east-asian-width-property)).
     Rules LB19a and LB30 look at this set,
     and so does rule LB21a in Unicode 16.0.0."))
  (and (member-eq (east-asian-width-kind
                   (code-point-east-asian-width cp ver))
                  '(:fullwidth :wide :halfwidth))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-general-category-kind ((cp code-point-p)
                                          (ver versionp))
  :returns (kind symbolp)
  :short "The keyword of the general category of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an abbreviation for the rules,
     which look at the categories @('Pi') (@(':initial-punctuation')),
     @('Pf') (@(':final-punctuation'))
     and @('Cn') (@(':unassigned')).
     See @(tsee code-point-general-category)."))
  (general-category-kind (code-point-general-category cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-mark-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the resolved line breaking class of a code point
          is @('CM') or @('ZWJ'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rule LB9 treats a code point of the class @('ZWJ')
     as one of the class @('CM'), which is for combining marks.
     We call these code points the marks."))
  (and (member-eq (line-break-first-kind (list cp) ver) '(:cm :zwj))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-non-base-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the resolved line breaking class of a code point
          is @('BK'), @('CR'), @('LF'), @('NL'), @('SP') or @('ZW'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points with which rule LB9
     does not join the marks that follow them."))
  (and (member-eq (line-break-first-kind (list cp) ver)
                  '(:bk :cr :lf :nl :sp :zw))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-skip-marks ((cps code-point-listp) (ver versionp))
  :returns (rest code-point-listp)
  :short "Remove the marks at the start of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee line-break-mark-p) for the marks."))
  (cond ((endp cps) nil)
        ((line-break-mark-p (car cps) ver)
         (line-break-skip-marks (cdr cps) ver))
        (t (code-point-list-fix cps)))
  :hooks (:fix)

  ///

  (defret len-of-line-break-skip-marks
    (<= (len rest) (len cps))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable line-break-skip-marks len))))

  (defret len-of-cdr-of-line-break-skip-marks
    (implies (consp rest)
             (< (len (cdr rest)) (len cps)))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable line-break-skip-marks len))))

  (defruled line-break-skip-marks-when-not-mark
    (implies (and (consp cps)
                  (not (line-break-mark-p (car cps) ver)))
             (equal (line-break-skip-marks cps ver)
                    (code-point-list-fix cps)))
    :enable line-break-skip-marks)

  (defrule line-break-skip-marks-of-cons-mark
    (implies (line-break-mark-p cp ver)
             (equal (line-break-skip-marks (cons cp cps) ver)
                    (line-break-skip-marks cps ver)))
    :enable line-break-skip-marks))

;;;;;;;;;;;;;;;;;;;;

(define line-break-units-after ((after code-point-listp) (ver versionp))
  :returns (units code-point-listp)
  :short "The units of a list of code points [UAX #14, rules LB9 and LB10],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rule LB9 treats a code point and the marks after it
     (see @(tsee line-break-mark-p))
     as one unit, with the class and the properties of the code point,
     unless the class of the code point is
     @('BK'), @('CR'), @('LF'), @('NL'), @('SP') or @('ZW')
     (see @(tsee line-break-non-base-p)).
     The code point can itself be a mark,
     when it is not part of such a unit:
     rule LB10 then treats it as if it were
     U+0041 LATIN CAPITAL LETTER A,
     with its class @('AL') and its other properties,
     and rule LB9 joins to it the marks that follow it.")
   (xdoc::p
    "Each unit is given by one code point:
     the first code point of the unit,
     or U+0041 for a unit that starts with a mark.
     The rules after LB9 look at the units
     instead of the code points.")
   (xdoc::p
    "The list here is the list of the code points
     after a position, in order,
     and the result has their units, in order.
     The position must not be inside a unit,
     that is, it must not be before a mark that joins the unit before it:
     see @(tsee line-break-decision-at)."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       ((when (line-break-mark-p cp ver))
        (cons #x0041
              (line-break-units-after
               (line-break-skip-marks (cdr after) ver) ver)))
       ((when (line-break-non-base-p cp ver))
        (cons cp (line-break-units-after (cdr after) ver))))
    (cons cp (line-break-units-after
              (line-break-skip-marks (cdr after) ver) ver)))
  :measure (len after)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defret consp-of-line-break-units-after
    (equal (consp units)
           (consp after))
    :hints (("Goal" :expand ((line-break-units-after after ver)))))

  (defret len-of-line-break-units-after
    (<= (len units) (len after))
    :rule-classes :linear
    :hints (("Goal" :induct t
             :in-theory (enable line-break-units-after len)))))

;;;;;;;;;;;;;;;;;;;;

(define line-break-units-before ((before code-point-listp) (ver versionp))
  :returns (units code-point-listp)
  :short "The units before a position in a list of code points
          [UAX #14, rules LB9 and LB10],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list here is the list of the code points
     before a position, in reverse order,
     and the result has their units in reverse order,
     each given by one code point,
     as in @(tsee line-break-units-after).
     To find the unit that ends with a mark,
     we go back over the marks:
     the code point before them, if there is one
     and if it is not
     @('BK'), @('CR'), @('LF'), @('NL'), @('SP') or @('ZW'),
     starts the unit;
     otherwise the unit starts with the first of the marks,
     and is given by U+0041 LATIN CAPITAL LETTER A (rule LB10)."))
  (b* (((when (endp before)) nil)
       (cp (code-point-fix (car before)))
       ((unless (line-break-mark-p cp ver))
        (cons cp (line-break-units-before (cdr before) ver)))
       (rest (line-break-skip-marks (cdr before) ver))
       ((when (endp rest)) (list #x0041))
       (base (code-point-fix (car rest)))
       ((when (line-break-non-base-p base ver))
        (cons #x0041 (line-break-units-before rest ver))))
    (cons base (line-break-units-before (cdr rest) ver)))
  :measure (len before)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defret consp-of-line-break-units-before
    (equal (consp units)
           (consp before))
    :hints (("Goal" :expand ((line-break-units-before before ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-skip-kinds ((kinds symbol-listp)
                               (cps code-point-listp)
                               (ver versionp))
  :returns (rest code-point-listp)
  :short "Remove the code points or units at the start of a list
          whose resolved line breaking classes have some keywords,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes over @('SP*') in the rules,
     and over @('(SY | IS)*') in rule LB25."))
  (cond ((endp cps) nil)
        ((member-eq (line-break-first-kind cps ver) kinds)
         (line-break-skip-kinds kinds (cdr cps) ver))
        (t (code-point-list-fix cps)))
  :hooks ((:fix :omit (kinds)))

  ///

  (defret len-of-line-break-skip-kinds
    (<= (len rest) (len cps))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable line-break-skip-kinds len)))))

;;;;;;;;;;;;;;;;;;;;

(define line-break-numeric-before-p ((units code-point-listp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of units, in reverse order,
          starts with @('NU (SY | IS)*') [UAX #14, rule LB25],
          in a version of Unicode."
  (equal (line-break-first-kind
          (line-break-skip-kinds '(:sy :is) units ver) ver)
         :nu)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-aksara-p ((units code-point-listp)
                             (startp booleanp)
                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the first of a list of units
          is an aksara [UAX #14, rule LB28a],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The aksaras of rule LB28a are the units of the class @('AK')
     and U+25CC DOTTED CIRCLE,
     and also those of the class @('AS') when @('startp') is true."))
  (and (consp units)
       (or (equal (line-break-first-kind units ver) :ak)
           (equal (code-point-fix (car units)) #x25CC)
           (and startp
                (equal (line-break-first-kind units ver) :as))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-ri-count ((units code-point-listp) (ver versionp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "The number of units of the class @('RI')
          at the start of a list of units,
          in a version of Unicode."
  (cond ((endp units) 0)
        ((equal (line-break-first-kind units ver) :ri)
         (+ 1 (line-break-ri-count (cdr units) ver)))
        (t 0))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-no-break ((rule line-break-rule-p))
  :returns (decision line-break-decision-p)
  :short "The decision of a rule that allows no break."
  (line-break-decision rule (line-break-action-no-break))
  :hooks (:fix))

(define line-break-allowed ((rule line-break-rule-p))
  :returns (decision line-break-decision-p)
  :short "The decision of a rule that allows a break."
  (line-break-decision rule (line-break-action-allowed))
  :hooks (:fix))

(define line-break-mandatory ((rule line-break-rule-p))
  :returns (decision line-break-decision-p)
  :short "The decision of a rule that makes a mandatory break."
  (line-break-decision rule (line-break-action-mandatory))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb11-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB11 [UAX #14, Section 6.1] applies
          at a position between two units: a unit @('WJ')
          before or after the position."
  :long
  (xdoc::topstring
   (xdoc::p
    "Here and in the next predicates,
     the units before the position are in reverse order,
     and those after it are in order:
     see @(tsee line-break-units-before)
     and @(tsee line-break-units-after).
     There is at least one of each.
     The rules are listed in @(tsee line-break-rule)."))
  (or (equal (line-break-first-kind units-before ver) :wj)
      (equal (line-break-first-kind units-after ver) :wj))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb12-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB12 [UAX #14, Section 6.1] applies
          at a position between two units: a unit @('GL') before it."
  (declare (ignore units-after))
  (equal (line-break-first-kind units-before ver) :gl)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb12a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB12a [UAX #14, Section 6.2] applies
          at a position between two units: a unit @('GL') after it,
          and before it a unit that is not
          @('SP'), @('BA') or @('HY') in Unicode 16.0.0,
          @('SP'), @('BA'), @('HY') or @('HH') in Unicode 17.0.0,
          and @('SP'), @('HY') or @('HH') from Unicode 18.0.0 on."
  (and (equal (line-break-first-kind units-after ver) :gl)
       (not (member-eq (line-break-first-kind units-before ver)
                       (version-case ver
                                     :v16.0.0 '(:sp :ba :hy)
                                     :v17.0.0 '(:sp :ba :hy :hh)
                                     :v18.0.0 '(:sp :hy :hh)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb13-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB13 [UAX #14, Section 6.2] applies
          at a position between two units:
          a unit @('CL'), @('CP'), @('EX') or @('SY') after it."
  (declare (ignore units-before))
  (and (member-eq (line-break-first-kind units-after ver)
                  '(:cl :cp :ex :sy))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-skip-spaces ((units code-point-listp) (ver versionp))
  :returns (rest code-point-listp)
  :short "Remove the code points or the units of the class @('SP')
          at the start of a list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For the code points or the units before a position,
     in reverse order,
     this goes back over @('SP*') before the position,
     as rules LB8, LB14, LB15a, LB16 and LB17 do.
     Rule LB8 looks at the code points,
     and the others at the units."))
  (line-break-skip-kinds '(:sp) units ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb14-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB14 [UAX #14, Section 6.2] applies
          at a position between two units: @('OP SP*') before it."
  (declare (ignore units-after))
  (equal (line-break-first-kind (line-break-skip-spaces units-before ver)
                                ver)
         :op)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb15a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB15a [UAX #14, Section 6.2] applies
          at a position between two units:
          before it, @('SP*') and a unit @('QU')
          of the general category @('Pi'),
          which is at the start of the text or after a unit
          @('BK'), @('CR'), @('LF'), @('NL'), @('OP'), @('QU'), @('GL'),
          @('SP') or @('ZW')."
  (declare (ignore units-after))
  (b* ((rest (line-break-skip-spaces units-before ver)))
    (and (equal (line-break-first-kind rest ver) :qu)
         (equal (line-break-general-category-kind (car rest) ver)
                :initial-punctuation)
         (or (endp (cdr rest))
             (and (member-eq (line-break-first-kind (cdr rest) ver)
                             '(:bk :cr :lf :nl :op :qu :gl :sp :zw))
                  t))))
  :guard-hints (("Goal" :in-theory (enable line-break-first-kind)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb15b-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB15b [UAX #14, Section 6.2] applies
          at a position between two units:
          after it, a unit @('QU') of the general category @('Pf'),
          which is at the end of the text or before a unit
          @('SP'), @('GL'), @('WJ'), @('CL'), @('QU'), @('CP'), @('EX'),
          @('IS'), @('SY'), @('BK'), @('CR'), @('LF'), @('NL')
          or @('ZW')."
  (declare (ignore units-before))
  (b* ((units-after (code-point-list-fix units-after)))
    (and (equal (line-break-first-kind units-after ver) :qu)
         (equal (line-break-general-category-kind (car units-after) ver)
                :final-punctuation)
         (or (endp (cdr units-after))
             (and (member-eq (line-break-first-kind (cdr units-after) ver)
                             '(:sp :gl :wj :cl :qu :cp :ex :is :sy
                               :bk :cr :lf :nl :zw))
                  t))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb15c-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB15c [UAX #14, Section 6.2] applies
          at a position between two units:
          @('SP') before it, and @('IS NU') after it."
  (b* ((units-after (code-point-list-fix units-after)))
    (and (equal (line-break-first-kind units-before ver) :sp)
         (equal (line-break-first-kind units-after ver) :is)
         (equal (line-break-first-kind (cdr units-after) ver) :nu)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb15d-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB15d [UAX #14, Section 6.2] applies
          at a position between two units: a unit @('IS') after it."
  (declare (ignore units-before))
  (equal (line-break-first-kind units-after ver) :is)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb16-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB16 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('(CL | CP) SP*') before it, and a unit @('NS') after it."
  (and (member-eq (line-break-first-kind
                   (line-break-skip-spaces units-before ver) ver)
                  '(:cl :cp))
       (equal (line-break-first-kind units-after ver) :ns))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb17-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB17 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('B2 SP*') before it, and a unit @('B2') after it."
  (and (equal (line-break-first-kind
               (line-break-skip-spaces units-before ver) ver)
              :b2)
       (equal (line-break-first-kind units-after ver) :b2))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb18-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB18 [UAX #14, Section 6.2] applies
          at a position between two units: a unit @('SP') before it."
  (declare (ignore units-after))
  (equal (line-break-first-kind units-before ver) :sp)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb19-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB19 [UAX #14, Section 6.2] applies
          at a position between two units:
          after it, a unit @('QU') that is not
          of the general category @('Pi'),
          or before it, a unit @('QU') that is not
          of the general category @('Pf')."
  (b* ((units-before (code-point-list-fix units-before))
        (units-after (code-point-list-fix units-after)))
    (or (and (equal (line-break-first-kind units-after ver) :qu)
             (not (equal (line-break-general-category-kind
                          (car units-after) ver)
                         :initial-punctuation)))
        (and (equal (line-break-first-kind units-before ver) :qu)
             (not (equal (line-break-general-category-kind
                          (car units-before) ver)
                         :final-punctuation)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-first-east-asian-p ((units code-point-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of units starts with a unit
          in the set @('$EastAsian') [UAX #14, Section 6],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "An empty list, which stands for the start or the end of the text,
     does not.
     See @(tsee line-break-east-asian-p)."))
  (and (consp units)
       (line-break-east-asian-p (car units) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb19a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB19a [UAX #14, Section 6.2] applies
          at a position between two units:
          a unit @('QU') after it, unless the unit before it
          and the unit after the @('QU') are East Asian;
          or a unit @('QU') before it, unless the unit after it
          and the unit before the @('QU') are East Asian."
  :long
  (xdoc::topstring
   (xdoc::p
    "A unit is East Asian if it is in the set @('$EastAsian'):
     see @(tsee line-break-first-east-asian-p).
     The start and the end of the text are not East Asian."))
  (b* ((units-before (code-point-list-fix units-before))
        (units-after (code-point-list-fix units-after)))
    (or (and (equal (line-break-first-kind units-after ver) :qu)
             (not (and (line-break-first-east-asian-p units-before ver)
                       (line-break-first-east-asian-p (cdr units-after) ver))))
        (and (equal (line-break-first-kind units-before ver) :qu)
             (not (and (line-break-first-east-asian-p units-after ver)
                       (line-break-first-east-asian-p (cdr units-before)
                                                      ver))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb20-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB20 [UAX #14, Section 6.2] applies
          at a position between two units:
          a unit @('CB') before it or after it."
  (or (equal (line-break-first-kind units-after ver) :cb)
      (equal (line-break-first-kind units-before ver) :cb))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb20a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB20a [UAX #14, Section 6.2] applies
          at a position between two units:
          before it, a hyphen at the start of the text
          or after a unit @('BK'), @('CR'), @('LF'), @('NL'), @('SP'),
          @('ZW'), @('CB') or @('GL');
          in Unicode 16.0.0, the hyphen is @('HY') or U+2010 HYPHEN,
          and a unit @('AL') is after the position;
          from Unicode 17.0.0 on, the hyphen is @('HY') or @('HH'),
          and a unit @('AL') or @('HL') is after the position."
  (b* ((units-before (code-point-list-fix units-before)))
    (b* ((kb1 (line-break-first-kind units-before ver))
         (ka1 (line-break-first-kind units-after ver)))
      (and (or (endp (cdr units-before))
               (and (member-eq (line-break-first-kind (cdr units-before) ver)
                               '(:bk :cr :lf :nl :sp :zw :cb :gl))
                    t))
           (version-case
            ver
            :v16.0.0 (and (or (equal kb1 :hy)
                              (equal (code-point-fix (car units-before))
                                     #x2010))
                          (equal ka1 :al))
            :v17.0.0 (and (member-eq kb1 '(:hy :hh))
                          (member-eq ka1 '(:al :hl))
                          t)
            :v18.0.0 (and (member-eq kb1 '(:hy :hh))
                          (member-eq ka1 '(:al :hl))
                          t)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb21-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB21 [UAX #14, Section 6.2] applies
          at a position between two units:
          a unit @('BA'), @('HY') or @('NS') after it,
          and from Unicode 17.0.0 on also @('HH'),
          or a unit @('BB') before it."
  (or (and (member-eq (line-break-first-kind units-after ver)
                      (version-case ver
                                    :v16.0.0 '(:ba :hy :ns)
                                    :v17.0.0 '(:ba :hh :hy :ns)
                                    :v18.0.0 '(:ba :hh :hy :ns)))
           t)
      (equal (line-break-first-kind units-before ver) :bb))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb21a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB21a [UAX #14, Section 6.2] applies
          at a position between two units:
          before it, a unit @('HL') and a hyphen,
          and after it a unit that is not @('HL');
          the hyphen is @('HY') or a @('BA') that is not East Asian
          in Unicode 16.0.0,
          and @('HY') or @('HH') from Unicode 17.0.0 on."
  (b* ((units-before (code-point-list-fix units-before)))
    (b* ((kb1 (line-break-first-kind units-before ver)))
      (and (equal (line-break-first-kind (cdr units-before) ver) :hl)
           (version-case
            ver
            :v16.0.0 (or (equal kb1 :hy)
                         (and (equal kb1 :ba)
                              (not (line-break-first-east-asian-p units-before
                                                                  ver))))
            :v17.0.0 (and (member-eq kb1 '(:hy :hh)) t)
            :v18.0.0 (and (member-eq kb1 '(:hy :hh)) t))
           (not (equal (line-break-first-kind units-after ver) :hl)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb21b-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB21b [UAX #14, Section 6.2] applies
          at a position between two units:
          a unit @('SY') before it and a unit @('HL') after it."
  (and (equal (line-break-first-kind units-before ver) :sy)
       (equal (line-break-first-kind units-after ver) :hl))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb22-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB22 [UAX #14, Section 6.2] applies
          at a position between two units: a unit @('IN') after it."
  (declare (ignore units-before))
  (equal (line-break-first-kind units-after ver) :in)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb23-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB23 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('AL') or @('HL') and @('NU'), in either order."
  (b* ((kb1 (line-break-first-kind units-before ver))
       (ka1 (line-break-first-kind units-after ver)))
    (or (and (member-eq kb1 '(:al :hl)) (equal ka1 :nu))
        (and (equal kb1 :nu) (member-eq ka1 '(:al :hl)) t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb23a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB23a [UAX #14, Section 6.2] applies
          at a position between two units:
          @('PR') and @('ID'), @('EB') or @('EM'),
          or these three and @('PO')."
  (b* ((kb1 (line-break-first-kind units-before ver))
       (ka1 (line-break-first-kind units-after ver)))
    (or (and (equal kb1 :pr) (member-eq ka1 '(:id :eb :em)) t)
        (and (member-eq kb1 '(:id :eb :em)) (equal ka1 :po))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb24-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB24 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('PR') or @('PO') and @('AL') or @('HL'), in either order."
  (b* ((kb1 (line-break-first-kind units-before ver))
       (ka1 (line-break-first-kind units-after ver)))
    (or (and (member-eq kb1 '(:pr :po)) (member-eq ka1 '(:al :hl)) t)
        (and (member-eq kb1 '(:al :hl)) (member-eq ka1 '(:pr :po)) t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb25-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB25 [UAX #14, Section 6.2] applies
          at a position between two units."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule has fifteen lines.
     They do not break between
     @('NU (SY | IS)* CL') or @('NU (SY | IS)* CP')
     and @('PO') or @('PR');
     between @('NU (SY | IS)*') and @('PO'), @('PR') or @('NU');
     between @('PO') or @('PR') and @('OP NU'), @('OP IS NU') or @('NU');
     and between @('HY') or @('IS') and @('NU').
     See @(tsee line-break-numeric-before-p)."))
  (b* ((units-before (code-point-list-fix units-before))
        (units-after (code-point-list-fix units-after)))
    (b* ((kb1 (line-break-first-kind units-before ver))
         (ka1 (line-break-first-kind units-after ver))
         (ka2 (line-break-first-kind (cdr units-after) ver))
         (ka3 (line-break-first-kind (cddr units-after) ver)))
      (or (and (member-eq kb1 '(:cl :cp))
               (member-eq ka1 '(:po :pr))
               (line-break-numeric-before-p (cdr units-before) ver))
          (and (member-eq ka1 '(:po :pr :nu))
               (line-break-numeric-before-p units-before ver))
          (and (member-eq kb1 '(:po :pr))
               (or (equal ka1 :nu)
                   (and (equal ka1 :op) (equal ka2 :nu))
                   (and (equal ka1 :op) (equal ka2 :is) (equal ka3 :nu))))
          (and (member-eq kb1 '(:hy :is))
               (equal ka1 :nu)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb26-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB26 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('JL') and @('JL'), @('JV'), @('H2') or @('H3');
          @('JV') or @('H2') and @('JV') or @('JT');
          or @('JT') or @('H3') and @('JT')."
  (b* ((kb1 (line-break-first-kind units-before ver))
       (ka1 (line-break-first-kind units-after ver)))
    (or (and (equal kb1 :jl) (member-eq ka1 '(:jl :jv :h2 :h3)) t)
        (and (member-eq kb1 '(:jv :h2)) (member-eq ka1 '(:jv :jt)) t)
        (and (member-eq kb1 '(:jt :h3)) (equal ka1 :jt))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb27-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB27 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('JL'), @('JV'), @('JT'), @('H2') or @('H3') and @('PO'),
          or @('PR') and those five."
  (b* ((kb1 (line-break-first-kind units-before ver))
       (ka1 (line-break-first-kind units-after ver)))
    (or (and (member-eq kb1 '(:jl :jv :jt :h2 :h3)) (equal ka1 :po))
        (and (equal kb1 :pr) (member-eq ka1 '(:jl :jv :jt :h2 :h3)) t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb28-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB28 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('AL') or @('HL') before it and after it."
  (and (member-eq (line-break-first-kind units-before ver) '(:al :hl))
       (member-eq (line-break-first-kind units-after ver) '(:al :hl))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb28a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB28a [UAX #14, Section 6.2] applies
          at a position between two units:
          inside an orthographic syllable of a Brahmic script."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule has four lines.
     With the aksaras of @(tsee line-break-aksara-p),
     they do not break between @('AP') and an aksara;
     between an aksara and @('VF') or @('VI');
     between an aksara and @('VI') and an aksara that is not @('AS');
     and between two aksaras followed by @('VF')."))
  (b* ((units-before (code-point-list-fix units-before))
        (units-after (code-point-list-fix units-after)))
    (b* ((kb1 (line-break-first-kind units-before ver))
         (ka1 (line-break-first-kind units-after ver)))
      (or (and (equal kb1 :ap)
               (line-break-aksara-p units-after t ver))
          (and (line-break-aksara-p units-before t ver)
               (member-eq ka1 '(:vf :vi))
               t)
          (and (equal kb1 :vi)
               (line-break-aksara-p (cdr units-before) t ver)
               (line-break-aksara-p units-after nil ver))
          (and (line-break-aksara-p units-before t ver)
               (line-break-aksara-p units-after t ver)
               (equal (line-break-first-kind (cdr units-after) ver) :vf)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb29-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB29 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('IS') before it, and @('AL') or @('HL') after it."
  (and (equal (line-break-first-kind units-before ver) :is)
       (member-eq (line-break-first-kind units-after ver) '(:al :hl))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb30-p ((units-before code-point-listp)
                (units-after code-point-listp)
                (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB30 [UAX #14, Section 6.2] applies
          at a position between two units:
          @('AL'), @('HL') or @('NU') and an @('OP')
          that is not East Asian,
          or a @('CP') that is not East Asian
          and @('AL'), @('HL') or @('NU')."
  (b* ((kb1 (line-break-first-kind units-before ver))
       (ka1 (line-break-first-kind units-after ver)))
    (or (and (member-eq kb1 '(:al :hl :nu))
             (equal ka1 :op)
             (not (line-break-first-east-asian-p units-after ver)))
        (and (equal kb1 :cp)
             (not (line-break-first-east-asian-p units-before ver))
             (member-eq ka1 '(:al :hl :nu))
             t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb30a-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB30a [UAX #14, Section 6.2] applies
          at a position between two units:
          @('RI') before it and after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule then allows a break if the number of @('RI')
     just before the position is even,
     and no break otherwise:
     see @(tsee line-break-ri-count)."))
  (and (equal (line-break-first-kind units-before ver) :ri)
       (equal (line-break-first-kind units-after ver) :ri))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lb30b-p ((units-before code-point-listp)
                 (units-after code-point-listp)
                 (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (yes/no booleanp)
  :short "Check if rule LB30b [UAX #14, Section 6.2] applies
          at a position between two units:
          @('EM') after it, and before it @('EB')
          or an unassigned code point that is @('Extended_Pictographic')."
  (b* ((units-before (code-point-list-fix units-before)))
    (b* ((b1 (code-point-fix (car units-before))))
      (and (equal (line-break-first-kind units-after ver) :em)
           (or (equal (line-break-first-kind units-before ver) :eb)
               (and (extended-pictographic-p b1 ver)
                    (equal (line-break-general-category-kind b1 ver)
                           :unassigned))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-decision-of-units ((units-before code-point-listp)
                                      (units-after code-point-listp)
                                      (ver versionp))
  :guard (and (consp units-before) (consp units-after))
  :returns (decision line-break-decision-p)
  :short "The decision of the rules LB11 to LB31 [UAX #14, Section 6]
          at a position between two units,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The units before the position are in reverse order,
     and those after it are in order:
     see @(tsee line-break-units-before)
     and @(tsee line-break-units-after).
     There is at least one of each.
     The first rule that applies decides;
     see @(tsee line-break-rule) for the rules."))
  (cond ((lb11-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb11)))
        ((lb12-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb12)))
        ((lb12a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb12a)))
        ((lb13-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb13)))
        ((lb14-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb14)))
        ((lb15a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb15a)))
        ((lb15b-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb15b)))
        ((lb15c-p units-before units-after ver)
         (line-break-allowed (line-break-rule-lb15c)))
        ((lb15d-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb15d)))
        ((lb16-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb16)))
        ((lb17-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb17)))
        ((lb18-p units-before units-after ver)
         (line-break-allowed (line-break-rule-lb18)))
        ((lb19-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb19)))
        ((lb19a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb19a)))
        ((lb20-p units-before units-after ver)
         (line-break-allowed (line-break-rule-lb20)))
        ((lb20a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb20a)))
        ((lb21-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb21)))
        ((lb21a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb21a)))
        ((lb21b-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb21b)))
        ((lb22-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb22)))
        ((lb23-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb23)))
        ((lb23a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb23a)))
        ((lb24-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb24)))
        ((lb25-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb25)))
        ((lb26-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb26)))
        ((lb27-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb27)))
        ((lb28-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb28)))
        ((lb28a-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb28a)))
        ((lb29-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb29)))
        ((lb30-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb30)))
        ((lb30a-p units-before units-after ver)
         (if (evenp (line-break-ri-count units-before ver))
             (line-break-allowed (line-break-rule-lb30a))
           (line-break-no-break (line-break-rule-lb30a))))
        ((lb30b-p units-before units-after ver)
         (line-break-no-break (line-break-rule-lb30b)))
        (t (line-break-allowed (line-break-rule-lb31))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-decision-at ((before code-point-listp)
                                (after code-point-listp)
                                (ver versionp))
  :guard (and (consp before) (consp after))
  :returns (decision line-break-decision-p)
  :short "The decision of the rules LB4 to LB31 [UAX #14, Section 6]
          at a position inside a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is given by the code points before it,
     in reverse order, and by the code points after it, in order;
     there is at least one of each.
     The result is the decision of the first of the rules LB4 to LB31
     that applies:
     see @(tsee line-break-rule) for the rules.")
   (xdoc::p
    "The rules up to LB9 look at the code points as they are:
     @('k1') is the class of the code point just before the position,
     and @('k2') that of the code point just after it.
     Rule LB8 looks back over the spaces before the position.
     Where they do not decide,
     the position is not inside a unit (see @(tsee line-break-units-after)),
     and the rules after LB9 decide it from the units
     before it and after it:
     see @(tsee line-break-decision-of-units)."))
  (b* ((k1 (line-break-first-kind before ver))
       (k2 (line-break-first-kind after ver))
       ((when (eq k1 :bk))
        (line-break-mandatory (line-break-rule-lb4)))
       ((when (and (eq k1 :cr) (eq k2 :lf)))
        (line-break-no-break (line-break-rule-lb5)))
       ((when (member-eq k1 '(:cr :lf :nl)))
        (line-break-mandatory (line-break-rule-lb5)))
       ((when (member-eq k2 '(:bk :cr :lf :nl)))
        (line-break-no-break (line-break-rule-lb6)))
       ((when (member-eq k2 '(:sp :zw)))
        (line-break-no-break (line-break-rule-lb7)))
       ((when (eq (line-break-first-kind
                   (line-break-skip-spaces before ver) ver)
                  :zw))
        (line-break-allowed (line-break-rule-lb8)))
       ((when (eq k1 :zwj))
        (line-break-no-break (line-break-rule-lb8a)))
       ((when (and (member-eq k2 '(:cm :zwj))
                   (not (member-eq k1 '(:bk :cr :lf :nl :sp :zw)))))
        (line-break-no-break (line-break-rule-lb9))))
    (line-break-decision-of-units (line-break-units-before before ver)
                                  (line-break-units-after after ver)
                                  ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-opportunity-p ((before code-point-listp)
                                  (after code-point-listp)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a line may end at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee line-break-decision-at),
     but either list can be empty:
     the position is then the start or the end of the text.
     A line may not end at the start of a text (rule LB2),
     and it must end at the end of a text that is not empty (rule LB3);
     at a position inside the text, the decision of the rules says,
     and a mandatory break is also a break opportunity."))
  (cond ((endp before) nil)
        ((endp after) t)
        (t (not (line-break-action-case
                 (line-break-decision->action
                  (line-break-decision-at before after ver))
                 :no-break))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define mandatory-line-break-p ((before code-point-listp)
                                (after code-point-listp)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a line must end at a position in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are as in @(tsee line-break-opportunity-p).
     A line must end at the end of a text that is not empty (rule LB3),
     and inside the text where the decision of the rules says so,
     which is after a hard line break:
     see @(see line-break-mandatory-theorems)."))
  (cond ((endp before) nil)
        ((endp after) t)
        (t (line-break-action-case
            (line-break-decision->action
             (line-break-decision-at before after ver))
            :mandatory)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define line-break-decisions-from ((before code-point-listp)
                                   (after code-point-listp)
                                   (ver versionp))
  :returns (decisions line-break-decision-listp)
  :short "The decisions of the line breaking rules
          at a position in a list of code points
          and at the positions after it inside the list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The position is given as in @(tsee line-break-decision-at).
     There is one decision for each position inside the text
     from this one on, from left to right."))
  (b* ((before (code-point-list-fix before))
       ((when (or (endp before) (endp after))) nil))
    (cons (line-break-decision-at before after ver)
          (line-break-decisions-from (cons (car after) before)
                                     (cdr after)
                                     ver)))
  :measure (len after)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defret len-of-line-break-decisions-from
    (equal (len decisions)
           (if (consp before)
               (len after)
             0))
    :hints (("Goal" :induct t
             :in-theory (enable line-break-decisions-from len)))))

;;;;;;;;;;;;;;;;;;;;

; The decisions at all the positions, with the units of each position
; made from those of the position before it and of the position after it.
; This is what is executed for LINE-BREAK-DECISIONS.

(define line-break-units-before-next ((cp code-point-p)
                                      (before code-point-listp)
                                      (units code-point-listp)
                                      (ver versionp))
  :returns (new-units code-point-listp)
  :short "The units before the next position in a list of code points,
          from the units before a position, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the code point just after the position,
     the second one has the code points before the position,
     in reverse order,
     and the third one has the units before the position
     (see @(tsee line-break-units-before)).
     A code point that is not a mark is one more unit.
     A mark is a part of the unit before it;
     it is a unit like a letter when no code point is before it,
     or when the code point before it has one of the classes
     after which a mark does not combine
     (see @(tsee line-break-non-base-p)) [UAX #14, rules LB9 and LB10].
     The theorem
     @('line-break-units-before-next-of-line-break-units-before')
     says that these are the units before the next position."))
  (b* ((cp (code-point-fix cp))
       (units (code-point-list-fix units))
       ((unless (line-break-mark-p cp ver)) (cons cp units))
       ((when (or (endp before)
                  (and (not (line-break-mark-p (car before) ver))
                       (line-break-non-base-p (car before) ver))))
        (cons #x0041 units)))
    units)
  :hooks (:fix)

  ///

  (defruled line-break-units-before-next-of-line-break-units-before
    (equal (line-break-units-before-next
            cp
            before
            (line-break-units-before before ver)
            ver)
           (line-break-units-before (cons cp before) ver))
    :enable (line-break-skip-marks-when-not-mark)
    :expand ((line-break-units-before (cons cp before) ver)
             (line-break-units-before before ver)
             (line-break-skip-marks before ver))))

;;;;;;;;;;;;;;;;;;;;

(define line-break-units-after-all ((after code-point-listp) (ver versionp))
  :returns (all code-point-list-listp)
  :short "The units of a list of code points,
          of the list without its first code point, and so on
          to the list of its last code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the units after each position of a text
     (see @(tsee line-break-units-after)), from left to right.
     They are made from the end of the text,
     and each list of units shares the units of the lists after it,
     so that all of them take a time and a space
     that grow with the length of the text.
     The units of a list are a unit for its first code point
     and the units of the rest,
     without the first of them when it is the unit of marks
     that combine with the first code point
     [UAX #14, rules LB9 and LB10].")
   (xdoc::p
    "The theorems @('car-of-line-break-units-after-all')
     and @('cdr-of-line-break-units-after-all')
     say that the result has those lists of units."))
  (b* (((when (endp after)) nil)
       (rest (line-break-units-after-all (cdr after) ver))
       (units-rest (car rest))
       (units-skip (if (and (consp (cdr after))
                            (line-break-mark-p (cadr after) ver))
                       (cdr units-rest)
                     units-rest))
       (cp (code-point-fix (car after)))
       (units (cond ((line-break-mark-p cp ver) (cons #x0041 units-skip))
                    ((line-break-non-base-p cp ver) (cons cp units-rest))
                    (t (cons cp units-skip)))))
    (cons units rest))
  :verify-guards :after-returns
  :hooks (:fix)

  ///

  (defruled line-break-units-after-of-line-break-skip-marks
    (equal (line-break-units-after (line-break-skip-marks cps ver) ver)
           (if (and (consp cps)
                    (line-break-mark-p (car cps) ver))
               (cdr (line-break-units-after cps ver))
             (line-break-units-after cps ver)))
    :expand ((line-break-units-after cps ver)
             (line-break-skip-marks cps ver)
             (line-break-units-after nil ver)))

  (defrule cdr-of-line-break-units-after-all
    (equal (cdr (line-break-units-after-all after ver))
           (line-break-units-after-all (cdr after) ver))
    :expand ((line-break-units-after-all after ver)
             (line-break-units-after-all (cdr after) ver)))

  (defrule car-of-line-break-units-after-all
    (equal (car (line-break-units-after-all after ver))
           (line-break-units-after after ver))
    :induct t
    :enable line-break-units-after-of-line-break-skip-marks
    :expand ((line-break-units-after after ver)
             (line-break-units-after nil ver))))

;;;;;;;;;;;;;;;;;;;;

(define line-break-decision-with-units ((before code-point-listp)
                                        (after code-point-listp)
                                        (units-before code-point-listp)
                                        (units-after code-point-listp)
                                        (ver versionp))
  :guard (and (consp before)
              (consp after)
              (equal units-before (line-break-units-before before ver))
              (equal units-after (line-break-units-after after ver)))
  :returns (decision line-break-decision-p)
  :short "The decision of @(tsee line-break-decision-at),
          given the units before the position and after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is @(tsee line-break-decision-at):
     its guard says that the last two arguments are the units
     that @(tsee line-break-decision-at) makes,
     and what is executed uses them."))
  (mbe :logic (line-break-decision-at before after ver)
       :exec
       (b* ((k1 (line-break-first-kind before ver))
            (k2 (line-break-first-kind after ver))
            ((when (eq k1 :bk))
             (line-break-mandatory (line-break-rule-lb4)))
            ((when (and (eq k1 :cr) (eq k2 :lf)))
             (line-break-no-break (line-break-rule-lb5)))
            ((when (member-eq k1 '(:cr :lf :nl)))
             (line-break-mandatory (line-break-rule-lb5)))
            ((when (member-eq k2 '(:bk :cr :lf :nl)))
             (line-break-no-break (line-break-rule-lb6)))
            ((when (member-eq k2 '(:sp :zw)))
             (line-break-no-break (line-break-rule-lb7)))
            ((when (eq (line-break-first-kind
                        (line-break-skip-spaces before ver) ver)
                       :zw))
             (line-break-allowed (line-break-rule-lb8)))
            ((when (eq k1 :zwj))
             (line-break-no-break (line-break-rule-lb8a)))
            ((when (and (member-eq k2 '(:cm :zwj))
                        (not (member-eq k1 '(:bk :cr :lf :nl :sp :zw)))))
             (line-break-no-break (line-break-rule-lb9))))
         (line-break-decision-of-units units-before units-after ver)))
  :guard-hints (("Goal" :in-theory (enable line-break-decision-at)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define line-break-decisions-exec ((before code-point-listp)
                                   (after code-point-listp)
                                   (units-before code-point-listp)
                                   (units-after-all code-point-list-listp)
                                   (ver versionp))
  :guard (and (equal units-before (line-break-units-before before ver))
              (equal units-after-all
                     (line-break-units-after-all after ver)))
  :returns (decisions line-break-decision-listp)
  :short "The decisions of @(tsee line-break-decisions-from),
          given the units before the position
          and the units after each position."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee line-break-decisions-from),
     which turns all the text before a position
     and all the text after it into units, at each position,
     in a time that grows with the square of the length of the text.
     This function makes the units before a position
     from those before the position to its left
     (see @(tsee line-break-units-before-next)),
     and it is given the units after each position
     (see @(tsee line-break-units-after-all)):
     its guard says that the last two arguments are those units.
     The theorem
     @('line-break-decisions-exec-is-line-break-decisions-from')
     says that the two functions give the same decisions."))
  (b* (((when (or (endp before) (endp after))) nil))
    (cons (line-break-decision-with-units before
                                          after
                                          units-before
                                          (car units-after-all)
                                          ver)
          (line-break-decisions-exec
           (cons (car after) before)
           (cdr after)
           (line-break-units-before-next (car after) before units-before ver)
           (cdr units-after-all)
           ver)))
  :measure (len after)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable line-break-units-before-next-of-line-break-units-before)))
  :hooks nil ; done below

  ///

  (defruled line-break-decisions-exec-is-line-break-decisions-from
    (equal (line-break-decisions-exec before
                                      after
                                      units-before
                                      units-after-all
                                      ver)
           (line-break-decisions-from before after ver))
    :induct t
    :enable (line-break-decision-with-units
             line-break-decisions-from))

  (fty::deffixequiv line-break-decisions-exec
    :hints
    (("Goal"
      :in-theory
      (enable line-break-decisions-exec-is-line-break-decisions-from)))))

;;;;;;;;;;;;;;;;;;;;

(define line-break-decisions ((cps code-point-listp) (ver versionp))
  :returns (decisions line-break-decision-listp)
  :short "The decisions of the line breaking rules
          at the positions inside a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one decision for each position between two code points,
     from left to right:
     see @(tsee line-break-decision-at).
     Their rules are those that the comments of
     the file @('LineBreakTest.txt') give."))
  (if (endp cps)
      nil
    (mbe :logic (line-break-decisions-from (list (car cps)) (cdr cps) ver)
         :exec (line-break-decisions-exec
                (list (car cps))
                (cdr cps)
                (line-break-units-before (list (car cps)) ver)
                (line-break-units-after-all (cdr cps) ver)
                ver)))
  :guard-hints
  (("Goal"
    :in-theory
    (enable line-break-decisions-exec-is-line-break-decisions-from)))
  :hooks (:fix)

  ///

  (defret len-of-line-break-decisions
    (equal (len decisions)
           (if (consp cps)
               (+ -1 (len cps))
             0))
    :hints (("Goal" :in-theory (enable line-break-decisions len fix)))))

;;;;;;;;;;;;;;;;;;;;

; Included here, after the list type above, so that the theorems of that
; type do not mention functions that only this local book defines.
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(define line-break-positions ((decisions line-break-decision-listp)
                              (kinds symbol-listp)
                              (position natp))
  :returns (positions nat-listp)
  :short "The positions of the decisions of a list
          whose actions have some keywords."
  :long
  (xdoc::topstring
   (xdoc::p
    "The decisions are those of consecutive positions,
     and the first is at @('position'),
     which is the number of code points before it."))
  (b* (((when (endp decisions)) nil)
       (position (nfix position))
       (rest (line-break-positions (cdr decisions) kinds (+ 1 position))))
    (if (member-eq (line-break-action-kind
                    (line-break-decision->action (car decisions)))
                   kinds)
        (cons position rest)
      rest))
  :hooks ((:fix :omit (kinds))))

;;;;;;;;;;;;;;;;;;;;

(define line-break-opportunities ((cps code-point-listp) (ver versionp))
  :returns (positions nat-listp)
  :short "The positions where a line may end in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A position is the number of code points before it.
     The positions are in increasing order:
     those inside the text whose decision is a mandatory break
     or a break allowed,
     and the end of the text if it is not empty (rule LB3).
     There is no break opportunity at the start of the text (rule LB2).
     These are the positions where @(tsee line-break-opportunity-p)
     holds."))
  (if (endp cps)
      nil
    (append (line-break-positions (line-break-decisions cps ver)
                                  '(:mandatory :allowed)
                                  1)
            (list (len cps))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define mandatory-line-breaks ((cps code-point-listp) (ver versionp))
  :returns (positions nat-listp)
  :short "The positions where a line must end in a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The positions are given as in @(tsee line-break-opportunities):
     those inside the text whose decision is a mandatory break,
     and the end of the text if it is not empty (rule LB3).
     These are the positions where @(tsee mandatory-line-break-p) holds."))
  (if (endp cps)
      nil
    (append (line-break-positions (line-break-decisions cps ver)
                                  '(:mandatory)
                                  1)
            (list (len cps))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-break-mandatory-theorems
  :short "The mandatory breaks inside a text are after the hard line breaks."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #14, Section 6.1] calls the code points of the classes
     @('BK'), @('CR'), @('LF') and @('NL') hard line breaks:
     a line ends after them,
     except between @('CR') and @('LF'),
     which end a line together.
     The theorem here says that these are
     the only mandatory breaks inside a text.
     Rules LB4 and LB5 are among the rules that cannot be tailored
     [UAX #14, Section 6.1]."))

  (defrulel line-break-action-kind-of-line-break-decision-of-units
    (not (equal (line-break-action-kind
                 (line-break-decision->action
                  (line-break-decision-of-units units-before units-after ver)))
                :mandatory))
    :enable (line-break-decision-of-units
             line-break-no-break
             line-break-allowed))

  (defrule mandatory-line-break-p-inside
    (implies (and (consp before)
                  (consp after))
             (equal (mandatory-line-break-p before after ver)
                    (and (member-eq (line-break-first-kind before ver)
                                    '(:bk :cr :lf :nl))
                         (not (and (equal (line-break-first-kind before ver)
                                          :cr)
                                   (equal (line-break-first-kind after ver)
                                          :lf)))
                         t)))
    :enable (mandatory-line-break-p
             line-break-decision-at
             line-break-no-break
             line-break-allowed
             line-break-mandatory)))

;;;;;;;;;;;;;;;;;;;;

(defsection line-break-marks-theorems
  :short "What rules LB9 and LB10 say about the marks."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rule LB9 says that a line is not broken
     before a mark (see @(tsee line-break-mark-p))
     that follows a code point that is not
     @('BK'), @('CR'), @('LF'), @('NL'), @('SP') or @('ZW'),
     and that the rules after it treat the code point
     and the marks after it as the code point alone.
     The theorems here say so.
     A position just after such a code point is decided
     as if a combining mark, whose class is @('CM'),
     were between the code point and the position;
     this does not hold for a mark of the class @('ZWJ'),
     after which rule LB8a never breaks.
     A position just before such a code point is decided
     as if a mark were after the code point.")
   (xdoc::p
    "Rule LB10 treats a mark that does not follow such a code point
     as U+0041 LATIN CAPITAL LETTER A.
     The last theorem here says that the position before it
     is decided as if it were U+0041."))

  (defrule line-break-decision-at-before-joined-mark
    (implies (and (consp before)
                  (consp after)
                  (line-break-mark-p (car after) ver)
                  (not (line-break-non-base-p (car before) ver)))
             (equal (line-break-action-kind
                     (line-break-decision->action
                      (line-break-decision-at before after ver)))
                    :no-break))
    :enable (line-break-decision-at
             line-break-mark-p
             line-break-non-base-p
             line-break-first-kind
             line-break-skip-spaces
             line-break-skip-kinds
             line-break-no-break))

  (defrule line-break-decision-at-of-combining-mark-before
    (implies (and (consp after)
                  (equal (line-break-first-kind (list mark) ver) :cm)
                  (not (line-break-mark-p base ver))
                  (not (line-break-non-base-p base ver)))
             (equal (line-break-decision-at (list* mark base before)
                                            after
                                            ver)
                    (line-break-decision-at (cons base before) after ver)))
    :enable (line-break-decision-at
             line-break-units-before
             line-break-mark-p
             line-break-non-base-p
             line-break-first-kind
             line-break-skip-spaces
             line-break-skip-kinds
             line-break-skip-marks-when-not-mark))

  (defrule line-break-decision-at-of-mark-after
    (implies (and (consp before)
                  (line-break-mark-p mark ver)
                  (not (line-break-mark-p first ver))
                  (not (line-break-non-base-p first ver)))
             (equal (line-break-decision-at before
                                            (list* first mark after)
                                            ver)
                    (line-break-decision-at before (cons first after) ver)))
    :enable (line-break-decision-at
             line-break-units-after
             line-break-first-kind))

  (defrulel line-break-resolved-class-of-letter-a-at-version-fix
    (b* ((ver (version-fix ver)))
      (equal (line-break-resolved-class #x0041 ver)
             (line-break-al)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel line-break-resolved-class-of-letter-a
    (equal (line-break-resolved-class #x0041 ver)
           (line-break-al))
    :use line-break-resolved-class-of-letter-a-at-version-fix)

  (defrule line-break-decision-at-of-lone-mark
    (implies (and (consp before)
                  (line-break-non-base-p (car before) ver)
                  (line-break-mark-p mark ver))
             (equal (line-break-decision-at before (cons mark after) ver)
                    (line-break-decision-at before
                                            (cons #x0041 after)
                                            ver)))
    :enable (line-break-decision-at
             line-break-mark-p
             line-break-non-base-p
             line-break-first-kind)
    :expand ((line-break-units-after (cons mark after) ver)
             (line-break-units-after (cons #x0041 after) ver))))

;;;;;;;;;;;;;;;;;;;;

(defsection line-break-required-theorems
  :short "Some positions at which no implementation may break a line."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #14, Section 6.1] says that the rules up to LB12,
     with the classes
     @('BK'), @('CM'), @('CR'), @('GL'), @('LF'), @('NL'), @('SP'),
     @('WJ'), @('ZW') and @('ZWJ'),
     are required of all implementations,
     and [UAX #14, Section 4] says why:
     these code points were encoded for their effect on line breaking.
     The theorems here say what the rules give at a position inside a text
     after or before some of them:
     no break before @('SP') and @('ZW')
     unless rules LB4 and LB5 have decided,
     that is, after a hard line break;
     no break before @('WJ') unless rules LB4 to LB8 have decided,
     that is, after a hard line break or after @('ZW SP*');
     and no break after @('WJ'), @('GL') and @('ZWJ').
     The mandatory breaks are in @(see line-break-mandatory-theorems),
     and the marks in @(see line-break-marks-theorems)."))

  (defrule car-of-line-break-units-before-when-not-mark
    (implies (and (consp before)
                  (not (line-break-mark-p (car before) ver)))
             (equal (car (line-break-units-before before ver))
                    (code-point-fix (car before))))
    :expand ((line-break-units-before before ver)))

  (defrule car-of-line-break-units-after-when-not-mark
    (implies (and (consp after)
                  (not (line-break-mark-p (car after) ver)))
             (equal (car (line-break-units-after after ver))
                    (code-point-fix (car after))))
    :expand ((line-break-units-after after ver)))

  (defrule not-line-break-opportunity-p-before-space
    (implies (and (consp before)
                  (consp after)
                  (member-eq (line-break-first-kind after ver) '(:sp :zw))
                  (not (member-eq (line-break-first-kind before ver)
                                  '(:bk :cr :lf :nl))))
             (not (line-break-opportunity-p before after ver)))
    :enable (line-break-opportunity-p
             line-break-decision-at
             line-break-no-break))

  (defrule not-line-break-opportunity-p-before-word-joiner
    (implies (and (consp before)
                  (consp after)
                  (equal (line-break-first-kind after ver) :wj)
                  (not (member-eq (line-break-first-kind before ver)
                                  '(:bk :cr :lf :nl)))
                  (not (equal (line-break-first-kind
                               (line-break-skip-spaces before ver) ver)
                              :zw)))
             (not (line-break-opportunity-p before after ver)))
    :enable (line-break-opportunity-p
             line-break-decision-at
             line-break-decision-of-units
             lb11-p
             line-break-mark-p
             line-break-first-kind
             line-break-no-break))

  (defrule not-line-break-opportunity-p-after-word-joiner
    (implies (and (consp before)
                  (consp after)
                  (equal (line-break-first-kind before ver) :wj))
             (not (line-break-opportunity-p before after ver)))
    :enable (line-break-opportunity-p
             line-break-decision-at
             line-break-decision-of-units
             lb11-p
             line-break-mark-p
             line-break-first-kind
             line-break-skip-spaces
             line-break-skip-kinds
             line-break-no-break))

  (defrule not-line-break-opportunity-p-after-glue
    (implies (and (consp before)
                  (consp after)
                  (equal (line-break-first-kind before ver) :gl))
             (not (line-break-opportunity-p before after ver)))
    :enable (line-break-opportunity-p
             line-break-decision-at
             line-break-decision-of-units
             lb11-p
             lb12-p
             line-break-mark-p
             line-break-first-kind
             line-break-skip-spaces
             line-break-skip-kinds
             line-break-no-break))

  (defrule not-line-break-opportunity-p-after-zero-width-joiner
    (implies (and (consp before)
                  (consp after)
                  (equal (line-break-first-kind before ver) :zwj))
             (not (line-break-opportunity-p before after ver)))
    :enable (line-break-opportunity-p
             line-break-decision-at
             line-break-first-kind
             line-break-skip-spaces
             line-break-skip-kinds
             line-break-no-break)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection line-breaking-examples
  :short "Examples of break opportunities:
          the texts of [UAX #14, Section 6.2],
          and texts that are broken differently in different versions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The break opportunities of a text are given
     as in @(tsee line-break-opportunities),
     by the number of code points before them,
     and the last is the end of the text.")
   (xdoc::p
    "[UAX #14, rule LB25] recommends not to break numbers
     and gives seven of them as examples:
     @('$(12.35)'), @('2,1234'), @('(12)') and @('12.54')
     followed by U+00A2 CENT SIGN, @('.50'),
     U+20B9 INDIAN RUPEE SIGN followed by @('1,00,000.00'),
     and @('-1/12').
     None of them has a break opportunity before its end.
     Rule LB30 keeps @('person(s)') together.
     Rule LB30 also has a Japanese text in which a Latin capital letter G
     is followed by U+300C LEFT CORNER BRACKET,
     whose @('East_Asian_Width') is @('W'),
     and says that a break is preferred between them:
     the rules allow it, as they allow a break between most ideographs.
     Rule LB15c allows a break between a space and a full stop
     that starts a number, as in @('a .5').")
   (xdoc::p
    "The rules here keep @('a') and the quotation marks together
     in @('a \"b\" c'),
     written with U+201C LEFT DOUBLE QUOTATION MARK,
     whose general category is @('Pi'),
     and U+201D RIGHT DOUBLE QUOTATION MARK,
     whose general category is @('Pf') (rules LB15a and LB15b).
     A carriage return and a line feed make one mandatory break,
     after the line feed (rule LB5).
     Rule LB30a keeps the regional indicators in pairs:
     a text of five of them
     has break opportunities after the second and the fourth.
     A space followed by a combining mark
     is broken between the two by rule LB18
     (see @(see line-breaks-and-grapheme-clusters)).
     The hyphen in U+00A0 NO-BREAK SPACE, U+0301 COMBINING ACUTE ACCENT,
     U+002D HYPHEN-MINUS and @('A') is not broken from the letter:
     rule LB9 makes the space and the accent one unit
     of the class @('GL') of the space,
     after which rule LB20a keeps a hyphen with the letter that follows,
     as at the start of a word.")
   (xdoc::p
    "U+2013 EN DASH and U+00A0 NO-BREAK SPACE,
     whose class is @('GL'),
     can be broken in Unicode 16.0.0 and 17.0.0 and not in 18.0.0:
     in 16.0.0 the class of U+2013 is @('BA'),
     in 17.0.0 it is @('HH'),
     both of which rule LB12a lets break before @('GL'),
     and in 18.0.0 it is @('BA') again,
     which that rule no longer lets break.
     A space, U+002D HYPHEN-MINUS and the Hebrew letter alef
     can be broken after the hyphen-minus in Unicode 16.0.0 only:
     from 17.0.0 on, rule LB20a keeps a hyphen at the start of a word
     with a Hebrew letter as with a Latin one.")
   (xdoc::p
    "The examples are proved in every supported version."))

  (defrulel line-breaking-examples-at-version-fix
    (b* ((ver (version-fix ver))
         ;; $(12.35)
         (dollars (list #x0024 #x0028 #x0031 #x0032 #x002E #x0033 #x0035
                        #x0029))
         ;; 2,1234
         (comma (list #x0032 #x002C #x0031 #x0032 #x0033 #x0034))
         ;; (12) and U+00A2 CENT SIGN
         (cents (list #x0028 #x0031 #x0032 #x0029 #x00A2))
         ;; 12.54 and U+00A2 CENT SIGN
         (decimal-cents (list #x0031 #x0032 #x002E #x0035 #x0034 #x00A2))
         ;; .50
         (fraction (list #x002E #x0035 #x0030))
         ;; U+20B9 INDIAN RUPEE SIGN and 1,00,000.00
         (rupees (list #x20B9 #x0031 #x002C #x0030 #x0030 #x002C #x0030
                       #x0030 #x0030 #x002E #x0030 #x0030))
         ;; -1/12
         (ratio (list #x002D #x0031 #x002F #x0031 #x0032))
         ;; person(s)
         (persons (list #x0070 #x0065 #x0072 #x0073 #x006F #x006E #x0028
                        #x0073 #x0029))
         ;; nine ideographs, G, and katakana in corner brackets
         (japanese (list #x65E5 #x4E2D #x97D3 #x7D71 #x5408 #x6F22 #x5B57
                         #x62E1 #x5F35 #x0047 #x300C #x30E6 #x30CB #x30B3
                         #x30FC #x30C9 #x300D))
         ;; a .5
         (subtract (list #x0061 #x0020 #x002E #x0035))
         ;; a "b" c, with U+201C and U+201D
         (quotes (list #x0061 #x0020 #x201C #x0062 #x201D #x0020 #x0063))
         ;; a CR LF b SPACE c
         (lines (list #x0061 #x000D #x000A #x0062 #x0020 #x0063))
         ;; five regional indicators
         (flags (list #x1F1E6 #x1F1E8 #x1F1E6 #x1F1E8 #x1F1E6))
         ;; SPACE and U+0301 COMBINING ACUTE ACCENT
         (accent (list #x0020 #x0301))
         ;; U+00A0 NO-BREAK SPACE, U+0301, HYPHEN-MINUS and A
         (glued-hyphen (list #x00A0 #x0301 #x002D #x0041))
         ;; U+2013 EN DASH and U+00A0 NO-BREAK SPACE
         (dash (list #x2013 #x00A0))
         ;; SPACE, HYPHEN-MINUS and U+05D0 HEBREW LETTER ALEF
         (hebrew (list #x0020 #x002D #x05D0)))
      (and (equal (line-break-opportunities dollars ver) (list 8))
           (equal (line-break-opportunities comma ver) (list 6))
           (equal (line-break-opportunities cents ver) (list 5))
           (equal (line-break-opportunities decimal-cents ver) (list 6))
           (equal (line-break-opportunities fraction ver) (list 3))
           (equal (line-break-opportunities rupees ver) (list 12))
           (equal (line-break-opportunities ratio ver) (list 5))
           (equal (line-break-opportunities persons ver) (list 9))
           (equal (line-break-opportunities japanese ver)
                  (list 1 2 3 4 5 6 7 8 9 10 12 13 15 17))
           (equal (line-break-opportunities subtract ver) (list 2 4))
           (equal (line-break-opportunities quotes ver) (list 2 6 7))
           (equal (line-break-opportunities lines ver) (list 3 5 6))
           (equal (mandatory-line-breaks lines ver) (list 3 6))
           (equal (line-break-opportunities flags ver) (list 2 4 5))
           (equal (line-break-opportunities accent ver) (list 1 2))
           (equal (line-break-opportunities glued-hyphen ver) (list 4))
           (equal (line-break-opportunities dash ver)
                  (if (version<= (version-v18.0.0) ver)
                      (list 2)
                    (list 1 2)))
           (equal (line-break-opportunities hebrew ver)
                  (if (version<= (version-v17.0.0) ver)
                      (list 1 3)
                    (list 1 2 3)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule line-breaking-examples
    (b* (;; $(12.35)
         (dollars (list #x0024 #x0028 #x0031 #x0032 #x002E #x0033 #x0035
                        #x0029))
         ;; 2,1234
         (comma (list #x0032 #x002C #x0031 #x0032 #x0033 #x0034))
         ;; (12) and U+00A2 CENT SIGN
         (cents (list #x0028 #x0031 #x0032 #x0029 #x00A2))
         ;; 12.54 and U+00A2 CENT SIGN
         (decimal-cents (list #x0031 #x0032 #x002E #x0035 #x0034 #x00A2))
         ;; .50
         (fraction (list #x002E #x0035 #x0030))
         ;; U+20B9 INDIAN RUPEE SIGN and 1,00,000.00
         (rupees (list #x20B9 #x0031 #x002C #x0030 #x0030 #x002C #x0030
                       #x0030 #x0030 #x002E #x0030 #x0030))
         ;; -1/12
         (ratio (list #x002D #x0031 #x002F #x0031 #x0032))
         ;; person(s)
         (persons (list #x0070 #x0065 #x0072 #x0073 #x006F #x006E #x0028
                        #x0073 #x0029))
         ;; nine ideographs, G, and katakana in corner brackets
         (japanese (list #x65E5 #x4E2D #x97D3 #x7D71 #x5408 #x6F22 #x5B57
                         #x62E1 #x5F35 #x0047 #x300C #x30E6 #x30CB #x30B3
                         #x30FC #x30C9 #x300D))
         ;; a .5
         (subtract (list #x0061 #x0020 #x002E #x0035))
         ;; a "b" c, with U+201C and U+201D
         (quotes (list #x0061 #x0020 #x201C #x0062 #x201D #x0020 #x0063))
         ;; a CR LF b SPACE c
         (lines (list #x0061 #x000D #x000A #x0062 #x0020 #x0063))
         ;; five regional indicators
         (flags (list #x1F1E6 #x1F1E8 #x1F1E6 #x1F1E8 #x1F1E6))
         ;; SPACE and U+0301 COMBINING ACUTE ACCENT
         (accent (list #x0020 #x0301))
         ;; U+00A0 NO-BREAK SPACE, U+0301, HYPHEN-MINUS and A
         (glued-hyphen (list #x00A0 #x0301 #x002D #x0041))
         ;; U+2013 EN DASH and U+00A0 NO-BREAK SPACE
         (dash (list #x2013 #x00A0))
         ;; SPACE, HYPHEN-MINUS and U+05D0 HEBREW LETTER ALEF
         (hebrew (list #x0020 #x002D #x05D0)))
      (and (equal (line-break-opportunities dollars ver) (list 8))
           (equal (line-break-opportunities comma ver) (list 6))
           (equal (line-break-opportunities cents ver) (list 5))
           (equal (line-break-opportunities decimal-cents ver) (list 6))
           (equal (line-break-opportunities fraction ver) (list 3))
           (equal (line-break-opportunities rupees ver) (list 12))
           (equal (line-break-opportunities ratio ver) (list 5))
           (equal (line-break-opportunities persons ver) (list 9))
           (equal (line-break-opportunities japanese ver)
                  (list 1 2 3 4 5 6 7 8 9 10 12 13 15 17))
           (equal (line-break-opportunities subtract ver) (list 2 4))
           (equal (line-break-opportunities quotes ver) (list 2 6 7))
           (equal (line-break-opportunities lines ver) (list 3 5 6))
           (equal (mandatory-line-breaks lines ver) (list 3 6))
           (equal (line-break-opportunities flags ver) (list 2 4 5))
           (equal (line-break-opportunities accent ver) (list 1 2))
           (equal (line-break-opportunities glued-hyphen ver) (list 4))
           (equal (line-break-opportunities dash ver)
                  (if (version<= (version-v18.0.0) ver)
                      (list 2)
                    (list 1 2)))
           (equal (line-break-opportunities hebrew ver)
                  (if (version<= (version-v17.0.0) ver)
                      (list 1 3)
                    (list 1 2 3)))))
    :rule-classes nil
    :use line-breaking-examples-at-version-fix))
