; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "general-category")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ unlikely-mark-sequences
  :parents (unicode)
  :short "Whether a string has an unlikely sequence of combining marks."
  :long
  (xdoc::topstring
   (xdoc::p
    "Many combining marks on one character,
     or the same mark more than once,
     can be hard or impossible to see,
     and no orthography needs them.
     Unicode Security Mechanisms [UTS #39, Section 5.4]
     lists, among the optional enhancements of the detection of spoofs,
     a check for unlikely sequences of combining marks, in three parts:
     forbid sequences of the same nonspacing mark;
     forbid sequences of more than four nonspacing marks;
     and forbid a base character followed by a nonspacing mark
     that looks like the base character alone.
     A nonspacing mark is a character whose @('General_Category')
     is @('Nonspacing_Mark') (@('Mn')) or @('Enclosing_Mark') (@('Me'))
     [Unicode, Section 3.6, D53]:
     see @(tsee nonspacing-mark-p).")
   (xdoc::p
    "The first part can be read in two ways.
     The same specification has this condition
     for the quoted-string part of an email address
     [UTS #39, Section 3.3]:
     no more than four nonspacing marks in a row,
     and no sequence of two of the same nonspacing marks.
     By this, the sequence of the first part
     is a mark that is directly followed by the same mark:
     see @(tsee doubled-nonspacing-mark-p).
     The sentence of Section 5.4 can also mean
     a sequence of nonspacing marks, one directly after the other,
     in which some mark is there more than once:
     see @(tsee repeated-nonspacing-mark-p).
     The second reading forbids whatever the first one forbids,
     by the theorem
     @('repeated-nonspacing-mark-p-when-doubled-nonspacing-mark-p').
     The second part is @(tsee long-nonspacing-mark-run-p).
     The third part has no definition and no data in the specification,
     and is not modeled.")
   (xdoc::p
    "The specification does not say
     in which normalization form the string is checked,
     and the three checks depend on it.
     U+00E9 LATIN SMALL LETTER E WITH ACUTE
     followed by U+0301 COMBINING ACUTE ACCENT
     is in Normalization Form C and has one nonspacing mark;
     its Normalization Form D is the letter @('e')
     followed by the same mark twice.
     The functions of this book check a list of code points as it is given.
     To have one answer for all the strings that are canonical equivalents,
     which have the same Normalization Form D [Unicode, D70],
     apply them to that form: see @(tsee nfd).")
   (xdoc::p
    "A string in which a check finds nothing has no part
     in which the check finds something:
     see the three theorems about @(tsee append),
     such as @('doubled-nonspacing-mark-p-of-append')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define nonspacing-mark-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is a nonspacing mark,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if its @('General_Category')
     is @('Nonspacing_Mark') or @('Enclosing_Mark')
     [Unicode, Section 3.6, D53].
     The third kind of combining mark, @('Spacing_Mark'),
     is not a nonspacing mark [Unicode, Section 3.6, D55]."))
  (b* ((gc (code-point-general-category cp ver)))
    (general-category-case gc
                           :nonspacing-mark t
                           :enclosing-mark t
                           :otherwise nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define leading-nonspacing-marks ((cps code-point-listp) (ver versionp))
  :returns (marks code-point-listp)
  :short "The nonspacing marks at the start of a list of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points before the first one
     that is not a nonspacing mark.
     This function is this library's own."))
  (cond ((endp cps) nil)
        ((nonspacing-mark-p (car cps) ver)
         (cons (code-point-fix (car cps))
               (leading-nonspacing-marks (cdr cps) ver)))
        (t nil))
  :hooks (:fix)

  ///

  (defrule leading-nonspacing-marks-when-not-consp
    (implies (not (consp cps))
             (equal (leading-nonspacing-marks cps ver)
                    nil)))

  (defrule leading-nonspacing-marks-of-cons
    (equal (leading-nonspacing-marks (cons cp cps) ver)
           (if (nonspacing-mark-p cp ver)
               (cons (code-point-fix cp)
                     (leading-nonspacing-marks cps ver))
             nil)))

  (defruled member-equal-of-leading-nonspacing-marks-of-append
    (implies (member-equal cp (leading-nonspacing-marks cps1 ver))
             (member-equal cp (leading-nonspacing-marks (append cps1 cps2)
                                                        ver)))
    :induct (len cps1)
    :enable (len append))

  (defruled len-of-leading-nonspacing-marks-of-append
    (<= (len (leading-nonspacing-marks cps1 ver))
        (len (leading-nonspacing-marks (append cps1 cps2) ver)))
    :rule-classes :linear
    :induct (len cps1)
    :enable (len append)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define doubled-nonspacing-mark-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if, in a list of code points,
          some nonspacing mark is directly followed by the same mark,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first of the checks
     for unlikely sequences of combining marks [UTS #39, Section 5.4],
     as the condition on email addresses words it
     [UTS #39, Section 3.3]:
     see @(see unlikely-mark-sequences)."))
  (b* (((when (endp cps)) nil)
       ((when (endp (cdr cps))) nil)
       (cp (code-point-fix (car cps)))
       (next (code-point-fix (cadr cps))))
    (or (and (equal cp next)
             (nonspacing-mark-p cp ver))
        (doubled-nonspacing-mark-p (cdr cps) ver)))
  :hooks (:fix)

  ///

  (defrule doubled-nonspacing-mark-p-of-append
    (implies (or (doubled-nonspacing-mark-p cps1 ver)
                 (doubled-nonspacing-mark-p cps2 ver))
             (doubled-nonspacing-mark-p (append cps1 cps2) ver))
    :induct (len cps1)
    :enable (len append)))

;;;;;;;;;;;;;;;;;;;;

(defruledl code-point-equiv-when-equal-of-code-point-fix
  (implies (equal (code-point-fix x) (code-point-fix y))
           (code-point-equiv x y))
  :rule-classes :forward-chaining
  :enable code-point-equiv)

(define repeated-nonspacing-mark-exec ((cps code-point-listp)
                                       (seen code-point-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if, in a list of code points,
          some nonspacing mark is there again
          among the nonspacing marks that directly follow it,
          given the nonspacing marks just before the list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is how @(tsee repeated-nonspacing-mark-p) is executed:
     it passes over the list once,
     with the nonspacing marks of the sequence that it is in,
     and stops at the first mark that is one of them.
     The nonspacing marks at the start of the list
     are also looked for among the given ones,
     which stand for the ones just before the list.
     This function is this library's own.")
   (xdoc::p
    "The marks that it keeps are all different,
     so they are no more than the nonspacing marks of the version,
     however long the sequence is."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((unless (nonspacing-mark-p cp ver))
        (repeated-nonspacing-mark-exec (cdr cps) nil ver))
       ((when (member-equal cp (code-point-list-fix seen))) t))
    (repeated-nonspacing-mark-exec (cdr cps)
                                   (cons cp (code-point-list-fix seen))
                                   ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define repeated-nonspacing-mark-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if, in a list of code points,
          some nonspacing mark is there again
          among the nonspacing marks that directly follow it,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if some sequence of nonspacing marks,
     one directly after the other,
     has the same mark more than once.
     This is the other reading of the first of the checks
     for unlikely sequences of combining marks [UTS #39, Section 5.4]:
     see @(see unlikely-mark-sequences).
     U+0301 COMBINING ACUTE ACCENT, U+0300 COMBINING GRAVE ACCENT
     and U+0301 again, in a row,
     are an example that this check finds
     and that @(tsee doubled-nonspacing-mark-p) does not find.")
   (xdoc::p
    "It is executed as @(tsee repeated-nonspacing-mark-exec),
     in one pass over the list."))
  (mbe :logic
       (b* (((when (endp cps)) nil)
            (cp (code-point-fix (car cps))))
         (or (and (nonspacing-mark-p cp ver)
                  (member-equal cp (leading-nonspacing-marks (cdr cps) ver))
                  t)
             (repeated-nonspacing-mark-p (cdr cps) ver)))
       :exec (repeated-nonspacing-mark-exec cps nil ver))
  :verify-guards nil ; done below
  :hooks (:fix)

  ///

  (defruled repeated-nonspacing-mark-exec-in-terms-of-repeated-nonspacing-mark-p
    (equal (repeated-nonspacing-mark-exec cps seen ver)
           (or (intersectp-equal (code-point-list-fix seen)
                                 (leading-nonspacing-marks cps ver))
               (repeated-nonspacing-mark-p cps ver)))
    :induct (repeated-nonspacing-mark-exec cps seen ver)
    :enable repeated-nonspacing-mark-exec)

  (verify-guards repeated-nonspacing-mark-p
    :hints
    (("Goal"
      :in-theory
      (enable
       repeated-nonspacing-mark-exec-in-terms-of-repeated-nonspacing-mark-p)
      :expand (repeated-nonspacing-mark-p cps ver))))

  (defrule repeated-nonspacing-mark-p-when-doubled-nonspacing-mark-p
    (implies (doubled-nonspacing-mark-p cps ver)
             (repeated-nonspacing-mark-p cps ver))
    :induct (len cps)
    :enable (len
             doubled-nonspacing-mark-p
             code-point-equiv-when-equal-of-code-point-fix)
    :expand (leading-nonspacing-marks (cdr cps) ver))

  (defrule repeated-nonspacing-mark-p-of-append
    (implies (or (repeated-nonspacing-mark-p cps1 ver)
                 (repeated-nonspacing-mark-p cps2 ver))
             (repeated-nonspacing-mark-p (append cps1 cps2) ver))
    :induct (len cps1)
    :enable (len
             append
             member-equal-of-leading-nonspacing-marks-of-append)))

;;;;;;;;;;;;;;;;;;;;

(define long-nonspacing-mark-run-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points
          has more than four nonspacing marks in a row,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the second of the checks
     for unlikely sequences of combining marks [UTS #39, Section 5.4]:
     see @(see unlikely-mark-sequences).
     The marks need not differ from each other.
     A spacing mark, like any other character, ends a run:
     four nonspacing marks, a spacing mark and a nonspacing mark
     are not more than four nonspacing marks in a row."))
  (b* (((when (endp cps)) nil))
    (or (< 4 (len (leading-nonspacing-marks cps ver)))
        (long-nonspacing-mark-run-p (cdr cps) ver)))
  :hooks (:fix)

  ///

  (defrule long-nonspacing-mark-run-p-of-append
    (implies (or (long-nonspacing-mark-run-p cps1 ver)
                 (long-nonspacing-mark-run-p cps2 ver))
             (long-nonspacing-mark-run-p (append cps1 cps2) ver))
    :induct (len cps1)
    :enable (len
             append
             len-of-leading-nonspacing-marks-of-append)))
