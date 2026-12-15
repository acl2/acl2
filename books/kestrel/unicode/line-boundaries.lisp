; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-points")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ line-boundaries
  :parents (unicode)
  :short "The newline sequences and the logical lines
          of regular expressions [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Regular expressions can test for the start and the end of a line,
     and tools count lines to say where something is in a text.
     [UTS #18, RL1.6] asks that a test for line boundaries recognize,
     besides U+000A LINE FEED, U+000D CARRIAGE RETURN
     and the two in a row, which is written CRLF,
     also U+0085 NEXT LINE, U+2028 LINE SEPARATOR
     and U+2029 PARAGRAPH SEPARATOR.
     [UTS #18, Section 1.6] then defines a newline sequence
     as one of those, or U+000B LINE TABULATION, or U+000C FORM FEED:
     seven code points
     (see @(tsee newline-character-p)),
     and the sequence of two code points CRLF.
     It says that the logical line number goes up by one
     for each newline sequence,
     and that there is no empty line inside a CRLF.")
   (xdoc::p
    "Here the newline sequence at the start of a text
     is found with @(tsee newline-sequence-length),
     the newline sequences of a text
     are counted with @(tsee newline-sequence-count),
     and @(tsee logical-lines) gives the lines between them.
     These functions do not depend on the version of Unicode.")
   (xdoc::p
    "[UTS #18, Section 1.6] also describes the patterns
     for the start and the end of a line.
     Where they match depends on options of the regular expression,
     and for the end of a line it gives three interpretations.
     They are not defined here."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define newline-character-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is a newline sequence by itself
          [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "There are seven such code points:
     U+000A LINE FEED, U+000B LINE TABULATION, U+000C FORM FEED,
     U+000D CARRIAGE RETURN, U+0085 NEXT LINE,
     U+2028 LINE SEPARATOR and U+2029 PARAGRAPH SEPARATOR."))
  (b* ((cp (code-point-fix cp)))
    (or (and (<= #x000A cp)
             (<= cp #x000D))
        (equal cp #x0085)
        (equal cp #x2028)
        (equal cp #x2029)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define newline-sequence-length ((cps code-point-listp))
  :returns (length natp :rule-classes (:rewrite :type-prescription))
  :short "The length of the newline sequence at the start
          of a list of code points [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is 2 if the list starts with U+000D CARRIAGE RETURN
     followed by U+000A LINE FEED,
     which are one newline sequence;
     1 if it starts with another newline sequence,
     which is one code point (see @(tsee newline-character-p));
     and 0 if it does not start with a newline sequence."))
  (cond ((endp cps) 0)
        ((and (equal (code-point-fix (car cps)) #x000D)
              (consp (cdr cps))
              (equal (code-point-fix (cadr cps)) #x000A))
         2)
        ((newline-character-p (car cps)) 1)
        (t 0))
  :hooks nil

  ///

  (fty::deffixequiv newline-sequence-length
    :hints (("Goal" :in-theory (enable code-point-list-fix))))

  (defrule newline-sequence-length-upper-bound
    (<= (newline-sequence-length cps) 2)
    :rule-classes :linear)

  (defrule newline-sequence-length-under-len
    (<= (newline-sequence-length cps) (len cps))
    :rule-classes ((:linear :trigger-terms ((newline-sequence-length cps))))
    :enable len))

;;;;;;;;;;;;;;;;;;;;

(define newline-sequence-count ((cps code-point-listp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "The number of newline sequences in a list of code points
          [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, Section 1.6] says that the logical line number
     is increased by one for each newline sequence.
     So this is the number of the line at the end of the text,
     if the first line has the number zero."))
  (b* (((when (endp cps)) 0)
       (length (newline-sequence-length cps))
       ((when (equal length 2))
        (+ 1 (newline-sequence-count (cddr cps))))
       ((when (equal length 1))
        (+ 1 (newline-sequence-count (cdr cps)))))
    (newline-sequence-count (cdr cps)))
  :measure (len cps)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil

  ///

  (fty::deffixequiv newline-sequence-count
    :hints (("Goal"
             :induct (newline-sequence-count cps)
             :expand ((newline-sequence-count (code-point-list-fix cps)))
             :in-theory (enable newline-sequence-count))))

  (defrule newline-sequence-count-under-len
    (<= (newline-sequence-count cps) (len cps))
    :rule-classes ((:linear :trigger-terms ((newline-sequence-count cps))))
    :induct t
    :enable len))

;;;;;;;;;;;;;;;;;;;;

(define logical-lines ((cps code-point-listp))
  :returns (lines code-point-list-listp)
  :short "The lines of a list of code points [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list is cut at each newline sequence
     (see @(tsee newline-sequence-length)),
     and the newline sequences are left out.
     A text with no newline sequence is one line,
     and so is the empty text;
     a text that ends with a newline sequence
     has an empty line at its end.
     So there is one more line than there are newline sequences:
     see the theorem @('len-of-logical-lines').
     No line has a code point that is a newline sequence by itself:
     see the theorem
     @('not-newline-character-p-when-member-equal-of-logical-lines').")
   (xdoc::p
    "U+000D followed by U+000A is one newline sequence,
     so the text of those two has two lines, both empty.
     The text of U+000A followed by U+000D
     has two newline sequences and three lines,
     one of them between the two code points.
     See @(see logical-lines-examples)."))
  (b* (((when (endp cps)) (list nil))
       (length (newline-sequence-length cps))
       ((when (equal length 2))
        (cons nil (logical-lines (cddr cps))))
       ((when (equal length 1))
        (cons nil (logical-lines (cdr cps))))
       (lines (logical-lines (cdr cps))))
    (cons (cons (code-point-fix (car cps))
                (code-point-list-fix (car lines)))
          (code-point-list-list-fix (cdr lines))))
  :measure (len cps)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil
  :verify-guards :after-returns

  ///

  (fty::deffixequiv logical-lines
    :hints (("Goal"
             :induct (logical-lines cps)
             :expand ((logical-lines (code-point-list-fix cps)))
             :in-theory (enable logical-lines))))

  (defrule consp-of-logical-lines
    (consp (logical-lines cps))
    :rule-classes :type-prescription
    :induct t)

  (defrule len-of-logical-lines
    (equal (len (logical-lines cps))
           (+ 1 (newline-sequence-count cps)))
    :induct t
    :enable (newline-sequence-count
             len))

  (defrule logical-lines-when-no-newline-sequence
    (implies (equal (newline-sequence-count cps) 0)
             (equal (logical-lines cps)
                    (list (code-point-list-fix cps))))
    :induct t
    :enable (newline-sequence-count
             code-point-list-fix))

  (defrulel not-newline-character-p-when-member-equal-of-first-line
    (implies (member-equal cp (car (logical-lines cps)))
             (not (newline-character-p cp)))
    :induct t
    :enable (member-equal
             newline-sequence-length))

  (defrulel not-newline-character-p-when-member-equal-of-later-line
    (implies (and (member-equal line (cdr (logical-lines cps)))
                  (member-equal cp line))
             (not (newline-character-p cp)))
    :induct t
    :enable (member-equal
             newline-sequence-length))

  (defrule not-newline-character-p-when-member-equal-of-logical-lines
    (implies (and (member-equal line (logical-lines cps))
                  (member-equal cp line))
             (not (newline-character-p cp)))
    :expand (member-equal line (logical-lines cps))
    :disable logical-lines))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection logical-lines-examples
  :short "Examples of newline sequences and of logical lines."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "The text of the letters @('ab') is one line,
      and the empty text is one empty line.")
    (xdoc::li
     "@('a'), U+000D, U+000A, @('b') is two lines, @('a') and @('b'):
      the two code points in the middle are one newline sequence.")
    (xdoc::li
     "@('a'), U+000A, U+000D, @('b') is three lines,
      @('a'), an empty line and @('b').")
    (xdoc::li
     "@('a'), U+2028, @('b'), U+0085 is three lines,
      @('a'), @('b') and an empty line.")
    (xdoc::li
     "U+000C FORM FEED and U+000B LINE TABULATION are newline sequences.
      U+001C INFORMATION SEPARATOR FOUR is not:
      the text of @('a'), U+001C, @('b') is one line.")))

  (defrule logical-lines-examples
    (and (equal (logical-lines '(#x0061 #x0062))
                '((#x0061 #x0062)))
         (equal (logical-lines nil)
                '(nil))
         (equal (logical-lines '(#x0061 #x000D #x000A #x0062))
                '((#x0061) (#x0062)))
         (equal (newline-sequence-length '(#x000D #x000A #x0062))
                2)
         (equal (logical-lines '(#x000D #x000A))
                '(nil nil))
         (equal (logical-lines '(#x0061 #x000A #x000D #x0062))
                '((#x0061) nil (#x0062)))
         (equal (logical-lines '(#x000A #x000D))
                '(nil nil nil))
         (equal (logical-lines '(#x0061 #x2028 #x0062 #x0085))
                '((#x0061) (#x0062) nil))
         (equal (newline-sequence-count '(#x0061 #x2028 #x0062 #x0085))
                2)
         (newline-character-p #x000B)
         (newline-character-p #x000C)
         (not (newline-character-p #x001C))
         (equal (logical-lines '(#x0061 #x001C #x0062))
                '((#x0061 #x001C #x0062))))
    :rule-classes nil))
