; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-ordering")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ source-code-plain-text
  :parents (source-code-ordering)
  :short "The conversion of source code to plain text,
          of Unicode Source Code Handling."
  :long
  (xdoc::topstring
   (xdoc::p
    "A line of source code that an editor displays
     in the basic ordering (see @(see source-code-ordering))
     can be displayed in another order
     where it is shown as plain text,
     by the Unicode Bidirectional Algorithm alone.
     [UTS #55, Section 5.2] has an algorithm that puts
     formatting characters into the source code,
     at places where they do not change the meaning of the program,
     so that the two displays show the code in the same order:
     a conversion to plain text
     in the sense of [UAX #9, Section 6.5].
     This book has that algorithm
     (see @(tsee plain-text-conversion-of-lines)).")
   (xdoc::p
    "The algorithm goes through the atoms of each line, and it")
   (xdoc::ul
    (xdoc::li
     "takes U+200E LEFT-TO-RIGHT MARK (@('LRM'))
      and U+200F RIGHT-TO-LEFT MARK (@('RLM'))
      out of the whitespace atoms;")
    (xdoc::li
     "puts an @('LRM') after an atom whose last character
      with a strong direction, or that ends an embedding or an isolate,
      is not written from left to right,
      at the first place after the atom where it can be put;")
    (xdoc::li
     "puts U+2068 FIRST STRONG ISOLATE (@('FSI')) at the start
      of a comment content atom whose first character
      with a strong direction, or that starts an embedding or an isolate,
      is not written from left to right;")
    (xdoc::li
     "puts, at the end of a comment content atom
      that does not end its paragraph,
      the U+2069 POP DIRECTIONAL ISOLATE (@('PDI'))
      and the U+202C POP DIRECTIONAL FORMATTING (@('PDF'))
      that end the isolates, the embeddings and the overrides
      that the atom leaves open;")
    (xdoc::li
     "reports an error for a line that it cannot convert."))
   (xdoc::p
    "Two things that the algorithm needs depend on
     the computer language, and are given here with the atoms
     (see @(tsee conversion-atom) and @(tsee conversion-line)):
     whether an @('LRM') can be put before an atom
     without a change of the meaning of the program,
     and the character that ends each line.
     The result is again a list of lines of atoms.
     An @('LRM') that the algorithm puts before a whitespace atom
     becomes the first character of that atom,
     and one that it puts before another atom
     becomes a whitespace atom of its own,
     as [UTS #55, Section 4.1.1] says of the format controls
     that are next to white space or not.
     The characters that the algorithm puts
     at the start and at the end of a comment content atom
     become part of the atom.")
   (xdoc::p
    "The listing of the algorithm in [UTS #55, Section 5.2], revision 5,
     has thirteen @('if') and twelve @('end if'):
     the @('if') that tests whether an @('LRM') can be put before the atom
     is not closed.
     Here that test, with its two branches,
     is inside the test of the variable @('Needs_LRM'),
     which is the only reading in which the second branch
     uses the character that it looks for.")
   (xdoc::p
    "[UTS #55, Section 5.2] says three things of the algorithm:
     that it is idempotent;
     that the converted text has the same appearance as the text
     when both are displayed as [UTS #55, Section 4.1] says;
     and that a text converted without an error
     is displayed in that order as plain text,
     each line as a paragraph from left to right,
     but for the lines of [UTS #55, Section 5.2.1].
     The first is proved, in the book
     @('source-code-plain-text-theorem'),
     for the lines whose atoms meet three conditions
     (see @(see plain-text-conversion-idempotence)).
     The two others are not proved.
     The tests of the library have examples of each of the three,
     and the book @('tools/plain-text-conversion-check')
     has checks, run by hand, that evaluate the three
     on small lines
     (see the file @('README.md') for their results).
     The third does not hold for four kinds of lines,
     which are converted without an error
     and are displayed in another order as plain text:
     the three of the list below,
     and the lines with brackets of the last paragraph.")
   (xdoc::ul
    (xdoc::li
     "A line with a character of the bidirectional class @('AN')
      (Arabic Number), such as U+0661 ARABIC-INDIC DIGIT ONE.
      The test after which the algorithm asks for an @('LRM')
      looks for the last character of an atom of the classes
      @('L'), @('R'), @('AL'), @('PDF') and @('PDI')
      (see @(tsee atom-ends-right-to-left-p)).
      For an identifier made of the letter @('a') and U+0661,
      that is the letter, and no @('LRM') is put after the identifier;
      as plain text the digit, with what follows it
      up to the next letter written from right to left,
      is displayed from right to left.")
    (xdoc::li
     "A line with U+202E RIGHT-TO-LEFT OVERRIDE
      at the start of an atom before which no mark can be put.
      The two tests of the start of an atom
      (see @(tsee atom-starts-right-to-left-p))
      look for the first character of classes among which
      are those of the embeddings and not those of the overrides,
      @('LRO') and @('RLO').")
    (xdoc::li
     "A line in which an atom before which no mark can be put
      starts with a nonspacing mark (class @('NSM'))
      or with a European terminator (class @('ET')),
      such as the percent sign, after text from right to left.
      The test of the start of such an atom does not look
      at those two classes.
      Rule W1 gives the mark the class of the character before it,
      and rule W5 makes the terminator a part of a number before it:
      the character is displayed with the atom before its own."))
   (xdoc::p
    "The functions of @(see corrected-plain-text-conversion)
     are the algorithm with a change for each of the four kinds.
     With them the third statement holds on all the lines of the checks,
     and it is proved for a part of the lines
     (see @(see corrected-plain-text-conversion-display)).
     The second statement holds on the lines of the checks
     when the display of [UTS #55, Section 4.1] is taken
     as that of its equivalent isolate insertion,
     but for some of the lines in which an atom has a @('PDI')
     that matches no isolate initiator of the atom
     (see @(see basic-ordering-with-isolates-differences)),
     and for some of those in which a comment content atom
     ends with white space.")
   (xdoc::p
    "The lines of [UTS #55, Section 5.2.1] are those in which
     rule N0 of the Unicode Bidirectional Algorithm pairs a bracket
     of a delimiter with a bracket of the text before it.
     The section gives a check for them:
     see @(see plain-text-bracket-check).
     The lines of the check above have no bracket.
     Another check of the same book, on some 600,000 lines
     of two atoms with brackets,
     finds lines that are converted without an error,
     that are displayed in another order as plain text,
     and that the check of that section passes:
     a bracket pair has its two brackets in two atoms,
     and rule N0 sets the two to @('L').
     The conversion with the changes has another check
     of the bracket pairs (see @(tsee plain-text-bracket-error-p))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod conversion-atom
  :short "Fixtype of atoms of source code for the conversion to plain text:
          an atom, and whether a mark can be put before it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second component says whether U+200E LEFT-TO-RIGHT MARK
     can be put before the atom
     without a change of the meaning of the program
     [UTS #55, Section 5.2].
     This depends on the computer language:
     it is so between two tokens of a language
     that allows the implicit directional marks there
     [UTS #55, Section 3.2],
     and it is not so inside a string literal."))
  ((atom source-atom)
   (mark-allowed bool))
  :pred conversion-atom-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist conversion-atom-list
  :short "Fixtype of lists of atoms for the conversion to plain text."
  :elt-type conversion-atom
  :true-listp t
  :elementp-of-nil nil
  :pred conversion-atom-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod conversion-line
  :short "Fixtype of lines of source code for the conversion to plain text:
          the atoms of a line, and the character that ends the line."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second component is the code point that follows
     the last atom of the line,
     or @('nil') for a line that ends with the text.
     When two characters end the line,
     U+000D (carriage return) and U+000A (line feed),
     it is the first of them.
     The algorithm asks whether its bidirectional class is @('B')
     (Paragraph Separator),
     which is so for four of the seven characters
     that end a line alone:
     see @('bidi-separators-and-newline-characters')."))
  ((atoms conversion-atom-list)
   (terminator code-point-option))
  :pred conversion-line-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist conversion-line-list
  :short "Fixtype of lists of lines for the conversion to plain text."
  :elt-type conversion-line
  :true-listp t
  :elementp-of-nil nil
  :pred conversion-line-listp)

;;;;;;;;;;;;;;;;;;;;

(define conversion-atom-list-code-points ((atoms conversion-atom-listp))
  :returns (cps code-point-listp)
  :short "The code points of a list of atoms for the conversion:
          the text of the line that the atoms make."
  (if (endp atoms)
      nil
    (append (source-atom->code-points (conversion-atom->atom (car atoms)))
            (conversion-atom-list-code-points (cdr atoms))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-line-list-code-points ((lines conversion-line-listp))
  :returns (cps code-point-listp)
  :short "The code points of a list of lines for the conversion:
          the text that the lines make."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each line gives the code points of its atoms
     and then the code point that ends it, if it has one.
     This function is this library's own."))
  (b* (((when (endp lines)) nil)
       ((conversion-line line) (car lines)))
    (append (conversion-atom-list-code-points line.atoms)
            (and line.terminator
                 (list (code-point-fix line.terminator)))
            (conversion-line-list-code-points (cdr lines))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-atom-list-atoms ((atoms conversion-atom-listp))
  :returns (source-atoms source-atom-listp)
  :short "The atoms of a list of atoms for the conversion."
  (if (endp atoms)
      nil
    (cons (conversion-atom->atom (car atoms))
          (conversion-atom-list-atoms (cdr atoms))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What the algorithm looks for in an atom.

(define remove-implicit-marks ((cps code-point-listp))
  :returns (new-cps code-point-listp)
  :short "A list of code points without its
          U+200E LEFT-TO-RIGHT MARK and U+200F RIGHT-TO-LEFT MARK."
  (cond ((endp cps) nil)
        ((member (code-point-fix (car cps)) '(#x200E #x200F))
         (remove-implicit-marks (cdr cps)))
        (t (cons (code-point-fix (car cps))
                 (remove-implicit-marks (cdr cps)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atom-starts-right-to-left-p ((cps code-point-listp)
                                     (numbers booleanp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the first character of a list of code points
          that has one of some bidirectional classes
          has another class than @('L'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The classes are @('L'), @('R'), @('AL'),
     @('LRE'), @('RLE'), @('LRI'), @('RLI') and @('FSI'),
     and, if the second argument is not @('nil'),
     also @('EN') and @('AN').
     With the numbers this is the test that
     [UTS #55, Section 5.2] makes of an atom
     before which no mark can be put,
     and without them the test that it makes of a comment content atom.
     The result is @('nil') if no character has one of the classes.
     The classes @('LRO') and @('RLO') of the overrides
     are not among them."))
  (b* (((when (endp cps)) nil)
       (class (code-point-bidi-class (car cps) ver)))
    (bidi-class-case
     class
     :left-to-right nil
     :right-to-left t
     :arabic-letter t
     :left-to-right-embedding t
     :right-to-left-embedding t
     :left-to-right-isolate t
     :right-to-left-isolate t
     :first-strong-isolate t
     :european-number (or (and numbers t)
                          (atom-starts-right-to-left-p (cdr cps) numbers ver))
     :arabic-number (or (and numbers t)
                        (atom-starts-right-to-left-p (cdr cps) numbers ver))
     :otherwise (atom-starts-right-to-left-p (cdr cps) numbers ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atom-ends-right-to-left-exec ((cps code-point-listp)
                                      (before booleanp)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "The check of @(tsee atom-ends-right-to-left-p),
          in one pass over the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee atom-ends-right-to-left-p),
     which asks at each character whether a character after it
     has one of the five classes,
     in a time that grows with the square of the length
     of a list that has no such character.")
   (xdoc::p
    "This function goes through the list once.
     Its second argument is the result for the characters before the list:
     whether the last of them that has one of the five classes
     has another class than @('L').
     With @('nil') as the second argument,
     the result is that of @(tsee atom-ends-right-to-left-p):
     this is the theorem
     @('atom-ends-right-to-left-exec-is-atom-ends-right-to-left-p')."))
  (b* (((when (endp cps)) (and before t))
       (class (code-point-bidi-class (car cps) ver)))
    (atom-ends-right-to-left-exec
     (cdr cps)
     (bidi-class-case class
                      :left-to-right nil
                      :right-to-left t
                      :arabic-letter t
                      :pop-directional-format t
                      :pop-directional-isolate t
                      :otherwise (and before t))
     ver))
  :hooks nil) ; done below

;;;;;;;;;;;;;;;;;;;;

(define atom-ends-right-to-left-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the last character of a list of code points
          that has one of five bidirectional classes
          has another class than @('L'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The classes are @('L'), @('R'), @('AL'), @('PDF') and @('PDI').
     This is the test after which [UTS #55, Section 5.2]
     asks for a U+200E LEFT-TO-RIGHT MARK after an atom.
     The result is @('nil') if no character has one of the classes."))
  (mbe :logic
       (b* (((when (endp cps)) nil)
            (class (code-point-bidi-class (car cps) ver))
            (rest (atom-ends-right-to-left-p (cdr cps) ver)))
         (if (atom-has-end-class-p (cdr cps) ver)
             rest
           (bidi-class-case class
                            :right-to-left t
                            :arabic-letter t
                            :pop-directional-format t
                            :pop-directional-isolate t
                            :otherwise nil)))
       :exec (atom-ends-right-to-left-exec cps nil ver))
  :prepwork
  ((define atom-has-end-class-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     :parents (atom-ends-right-to-left-p)
     :short "Check if a list of code points has a character
             of the class @('L'), @('R'), @('AL'), @('PDF') or @('PDI'),
             in a version of Unicode."
     (b* (((when (endp cps)) nil)
          (class (code-point-bidi-class (car cps) ver)))
       (bidi-class-case class
                        :left-to-right t
                        :right-to-left t
                        :arabic-letter t
                        :pop-directional-format t
                        :pop-directional-isolate t
                        :otherwise (atom-has-end-class-p (cdr cps) ver)))
     :hooks (:fix)))
  :verify-guards nil ; done below
  :hooks (:fix)

  ///

  (defruled atom-ends-right-to-left-exec-in-terms-of-atom-ends-right-to-left-p
    (equal (atom-ends-right-to-left-exec cps before ver)
           (if (atom-has-end-class-p cps ver)
               (atom-ends-right-to-left-p cps ver)
             (and before t)))
    :induct (atom-ends-right-to-left-exec cps before ver)
    :enable (atom-ends-right-to-left-exec
             atom-has-end-class-p)
    :expand (atom-ends-right-to-left-p cps ver))

  (defrule not-atom-ends-right-to-left-p-when-not-atom-has-end-class-p
    (implies (not (atom-has-end-class-p cps ver))
             (not (atom-ends-right-to-left-p cps ver)))
    :induct t
    :enable atom-has-end-class-p)

  (defruled atom-ends-right-to-left-exec-is-atom-ends-right-to-left-p
    (equal (atom-ends-right-to-left-exec cps nil ver)
           (atom-ends-right-to-left-p cps ver))
    :enable atom-ends-right-to-left-exec-in-terms-of-atom-ends-right-to-left-p)

  (verify-guards atom-ends-right-to-left-p
    :hints
    (("Goal"
      :in-theory
      (enable atom-ends-right-to-left-exec-is-atom-ends-right-to-left-p)
      :expand (atom-ends-right-to-left-p cps ver)))))

(fty::deffixequiv atom-ends-right-to-left-exec
  :hints
  (("Goal"
    :in-theory
    (enable
     atom-ends-right-to-left-exec-in-terms-of-atom-ends-right-to-left-p))))

;;;;;;;;;;;;;;;;;;;;

(define unmatched-embedding-initiators ((cps code-point-listp)
                                        (isolates natp)
                                        (embeddings natp)
                                        (ver versionp))
  :returns (count natp :rule-classes (:rewrite :type-prescription))
  :short "The number of embedding initiators of a list of code points
          that are in no isolate of the list
          and have no matching @('PDF') in the list,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "An embedding initiator is a character of the class
     @('LRE'), @('RLE'), @('LRO') or @('RLO') [UAX #9, BD10].
     The second argument is the number of isolate initiators
     found so far that can still be matched,
     and the third the number of embedding initiators
     found so far outside every isolate
     that can still be matched: both are 0 at first.
     Between an isolate initiator and its matching @('PDI'),
     or the end of the paragraph if it has none,
     the embedding initiators are not counted
     and a @('PDF') matches none of those outside [UAX #9, BD11].
     At a paragraph separator, a character of the class @('B'),
     the embedding initiators that are not matched yet
     stay without a matching @('PDF'),
     and the counts start again at zero for what follows."))
  (b* (((when (endp cps)) (lnfix embeddings))
       (isolates (lnfix isolates))
       (embeddings (lnfix embeddings))
       (class (code-point-bidi-class (car cps) ver)))
    (bidi-class-case
     class
     :left-to-right-isolate
     (unmatched-embedding-initiators (cdr cps) (+ 1 isolates) embeddings ver)
     :right-to-left-isolate
     (unmatched-embedding-initiators (cdr cps) (+ 1 isolates) embeddings ver)
     :first-strong-isolate
     (unmatched-embedding-initiators (cdr cps) (+ 1 isolates) embeddings ver)
     :pop-directional-isolate
     (unmatched-embedding-initiators (cdr cps)
                                     (if (> isolates 0) (- isolates 1) 0)
                                     embeddings
                                     ver)
     :paragraph-separator
     (+ embeddings (unmatched-embedding-initiators (cdr cps) 0 0 ver))
     :pop-directional-format
     (unmatched-embedding-initiators (cdr cps)
                                     isolates
                                     (if (and (equal isolates 0)
                                              (> embeddings 0))
                                         (- embeddings 1)
                                       embeddings)
                                     ver)
     :otherwise
     (unmatched-embedding-initiators (cdr cps)
                                     isolates
                                     (if (and (equal isolates 0)
                                              (bidi-class-embedding-initiator-p
                                               class))
                                         (+ 1 embeddings)
                                       embeddings)
                                     ver)))
  :prepwork
  ((define bidi-class-embedding-initiator-p ((class bidi-class-p))
     :returns (yes/no booleanp)
     :parents (unmatched-embedding-initiators)
     :short "Check if a bidirectional class is that
             of an embedding initiator [UAX #9, BD10]."
     (bidi-class-case class
                      :left-to-right-embedding t
                      :right-to-left-embedding t
                      :left-to-right-override t
                      :right-to-left-override t
                      :otherwise nil)
     :hooks (:fix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define after-last-paragraph-separator ((cps code-point-listp)
                                        (ver versionp))
  :returns (rest code-point-listp)
  :short "The code points of a list after its last paragraph separator,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the whole list if no code point of the list
     has the bidirectional class @('B')."))
  (cond ((endp cps) nil)
        ((has-paragraph-separator-p cps ver)
         (after-last-paragraph-separator (cdr cps) ver))
        (t (code-point-list-fix cps)))
  :prepwork
  ((define has-paragraph-separator-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     :parents (after-last-paragraph-separator)
     :short "Check if a list of code points has a paragraph separator,
             in a version of Unicode."
     (and (consp cps)
          (or (equal (bidi-class-kind (code-point-bidi-class (car cps) ver))
                     :paragraph-separator)
              (has-paragraph-separator-p (cdr cps) ver)))
     :hooks (:fix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The algorithm.

(define plain-text-conversion-of-comment ((cps code-point-listp)
                                          (close booleanp)
                                          (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The code points of a comment content atom
          after the conversion to plain text, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A U+2068 FIRST STRONG ISOLATE is put before the atom
     if the atom does not start with one
     and its first character of one of eight classes
     is not of the class @('L')
     (see @(tsee atom-starts-right-to-left-p)).
     If the second argument is not @('nil'),
     which is for an atom that is followed
     by a character that is not a paragraph separator,
     the atom then gets at its end
     as many U+2069 POP DIRECTIONAL ISOLATE as it has isolate initiators
     without a matching @('PDI'),
     and after them as many U+202C POP DIRECTIONAL FORMATTING
     as it has embedding initiators that are in no isolate
     and have no matching @('PDF')
     [UTS #55, Section 5.2].")
   (xdoc::p
    "The characters at the end of the atom can end
     the isolates and the embeddings of its last paragraph only
     (see @(tsee after-last-paragraph-separator)):
     those are counted.
     [UTS #55, Section 5.2] does not speak of an atom
     that has a paragraph separator."))
  (b* ((cps (code-point-list-fix cps))
       (cps (if (and (not (and (consp cps)
                               (equal (car cps) #x2068)))
                     (atom-starts-right-to-left-p cps nil ver))
                (cons #x2068 cps)
              cps))
       ((unless close) cps)
       (last (after-last-paragraph-separator cps ver))
       (pdis (repeat (unmatched-isolate-initiators last 0 ver) #x2069))
       (pdfs (repeat (unmatched-embedding-initiators (append last pdis)
                                                     0 0 ver)
                     #x202C)))
    (append cps pdis pdfs))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-atoms-next-code-point ((atoms conversion-atom-listp)
                                          (terminator code-point-option-p))
  :returns (next? code-point-option-p)
  :short "The first code point of a list of atoms,
          or the character that ends the line if they have none."
  (b* (((when (endp atoms)) (code-point-option-fix terminator))
       (cps (source-atom->code-points (conversion-atom->atom (car atoms)))))
    (if (consp cps)
        (code-point-fix (car cps))
      (conversion-atoms-next-code-point (cdr atoms) terminator)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define plain-text-conversion-of-atoms ((atoms conversion-atom-listp)
                                        (terminator code-point-option-p)
                                        (needs-mark booleanp)
                                        (ver versionp))
  :returns (mv (error booleanp)
               (new-atoms conversion-atom-listp)
               (new-needs-mark booleanp))
  :short "The atoms of a line of source code,
          or of the rest of a line,
          after the conversion to plain text, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the loop over the atoms of a line
     of [UTS #55, Section 5.2].
     The second argument is the character that ends the line, if any,
     and the third the value of the variable @('Needs_LRM')
     of the algorithm before the first atom of the list.
     The first result says whether the algorithm emits an error
     for one of the atoms,
     the second is the atoms after the conversion,
     and the third is the value of @('Needs_LRM') after the last atom.")
   (xdoc::p
    "For each atom, in this order:")
   (xdoc::ol
    (xdoc::li
     "The @('LRM') and @('RLM') are taken out of a whitespace atom
      (see @(tsee remove-implicit-marks)).")
    (xdoc::li
     "If @('Needs_LRM') is set and a mark can be put before the atom,
      an @('LRM') is put there and @('Needs_LRM') is no longer set.
      If it is set and no mark can be put there,
      it is an error if the first character of the atom
      of one of ten classes is not of the class @('L')
      (see @(tsee atom-starts-right-to-left-p)).")
    (xdoc::li
     "A comment content atom gets the characters of
      @(tsee plain-text-conversion-of-comment).")
    (xdoc::li
     "If the atom is followed by a character
      that is not a paragraph separator,
      it is an error if the atom has an isolate initiator
      without a matching @('PDI'),
      or an embedding initiator, in no isolate,
      without a matching @('PDF');
      and @('Needs_LRM') is set if the last character of the atom
      of one of five classes is not of the class @('L')
      (see @(tsee atom-ends-right-to-left-p))."))
   (xdoc::p
    "The character that follows an atom is the first code point
     of the atoms after it, as they are before the conversion,
     or the character that ends the line.
     The characters that the third step puts
     at the start and at the end of a comment content atom
     are taken as part of the atom in the fourth step:
     [UTS #55, Section 5.2] says that they are put after the atom,
     and if they were not part of it,
     every comment that leaves an isolate open would be an error.")
   (xdoc::p
    "An @('LRM') that is put before a whitespace atom
     is the first code point of that atom in the result,
     and one that is put before another atom
     is a whitespace atom of its own, before which a mark can be put
     [UTS #55, Section 4.1.1]."))
  (b* (((when (endp atoms)) (mv nil nil (and needs-mark t)))
       ((conversion-atom catom) (car atoms))
       ((source-atom atom) catom.atom)
       (whitespace (equal (source-atom-kind-kind atom.kind) :whitespace))
       (comment (equal (source-atom-kind-kind atom.kind) :comment-content))
       (cps (if whitespace
                (remove-implicit-marks atom.code-points)
              atom.code-points))
       (insert (and needs-mark catom.mark-allowed))
       (error1 (and needs-mark
                    (not catom.mark-allowed)
                    (atom-starts-right-to-left-p cps t ver)))
       (needs-mark (and needs-mark (not catom.mark-allowed)))
       (next? (conversion-atoms-next-code-point (cdr atoms) terminator))
       (followed (and next?
                      (not (equal (bidi-class-kind
                                   (code-point-bidi-class next? ver))
                                  :paragraph-separator))))
       (cps (if comment
                (plain-text-conversion-of-comment cps followed ver)
              cps))
       (error2 (and followed
                    (or (< 0 (unmatched-isolate-initiators cps 0 ver))
                        (< 0 (unmatched-embedding-initiators cps 0 0 ver)))))
       (needs-mark (or needs-mark
                       (and followed
                            (atom-ends-right-to-left-p cps ver))))
       ((mv error-rest atoms-rest needs-mark)
        (plain-text-conversion-of-atoms (cdr atoms)
                                        terminator
                                        needs-mark
                                        ver))
       (new-atom (make-conversion-atom
                  :atom (make-source-atom
                         :code-points (if (and insert whitespace)
                                          (cons #x200E cps)
                                        cps)
                         :kind atom.kind)
                  :mark-allowed catom.mark-allowed))
       (mark-atom (make-conversion-atom
                   :atom (make-source-atom
                          :code-points (list #x200E)
                          :kind (source-atom-kind-whitespace))
                   :mark-allowed t)))
    (mv (or error1 error2 error-rest)
        (if (and insert (not whitespace))
            (list* mark-atom new-atom atoms-rest)
          (cons new-atom atoms-rest))
        needs-mark))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define plain-text-conversion-of-lines ((lines conversion-line-listp)
                                        (needs-mark booleanp)
                                        (ver versionp))
  :returns (mv (errors boolean-listp)
               (new-lines conversion-line-listp))
  :short "The lines of a source code text
          after the conversion to plain text, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the algorithm of [UTS #55, Section 5.2].
     The second argument is the value of its variable @('Needs_LRM')
     before the first line of the list:
     @('nil') for a whole text.
     The first result says, for each line,
     whether the algorithm emits an error for it:
     the line cannot be converted to plain text.
     The second result is the lines after the conversion
     (see @(tsee plain-text-conversion-of-atoms)).")
   (xdoc::p
    "After a line that a paragraph separator ends,
     @('Needs_LRM') is not set.
     It keeps its value after a line that ends
     with a character of another class,
     such as U+2028 LINE SEPARATOR,
     which ends a line and not a paragraph
     for the Unicode Bidirectional Algorithm."))
  (b* (((when (endp lines)) (mv nil nil))
       ((conversion-line line) (car lines))
       ((mv error atoms needs-mark)
        (plain-text-conversion-of-atoms line.atoms
                                        line.terminator
                                        needs-mark
                                        ver))
       (needs-mark
        (and needs-mark
             (not (and line.terminator
                       (equal (bidi-class-kind
                               (code-point-bidi-class line.terminator ver))
                              :paragraph-separator)))))
       ((mv errors-rest lines-rest)
        (plain-text-conversion-of-lines (cdr lines) needs-mark ver)))
    (mv (cons error errors-rest)
        (cons (make-conversion-line :atoms atoms
                                    :terminator line.terminator)
              lines-rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define directional-formatting-warning-p ((atoms conversion-atom-listp)
                                          (terminator code-point-option-p)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the effect of an explicit directional formatting character
          of an atom of a line goes on after the atom,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 5.1.6] says that it may be useful
     to warn when the effect of such a character extends across atoms,
     and that the algorithm of [UTS #55, Section 5.2]
     includes such a diagnostic.
     This function is the condition of the two errors of that algorithm
     about the isolates and the embeddings:
     some atom of the line is followed by a character
     that is not a paragraph separator,
     and has an isolate initiator without a matching @('PDI')
     (see @(tsee unmatched-isolate-initiators)),
     or an embedding initiator, in no isolate,
     without a matching @('PDF')
     (see @(tsee unmatched-embedding-initiators)).
     The second argument is the character that ends the line, if any.
     Whether a mark can be put before an atom plays no part.")
   (xdoc::p
    "The algorithm makes this test on a comment content atom
     after it has put the @('PDI') and the @('PDF') at its end
     (see @(tsee plain-text-conversion-of-atoms)).
     A line that the algorithm converts without an error
     has no such atom after the conversion,
     when its atoms meet the conditions of
     @(tsee conversion-atom-regular-p)
     (see @(see plain-text-conversion-idempotence))."))
  (b* (((when (endp atoms)) nil)
       (cps (source-atom->code-points (conversion-atom->atom (car atoms))))
       (next? (conversion-atoms-next-code-point (cdr atoms) terminator))
       (followed (and next?
                      (not (equal (bidi-class-kind
                                   (code-point-bidi-class next? ver))
                                  :paragraph-separator)))))
    (or (and followed
             (or (< 0 (unmatched-isolate-initiators cps 0 ver))
                 (< 0 (unmatched-embedding-initiators cps 0 0 ver))))
        (directional-formatting-warning-p (cdr atoms) terminator ver)))
  :hooks (:fix))
