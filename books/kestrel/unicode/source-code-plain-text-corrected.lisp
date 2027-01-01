; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-plain-text-brackets")
(include-book "right-to-left-free")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ corrected-plain-text-conversion
  :parents (source-code-plain-text)
  :short "A variant of the conversion of source code to plain text
          of Unicode Source Code Handling, with four changes,
          for which a converted line is displayed as the specification says."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 5.2] says that a line that its algorithm
     converts without an error is displayed as plain text
     in the order of [UTS #55, Section 4.1].
     The algorithm as it is published
     (see @(tsee plain-text-conversion-of-atoms))
     converts some lines without an error
     that are displayed in another order:
     see @(see source-code-plain-text) and
     @(see plain-text-bracket-check).
     The functions of this book are that algorithm with four changes.
     They are not in [UTS #55]:
     they are this library's own, what the algorithm has to do
     for the statement to hold on the lines of the checks below.
     Each change is for a rule of the Unicode Bidirectional Algorithm
     [UAX #9] that reaches from one atom into the next:")
   (xdoc::ol
    (xdoc::li
     "The test of the end of an atom, after which the algorithm asks
      for a U+200E LEFT-TO-RIGHT MARK, also stops at a character
      of the class @('AN') (Arabic Number).
      For the characters between two numbers,
      a number acts as a character from right to left
      [UAX #9, rule N1],
      and rule W7 does not turn a number of that class
      into a character from left to right as it does
      for a European number
      (see @(tsee atom-needs-mark-after-p)).")
    (xdoc::li
     "The test of the start of an atom before which no mark can be put
      also stops at a character of the class @('LRO') or @('RLO').
      An override raises the embedding level
      as an embedding does [UAX #9, rules X4 and X5],
      and the published list has the two embeddings only
      (see @(tsee atom-starts-other-direction-p)).")
    (xdoc::li
     "It is also an error when such an atom starts,
      before any character that rule X9 keeps,
      with a character of the class @('NSM') (Nonspacing Mark)
      or @('ET') (European Terminator):
      rule W1 gives the first the class of the character before it,
      and rule W5 makes the second a part of a number before it
      (see @(tsee atom-starts-attached-p)).")
    (xdoc::li
     "After the atoms of a line are converted,
      it is an error when the line, as plain text,
      has a bracket pair [UAX #9, BD16] with one bracket
      in an atom that has a character
      that can make text be displayed from right to left
      and the other bracket in another atom,
      or when the search for the bracket pairs gives up
      (see @(tsee plain-text-bracket-error-p)).
      This takes the place of the check of
      [UTS #55, Section 5.2.1], which looks only at the pairs
      that rule N0 sets to @('R')
      (see @(tsee plain-text-bracket-warning-p))."))
   (xdoc::p
    "The test of the start of a comment content atom is not changed.
     The first three changes are needed and are enough
     on the lines of a check without brackets;
     the fourth reports some lines
     that are displayed in the order of the specification,
     and misses none on the lines of a check with brackets.
     The checks are in the book
     @('tools/plain-text-conversion-check') and are run by hand:
     the @('README.md') file of the library has their results.")
   (xdoc::p
    "For a line whose atoms have no explicit directional formatting
     character and no character that rule X9 removes,
     the book @('source-code-plain-text-corrected-theorem')
     has proofs: see @(see corrected-plain-text-conversion-display).
     Nothing is proved for the other lines,
     nor about the two other statements of [UTS #55, Section 5.2],
     which the checks evaluate."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define atom-starts-other-direction-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the first character of a list of code points
          that has one of twelve bidirectional classes
          has another class than @('L'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The classes are the ten of the test that [UTS #55, Section 5.2]
     makes of an atom before which no mark can be put
     (see @(tsee atom-starts-right-to-left-p)),
     @('L'), @('R'), @('AL'), @('EN'), @('AN'),
     @('LRE'), @('RLE'), @('LRI'), @('RLI') and @('FSI'),
     and the two classes @('LRO') and @('RLO') of the overrides.
     The result is @('nil') if no character has one of the classes.
     This function is this library's own."))
  (b* (((when (endp cps)) nil)
       (class (code-point-bidi-class (car cps) ver)))
    (bidi-class-case
     class
     :left-to-right nil
     :right-to-left t
     :arabic-letter t
     :european-number t
     :arabic-number t
     :left-to-right-embedding t
     :right-to-left-embedding t
     :left-to-right-override t
     :right-to-left-override t
     :left-to-right-isolate t
     :right-to-left-isolate t
     :first-strong-isolate t
     :otherwise (atom-starts-other-direction-p (cdr cps) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atom-starts-attached-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the first character of a list of code points
          that rule X9 does not remove has the class
          @('NSM') or @('ET'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A nonspacing mark takes the class of the character before it
     [UAX #9, rule W1],
     and a European terminator next to a European number
     becomes a part of the number [UAX #9, rule W5].
     The characters that rule X9 removes
     (see @(tsee bidi-class-removed-p)) do not count
     for what is next to what.
     This function is this library's own."))
  (b* (((when (endp cps)) nil)
       (class (code-point-bidi-class (car cps) ver))
       ((when (bidi-class-removed-p class))
        (atom-starts-attached-p (cdr cps) ver)))
    (or (equal (bidi-class-kind class) :nonspacing-mark)
        (equal (bidi-class-kind class) :european-terminator)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define atom-needs-mark-after-exec ((cps code-point-listp)
                                    (before booleanp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "The check of @(tsee atom-needs-mark-after-p),
          in one pass over the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function is executed
     in place of @(tsee atom-needs-mark-after-p),
     which asks at each character whether a character after it
     has one of the six classes,
     in a time that grows with the square of the length
     of a list that has no such character.")
   (xdoc::p
    "This function goes through the list once.
     Its second argument is the result for the characters before the list:
     whether the last of them that has one of the six classes
     has another class than @('L').
     With @('nil') as the second argument,
     the result is that of @(tsee atom-needs-mark-after-p):
     this is the theorem
     @('atom-needs-mark-after-exec-is-atom-needs-mark-after-p').
     This function is this library's own."))
  (b* (((when (endp cps)) (and before t))
       (class (code-point-bidi-class (car cps) ver)))
    (atom-needs-mark-after-exec
     (cdr cps)
     (bidi-class-case class
                      :left-to-right nil
                      :right-to-left t
                      :arabic-letter t
                      :arabic-number t
                      :pop-directional-format t
                      :pop-directional-isolate t
                      :otherwise (and before t))
     ver))
  :hooks nil) ; done below

;;;;;;;;;;;;;;;;;;;;

(define atom-needs-mark-after-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the last character of a list of code points
          that has one of six bidirectional classes
          has another class than @('L'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The classes are the five of the test of [UTS #55, Section 5.2]
     (see @(tsee atom-ends-right-to-left-p)),
     @('L'), @('R'), @('AL'), @('PDF') and @('PDI'),
     and the class @('AN').
     The result is @('nil') if no character has one of the classes.
     This function is this library's own."))
  (mbe :logic
       (b* (((when (endp cps)) nil)
            (class (code-point-bidi-class (car cps) ver))
            (rest (atom-needs-mark-after-p (cdr cps) ver)))
         (if (atom-has-mark-class-p (cdr cps) ver)
             rest
           (bidi-class-case class
                            :right-to-left t
                            :arabic-letter t
                            :arabic-number t
                            :pop-directional-format t
                            :pop-directional-isolate t
                            :otherwise nil)))
       :exec (atom-needs-mark-after-exec cps nil ver))
  :prepwork
  ((define atom-has-mark-class-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     :parents (atom-needs-mark-after-p)
     :short "Check if a list of code points has a character
             of the class @('L'), @('R'), @('AL'), @('AN'),
             @('PDF') or @('PDI'), in a version of Unicode."
     (b* (((when (endp cps)) nil)
          (class (code-point-bidi-class (car cps) ver)))
       (bidi-class-case class
                        :left-to-right t
                        :right-to-left t
                        :arabic-letter t
                        :arabic-number t
                        :pop-directional-format t
                        :pop-directional-isolate t
                        :otherwise (atom-has-mark-class-p (cdr cps) ver)))
     :hooks (:fix)))
  :verify-guards nil ; done below
  :hooks (:fix)

  ///

  (defruled atom-needs-mark-after-exec-in-terms-of-atom-needs-mark-after-p
    (equal (atom-needs-mark-after-exec cps before ver)
           (if (atom-has-mark-class-p cps ver)
               (atom-needs-mark-after-p cps ver)
             (and before t)))
    :induct (atom-needs-mark-after-exec cps before ver)
    :enable (atom-needs-mark-after-exec
             atom-has-mark-class-p)
    :expand (atom-needs-mark-after-p cps ver))

  (defrule not-atom-needs-mark-after-p-when-not-atom-has-mark-class-p
    (implies (not (atom-has-mark-class-p cps ver))
             (not (atom-needs-mark-after-p cps ver)))
    :induct t
    :enable atom-has-mark-class-p)

  (defruled atom-needs-mark-after-exec-is-atom-needs-mark-after-p
    (equal (atom-needs-mark-after-exec cps nil ver)
           (atom-needs-mark-after-p cps ver))
    :enable atom-needs-mark-after-exec-in-terms-of-atom-needs-mark-after-p)

  (verify-guards atom-needs-mark-after-p
    :hints
    (("Goal"
      :in-theory
      (enable atom-needs-mark-after-exec-is-atom-needs-mark-after-p)
      :expand (atom-needs-mark-after-p cps ver)))))

(fty::deffixequiv atom-needs-mark-after-exec
  :hints
  (("Goal"
    :in-theory
    (enable
     atom-needs-mark-after-exec-in-terms-of-atom-needs-mark-after-p))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define corrected-plain-text-conversion-of-atoms ((atoms
                                                   conversion-atom-listp)
                                                  (terminator
                                                   code-point-option-p)
                                                  (needs-mark booleanp)
                                                  (marks-only booleanp)
                                                  (ver versionp))
  :returns (mv (error booleanp)
               (new-atoms conversion-atom-listp)
               (new-needs-mark booleanp))
  :short "The atoms of a line of source code, or of the rest of a line,
          after the conversion to plain text with the changes
          to the tests of the atoms, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments, the results and the steps are those of
     @(tsee plain-text-conversion-of-atoms),
     the loop over the atoms of a line of [UTS #55, Section 5.2],
     but for three tests
     (see @(see corrected-plain-text-conversion)):")
   (xdoc::ul
    (xdoc::li
     "If @('Needs_LRM') is set and no mark can be put before the atom,
      it is an error if the first character of the atom
      of one of twelve classes is not of the class @('L')
      (see @(tsee atom-starts-other-direction-p)),")
    (xdoc::li
     "and it is an error if the atom starts
      with a nonspacing mark or a European terminator
      (see @(tsee atom-starts-attached-p)).")
    (xdoc::li
     "If the atom is followed by a character
      that is not a paragraph separator,
      @('Needs_LRM') is set if the last character of the atom
      of one of six classes is not of the class @('L')
      (see @(tsee atom-needs-mark-after-p))."))
   (xdoc::p
    "With the flag @('marks-only'), the conversion puts nothing
     but marks into the text
     (see @(see marks-only-plain-text-conversion)):")
   (xdoc::ul
    (xdoc::li
     "A comment content atom stays as it is.
      It is gone through as any other atom is.")
    (xdoc::li
     "A whitespace atom that has only marks becomes one U+200E,
      where without the flag it becomes empty."))
   (xdoc::p
    "This function does not look at the bracket pairs of the line:
     see @(tsee corrected-plain-text-conversion-of-line).
     It is this library's own."))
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
                    (or (atom-starts-other-direction-p cps ver)
                        (atom-starts-attached-p cps ver))))
       (needs-mark (and needs-mark (not catom.mark-allowed)))
       (next? (conversion-atoms-next-code-point (cdr atoms) terminator))
       (followed (and next?
                      (not (equal (bidi-class-kind
                                   (code-point-bidi-class next? ver))
                                  :paragraph-separator))))
       (cps (if (and comment (not marks-only))
                (plain-text-conversion-of-comment cps followed ver)
              cps))
       (error2 (and followed
                    (or (< 0 (unmatched-isolate-initiators cps 0 ver))
                        (< 0 (unmatched-embedding-initiators cps 0 0 ver)))))
       (needs-mark (or needs-mark
                       (and followed
                            (atom-needs-mark-after-p cps ver))))
       ((mv error-rest atoms-rest needs-mark)
        (corrected-plain-text-conversion-of-atoms (cdr atoms)
                                                  terminator
                                                  needs-mark
                                                  marks-only
                                                  ver))
       (lone-mark (and marks-only
                       whitespace
                       (endp cps)
                       (consp atom.code-points)))
       (new-atom (make-conversion-atom
                  :atom (make-source-atom
                         :code-points (if (or (and insert whitespace)
                                              lone-mark)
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define position-in-right-to-left-atom-p ((position natp)
                                          (atoms conversion-atom-listp)
                                          (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the atom of a position of a line has a character
          that can make text be displayed from right to left,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A position is the number of the code points of the line before it.
     The characters are those of @(tsee right-to-left-code-point-p),
     of the classes @('R'), @('AL'), @('AN'),
     @('RLE'), @('RLO') and @('RLI').
     The result is @('nil') if the position is not in the line.
     This function is this library's own."))
  (b* (((when (endp atoms)) nil)
       (position (lnfix position))
       (cps (source-atom->code-points (conversion-atom->atom (car atoms))))
       ((when (< position (len cps)))
        (not (right-to-left-free-p cps ver))))
    (position-in-right-to-left-atom-p (- position (len cps))
                                      (cdr atoms)
                                      ver))
  :measure (acl2-count atoms)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define directed-pairs-in-right-to-left-atoms-p ((dpairs
                                                  directed-bracket-pair-listp)
                                                 (atoms conversion-atom-listp)
                                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a bracket pair of a list has a bracket in an atom
          that has a character that can make text
          be displayed from right to left, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee position-in-right-to-left-atom-p).
     This function is this library's own."))
  (b* (((when (endp dpairs)) nil)
       ((directed-bracket-pair dpair) (car dpairs)))
    (or (position-in-right-to-left-atom-p dpair.open atoms ver)
        (position-in-right-to-left-atom-p dpair.close atoms ver)
        (directed-pairs-in-right-to-left-atoms-p (cdr dpairs) atoms ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define plain-text-bracket-overflow-p ((atoms conversion-atom-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the search for the bracket pairs gives up
          in a line of source code displayed as plain text,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The line is one paragraph from left to right,
     as in @(tsee plain-text-directed-bracket-pairs);
     see @(tsee bidi-paragraph-bracket-overflow-p).
     This function is this library's own."))
  (b* ((chars (code-points-to-bidi-chars
               (conversion-atom-list-code-points atoms)
               ver))
       (paragraph-level (bidi-paragraph-embedding-level
                         chars
                         (paragraph-direction-left-to-right))))
    (bidi-paragraph-bracket-overflow-p chars paragraph-level))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define plain-text-bracket-error-p ((atoms conversion-atom-listp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a bracket of an atom with a character
          from right to left is paired with a bracket of another atom,
          or the search for the bracket pairs gives up,
          in a line of source code displayed as plain text,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bracket pairs are all those of the line
     as a paragraph from left to right [UAX #9, BD16],
     whatever rule N0 does with them
     (see @(tsee plain-text-directed-bracket-pairs)).
     A bracket of an atom displayed alone is paired, if at all,
     with a bracket of the same atom.
     When the atom has no character from right to left,
     its brackets are displayed from left to right alone
     and, on the lines of the checks,
     in a line that is converted without another error too.
     When it has one, a bracket that is paired with a bracket
     of another atom can get another direction than alone,
     and it can keep two brackets of the atom from being a pair.
     The check does not tell those lines
     from the lines in which such a pair changes nothing:
     it is an error for both.")
   (xdoc::p
    "When the search for the pairs gives up, the line has no pair,
     and an atom alone can have some
     (see @(tsee plain-text-bracket-overflow-p)).")
   (xdoc::p
    "This function is this library's own.
     It is for a line after the conversion of its atoms
     (see @(tsee corrected-plain-text-conversion-of-line)),
     and it takes any line."))
  (or (plain-text-bracket-overflow-p atoms ver)
      (directed-pairs-in-right-to-left-atoms-p
       (directed-pairs-across-atoms
        (plain-text-directed-bracket-pairs atoms ver)
        atoms)
       atoms
       ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define corrected-plain-text-conversion-of-line ((atoms conversion-atom-listp)
                                                 (terminator
                                                  code-point-option-p)
                                                 (needs-mark booleanp)
                                                 (marks-only booleanp)
                                                 (ver versionp))
  :returns (mv (error booleanp)
               (new-atoms conversion-atom-listp)
               (new-needs-mark booleanp))
  :short "The atoms of a line of source code
          after the conversion to plain text with the four changes,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments and the results are those of
     @(tsee corrected-plain-text-conversion-of-atoms),
     for all the atoms of a line.
     It is an error if that function reports one,
     or if the converted line has a bracket pair
     that @(tsee plain-text-bracket-error-p) does not allow.
     This function is this library's own."))
  (b* (((mv error new-atoms needs-mark)
        (corrected-plain-text-conversion-of-atoms atoms
                                                  terminator
                                                  needs-mark
                                                  marks-only
                                                  ver)))
    (mv (or error (plain-text-bracket-error-p new-atoms ver))
        new-atoms
        needs-mark))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define corrected-plain-text-conversion-of-lines ((lines
                                                   conversion-line-listp)
                                                  (needs-mark booleanp)
                                                  (marks-only booleanp)
                                                  (ver versionp))
  :returns (mv (errors boolean-listp)
               (new-lines conversion-line-listp))
  :short "The lines of a source code text
          after the conversion to plain text with the four changes,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments and the results are those of
     @(tsee plain-text-conversion-of-lines),
     and the lines are gone through in the same way,
     each with @(tsee corrected-plain-text-conversion-of-line).
     This function is this library's own."))
  (b* (((when (endp lines)) (mv nil nil))
       ((conversion-line line) (car lines))
       ((mv error atoms needs-mark)
        (corrected-plain-text-conversion-of-line line.atoms
                                                 line.terminator
                                                 needs-mark
                                                 marks-only
                                                 ver))
       (needs-mark
        (and needs-mark
             (not (and line.terminator
                       (equal (bidi-class-kind
                               (code-point-bidi-class line.terminator ver))
                              :paragraph-separator)))))
       ((mv errors-rest lines-rest)
        (corrected-plain-text-conversion-of-lines (cdr lines)
                                                  needs-mark
                                                  marks-only
                                                  ver)))
    (mv (cons error errors-rest)
        (cons (make-conversion-line :atoms atoms
                                    :terminator line.terminator)
              lines-rest)))
  :hooks (:fix))
