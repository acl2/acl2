; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-plain-text-corrected")
(include-book "source-code-plain-text-theorem")
(include-book "bidi-self-contained")

(local (include-book "bidi-plain-bracket-pairs"))
(local (include-book "bidi-guarded-brackets"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define conversion-atom-list-segments ((atoms conversion-atom-listp))
  :returns (segments code-point-list-listp)
  :parents (corrected-plain-text-conversion-display)
  :short "The code points of each atom of a list of atoms
          for the conversion: the line as a list of segments."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see bidi-confinement) for the segments of a text.
     This function is this library's own."))
  (if (endp atoms)
      nil
    (cons (source-atom->code-points (conversion-atom->atom (car atoms)))
          (conversion-atom-list-segments (cdr atoms))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define comment-atoms-left-to-right-p ((atoms conversion-atom-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :parents (corrected-plain-text-conversion-display)
  :short "Check that each comment content atom of a list
          is a paragraph from left to right when it is displayed alone,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the basic ordering a comment content atom has the direction
     of its first character with a strong direction
     [UTS #55, Section 4.1.2];
     see @(tsee source-atom-direction).
     The check is that rules P2 and P3 give it
     the paragraph embedding level 0
     (see @(tsee bidi-paragraph-embedding-level)).
     This function is this library's own."))
  (if (endp atoms)
      t
    (b* (((source-atom atom) (conversion-atom->atom (car atoms))))
      (and (or (not (equal (source-atom-kind-kind atom.kind)
                           :comment-content))
               (equal (bidi-paragraph-embedding-level
                       (code-points-to-bidi-chars atom.code-points ver)
                       (paragraph-direction-first-strong))
                      0))
           (comment-atoms-left-to-right-p (cdr atoms) ver))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv comment-atoms-left-to-right-p
    :hints (("Goal"
             :induct (comment-atoms-left-to-right-p atoms ver)
             :expand ((:free (ver)
                       (comment-atoms-left-to-right-p
                        (conversion-atom-list-fix atoms)
                        ver))
                      (:free (ver)
                       (comment-atoms-left-to-right-p atoms ver)))
             :in-theory (enable comment-atoms-left-to-right-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define conversion-atom-list-comments-as-other ((atoms conversion-atom-listp))
  :returns (new-atoms conversion-atom-listp)
  :parents (corrected-plain-text-conversion-display)
  :short "A list of atoms for the conversion
          with each comment content atom as an atom of the kind other."
  :long
  (xdoc::topstring
   (xdoc::p
    "The basic ordering of [UTS #55, Section 4.1.2] displays
     a comment content atom in the direction
     of its first character with a strong direction,
     and an atom of the kind other from left to right
     when the atoms go from left to right
     (see @(tsee source-atom-direction)).
     So the basic ordering of the result is the basic ordering
     of the atoms but for the comments,
     which are displayed from left to right.
     [UTS #55, Section 4.1.2] says of two editors
     that they display comments in that way.
     This function is this library's own."))
  (b* (((when (endp atoms)) nil)
       ((conversion-atom catom) (car atoms))
       ((source-atom atom) catom.atom))
    (cons (if (equal (source-atom-kind-kind atom.kind) :comment-content)
              (change-conversion-atom
               catom
               :atom (change-source-atom atom
                                         :kind (source-atom-kind-other)))
            (conversion-atom-fix catom))
          (conversion-atom-list-comments-as-other (cdr atoms))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-atoms-end-right-to-left-p ((atoms conversion-atom-listp)
                                              (ver versionp))
  :returns (yes/no booleanp)
  :parents (corrected-plain-text-conversion-display)
  :short "Check that each atom of a list that has a character
          from right to left asks for a mark after it,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "An atom has a character from right to left
     if it does not satisfy @(tsee right-to-left-free-p),
     and it asks for a mark after it if its last character
     of one of six classes is not of the class @('L')
     (see @(tsee atom-needs-mark-after-p)).
     An identifier, or the text of a string, that is in one script
     meets the condition.
     The text of a string with a word from right to left
     followed by a word from left to right does not:
     the algorithm asks for no mark after it,
     and none is needed, but the proof of
     @(see corrected-plain-text-conversion-display)
     does not cover it.
     This function is this library's own."))
  (if (endp atoms)
      t
    (b* ((cps (source-atom->code-points (conversion-atom->atom (car atoms)))))
      (and (or (right-to-left-free-p cps ver)
               (atom-needs-mark-after-p cps ver))
           (conversion-atoms-end-right-to-left-p (cdr atoms) ver))))
  :hooks nil ; done below

  ///

  (fty::deffixequiv conversion-atoms-end-right-to-left-p
    :hints (("Goal"
             :induct (conversion-atoms-end-right-to-left-p atoms ver)
             :expand ((:free (ver)
                       (conversion-atoms-end-right-to-left-p
                        (conversion-atom-list-fix atoms)
                        ver))
                      (:free (ver)
                       (conversion-atoms-end-right-to-left-p atoms ver)))
             :in-theory (enable conversion-atoms-end-right-to-left-p)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-segments-closed-from-p ((segments code-point-list-listp)
                                     (start natp)
                                     (pairs bracket-pair-listp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :parents (corrected-plain-text-conversion-display)
  :short "Check, for some of the segments of a text,
          that every bracket pair that opens in a right-to-left segment
          closes in that segment,
          given the bracket pairs of the text,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments are those of @(tsee bidi-segments-opened-from-p),
     which is the same check for the pairs that close in a segment.
     This is the third condition of the guarded segments
     (see @(see bidi-guarded-segments)), by itself.
     This function is this library's own."))
  (b* (((when (endp segments)) t)
       (segment (code-point-list-fix (car segments)))
       (start (lnfix start))
       (end (+ start (len segment))))
    (and (or (right-to-left-free-p segment ver)
             (bidi-bracket-pairs-closed-p pairs start end))
         (bidi-segments-closed-from-p (cdr segments) end pairs ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv bidi-segments-closed-from-p
    :hints (("Goal"
             :induct (bidi-segments-closed-from-p segments start pairs ver)
             :expand ((bidi-segments-closed-from-p segments start pairs ver)
                      (bidi-segments-closed-from-p
                       (code-point-list-list-fix segments)
                       start
                       pairs
                       ver)
                      (bidi-segments-closed-from-p segments
                                                   (nfix start)
                                                   pairs
                                                   ver)
                      (bidi-segments-closed-from-p
                       segments
                       start
                       (bracket-pair-list-fix pairs)
                       ver)
                      (bidi-segments-closed-from-p segments
                                                   start
                                                   pairs
                                                   (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define conversion-atoms-brackets-apart-p ((atoms conversion-atom-listp)
                                           (ver versionp))
  :returns (yes/no booleanp)
  :parents (corrected-plain-text-conversion-display)
  :short "Check that no bracket of an atom with a character
          from right to left is paired with a bracket of another atom,
          and that the search for the bracket pairs does not give up,
          for a line taken as one isolating run sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bracket pairs are those of the characters of the line
     in one sequence (see @(tsee bidi-bracket-pairs)),
     which is what a line is
     when it has no explicit directional formatting character.
     These are the conditions on the bracket pairs
     of self-contained segments
     (see @(see bidi-self-contained-segments)),
     for the atoms of the line as segments.
     For a plain line the check is the negation of
     @(tsee plain-text-bracket-error-p),
     which finds the bracket pairs in each isolating run sequence
     and then the atoms of the two brackets of each pair:
     see the fourth theorem of
     @(see corrected-plain-text-conversion-display).
     This function is this library's own."))
  (b* ((segments (conversion-atom-list-segments atoms))
       (chars (code-points-to-bidi-chars
               (conversion-atom-list-code-points atoms)
               ver))
       (classes (bidi-char-list-classes chars))
       (roles (bidi-char-list-brackets chars))
       (pairs (bidi-bracket-pairs classes roles)))
    (and (not (bidi-bracket-pairs-overflow-p classes roles))
         (bidi-segments-closed-from-p segments 0 pairs ver)
         (bidi-segments-opened-from-p segments 0 pairs ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The display of a plain line whose atoms are self-contained segments.

; The text of the segments is the text of the line.

(defrulel flatten-of-conversion-atom-list-segments
  (equal (acl2::flatten (conversion-atom-list-segments atoms))
         (conversion-atom-list-code-points atoms))
  :induct (len atoms)
  :enable (len
           acl2::flatten
           conversion-atom-list-segments
           conversion-atom-list-code-points))

; A plain text is one paragraph.

(defrulel bidi-paragraph-length-when-plain
  (implies (bidi-plain-p cps ver)
           (equal (bidi-paragraph-length (code-points-to-bidi-chars cps ver))
                  (len cps)))
  :induct (len cps)
  :expand ((code-points-to-bidi-chars cps ver)
           (:free (a b) (bidi-paragraph-length (cons a b)))
           (bidi-paragraph-length nil))
  :enable (len
           code-point-bidi-char
           bidi-plain-code-point-p))

; A plain text whose paragraph embedding level is 0 for a direction
; is displayed as a paragraph from left to right.

(defruledl bidi-display-when-plain-at-level-0
  (implies (and (bidi-plain-p cps ver)
                (equal (bidi-paragraph-embedding-level
                        (code-points-to-bidi-chars cps ver)
                        direction)
                       0))
           (equal (bidi-display cps direction ver)
                  (bidi-display cps (paragraph-direction-left-to-right) ver)))
  :enable (bidi-display
           bidi-arrange-paragraph
           bidi-paragraph-embedding-level))

; The direction of an atom when the atoms go from left to right.

(defrulel source-atom-direction-when-left-to-right
  (implies (equal (atom-order-kind order) :left-to-right)
           (equal (source-atom-direction atom order)
                  (if (equal (source-atom-kind-kind (source-atom->kind atom))
                             :comment-content)
                      (paragraph-direction-first-strong)
                    (paragraph-direction-left-to-right))))
  :enable (source-atom-direction
           atom-order-direction))

; The displays of the segments one after the other
; are the basic ordering of the atoms.

; The two directions are written as the constants
; that the rewriter makes of (paragraph-direction-left-to-right)
; and of (atom-order-left-to-right), so that the rules apply.

(defruledl bidi-display-of-each-segment-of-conversion-atom-list-segments
  (implies (and (bidi-plain-p (conversion-atom-list-code-points atoms) ver)
                (comment-atoms-left-to-right-p atoms ver))
           (equal (bidi-display-of-each-segment
                   (conversion-atom-list-segments atoms)
                   '(:left-to-right)
                   ver)
                  (basic-ordering-display (conversion-atom-list-atoms atoms)
                                          '(:left-to-right)
                                          ver)))
  :induct (len atoms)
  :enable (len
           bidi-display-of-each-segment
           conversion-atom-list-segments
           conversion-atom-list-code-points
           conversion-atom-list-atoms
           comment-atoms-left-to-right-p
           basic-ordering-display
           source-atom-display
           bidi-display-when-plain-at-level-0))


; The text of the line as the text of its segments,
; for the theorem about self-contained segments.

(defruledl conversion-atom-list-code-points-as-flatten
  (equal (conversion-atom-list-code-points atoms)
         (acl2::flatten (conversion-atom-list-segments atoms))))

(defruledl plain-text-display-when-self-contained-atoms-lemma
  (implies (and (bidi-plain-p (conversion-atom-list-code-points atoms) ver)
                (bidi-self-contained-segments-p
                 (conversion-atom-list-segments atoms)
                 ver)
                (comment-atoms-left-to-right-p atoms ver))
           (equal (bidi-display (conversion-atom-list-code-points atoms)
                                '(:left-to-right)
                                ver)
                  (basic-ordering-display (conversion-atom-list-atoms atoms)
                                          '(:left-to-right)
                                          ver)))
  :enable (conversion-atom-list-code-points-as-flatten
           bidi-display-of-each-segment-of-conversion-atom-list-segments)
  :disable flatten-of-conversion-atom-list-segments)

; The same with each comment as an atom of the kind other:
; no condition on the comments is needed.

(defruledl bidi-display-of-each-segment-with-comments-as-other
  (equal (bidi-display-of-each-segment
          (conversion-atom-list-segments atoms)
          '(:left-to-right)
          ver)
         (basic-ordering-display
          (conversion-atom-list-atoms
           (conversion-atom-list-comments-as-other atoms))
          '(:left-to-right)
          ver))
  :induct (len atoms)
  :enable (len
           bidi-display-of-each-segment
           conversion-atom-list-segments
           conversion-atom-list-atoms
           conversion-atom-list-comments-as-other
           basic-ordering-display
           source-atom-display))

(defruledl plain-text-display-with-comments-as-other-lemma
  (implies (and (bidi-plain-p (conversion-atom-list-code-points atoms) ver)
                (bidi-self-contained-segments-p
                 (conversion-atom-list-segments atoms)
                 ver))
           (equal (bidi-display (conversion-atom-list-code-points atoms)
                                '(:left-to-right)
                                ver)
                  (basic-ordering-display
                   (conversion-atom-list-atoms
                    (conversion-atom-list-comments-as-other atoms))
                   '(:left-to-right)
                   ver)))
  :enable (conversion-atom-list-code-points-as-flatten
           bidi-display-of-each-segment-with-comments-as-other)
  :disable flatten-of-conversion-atom-list-segments)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The classes of the characters that the conversion inserts, in every version.

(defrulel classes-of-inserted-characters-at-version-fix
  (b* ((ver (version-fix ver)))
    (and (equal (bidi-class-kind (code-point-bidi-class #x200E ver))
                :left-to-right)
         (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
                :first-strong-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
                :pop-directional-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x202C ver))
                :pop-directional-format)))
  :rule-classes nil
  :enable version-fix-in-terms-of-version-case)

(defrulel classes-of-inserted-characters
  (and (equal (bidi-class-kind (code-point-bidi-class #x200E ver))
              :left-to-right)
       (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
              :first-strong-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
              :pop-directional-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x202C ver))
              :pop-directional-format))
  :use classes-of-inserted-characters-at-version-fix)

;;;;;;;;;;;;;;;;;;;;

; A mark at the start of a text.

(defrulel right-to-left-free-p-of-mark
  (right-to-left-free-p '(#x200E) ver)
  :expand ((right-to-left-free-p '(#x200E) ver))
  :enable right-to-left-code-point-p)

(defrulel right-to-left-free-p-of-cons-of-mark
  (equal (right-to-left-free-p (cons #x200E cps) ver)
         (right-to-left-free-p cps ver))
  :enable right-to-left-code-point-p)

(defrulel bidi-turns-left-to-right-p-of-cons-of-mark
  (bidi-turns-left-to-right-p (cons #x200E cps) ver)
  :expand ((bidi-turns-left-to-right-p (cons #x200E cps) ver)))

(defrulel bidi-attaches-p-of-cons-of-mark
  (not (bidi-attaches-p (cons #x200E cps) ver))
  :enable bidi-attaches-p)

(defrulel atom-needs-mark-after-p-of-cons-of-mark
  (implies (atom-needs-mark-after-p (cons #x200E cps) ver)
           (atom-needs-mark-after-p cps ver))
  :expand ((atom-needs-mark-after-p (cons #x200E cps) ver)))

;;;;;;;;;;;;;;;;;;;;

; An atom that passes the two tests of its start, before a text
; that turns to left to right.

(defrulel bidi-turns-left-to-right-p-of-append-when-not-other-direction
  (implies (and (not (atom-starts-other-direction-p cps ver))
                (bidi-turns-left-to-right-p rest ver))
           (bidi-turns-left-to-right-p (append cps rest) ver))
  :induct (len cps)
  :enable (len
           atom-starts-other-direction-p
           bidi-turns-left-to-right-p))

(defrulel bidi-turns-left-to-right-p-of-nil
  (bidi-turns-left-to-right-p nil ver)
  :enable bidi-turns-left-to-right-p)

(defrulel bidi-attaches-p-of-nil
  (not (bidi-attaches-p nil ver))
  :enable bidi-attaches-p)

(defrulel bidi-turns-left-to-right-p-when-not-other-direction
  (implies (not (atom-starts-other-direction-p cps ver))
           (bidi-turns-left-to-right-p cps ver))
  :induct (len cps)
  :enable (len
           atom-starts-other-direction-p
           bidi-turns-left-to-right-p))

(defrulel bidi-attaches-p-when-not-attached
  (implies (not (atom-starts-attached-p cps ver))
           (not (bidi-attaches-p cps ver)))
  :enable (bidi-attaches-p
           atom-starts-attached-p
           bidi-class-removed-p))

(defrulel bidi-attaches-p-of-append-when-not-attached
  (implies (and (consp cps)
                (not (atom-starts-attached-p cps ver)))
           (not (bidi-attaches-p (append cps rest) ver)))
  :enable (bidi-attaches-p
           atom-starts-attached-p
           bidi-class-removed-p))

;;;;;;;;;;;;;;;;;;;;

; A comment content atom that is plain after the conversion was not changed.

(defrulel plain-text-conversion-of-comment-when-plain
  (implies (bidi-plain-p (plain-text-conversion-of-comment cps close ver) ver)
           (equal (plain-text-conversion-of-comment cps close ver)
                  (code-point-list-fix cps)))
  :enable (plain-text-conversion-of-comment
           bidi-plain-code-point-p
           bidi-class-isolate-formatting-p
           bidi-class-isolate-initiator-p
           bidi-class-removed-p))

;;;;;;;;;;;;;;;;;;;;

; After an atom of a list of regular atoms comes a character
; that is not a paragraph separator, unless the atom is the last.

(defrulel not-paragraph-separator-of-car-when-no-separator
  (implies (and (consp cps)
                (not (has-paragraph-separator-p cps ver)))
           (not (equal (bidi-class-kind (code-point-bidi-class (car cps) ver))
                       :paragraph-separator)))
  :enable has-paragraph-separator-p)

(defrulel car-of-code-points-under-iff
  (implies (and (code-point-listp cps)
                (consp cps))
           (car cps))
  :enable (code-point-listp code-point-p))

(defruledl next-code-point-when-regular
  (implies (and (consp atoms)
                (conversion-atoms-regular-p atoms ver))
           (b* ((next? (conversion-atoms-next-code-point atoms terminator)))
             (and next?
                  (not (equal (bidi-class-kind
                               (code-point-bidi-class next? ver))
                              :paragraph-separator)))))
  :expand ((conversion-atoms-next-code-point atoms terminator)
           (conversion-atoms-regular-p atoms ver))
  :enable conversion-atom-regular-p)

(defrulel not-consp-when-regular-and-not-followed
  (implies (and (conversion-atoms-regular-p atoms ver)
                (b* ((next? (conversion-atoms-next-code-point atoms
                                                              terminator)))
                  (or (not next?)
                      (equal (bidi-class-kind
                              (code-point-bidi-class next? ver))
                             :paragraph-separator))))
           (not (consp atoms)))
  :rule-classes ((:forward-chaining
                  :trigger-terms ((conversion-atoms-next-code-point
                                   atoms
                                   terminator))))
  :enable next-code-point-when-regular)

(defrulel corrected-plain-text-conversion-of-atoms-when-not-consp
  (implies (not (consp atoms))
           (equal (corrected-plain-text-conversion-of-atoms atoms
                                                            terminator
                                                            needs-mark
                                                            marks-only
                                                            ver)
                  (mv nil nil (and needs-mark t))))
  :enable corrected-plain-text-conversion-of-atoms)

;;;;;;;;;;;;;;;;;;;;

; The conditions on the classes of guarded segments, for a list of atoms:
; after each atom with a character from right to left,
; the text turns to left to right and does not start
; with a character that attaches to the atom.

(local
 (defund atoms-classes-guarded-p (atoms ver)
   (or (atom atoms)
       (b* ((cps (source-atom->code-points (conversion-atom->atom (car atoms))))
            (rest (conversion-atom-list-code-points (cdr atoms))))
         (and (or (right-to-left-free-p cps ver)
                  (and (bidi-turns-left-to-right-p rest ver)
                       (not (bidi-attaches-p rest ver))))
              (atoms-classes-guarded-p (cdr atoms) ver))))))

; The loop over the atoms gives those conditions.
; The second conjunct is what makes the induction go through:
; when Needs_LRM is set, the converted atoms turn to left to right
; and do not start with a character that attaches.

(defruledl corrected-conversion-guards-classes
  (b* (((mv error new-atoms &)
        (corrected-plain-text-conversion-of-atoms atoms
                                                  terminator
                                                  needs-mark
                                                  marks-only
                                                  ver))
       (cps (conversion-atom-list-code-points new-atoms)))
    (implies (and (conversion-atoms-regular-p atoms ver)
                  (not error)
                  (bidi-plain-p cps ver)
                  (conversion-atoms-end-right-to-left-p new-atoms ver))
             (and (atoms-classes-guarded-p new-atoms ver)
                  (implies needs-mark
                           (and (bidi-turns-left-to-right-p cps ver)
                                (not (bidi-attaches-p cps ver)))))))
  :induct (corrected-plain-text-conversion-of-atoms atoms
                                                    terminator
                                                    needs-mark
                                                    marks-only
                                                    ver)
  :expand ((:free (needs-mark)
            (corrected-plain-text-conversion-of-atoms atoms
                                                      terminator
                                                      needs-mark
                                                      marks-only
                                                      ver)))
  :enable (corrected-plain-text-conversion-of-atoms
           conversion-atoms-regular-p
           conversion-atom-regular-p
           atoms-classes-guarded-p
           conversion-atoms-end-right-to-left-p
           conversion-atom-list-code-points))

;;;;;;;;;;;;;;;;;;;;

; From the atoms to their segments.

(local
 (defun segments-induction (atoms start)
   (declare (xargs :measure (acl2-count atoms)
                   :hints (("Goal" :in-theory (enable o-p o-finp o< nfix)))))
   (if (consp atoms)
       (segments-induction
        (cdr atoms)
        (+ (nfix start)
           (len (source-atom->code-points
                 (conversion-atom->atom (car atoms))))))
     (list atoms start))))

(defruledl bidi-guarded-segments-from-p-of-conversion-atom-list-segments
  (implies (and (atoms-classes-guarded-p atoms ver)
                (bidi-segments-closed-from-p
                 (conversion-atom-list-segments atoms)
                 start
                 pairs
                 ver))
           (bidi-guarded-segments-from-p (conversion-atom-list-segments atoms)
                                         start
                                         pairs
                                         ver))
  :induct (segments-induction atoms start)
  :expand ((conversion-atom-list-segments atoms)
           (atoms-classes-guarded-p atoms ver)
           (:free (segments)
            (bidi-guarded-segments-from-p segments start pairs ver))
           (:free (segments)
            (bidi-segments-closed-from-p segments start pairs ver))))

(defruledl bidi-self-contained-segments-p-of-conversion-atom-list-segments
  (implies (and (atoms-classes-guarded-p atoms ver)
                (conversion-atoms-brackets-apart-p atoms ver))
           (bidi-self-contained-segments-p
            (conversion-atom-list-segments atoms)
            ver))
  :enable (bidi-self-contained-segments-p
           bidi-guarded-segments-p
           conversion-atoms-brackets-apart-p
           bidi-guarded-segments-from-p-of-conversion-atom-list-segments))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The check of the bracket pairs of a plain line
; and the conditions on the bracket pairs of its atoms as segments.
;
; The check goes through the pairs,
; and finds the atoms of the two brackets of each pair.
; The conditions go through the segments,
; and look at every pair for each segment.
; The two functions below are the two conditions for one pair.

(local
 (define pair-closed-p ((open natp)
                        (close natp)
                        (atoms conversion-atom-listp)
                        (start natp)
                        (ver versionp))
   :returns (yes/no booleanp)
   (b* (((when (endp atoms)) t)
        (cps (source-atom->code-points (conversion-atom->atom (car atoms))))
        (start (lnfix start))
        (end (+ start (len cps))))
     (and (or (right-to-left-free-p cps ver)
              (< open start)
              (<= end open)
              (< close end))
          (pair-closed-p open close (cdr atoms) end ver)))
   :hooks nil))

(local
 (define pair-opened-p ((open natp)
                        (close natp)
                        (atoms conversion-atom-listp)
                        (start natp)
                        (ver versionp))
   :returns (yes/no booleanp)
   (b* (((when (endp atoms)) t)
        (cps (source-atom->code-points (conversion-atom->atom (car atoms))))
        (start (lnfix start))
        (end (+ start (len cps))))
     (and (or (right-to-left-free-p cps ver)
              (< close start)
              (<= end close)
              (<= start open))
          (pair-opened-p open close (cdr atoms) end ver)))
   :hooks nil))

; The conditions for a list of pairs are the conditions for each pair.

(defrulel bidi-segments-closed-from-p-when-not-consp-pairs
  (implies (not (consp pairs))
           (bidi-segments-closed-from-p segments start pairs ver))
  :induct (bidi-segments-closed-from-p segments start pairs ver)
  :enable (bidi-segments-closed-from-p
           bidi-bracket-pairs-closed-p))

(defrulel bidi-segments-opened-from-p-when-not-consp-pairs
  (implies (not (consp pairs))
           (bidi-segments-opened-from-p segments start pairs ver))
  :induct (bidi-segments-opened-from-p segments start pairs ver)
  :enable (bidi-segments-opened-from-p
           bidi-bracket-pairs-opened-p))

(defrulel bidi-segments-closed-from-p-when-consp-pairs
  (implies (and (consp pairs)
                (natp start))
           (equal (bidi-segments-closed-from-p
                   (conversion-atom-list-segments atoms)
                   start
                   pairs
                   ver)
                  (and (pair-closed-p (bracket-pair->open (car pairs))
                                      (bracket-pair->close (car pairs))
                                      atoms
                                      start
                                      ver)
                       (bidi-segments-closed-from-p
                        (conversion-atom-list-segments atoms)
                        start
                        (cdr pairs)
                        ver))))
  :induct (segments-induction atoms start)
  :expand ((conversion-atom-list-segments atoms)
           (:free (open close) (pair-closed-p open close atoms start ver))
           (:free (segments pairs)
            (bidi-segments-closed-from-p segments start pairs ver))
           (:free (end) (bidi-bracket-pairs-closed-p pairs start end)))
  :enable (nfix natp))

(defrulel bidi-segments-opened-from-p-when-consp-pairs
  (implies (and (consp pairs)
                (natp start))
           (equal (bidi-segments-opened-from-p
                   (conversion-atom-list-segments atoms)
                   start
                   pairs
                   ver)
                  (and (pair-opened-p (bracket-pair->open (car pairs))
                                      (bracket-pair->close (car pairs))
                                      atoms
                                      start
                                      ver)
                       (bidi-segments-opened-from-p
                        (conversion-atom-list-segments atoms)
                        start
                        (cdr pairs)
                        ver))))
  :induct (segments-induction atoms start)
  :expand ((conversion-atom-list-segments atoms)
           (:free (open close) (pair-opened-p open close atoms start ver))
           (:free (segments pairs)
            (bidi-segments-opened-from-p segments start pairs ver))
           (:free (end) (bidi-bracket-pairs-opened-p pairs start end)))
  :enable (nfix natp))

; One pair and the segments after its opening bracket,
; or after its closing bracket.

(defrulel pair-closed-p-when-opens-before
  (implies (and (natp start)
                (< open start))
           (pair-closed-p open close atoms start ver))
  :induct (segments-induction atoms start)
  :expand (pair-closed-p open close atoms start ver)
  :enable (nfix natp))

(defrulel pair-opened-p-when-closes-before
  (implies (and (natp start)
                (< close start))
           (pair-opened-p open close atoms start ver))
  :induct (segments-induction atoms start)
  :expand (pair-opened-p open close atoms start ver)
  :enable (nfix natp))

; One pair that opens before the segments and closes in one of them:
; the condition is on the atom of the closing bracket.

(defrulel pair-opened-p-when-opens-before
  (implies (and (natp start)
                (natp close)
                (< open start)
                (<= start close))
           (equal (pair-opened-p open close atoms start ver)
                  (not (position-in-right-to-left-atom-p (- close start)
                                                         atoms
                                                         ver))))
  :induct (segments-induction atoms start)
  :expand ((pair-opened-p open close atoms start ver)
           (:free (position)
            (position-in-right-to-left-atom-p position atoms ver)))
  :enable (nfix natp))

; One pair that opens in a segment:
; the two conditions are on the atoms of the two brackets.

(defrulel pair-closed-p-when-opens-inside
  (implies (and (natp start)
                (natp open)
                (natp close)
                (<= start open)
                (< open close))
           (equal (pair-closed-p open close atoms start ver)
                  (or (positions-in-one-atom-p (- open start)
                                               (- close start)
                                               atoms)
                      (not (position-in-right-to-left-atom-p (- open start)
                                                             atoms
                                                             ver)))))
  :induct (segments-induction atoms start)
  :expand ((pair-closed-p open close atoms start ver)
           (:free (first second)
            (positions-in-one-atom-p first second atoms))
           (:free (position)
            (position-in-right-to-left-atom-p position atoms ver)))
  :enable (nfix natp))

(defrulel pair-opened-p-when-opens-inside
  (implies (and (natp start)
                (natp open)
                (natp close)
                (<= start open)
                (< open close))
           (equal (pair-opened-p open close atoms start ver)
                  (or (positions-in-one-atom-p (- open start)
                                               (- close start)
                                               atoms)
                      (not (position-in-right-to-left-atom-p (- close start)
                                                             atoms
                                                             ver)))))
  :induct (segments-induction atoms start)
  :expand ((pair-opened-p open close atoms start ver)
           (:free (first second)
            (positions-in-one-atom-p first second atoms))
           (:free (position)
            (position-in-right-to-left-atom-p position atoms ver)))
  :enable (nfix natp))

; The opening bracket of a bracket pair is before its closing bracket.

(local
 (define pairs-ordered-p ((pairs bracket-pair-listp))
   :returns (yes/no booleanp)
   (or (endp pairs)
       (and (< (bracket-pair->open (car pairs))
               (bracket-pair->close (car pairs)))
            (pairs-ordered-p (cdr pairs))))
   :hooks nil))

(defruledl pairs-ordered-p-when-bidi-pairs-sound-p
  (implies (bidi-pairs-sound-p pairs classes roles)
           (pairs-ordered-p pairs))
  :induct (len pairs)
  :enable (len
           pairs-ordered-p
           bidi-pairs-sound-p
           bidi-pair-sound-p))

; The rule above has the variables CLASSES and ROLES in its hypothesis only.

(defrulel pairs-ordered-p-of-bidi-bracket-pairs
  (pairs-ordered-p (bidi-bracket-pairs classes roles))
  :enable pairs-ordered-p-when-bidi-pairs-sound-p
  :restrict ((pairs-ordered-p-when-bidi-pairs-sound-p
              ((classes classes) (roles roles)))))

; The check on the atoms of the two brackets of each pair
; is the negation of the two conditions on the segments.

(defruledl directed-pairs-in-right-to-left-atoms-p-of-across-atoms
  (implies (pairs-ordered-p (directed-bracket-pair-list-pairs dpairs))
           (equal (directed-pairs-in-right-to-left-atoms-p
                   (directed-pairs-across-atoms dpairs atoms)
                   atoms
                   ver)
                  (b* ((segments (conversion-atom-list-segments atoms))
                       (pairs (directed-bracket-pair-list-pairs dpairs)))
                    (not (and (bidi-segments-closed-from-p segments
                                                           0
                                                           pairs
                                                           ver)
                              (bidi-segments-opened-from-p segments
                                                           0
                                                           pairs
                                                           ver))))))
  :induct (len dpairs)
  :enable (len
           directed-pairs-across-atoms
           directed-pairs-in-right-to-left-atoms-p
           directed-bracket-pair-list-pairs
           pairs-ordered-p
           fix))

; The type of the result of the search, for the type reasoning.

(defrulel booleanp-of-bidi-bracket-pairs-overflow-p-as-type
  (booleanp (bidi-bracket-pairs-overflow-p classes roles))
  :rule-classes :type-prescription)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection corrected-plain-text-conversion-display
  :parents (corrected-plain-text-conversion)
  :short "A line of source code without explicit directional formatting
          that the conversion with the changes converts without an error
          is displayed as plain text in the basic ordering,
          under conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 5.2] says that a line
     that its algorithm converts without an error
     is displayed as plain text, in a paragraph from left to right,
     in the order of [UTS #55, Section 4.1].
     The five theorems here are about that statement
     for the conversion with the changes
     (see @(see corrected-plain-text-conversion)),
     and for a line that is plain after the conversion
     (see @(tsee bidi-plain-p)):
     it has no explicit directional formatting character,
     no character that rule X9 removes and no paragraph separator.
     A comment content atom of such a line did not get a U+2068,
     so the theorems say nothing of a line
     with a comment that is written from right to left.
     The display is that of @(tsee bidi-display),
     and the order of the specification is the basic ordering
     with the atoms from left to right
     (see @(tsee basic-ordering-display)).")
   (xdoc::ol
    (xdoc::li
     "@('plain-text-display-when-self-contained-atoms')
      is for any plain line, converted or not.
      If its atoms are self-contained segments
      (see @(tsee bidi-self-contained-segments-p)
      and @(tsee conversion-atom-list-segments)),
      and each comment content atom is a paragraph
      from left to right when it is alone
      (see @(tsee comment-atoms-left-to-right-p)),
      the line is displayed in the basic ordering.
      This is the theorem of @(see bidi-self-contained-segments-theorem)
      with the atoms for segments.")
    (xdoc::li
     "@('corrected-plain-text-conversion-gives-self-contained-atoms')
      says that the atoms that the loop over the atoms
      (see @(tsee corrected-plain-text-conversion-of-atoms))
      gives without an error are self-contained segments,
      when the atoms of the line are regular
      (see @(tsee conversion-atoms-regular-p),
      the conditions of @(see plain-text-conversion-idempotence)),
      the converted line is plain,
      each converted atom with a character from right to left
      asks for a mark after it
      (see @(tsee conversion-atoms-end-right-to-left-p)),
      and no bracket of such an atom is paired
      with a bracket of another atom
      (see @(tsee conversion-atoms-brackets-apart-p)).")
    (xdoc::li
     "@('plain-text-display-after-corrected-conversion')
      puts the two together:
      under those conditions the converted line
      is displayed as plain text in the basic ordering.")
    (xdoc::li
     "@('plain-text-bracket-error-p-when-plain')
      says that, for a plain line,
      the check of the bracket pairs that the conversion makes
      (see @(tsee plain-text-bracket-error-p))
      is the negation of the condition on the bracket pairs
      of the second theorem.
      It is disabled.")
    (xdoc::li
     "@('plain-text-display-after-corrected-conversion-of-line')
      is the third theorem for the conversion of a line
      (see @(tsee corrected-plain-text-conversion-of-line)),
      whose error is that of the loop over the atoms
      or that of the check of the bracket pairs.
      With the fourth theorem, the condition on the bracket pairs
      is no longer a hypothesis:
      a line that is converted without an error,
      that is plain after the conversion,
      and each of whose converted atoms with a character
      from right to left asks for a mark after it,
      is displayed as plain text in the basic ordering,
      when its comment content atoms are paragraphs from left to right."))
   (xdoc::p
    "The proof of the second theorem is by induction on the atoms.
     It shows what the variable @('Needs_LRM') of the algorithm stands for:
     when it is set before an atom,
     the converted text from that atom on
     turns to left to right before any other letter or number
     (see @(tsee bidi-turns-left-to-right-p))
     and does not start with a character that attaches
     to the text before it (see @(tsee bidi-attaches-p)),
     because a mark is put there
     or the atom passes the two tests of its start.
     Those are the first two conditions of the guarded segments
     (see @(see bidi-guarded-segments)).")
   (xdoc::p
    "The check of the bracket pairs and the condition
     of the second theorem are stated in two ways.
     The check finds the bracket pairs with the functions
     that follow the algorithm through its isolating run sequences
     (see @(see bidi-bracket-pair-directions)),
     and then goes through the pairs,
     looking for the atoms of the two brackets of each.
     The condition takes the bracket pairs of the line as one sequence,
     and goes through the atoms, looking at every pair for each atom.
     The fourth theorem rests on two facts:
     a plain line is one isolating run sequence,
     whose bracket pairs are those of its characters as they are at first
     (see @(see bidi-plain-bracket-pairs));
     and the opening bracket of a pair is before its closing bracket,
     so that a pair has a bracket in an atom and the other bracket
     outside it exactly when the two brackets are not in the same atom.")
   (xdoc::p
    "Two things are not proved.
     An atom with a character from right to left
     whose last letter is from left to right
     is outside the second theorem,
     and so is every line that is not plain after the conversion.
     The check of the book @('tools/plain-text-conversion-check'),
     which is run by hand, has lines of those kinds."))

  (defrule plain-text-display-when-self-contained-atoms
    (implies (and (bidi-plain-p (conversion-atom-list-code-points atoms) ver)
                  (bidi-self-contained-segments-p
                   (conversion-atom-list-segments atoms)
                   ver)
                  (comment-atoms-left-to-right-p atoms ver))
             (equal (bidi-display (conversion-atom-list-code-points atoms)
                                  (paragraph-direction-left-to-right)
                                  ver)
                    (basic-ordering-display
                     (conversion-atom-list-atoms atoms)
                     (atom-order-left-to-right)
                     ver)))
    :enable plain-text-display-when-self-contained-atoms-lemma)

  (defruled plain-text-display-when-self-contained-atoms-as-other
    (implies (and (bidi-plain-p (conversion-atom-list-code-points atoms) ver)
                  (bidi-self-contained-segments-p
                   (conversion-atom-list-segments atoms)
                   ver))
             (equal (bidi-display (conversion-atom-list-code-points atoms)
                                  (paragraph-direction-left-to-right)
                                  ver)
                    (basic-ordering-display
                     (conversion-atom-list-atoms
                      (conversion-atom-list-comments-as-other atoms))
                     (atom-order-left-to-right)
                     ver)))
    :enable plain-text-display-with-comments-as-other-lemma)

  (defrule corrected-plain-text-conversion-gives-self-contained-atoms
    (b* (((mv error new-atoms &)
          (corrected-plain-text-conversion-of-atoms atoms
                                                    terminator
                                                    needs-mark
                                                    marks-only
                                                    ver)))
      (implies (and (conversion-atoms-regular-p atoms ver)
                    (not error)
                    (bidi-plain-p (conversion-atom-list-code-points new-atoms)
                                  ver)
                    (conversion-atoms-end-right-to-left-p new-atoms ver)
                    (conversion-atoms-brackets-apart-p new-atoms ver))
               (bidi-self-contained-segments-p
                (conversion-atom-list-segments new-atoms)
                ver)))
    :enable (corrected-conversion-guards-classes
             bidi-self-contained-segments-p-of-conversion-atom-list-segments))

  (defrule plain-text-display-after-corrected-conversion
    (b* (((mv error new-atoms &)
          (corrected-plain-text-conversion-of-atoms atoms
                                                    terminator
                                                    needs-mark
                                                    marks-only
                                                    ver)))
      (implies (and (conversion-atoms-regular-p atoms ver)
                    (not error)
                    (bidi-plain-p (conversion-atom-list-code-points new-atoms)
                                  ver)
                    (conversion-atoms-end-right-to-left-p new-atoms ver)
                    (conversion-atoms-brackets-apart-p new-atoms ver)
                    (comment-atoms-left-to-right-p new-atoms ver))
               (equal (bidi-display
                       (conversion-atom-list-code-points new-atoms)
                       (paragraph-direction-left-to-right)
                       ver)
                      (basic-ordering-display
                       (conversion-atom-list-atoms new-atoms)
                       (atom-order-left-to-right)
                       ver))))
    :enable plain-text-display-when-self-contained-atoms-lemma)

  (defruled plain-text-bracket-error-p-when-plain
    (implies (bidi-plain-p (conversion-atom-list-code-points atoms) ver)
             (equal (plain-text-bracket-error-p atoms ver)
                    (not (conversion-atoms-brackets-apart-p atoms ver))))
    :enable (plain-text-bracket-error-p
             plain-text-bracket-overflow-p
             plain-text-directed-bracket-pairs
             conversion-atoms-brackets-apart-p
             bracket-pairs-of-bidi-paragraph-directed-pairs-when-plain
             bidi-paragraph-bracket-overflow-p-when-plain
             directed-pairs-in-right-to-left-atoms-p-of-across-atoms))

  (defrule plain-text-display-after-corrected-conversion-of-line
    (b* (((mv error new-atoms &)
          (corrected-plain-text-conversion-of-line atoms
                                                   terminator
                                                   needs-mark
                                                   marks-only
                                                   ver)))
      (implies (and (conversion-atoms-regular-p atoms ver)
                    (not error)
                    (bidi-plain-p (conversion-atom-list-code-points new-atoms)
                                  ver)
                    (conversion-atoms-end-right-to-left-p new-atoms ver)
                    (comment-atoms-left-to-right-p new-atoms ver))
               (equal (bidi-display
                       (conversion-atom-list-code-points new-atoms)
                       (paragraph-direction-left-to-right)
                       ver)
                      (basic-ordering-display
                       (conversion-atom-list-atoms new-atoms)
                       (atom-order-left-to-right)
                       ver))))
    :enable (corrected-plain-text-conversion-of-line
             plain-text-bracket-error-p-when-plain
             corrected-conversion-guards-classes
             bidi-self-contained-segments-p-of-conversion-atom-list-segments
             plain-text-display-when-self-contained-atoms-lemma)))
