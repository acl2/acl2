; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-bracket-pair-directions")
(include-book "bidi-confinement")

(local (include-book "bidi-guarded-plain"))
(local (include-book "bidi-guarded-brackets"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book proves that, in a plain paragraph,
; the bracket pairs with directions of the book
; bidi-bracket-pair-directions.lisp are the bracket pairs
; of the characters of the paragraph as one isolating run sequence.
; The two theorems are at the end.
;
; The rules of the book bidi-guarded-plain.lisp about a plain paragraph
; after rules X1 to X10: every character at the paragraph embedding level,
; none removed, and one isolating run sequence.

(local
 (in-theory
  (enable
   len-of-flat-lchars
   flat-lchars-of-nfix
   bidi-leveled-char-list-classes-of-flat-lchars
   bidi-leveled-char-list-brackets-of-flat-lchars
   bidi-leveled-chars-of-bidi-explicit-levels-from-when-plain
   bidi-remove-by-x9-of-flat-lchars
   bidi-leveled-char->level-of-bidi-leveled-char-at-of-flat-lchars
   nat-range-when-not-below
   bidi-sequence-from-of-flat-lchars
   bidi-sequence-start-p-of-flat-lchars
   bidi-level-at-of-flat-lchars
   consp-of-nat-range-of-0
   car-of-nat-range-of-0
   bidi-leveled-chars-at-of-nat-range-of-all-of-flat-lchars
   flat-lchars-under-iff)))

;;;;;;;;;;;;;;;;;;;;

(defrulel fix-of-len
  (equal (fix (len x))
         (len x))
  :enable fix)

(defrulel nat-range-of-0-and-len-under-iff
  (iff (nat-range 0 (len x))
       (consp x))
  :expand ((len x)
           (nat-range 0 0)
           (nat-range 0 (+ 1 (len (cdr x)))))
  :enable nfix)

; The positions of a range.

(local
 (defun range-induction (index start)
   (declare (xargs :measure (nfix index)
                   :hints (("Goal" :in-theory (enable o-p o-finp o< nfix)))))
   (if (zp index)
       start
     (range-induction (- index 1) (+ 1 start)))))

(defrulel bidi-position-at-of-nat-range
  (implies (and (natp start)
                (natp end)
                (natp index)
                (< (+ start index) end))
           (equal (bidi-position-at index (nat-range start end))
                  (+ start index)))
  :induct (range-induction index start)
  :expand ((nat-range start end)
           (:free (index a b) (bidi-position-at index (cons a b))))
  :enable (nfix natp fix zp))

; The positions of the characters that rule X9 keeps: all of them.

(defrulel bidi-kept-positions-when-plain
  (implies (and (bidi-plain-class-listp classes)
                (natp position))
           (equal (bidi-kept-positions classes position)
                  (nat-range position (+ position (len classes)))))
  :induct (bidi-kept-positions classes position)
  :enable (bidi-kept-positions
           bidi-plain-class-p
           len
           nfix
           natp
           fix)
  :expand ((:free (end) (nat-range position end))))

(defrulel bidi-position-at-of-nat-range-of-0
  (implies (and (natp n)
                (natp index)
                (< index n))
           (equal (bidi-position-at index (nat-range 0 n))
                  index))
  :enable (fix natp))

; Pairs whose positions are below a number keep their positions
; in the range from 0 to that number.

(local
 (define pairs-below ((pairs bracket-pair-listp) (n natp))
   :returns (yes/no booleanp)
   (or (endp pairs)
       (and (< (bracket-pair->open (car pairs)) (lnfix n))
            (< (bracket-pair->close (car pairs)) (lnfix n))
            (pairs-below (cdr pairs) n)))
   :hooks nil))

(defrulel pairs-below-of-bracket-pair-list-fix
  (equal (pairs-below (bracket-pair-list-fix pairs) n)
         (pairs-below pairs n))
  :induct (len pairs)
  :enable (len pairs-below bracket-pair-list-fix))

(defrulel directed-bracket-pairs-at-of-nat-range
  (implies (and (pairs-below (directed-bracket-pair-list-pairs dpairs) n)
                (natp n))
           (equal (directed-bracket-pairs-at dpairs (nat-range 0 n))
                  (directed-bracket-pair-list-fix dpairs)))
  :induct (len dpairs)
  :enable (len
           pairs-below
           directed-bracket-pair-list-pairs
           directed-bracket-pairs-at
           directed-bracket-pair-list-fix
           nfix
           natp))

(defrulel directed-bracket-pair-list-pairs-of-directed-bracket-pair-list-fix
  (equal (directed-bracket-pair-list-pairs
          (directed-bracket-pair-list-fix dpairs))
         (directed-bracket-pair-list-pairs dpairs)))

; The pairs of rule N0 with their directions are the pairs it is given.

(defrulel directed-bracket-pair-list-pairs-of-bidi-n0-directed-pairs
  (equal (directed-bracket-pair-list-pairs
          (bidi-n0-directed-pairs classes originals pairs sos embedding))
         (bracket-pair-list-fix pairs))
  :induct (bidi-n0-directed-pairs classes originals pairs sos embedding)
  :enable (bidi-n0-directed-pairs
           directed-bracket-pair-list-pairs
           bracket-pair-list-fix))

; The positions of the brackets of a pair are positions of the sequence.

(defrulel bidi-bracket-role-kind-of-nth-when-too-large
  (implies (<= (len roles) (nfix n))
           (equal (bidi-bracket-role-kind (nth n roles))
                  :none))
  :enable (bidi-bracket-role-kind bidi-bracket-role-fix))

(defruledl pairs-below-when-bidi-pairs-sound-p
  (implies (bidi-pairs-sound-p pairs classes roles)
           (pairs-below pairs (len roles)))
  :induct (len pairs)
  :enable (len
           pairs-below
           bidi-pairs-sound-p
           bidi-pair-sound-p
           nfix))

; The rule above has the variable CLASSES in its hypothesis only.

(defrulel pairs-below-of-bidi-bracket-pairs
  (implies (equal n (len roles))
           (pairs-below (bidi-bracket-pairs classes roles) n))
  :enable pairs-below-when-bidi-pairs-sound-p
  :restrict ((pairs-below-when-bidi-pairs-sound-p ((classes classes)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The pairs of the one sequence of a plain paragraph.

(local
 (define up-to-induction (position n)
   (if (< (nfix position) (nfix n))
       (up-to-induction (+ 1 (nfix position)) n)
     nil)
   :measure (nfix (- (nfix n) (nfix position)))
   :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
   :verify-guards nil
   :hooks nil))

(defrulel bidi-directed-pairs-from-of-flat-lchars-and-not-first
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (equal n (len chars))
                (natp position)
                (< 0 position))
           (equal (bidi-directed-pairs-from position
                                            (flat-lchars chars level)
                                            paragraph-level)
                  nil))
  :induct (up-to-induction position n)
  :enable (up-to-induction
           nfix
           natp)
  :expand ((bidi-directed-pairs-from position
                                     (flat-lchars chars level)
                                     paragraph-level)))

(defrulel bidi-bracket-overflow-from-p-of-flat-lchars-and-not-first
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (equal n (len chars))
                (natp position)
                (< 0 position))
           (not (bidi-bracket-overflow-from-p position
                                              (flat-lchars chars level)
                                              paragraph-level)))
  :induct (up-to-induction position n)
  :enable (up-to-induction
           nfix
           natp)
  :expand ((bidi-bracket-overflow-from-p position
                                         (flat-lchars chars level)
                                         paragraph-level)))

(defrulel bidi-directed-pairs-from-of-flat-lchars
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (equal (bidi-directed-pairs-from 0
                                            (flat-lchars chars level)
                                            paragraph-level)
                  (and (consp chars)
                       (bidi-sequence-directed-pairs-at
                        (nat-range 0 (len chars))
                        (flat-lchars chars level)
                        paragraph-level))))
  :expand (bidi-directed-pairs-from 0
                                    (flat-lchars chars level)
                                    paragraph-level)
  :enable len)

(defrulel bidi-bracket-overflow-from-p-of-flat-lchars
  (implies (bidi-plain-class-listp (bidi-char-list-classes chars))
           (equal (bidi-bracket-overflow-from-p 0
                                                (flat-lchars chars level)
                                                paragraph-level)
                  (and (consp chars)
                       (bidi-sequence-bracket-overflow-at-p
                        (nat-range 0 (len chars))
                        (flat-lchars chars level)
                        paragraph-level))))
  :expand (bidi-bracket-overflow-from-p 0
                                        (flat-lchars chars level)
                                        paragraph-level)
  :enable len)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bracket pairs and the search for them, for plain classes.

(defrulel bidi-char-list-classes-when-not-consp
  (implies (not (consp chars))
           (equal (bidi-char-list-classes chars)
                  nil))
  :expand (bidi-char-list-classes chars))

(defrulel bidi-char-list-brackets-when-not-consp
  (implies (not (consp chars))
           (equal (bidi-char-list-brackets chars)
                  nil))
  :expand (bidi-char-list-brackets chars))

(defrulel bracket-pairs-of-bidi-paragraph-directed-pairs-when-plain-classes
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (bidi-roles-neutral-p (bidi-char-list-brackets chars)
                                      (bidi-char-list-classes chars)))
           (equal (directed-bracket-pair-list-pairs
                   (bidi-paragraph-directed-pairs chars level))
                  (bidi-bracket-pairs (bidi-char-list-classes chars)
                                      (bidi-char-list-brackets chars))))
  :enable (bidi-paragraph-directed-pairs
           bidi-explicit-levels
           bidi-sequence-directed-pairs-at
           bidi-sequence-directed-pairs))

(defrulel bidi-paragraph-bracket-overflow-p-when-plain-classes
  (implies (and (bidi-plain-class-listp (bidi-char-list-classes chars))
                (bidi-roles-neutral-p (bidi-char-list-brackets chars)
                                      (bidi-char-list-classes chars)))
           (equal (bidi-paragraph-bracket-overflow-p chars level)
                  (bidi-bracket-pairs-overflow-p
                   (bidi-char-list-classes chars)
                   (bidi-char-list-brackets chars))))
  :enable (bidi-paragraph-bracket-overflow-p
           bidi-explicit-levels
           bidi-sequence-bracket-overflow-at-p))

;;;;;;;;;;;;;;;;;;;;

; The characters of a list of plain code points.

(defrulel bidi-plain-class-listp-of-classes-of-code-points
  (implies (bidi-plain-p cps ver)
           (bidi-plain-class-listp
            (bidi-char-list-classes (code-points-to-bidi-chars cps ver))))
  :induct (len cps)
  :enable (len
           bidi-char-list-classes
           code-points-to-bidi-chars
           code-point-bidi-char
           bidi-plain-code-point-p
           bidi-plain-class-p))

(defrulel bidi-roles-neutral-p-of-code-points-to-bidi-chars
  (bidi-roles-neutral-p
   (bidi-char-list-brackets (code-points-to-bidi-chars cps ver))
   (bidi-char-list-classes (code-points-to-bidi-chars cps ver)))
  :induct (len cps)
  :enable (len
           bidi-roles-neutral-p
           bidi-char-list-brackets
           bidi-char-list-classes
           code-points-to-bidi-chars
           code-point-bidi-char))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-plain-bracket-pairs
  :parents (bidi-bracket-pair-directions)
  :short "In a plain paragraph, the bracket pairs with directions
          are the bracket pairs of the characters of the paragraph
          taken as one isolating run sequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "A plain paragraph (see @(tsee bidi-plain-p)) has
     no explicit directional formatting character,
     no character that rule X9 removes and no paragraph separator.
     So rules X1 to X8 put every character
     at the paragraph embedding level, rule X9 removes none,
     and the paragraph is one isolating run sequence [UAX #9, BD13].
     A paired bracket has the class @('ON')
     (see @(see bidi-brackets-are-neutral)),
     which rules W1 to W7 do not change,
     so the bracket pairs that rule N0 finds
     are those of the characters as they are at first [UAX #9, BD16].")
   (xdoc::ul
    (xdoc::li
     "@('bracket-pairs-of-bidi-paragraph-directed-pairs-when-plain'):
      the pairs of @(tsee bidi-paragraph-directed-pairs),
      without their directions
      (see @(tsee directed-bracket-pair-list-pairs)),
      are the pairs that @(tsee bidi-bracket-pairs) finds
      in the classes and the bracket roles of the characters.")
    (xdoc::li
     "@('bidi-paragraph-bracket-overflow-p-when-plain'):
      the search gives up in the paragraph
      (see @(tsee bidi-paragraph-bracket-overflow-p))
      exactly when it gives up on those classes and roles
      (see @(tsee bidi-bracket-pairs-overflow-p))."))
   (xdoc::p
    "The two theorems hold at any paragraph embedding level.
     They are disabled."))

  (defruled bracket-pairs-of-bidi-paragraph-directed-pairs-when-plain
    (implies (bidi-plain-p cps ver)
             (b* ((chars (code-points-to-bidi-chars cps ver)))
               (equal (directed-bracket-pair-list-pairs
                       (bidi-paragraph-directed-pairs chars level))
                      (bidi-bracket-pairs (bidi-char-list-classes chars)
                                          (bidi-char-list-brackets chars))))))

  (defruled bidi-paragraph-bracket-overflow-p-when-plain
    (implies (bidi-plain-p cps ver)
             (b* ((chars (code-points-to-bidi-chars cps ver)))
               (equal (bidi-paragraph-bracket-overflow-p chars level)
                      (bidi-bracket-pairs-overflow-p
                       (bidi-char-list-classes chars)
                       (bidi-char-list-brackets chars)))))))
