; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-reordering")

(local (include-book "bidi-rearrangement"))

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-boundary-neutrals
  :parents (bidirectional-algorithm)
  :short "The characters of the bidirectional class @('BN')
          do not change the levels or the order of display
          of the other characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bidirectional class @('BN') (Boundary Neutral) has
     U+200C ZERO WIDTH NON-JOINER and U+200D ZERO WIDTH JOINER,
     among other characters.
     Rule X9 of the Unicode Bidirectional Algorithm
     removes the characters of that class from the text,
     with the characters that start or end an embedding or an override
     [UAX #9, rule X9]:
     they get no level and the order of display does not have them
     (see @(tsee bidi-class-removed-p)).")
   (xdoc::p
    "The rules that come before rule X9 see those characters:
     rules P2 and P3 go through the text
     to find the first character with a strong direction,
     and rules X1 to X8 go through it
     to give each character its explicit embedding level.
     The theorems of this book say that
     a character of the class @('BN') changes nothing there
     (see @(tsee bidi-boundary-neutrals-theorems)).
     For a paragraph,
     and for the same paragraph without its characters of that class
     (see @(tsee bidi-remove-boundary-neutrals)):")
   (xdoc::ul
    (xdoc::li
     "The paragraph embedding level is the same.")
    (xdoc::li
     "Each character that is not of the class @('BN')
      has the same level in both
      (see @(tsee bidi-restore-boundary-neutrals)).")
    (xdoc::li
     "The characters are displayed in the same order:
      the order of display of the paragraph is
      the order of display of the shorter paragraph,
      with each position replaced by the position
      of the same character in the paragraph
      (see @(tsee bidi-positions-without-boundary-neutrals)
      and @(tsee bidi-original-positions))."))
   (xdoc::p
    "The same holds for a text of several paragraphs,
     and for a list of code points in a version of Unicode
     (see @(tsee bidi-remove-boundary-neutral-code-points)).")
   (xdoc::p
    "The theorems are about the class @('BN') alone.
     The other characters that rule X9 removes
     change the embedding levels of the characters that follow them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-remove-boundary-neutrals ((chars bidi-char-listp))
  :returns (new-chars bidi-char-listp)
  :short "A list of characters without those of the class @('BN')."
  (cond ((endp chars) nil)
        ((equal (bidi-class-kind (bidi-char->class (car chars)))
                :boundary-neutral)
         (bidi-remove-boundary-neutrals (cdr chars)))
        (t (cons (bidi-char-fix (car chars))
                 (bidi-remove-boundary-neutrals (cdr chars)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-remove-boundary-neutral-code-points ((cps code-point-listp)
                                                  (ver versionp))
  :returns (new-cps code-point-listp)
  :short "A list of code points without those
          of the bidirectional class @('BN'), in a version of Unicode."
  (cond ((endp cps) nil)
        ((equal (bidi-class-kind (code-point-bidi-class (car cps) ver))
                :boundary-neutral)
         (bidi-remove-boundary-neutral-code-points (cdr cps) ver))
        (t (cons (code-point-fix (car cps))
                 (bidi-remove-boundary-neutral-code-points (cdr cps) ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-restore-boundary-neutrals ((chars bidi-char-listp)
                                        (levels bidi-level-option-listp))
  :returns (all-levels bidi-level-option-listp)
  :short "The levels of the characters of a text,
          from the levels of its characters
          that are not of the class @('BN')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the text.
     The second is a list of levels, one for each character
     of the text without its characters of the class @('BN')
     (see @(tsee bidi-remove-boundary-neutrals)).
     The result has an element for each character of the text:
     @('nil') for a character of the class @('BN'),
     which has no level because rule X9 removes it,
     and for each other character the next element of the list."))
  (b* (((when (endp chars)) nil)
       (levels (bidi-level-option-list-fix levels)))
    (if (equal (bidi-class-kind (bidi-char->class (car chars)))
               :boundary-neutral)
        (cons nil
              (bidi-restore-boundary-neutrals (cdr chars) levels))
      (cons (car levels)
            (bidi-restore-boundary-neutrals (cdr chars) (cdr levels)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-positions-without-boundary-neutrals ((chars bidi-char-listp)
                                                  (position natp))
  :returns (positions nat-listp)
  :short "The positions of the characters of a text
          that are not of the class @('BN'), in the order of the text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the list of the characters of the text
     from a position on, and the second is that position:
     0 for a whole text.
     The element of the result at position @('i') is
     the position in the text of the character
     that is at position @('i') in the text
     without its characters of the class @('BN')
     (see @(tsee bidi-remove-boundary-neutrals))."))
  (b* (((when (endp chars)) nil)
       (position (lnfix position))
       (rest (bidi-positions-without-boundary-neutrals (cdr chars)
                                                       (+ 1 position))))
    (if (equal (bidi-class-kind (bidi-char->class (car chars)))
               :boundary-neutral)
        rest
      (cons position rest)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-original-positions ((positions nat-listp) (kept nat-listp))
  :returns (original-positions nat-listp)
  :short "The positions in a text of the characters that are
          at a list of positions in the text without some characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second argument gives, for each position of the shorter text,
     the position of the same character in the text
     (see @(tsee bidi-positions-without-boundary-neutrals)).
     The result has, for each position of the first argument,
     the element of the second argument at that position,
     and 0 if the second argument has no element there."))
  (if (endp positions)
      nil
    (cons (nfix (nth (lnfix (car positions)) (nat-list-fix kept)))
          (bidi-original-positions (cdr positions) kept)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-boundary-neutrals-theorems
  :short "The characters of the class @('BN') do not change
          the paragraph embedding level, the levels of the other characters
          or their order of display."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems
     @('bidi-paragraph-embedding-level-of-bidi-remove-boundary-neutrals'),
     @('bidi-paragraph-levels-in-terms-of-bidi-remove-boundary-neutrals') and
     @('bidi-paragraph-order-in-terms-of-bidi-remove-boundary-neutrals')
     are about a paragraph.
     The theorems
     @('bidi-levels-of-chars-in-terms-of-bidi-remove-boundary-neutrals') and
     @('bidi-order-of-chars-in-terms-of-bidi-remove-boundary-neutrals')
     are about a text of any number of paragraphs,
     and the last two theorems of the section
     say the same of a list of code points.")
   (xdoc::p
    "The theorem
     @('bidi-order-of-part-in-terms-of-bidi-remove-boundary-neutrals')
     is the same fact for a text that is a part of a longer one.
     The argument @('offset') of @(tsee bidi-order-of-chars)
     is the number of characters before the text,
     so that the positions of the result are positions in the longer text.
     The lists @('prefix') and @('suffix') are any two lists:
     the positions of the order of the shorter text
     start at the length of @('prefix'),
     and the kept positions of the text
     are between the two lists.")
   (xdoc::p
    "The other theorems of the section are rules
     about the functions of this book,
     which the proofs of this book and of other books use."))

  (local (in-theory (enable fix)))

  (defrulel nfix-when-natp-local
    (implies (natp x)
             (equal (nfix x) x))
    :enable nfix)

  (local (in-theory (enable bidi-remove-boundary-neutrals
                            bidi-restore-boundary-neutrals
                            bidi-positions-without-boundary-neutrals
                            bidi-original-positions)))

  ;;;;;;;;;;;;;;;;;;;; rules P2 and P3, X1 to X9

  (defrulel bidi-char-list-classes-of-cons
    (equal (bidi-char-list-classes (cons a x))
           (cons (bidi-char->class a)
                 (bidi-char-list-classes x)))
    :enable bidi-char-list-classes)

  (defrulel bidi-char-list-classes-when-not-consp
    (implies (not (consp x))
             (equal (bidi-char-list-classes x) nil))
    :enable bidi-char-list-classes)

  (local
   (defun first-strong-induction (chars depth)
     (if (endp chars)
         depth
       (list (first-strong-induction (cdr chars) (+ 1 (nfix depth)))
             (first-strong-induction (cdr chars) (- (nfix depth) 1))
             (first-strong-induction (cdr chars) 0)
             (first-strong-induction (cdr chars) (nfix depth))
             (first-strong-induction (cdr chars) depth)))))

  (defruledl bidi-first-strong-of-bidi-remove-boundary-neutrals-when-natp
    (implies (natp depth)
             (equal (bidi-first-strong
                     (bidi-char-list-classes
                      (bidi-remove-boundary-neutrals chars))
                     depth
                     in-isolate)
                    (bidi-first-strong (bidi-char-list-classes chars)
                                       depth
                                       in-isolate)))
    :induct (first-strong-induction chars depth)
    :enable (bidi-class-isolate-initiator-p bidi-class-strong-p nfix natp)
    :disable (bidi-class-fix-when-left-to-right
              bidi-class-fix-when-right-to-left
              bidi-class-fix-when-arabic-letter)
    :expand ((bidi-char-list-classes chars)
             (:free (a b d i) (bidi-first-strong (cons a b) d i))))

  (defrulel bidi-first-strong-of-bidi-remove-boundary-neutrals
    (equal (bidi-first-strong
            (bidi-char-list-classes (bidi-remove-boundary-neutrals chars))
            depth
            in-isolate)
           (bidi-first-strong (bidi-char-list-classes chars) depth in-isolate))
    :use (:instance bidi-first-strong-of-bidi-remove-boundary-neutrals-when-natp
                    (depth (nfix depth)))
    :disable bidi-remove-boundary-neutrals)

  (defrulel bidi-explicit-step-of-bidi-remove-boundary-neutrals
    (equal (bidi-explicit-step
            class
            (bidi-char-list-classes (bidi-remove-boundary-neutrals chars))
            st
            paragraph-level)
           (bidi-explicit-step class
                               (bidi-char-list-classes chars)
                               st
                               paragraph-level))
    :enable (bidi-explicit-step bidi-first-strong-level))

  (local
   (defun explicit-induction (chars st paragraph-level)
     (if (endp chars)
         (list st paragraph-level)
       (mv-let (level class new-st)
         (bidi-explicit-step (bidi-char->class (car chars))
                             (bidi-char-list-classes (cdr chars))
                             st
                             paragraph-level)
         (declare (ignore level class))
         (explicit-induction (cdr chars) new-st paragraph-level)))))

  (defrulel bidi-explicit-step-when-boundary-neutral
    (implies (equal (bidi-class-kind class) :boundary-neutral)
             (equal (mv-nth 2
                            (bidi-explicit-step class rest st paragraph-level))
                    (explicit-state-fix st)))
    :enable bidi-explicit-step)

  ; The characters that rule X9 leaves, with their explicit levels,
  ; are the same with and without the characters of class BN.
  (defrulel bidi-remove-by-x9-of-bidi-remove-boundary-neutrals
    (b* ((stripped (bidi-remove-boundary-neutrals chars))
         ((mv levels1 classes1)
          (bidi-explicit-levels-from (bidi-char-list-classes stripped)
                                     st
                                     paragraph-level))
         ((mv levels2 classes2)
          (bidi-explicit-levels-from (bidi-char-list-classes chars)
                                     st
                                     paragraph-level)))
      (equal (bidi-remove-by-x9 (bidi-leveled-chars stripped levels1 classes1))
             (bidi-remove-by-x9 (bidi-leveled-chars chars levels2 classes2))))
    :induct (explicit-induction chars st paragraph-level)
    :enable (bidi-leveled-chars bidi-remove-by-x9 bidi-class-removed-p)
    :expand ((bidi-char-list-classes chars)
             (:free (a b)
              (bidi-explicit-levels-from (cons a b) st paragraph-level))
             (:free (st) (bidi-explicit-levels-from nil st paragraph-level))))

  ;;;;;;;;;;;;;;;;;;;; the levels of a paragraph

  (defrulel bidi-expand-levels-of-bidi-remove-boundary-neutrals
    (equal (bidi-restore-boundary-neutrals
            chars
            (bidi-expand-levels
             (bidi-char-list-classes (bidi-remove-boundary-neutrals chars))
             levels))
           (bidi-expand-levels (bidi-char-list-classes chars) levels))
    :induct (expand-induction chars levels)
    :enable (bidi-expand-levels bidi-class-removed-p)
    :expand ((bidi-char-list-classes chars))
    :prep-lemmas
    ((defun expand-induction (chars levels)
       (cond ((endp chars) levels)
             ((bidi-class-removed-p (bidi-char->class (car chars)))
              (expand-induction (cdr chars) levels))
             (t (list (expand-induction (cdr chars) (cdr levels))
                      (expand-induction (cdr chars) nil)))))))

  (defrule bidi-paragraph-embedding-level-of-bidi-remove-boundary-neutrals
    (equal (bidi-paragraph-embedding-level
            (bidi-remove-boundary-neutrals chars)
            direction)
           (bidi-paragraph-embedding-level chars direction))
    :enable (bidi-paragraph-embedding-level bidi-first-strong-level))

  (defruled bidi-paragraph-levels-in-terms-of-bidi-remove-boundary-neutrals
    (equal (bidi-paragraph-levels chars paragraph-level)
           (bidi-restore-boundary-neutrals
            chars
            (bidi-paragraph-levels (bidi-remove-boundary-neutrals chars)
                                   paragraph-level)))
    :enable (bidi-paragraph-levels bidi-explicit-levels)
    :disable (bidi-remove-boundary-neutrals bidi-restore-boundary-neutrals))

  ;;;;;;;;;;;;;;;;;;;; rule L2

  (defrule len-of-bidi-positions-without-boundary-neutrals
    (equal (len (bidi-positions-without-boundary-neutrals chars position))
           (len (bidi-remove-boundary-neutrals chars)))
    :induct (bidi-positions-without-boundary-neutrals chars position)
    :enable len)

  ; The items of a list of levels, at the positions of a list.
  (local
   (defun items-renumber (levels kept)
     (cond ((endp levels) nil)
           ((acl2::maybe-natp-fix (car levels))
            (cons (make-bidi-display-item
                   :position (nfix (car kept))
                   :level (acl2::maybe-natp-fix (car levels)))
                  (items-renumber (cdr levels) (cdr kept))))
           (t (items-renumber (cdr levels) (cdr kept))))))

  ; Items whose positions are replaced by the elements of a table
  ; at those positions.
  (local
   (defun items-with-table (items table)
     (if (endp items)
         nil
       (cons (make-bidi-display-item
              :position (nfix (nth (bidi-display-item->position (car items))
                                   table))
              :level (bidi-display-item->level (car items)))
             (items-with-table (cdr items) table)))))

  (local
   (defun restore-induction (chars levels position)
     (cond ((endp chars) (list levels position))
           ((equal (bidi-class-kind (bidi-char->class (car chars)))
                   :boundary-neutral)
            (restore-induction (cdr chars) levels (+ 1 (nfix position))))
           (t (restore-induction (cdr chars)
                                 (cdr levels)
                                 (+ 1 (nfix position)))))))

  (defrulel bidi-display-items-of-bidi-restore-boundary-neutrals
    (implies (equal (len levels) (len (bidi-remove-boundary-neutrals chars)))
             (equal (bidi-display-items
                     (bidi-restore-boundary-neutrals chars levels)
                     position)
                    (items-renumber
                     levels
                     (bidi-positions-without-boundary-neutrals chars
                                                               position))))
    :induct (restore-induction chars levels position)
    :enable (len bidi-display-items)
    :expand ((items-renumber
              levels
              (bidi-positions-without-boundary-neutrals chars position))))

  (defruledl nthcdr-of-+-of-1
    (implies (natp a)
             (equal (nthcdr (+ 1 a) l)
                    (cdr (nthcdr a l))))
    :induct (nthcdr a l)
    :enable (nthcdr natp))

  (defrulel items-with-table-of-bidi-display-items
    (implies (natp position)
             (equal (items-with-table (bidi-display-items levels position)
                                      table)
                    (items-renumber levels (nthcdr position table))))
    :induct (bidi-display-items levels position)
    :enable (bidi-display-items nthcdr-of-+-of-1)
    :expand ((:free (kept) (items-renumber levels kept))))

  (defrulel items-with-table-of-append
    (equal (items-with-table (append x y) table)
           (append (items-with-table x table)
                   (items-with-table y table)))
    :induct (len x)
    :enable (len append))

  (defrulel items-with-table-of-bidi-display-item-list-fix
    (equal (items-with-table (bidi-display-item-list-fix items) table)
           (items-with-table items table))
    :induct (len items)
    :enable (len bidi-display-item-list-fix))

  (defrulel bidi-display-item-listp-of-items-with-table
    (bidi-display-item-listp (items-with-table items table))
    :induct (len items)
    :enable len)

  (defrulel bidi-reverse-runs-of-items-with-table
    (equal (bidi-reverse-runs (items-with-table items table)
                              level
                              (items-with-table run table))
           (items-with-table (bidi-reverse-runs items level run) table))
    :induct (bidi-reverse-runs items level run)
    :enable bidi-reverse-runs)

  (defrulel bidi-reverse-runs-of-items-with-table-and-nil
    (equal (bidi-reverse-runs (items-with-table items table) level nil)
           (items-with-table (bidi-reverse-runs items level nil) table))
    :use (:instance bidi-reverse-runs-of-items-with-table (run nil))
    :disable bidi-reverse-runs-of-items-with-table)

  (defrulel bidi-reorder-items-of-items-with-table
    (equal (bidi-reorder-items (items-with-table items table) level lowest)
           (items-with-table (bidi-reorder-items items level lowest) table))
    :induct (bidi-reorder-items items level lowest)
    :enable bidi-reorder-items)

  (defrulel bidi-lowest-odd-level-of-items-with-table
    (equal (bidi-lowest-odd-level (items-with-table items table))
           (bidi-lowest-odd-level items))
    :induct (len items)
    :enable (len bidi-lowest-odd-level))

  (defrulel bidi-highest-level-of-items-with-table
    (equal (bidi-highest-level (items-with-table items table))
           (bidi-highest-level items))
    :induct (len items)
    :enable (len bidi-highest-level))

  (defrulel bidi-display-item-list-positions-of-items-with-table
    (equal (bidi-display-item-list-positions (items-with-table items table))
           (bidi-original-positions (bidi-display-item-list-positions items)
                                    table))
    :induct (len items)
    :enable (len bidi-display-item-list-positions))

  (defruled bidi-order-of-levels-of-bidi-restore-boundary-neutrals
    (implies (equal (len levels) (len (bidi-remove-boundary-neutrals chars)))
             (equal (bidi-order-of-levels
                     (bidi-restore-boundary-neutrals chars levels))
                    (bidi-original-positions
                     (bidi-order-of-levels levels)
                     (bidi-positions-without-boundary-neutrals chars 0))))
    :enable bidi-order-of-levels
    :disable (items-with-table-of-bidi-display-items
              bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions)
    :use (:instance items-with-table-of-bidi-display-items
                    (position 0)
                    (table (bidi-positions-without-boundary-neutrals chars 0))))

  (defruled bidi-paragraph-order-in-terms-of-bidi-remove-boundary-neutrals
    (equal (bidi-paragraph-order chars paragraph-level)
           (bidi-original-positions
            (bidi-paragraph-order (bidi-remove-boundary-neutrals chars)
                                  paragraph-level)
            (bidi-positions-without-boundary-neutrals chars 0)))
    :enable (bidi-paragraph-order
             bidi-order-of-levels-of-bidi-restore-boundary-neutrals)
    :disable (bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions)
    :use bidi-paragraph-levels-in-terms-of-bidi-remove-boundary-neutrals)

  ;;;;;;;;;;;;;;;;;;;; bounds on the positions of an order

  (local
   (defun below-p (positions bound)
     (or (atom positions)
         (and (< (car positions) bound)
              (below-p (cdr positions) bound)))))

  (local
   (defun below-witness (positions bound)
     (cond ((atom positions) 0)
           ((< (car positions) bound)
            (below-witness (cdr positions) bound))
           (t (car positions)))))

  (defrulel below-p-by-witness
    (implies (not (below-p positions bound))
             (and (member-equal (below-witness positions bound) positions)
                  (not (< (below-witness positions bound) bound))))
    :rule-classes nil
    :induct (below-p positions bound))

  (defrulel upper-bound-when-member-equal-of-bidi-positions-with-level
    (implies (and (member-equal x (bidi-positions-with-level levels position))
                  (natp position))
             (< x (+ position (len levels))))
    :rule-classes nil
    :induct (bidi-positions-with-level levels position)
    :enable (bidi-positions-with-level len))

  (defrulel below-p-of-bidi-paragraph-order
    (below-p (bidi-paragraph-order chars paragraph-level) (len chars))
    :use ((:instance below-p-by-witness
                     (positions (bidi-paragraph-order chars paragraph-level))
                     (bound (len chars)))
          (:instance upper-bound-when-member-equal-of-bidi-positions-with-level
                     (x (below-witness
                         (bidi-paragraph-order chars paragraph-level)
                         (len chars)))
                     (levels (bidi-paragraph-levels chars paragraph-level))
                     (position 0))))

  ;;;;;;;;;;;;;;;;;;;; the original positions

  (defrule bidi-original-positions-when-not-consp
    (implies (not (consp positions))
             (equal (bidi-original-positions positions kept)
                    nil)))

  (defrule bidi-original-positions-of-append
    (equal (bidi-original-positions (append x y) kept)
           (append (bidi-original-positions x kept)
                   (bidi-original-positions y kept)))
    :induct (len x)
    :enable (len append))

  (defrulel nth-of-nat-list-fix-of-append-when-below
    (implies (< (nfix n) (len x))
             (equal (nth n (nat-list-fix (append x y)))
                    (nth n (nat-list-fix x))))
    :induct (nth n x)
    :enable (nth len append nat-list-fix))

  (defrulel nth-of-nat-list-fix-of-append-of-len
    (implies (natp n)
             (equal (nth (+ n (len x)) (nat-list-fix (append x y)))
                    (nth n (nat-list-fix y))))
    :induct (len x)
    :enable (nth len append nat-list-fix))

  (defrulel bidi-original-positions-of-append-when-below-p
    (implies (and (below-p positions (len x))
                  (nat-listp positions))
             (equal (bidi-original-positions positions (append x y))
                    (bidi-original-positions positions x)))
    :induct (len positions)
    :enable (len nat-listp))

  (defrulel bidi-original-positions-of-nat-list-add-of-len
    (equal (bidi-original-positions (nat-list-add positions (len x))
                                    (append x y))
           (bidi-original-positions positions y))
    :induct (len positions)
    :enable (len nat-list-add))

  (defruledl bidi-positions-without-boundary-neutrals-of-+
    (implies (and (natp a)
                  (natp b))
             (equal (bidi-positions-without-boundary-neutrals chars (+ a b))
                    (nat-list-add
                     (bidi-positions-without-boundary-neutrals chars a)
                     b)))
    :induct (bidi-positions-without-boundary-neutrals chars a)
    :enable (nat-list-add nfix))

  (defruledl bidi-positions-without-boundary-neutrals-in-terms-of-zero
    (implies (and (syntaxp (not (equal position ''0)))
                  (natp position))
             (equal (bidi-positions-without-boundary-neutrals chars position)
                    (nat-list-add
                     (bidi-positions-without-boundary-neutrals chars 0)
                     position)))
    :use (:instance bidi-positions-without-boundary-neutrals-of-+
                    (a 0)
                    (b position))
    :disable bidi-positions-without-boundary-neutrals)

  (defrulel nth-of-nat-list-add-when-below
    (implies (< (nfix n) (len x))
             (equal (nth n (nat-list-add x offset))
                    (+ (nfix (nth n x)) (nfix offset))))
    :induct (nth n x)
    :enable (nth len nat-list-add))

  (defrulel nat-list-fix-of-nat-list-add
    (equal (nat-list-fix (nat-list-add x offset))
           (nat-list-add x offset)))

  (defrulel len-of-nat-list-add
    (equal (len (nat-list-add x offset))
           (len x))
    :induct (len x)
    :enable (len nat-list-add))

  (defruledl bidi-original-positions-of-nat-list-add-kept
    (implies (and (below-p positions (len kept))
                  (nat-listp positions))
             (equal (bidi-original-positions positions
                                             (nat-list-add kept offset))
                    (nat-list-add (bidi-original-positions positions kept)
                                  offset)))
    :induct (len positions)
    :enable (len nat-listp nat-list-add))

  ;;;;;;;;;;;;;;;;;;;; the paragraphs of a text

  (defrule bidi-remove-boundary-neutrals-of-append
    (equal (bidi-remove-boundary-neutrals (append x y))
           (append (bidi-remove-boundary-neutrals x)
                   (bidi-remove-boundary-neutrals y)))
    :induct (len x)
    :enable (len append))

  (defrulel bidi-paragraph-length-of-bidi-remove-boundary-neutrals
    (equal (bidi-paragraph-length (bidi-remove-boundary-neutrals chars))
           (len (bidi-remove-boundary-neutrals
                 (take (bidi-paragraph-length chars) chars))))
    :induct (bidi-paragraph-length chars)
    :enable (bidi-paragraph-length take len))

  (local
   (defun take-induction (n chars)
     (if (or (zp n) (endp chars))
         nil
       (take-induction (- n 1) (cdr chars)))))

  (defrulel take-of-bidi-remove-boundary-neutrals
    (implies (<= (nfix n) (len chars))
             (equal (take (len (bidi-remove-boundary-neutrals (take n chars)))
                          (bidi-remove-boundary-neutrals chars))
                    (bidi-remove-boundary-neutrals (take n chars))))
    :induct (take-induction n chars)
    :enable (take len nfix zp))

  (defrulel nthcdr-of-bidi-remove-boundary-neutrals
    (implies (<= (nfix n) (len chars))
             (equal (nthcdr (len (bidi-remove-boundary-neutrals (take n chars)))
                            (bidi-remove-boundary-neutrals chars))
                    (bidi-remove-boundary-neutrals (nthcdr n chars))))
    :induct (take-induction n chars)
    :enable (take nthcdr len nfix zp))

  (defrulel bidi-remove-boundary-neutrals-of-take-when-not-consp
    (implies (and (not (consp (bidi-remove-boundary-neutrals chars)))
                  (<= (nfix n) (len chars)))
             (equal (bidi-remove-boundary-neutrals (take n chars))
                    nil))
    :induct (take-induction n chars)
    :enable (take len nfix zp))

  (defrulel bidi-remove-boundary-neutrals-of-nthcdr-when-not-consp
    (implies (not (consp (bidi-remove-boundary-neutrals chars)))
             (equal (bidi-remove-boundary-neutrals (nthcdr n chars))
                    nil))
    :induct (take-induction n chars)
    :enable (nthcdr len nfix zp))

  (defrulel bidi-paragraph-levels-of-nil
    (equal (bidi-paragraph-levels nil paragraph-level)
           nil)
    :use (:instance len-of-bidi-paragraph-levels (chars nil))
    :disable len-of-bidi-paragraph-levels
    :enable len)

  (defrulel bidi-restore-boundary-neutrals-of-append
    (implies (equal (len levels1) (len (bidi-remove-boundary-neutrals chars1)))
             (equal (bidi-restore-boundary-neutrals (append chars1 chars2)
                                                    (append levels1 levels2))
                    (append (bidi-restore-boundary-neutrals chars1 levels1)
                            (bidi-restore-boundary-neutrals chars2 levels2))))
    :induct (restore-induction chars1 levels1 0)
    :enable (len append))

  (defruledl bidi-restore-boundary-neutrals-of-take-and-nthcdr
    (implies (and (<= (nfix n) (len chars))
                  (equal (len levels1)
                         (len (bidi-remove-boundary-neutrals (take n chars)))))
             (equal (append (bidi-restore-boundary-neutrals (take n chars)
                                                            levels1)
                            (bidi-restore-boundary-neutrals (nthcdr n chars)
                                                            levels2))
                    (bidi-restore-boundary-neutrals chars
                                                    (append levels1 levels2))))
    :use (:instance bidi-restore-boundary-neutrals-of-append
                    (chars1 (take n chars))
                    (chars2 (nthcdr n chars)))
    :disable (bidi-restore-boundary-neutrals-of-append
              bidi-restore-boundary-neutrals
              bidi-remove-boundary-neutrals))

  (defrulel bidi-restore-boundary-neutrals-of-bidi-paragraph-levels
    (equal (bidi-restore-boundary-neutrals
            chars
            (bidi-paragraph-levels (bidi-remove-boundary-neutrals chars)
                                   paragraph-level))
           (bidi-paragraph-levels chars paragraph-level))
    :use bidi-paragraph-levels-in-terms-of-bidi-remove-boundary-neutrals
    :disable (bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals))

  ; The levels of a text without its characters of class BN,
  ; in terms of the first paragraph of the text.
  (defruledl bidi-levels-of-chars-of-bidi-remove-boundary-neutrals
    (implies (and (syntaxp (symbolp chars))
                  (bidi-char-listp chars))
             (equal (bidi-levels-of-chars (bidi-remove-boundary-neutrals chars)
                                          direction)
                    (b* ((length (bidi-paragraph-length chars))
                         (paragraph (bidi-remove-boundary-neutrals
                                     (take length chars))))
                      (append (bidi-paragraph-levels
                               paragraph
                               (bidi-paragraph-embedding-level paragraph
                                                               direction))
                              (bidi-levels-of-chars
                               (bidi-remove-boundary-neutrals
                                (nthcdr length chars))
                               direction)))))
    :expand ((bidi-levels-of-chars (bidi-remove-boundary-neutrals chars)
                                   direction)
             (:free (direction) (bidi-levels-of-chars nil direction)))
    :disable (bidi-remove-boundary-neutrals))

  (defruledl bidi-levels-of-chars-and-boundary-neutrals-step
    (implies
     (and (syntaxp (symbolp chars))
          (bidi-char-listp chars))
     (equal (bidi-restore-boundary-neutrals
             chars
             (bidi-levels-of-chars (bidi-remove-boundary-neutrals chars)
                                   direction))
            (b* ((length (bidi-paragraph-length chars))
                 (paragraph (take length chars))
                 (rest (nthcdr length chars)))
              (append (bidi-paragraph-levels
                       paragraph
                       (bidi-paragraph-embedding-level paragraph direction))
                      (bidi-restore-boundary-neutrals
                       rest
                       (bidi-levels-of-chars
                        (bidi-remove-boundary-neutrals rest)
                        direction))))))
    :use (:instance bidi-restore-boundary-neutrals-of-take-and-nthcdr
                    (n (bidi-paragraph-length chars))
                    (levels1 (bidi-paragraph-levels
                              (bidi-remove-boundary-neutrals
                               (take (bidi-paragraph-length chars) chars))
                              (bidi-paragraph-embedding-level
                               (take (bidi-paragraph-length chars) chars)
                               direction)))
                    (levels2 (bidi-levels-of-chars
                              (bidi-remove-boundary-neutrals
                               (nthcdr (bidi-paragraph-length chars) chars))
                              direction)))
    :enable bidi-levels-of-chars-of-bidi-remove-boundary-neutrals
    :disable (bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals))

  (defruledl bidi-levels-of-chars-and-boundary-neutrals-lemma
    (implies (bidi-char-listp chars)
             (equal (bidi-levels-of-chars chars direction)
                    (bidi-restore-boundary-neutrals
                     chars
                     (bidi-levels-of-chars (bidi-remove-boundary-neutrals chars)
                                           direction))))
    :induct (bidi-levels-of-chars chars direction)
    :enable ((:induction bidi-levels-of-chars)
             bidi-levels-of-chars-and-boundary-neutrals-step)
    :expand ((bidi-levels-of-chars chars direction)
             (:free (direction) (bidi-levels-of-chars nil direction)))
    :disable (bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals))

  (defruled bidi-levels-of-chars-in-terms-of-bidi-remove-boundary-neutrals
    (equal (bidi-levels-of-chars chars direction)
           (bidi-restore-boundary-neutrals
            chars
            (bidi-levels-of-chars (bidi-remove-boundary-neutrals chars)
                                  direction)))
    :use (:instance
          bidi-levels-of-chars-and-boundary-neutrals-lemma
          (chars (bidi-char-list-fix chars)))
    :disable (bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals))

  ;;;;;;;;;;;;;;;;;;;; the order of a text

  (defrulel bidi-original-positions-of-bidi-paragraph-order
    (equal (bidi-original-positions
            (bidi-paragraph-order (bidi-remove-boundary-neutrals chars)
                                  paragraph-level)
            (bidi-positions-without-boundary-neutrals chars 0))
           (bidi-paragraph-order chars paragraph-level))
    :use bidi-paragraph-order-in-terms-of-bidi-remove-boundary-neutrals
    :disable (bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions))

  (defrule bidi-positions-without-boundary-neutrals-of-append
    (implies (natp position)
             (equal (bidi-positions-without-boundary-neutrals (append x y)
                                                              position)
                    (append
                     (bidi-positions-without-boundary-neutrals x position)
                     (bidi-positions-without-boundary-neutrals
                      y
                      (+ position (len x))))))
    :induct (bidi-positions-without-boundary-neutrals x position)
    :enable (len append))

  (defruledl bidi-positions-without-boundary-neutrals-of-first-paragraph
    (implies (and (syntaxp (symbolp chars))
                  (natp offset)
                  (true-listp chars))
             (equal (bidi-positions-without-boundary-neutrals chars offset)
                    (b* ((length (bidi-paragraph-length chars)))
                      (append (bidi-positions-without-boundary-neutrals
                               (take length chars)
                               offset)
                              (bidi-positions-without-boundary-neutrals
                               (nthcdr length chars)
                               (+ offset length))))))
    :use (:instance bidi-positions-without-boundary-neutrals-of-append
                    (x (take (bidi-paragraph-length chars) chars))
                    (y (nthcdr (bidi-paragraph-length chars) chars))
                    (position offset))
    :disable (bidi-positions-without-boundary-neutrals-of-append
              bidi-positions-without-boundary-neutrals))

  ; The order of a text without its characters of class BN,
  ; in terms of the first paragraph of the text.
  (defruledl bidi-order-of-chars-of-bidi-remove-boundary-neutrals
    (implies (and (syntaxp (symbolp chars))
                  (bidi-char-listp chars)
                  (natp offset))
             (equal (bidi-order-of-chars (bidi-remove-boundary-neutrals chars)
                                         direction
                                         offset)
                    (b* ((length (bidi-paragraph-length chars))
                         (paragraph (bidi-remove-boundary-neutrals
                                     (take length chars))))
                      (append (nat-list-add
                               (bidi-paragraph-order
                                paragraph
                                (bidi-paragraph-embedding-level paragraph
                                                                direction))
                               offset)
                              (bidi-order-of-chars
                               (bidi-remove-boundary-neutrals
                                (nthcdr length chars))
                               direction
                               (+ offset (len paragraph)))))))
    :expand ((bidi-order-of-chars (bidi-remove-boundary-neutrals chars)
                                  direction
                                  offset)
             (:free (direction offset)
              (bidi-order-of-chars nil direction offset)))
    :enable (bidi-paragraph-order bidi-order-of-levels bidi-display-items
                                  bidi-lowest-odd-level
                                  bidi-display-item-list-positions
                                  nat-list-add)
    :disable (bidi-remove-boundary-neutrals))

  (defrulel below-p-of-bidi-paragraph-order-of-bidi-remove-boundary-neutrals
    (below-p (bidi-paragraph-order (bidi-remove-boundary-neutrals chars)
                                   paragraph-level)
             (len (bidi-positions-without-boundary-neutrals chars position)))
    :use (:instance below-p-of-bidi-paragraph-order
                    (chars (bidi-remove-boundary-neutrals chars)))
    :disable (below-p-of-bidi-paragraph-order
              bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals))

  (defruledl bidi-order-of-chars-and-boundary-neutrals-step
    (implies
     (and (syntaxp (symbolp chars))
          (bidi-char-listp chars)
          (natp offset))
     (equal (bidi-original-positions
             (bidi-order-of-chars (bidi-remove-boundary-neutrals chars)
                                  direction
                                  (len prefix))
             (append prefix
                     (bidi-positions-without-boundary-neutrals chars offset)
                     suffix))
            (b* ((length (bidi-paragraph-length chars))
                 (paragraph (take length chars))
                 (rest (nthcdr length chars)))
              (append
               (nat-list-add
                (bidi-paragraph-order
                 paragraph
                 (bidi-paragraph-embedding-level paragraph direction))
                offset)
               (bidi-original-positions
                (bidi-order-of-chars
                 (bidi-remove-boundary-neutrals rest)
                 direction
                 (+ (len prefix)
                    (len (bidi-remove-boundary-neutrals paragraph))))
                (append
                 prefix
                 (bidi-positions-without-boundary-neutrals paragraph offset)
                 (bidi-positions-without-boundary-neutrals
                  rest
                  (+ offset length))
                 suffix))))))
    :enable (bidi-order-of-chars-of-bidi-remove-boundary-neutrals
             bidi-positions-without-boundary-neutrals-of-first-paragraph
             bidi-positions-without-boundary-neutrals-in-terms-of-zero
             bidi-original-positions-of-nat-list-add-kept)
    :disable (bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions))

  (local
   (defun order-induction (chars direction offset prefix suffix)
     (declare (xargs :measure (len chars)
                     :hints (("Goal" :in-theory (enable len nfix fix natp
                                                        o-p o-finp o<)))))
     (if (endp chars)
         (list direction offset prefix suffix)
       (order-induction
        (nthcdr (bidi-paragraph-length chars) chars)
        direction
        (+ offset (bidi-paragraph-length chars))
        (append prefix
                (bidi-positions-without-boundary-neutrals
                 (take (bidi-paragraph-length chars) chars)
                 offset))
        suffix))))

  (defruledl bidi-order-of-chars-and-boundary-neutrals-lemma
    (implies (and (bidi-char-listp chars)
                  (natp offset))
             (equal (bidi-order-of-chars chars direction offset)
                    (bidi-original-positions
                     (bidi-order-of-chars (bidi-remove-boundary-neutrals chars)
                                          direction
                                          (len prefix))
                     (append prefix
                             (bidi-positions-without-boundary-neutrals
                              chars
                              offset)
                             suffix))))
    :induct (order-induction chars direction offset prefix suffix)
    :enable (bidi-order-of-chars-and-boundary-neutrals-step)
    :expand ((bidi-order-of-chars chars direction offset)
             (:free (direction offset)
              (bidi-order-of-chars nil direction offset)))
    :disable (bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions))

  (defruled bidi-order-of-part-in-terms-of-bidi-remove-boundary-neutrals
    (equal (bidi-order-of-chars chars direction offset)
           (bidi-original-positions
            (bidi-order-of-chars (bidi-remove-boundary-neutrals chars)
                                 direction
                                 (len prefix))
            (append prefix
                    (bidi-positions-without-boundary-neutrals chars offset)
                    suffix)))
    :use (:instance
          bidi-order-of-chars-and-boundary-neutrals-lemma
          (chars (bidi-char-list-fix chars))
          (offset (nfix offset)))
    :disable (bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions))

  (defruled bidi-order-of-chars-in-terms-of-bidi-remove-boundary-neutrals
    (equal (bidi-order-of-chars chars direction 0)
           (bidi-original-positions
            (bidi-order-of-chars (bidi-remove-boundary-neutrals chars)
                                 direction
                                 0)
            (bidi-positions-without-boundary-neutrals chars 0)))
    :use (:instance
          bidi-order-of-part-in-terms-of-bidi-remove-boundary-neutrals
          (offset 0)
          (prefix nil)
          (suffix nil))
    :disable (bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions))

  ;;;;;;;;;;;;;;;;;;;; code points

  (defrule code-points-to-bidi-chars-of-bidi-remove-boundary-neutral-code-points
    (equal (code-points-to-bidi-chars
            (bidi-remove-boundary-neutral-code-points cps ver)
            ver)
           (bidi-remove-boundary-neutrals (code-points-to-bidi-chars cps ver)))
    :induct (len cps)
    :enable (len
             bidi-remove-boundary-neutral-code-points
             code-points-to-bidi-chars
             code-point-bidi-char))

  (defruled bidi-levels-in-terms-of-bidi-remove-boundary-neutral-code-points
    (equal (bidi-levels cps direction ver)
           (bidi-restore-boundary-neutrals
            (code-points-to-bidi-chars cps ver)
            (bidi-levels (bidi-remove-boundary-neutral-code-points cps ver)
                         direction
                         ver)))
    :enable bidi-levels
    :disable (bidi-remove-boundary-neutrals
              bidi-restore-boundary-neutrals)
    :use (:instance
          bidi-levels-of-chars-in-terms-of-bidi-remove-boundary-neutrals
          (chars (code-points-to-bidi-chars cps ver))))

  (defruled
    bidi-display-order-in-terms-of-bidi-remove-boundary-neutral-code-points
    (equal (bidi-display-order cps direction ver)
           (bidi-original-positions
            (bidi-display-order
             (bidi-remove-boundary-neutral-code-points cps ver)
             direction
             ver)
            (bidi-positions-without-boundary-neutrals
             (code-points-to-bidi-chars cps ver)
             0)))
    :enable bidi-display-order
    :disable (bidi-remove-boundary-neutrals
              bidi-positions-without-boundary-neutrals
              bidi-original-positions)
    :use (:instance
          bidi-order-of-chars-in-terms-of-bidi-remove-boundary-neutrals
          (chars (code-points-to-bidi-chars cps ver)))))
