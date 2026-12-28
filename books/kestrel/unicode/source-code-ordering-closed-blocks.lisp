; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-closed-blocks")
(include-book "bidi-boundary-neutrals")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems
; of the book source-code-ordering-theorem.lisp, which includes it locally.
; See that book for the outline of the proof.
;
; The book bidi-closed-blocks.lisp gives the levels of a line of blocks
; with closed contents, and of each content as a paragraph of its own,
; in terms of the characters that rule X9 of the Unicode Bidirectional
; Algorithm keeps.  The book source-code-ordering-segments.lisp
; compares the order and the levels of these characters in the line
; and in the contents alone.  This book puts the two together,
; for all the characters of the contents:
;
; - the algorithm displays the characters of the contents of the line
;   in the basic ordering of the blocks
;   (theorem BIDI-CLOSED-BLOCKS-ORDER-OF-LINE): each content in the order
;   that it has as a paragraph of its own, the blocks from left to right
;   if AI is LRI and from right to left if AI is RLI
;   (function BIDI-CLOSED-BLOCKS-ORDER);
;
; - each character of a content has, in the line and in the content
;   as a paragraph of its own, levels of the same direction, or no level
;   in both (theorem BIDI-CLOSED-BLOCKS-LEVELS-OF-LINE).
;
; The condition of both is the condition BIDI-SEGS-AGREE-P of the book
; source-code-ordering-segments.lisp on the segments of the blocks.
;
; The order of display of all the characters is the order
; of the characters that rule X9 keeps, with each position replaced
; by the position of the same character among all the characters
; (theorem BIDI-ORDER-OF-LEVELS-OF-BIDI-EXPAND-LEVELS):
; the characters that rule X9 removes have no level, and rule L2
; does not look at them.  So the order of the line and the order
; of each content alone are the orders of the other book,
; with each position replaced through a table,
; and the tables of the contents are the parts of the table of the line.
; The levels of all the characters are those of the characters
; that rule X9 keeps, with no level at the others.

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;; the positions of the characters that rule X9 keeps

; The positions, from POSITION on, of the classes of a list
; that rule X9 does not remove.
(define bidi-kept-positions ((classes bidi-class-listp) (position natp))
  :returns (positions nat-listp)
  (b* (((when (endp classes)) nil)
       (position (lnfix position)))
    (if (bidi-class-removed-p (car classes))
        (bidi-kept-positions (cdr classes) (+ 1 position))
      (cons position
            (bidi-kept-positions (cdr classes) (+ 1 position)))))
  :hooks nil)

(local (in-theory (enable bidi-kept-positions)))

;;;;;;;;;;;;;;;;;;;; rule L2 on the levels of all the characters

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
 (defun expand-induction (classes levels position)
   (cond ((endp classes) (list levels position))
         ((bidi-class-removed-p (car classes))
          (expand-induction (cdr classes) levels (+ 1 (nfix position))))
         (t (expand-induction (cdr classes)
                              (cdr levels)
                              (+ 1 (nfix position)))))))

(defrulel bidi-display-items-of-bidi-expand-levels
  (implies (and (equal (len levels)
                       (len (bidi-kept-positions classes position)))
                (nat-listp levels))
           (equal (bidi-display-items (bidi-expand-levels classes levels)
                                      position)
                  (items-renumber levels
                                  (bidi-kept-positions classes position))))
  :induct (expand-induction classes levels position)
  :enable (len bidi-display-items bidi-expand-levels nat-listp)
  :expand ((items-renumber levels (bidi-kept-positions classes position))))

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
  :enable (len bidi-display-item-list-positions bidi-original-positions))

; The order of all the characters is the order of the characters
; that rule X9 keeps, with their positions among all the characters.
(defruled bidi-order-of-levels-of-bidi-expand-levels
  (implies (and (equal (len levels) (len (bidi-kept-positions classes 0)))
                (nat-listp levels))
           (equal (bidi-order-of-levels (bidi-expand-levels classes levels))
                  (bidi-original-positions (bidi-order-of-levels levels)
                                           (bidi-kept-positions classes 0))))
  :enable bidi-order-of-levels
  :disable (items-with-table-of-bidi-display-items
            bidi-kept-positions)
  :use (:instance items-with-table-of-bidi-display-items
                  (position 0)
                  (table (bidi-kept-positions classes 0))))

;;;;;;;;;;;;;;;;;;;; the origins

; The origins of the characters that rule X9 keeps.
(local
 (defun keep-origins (classes origins)
   (cond ((endp classes) nil)
         ((bidi-class-removed-p (car classes))
          (keep-origins (cdr classes) (cdr origins)))
         (t (cons (car origins)
                  (keep-origins (cdr classes) (cdr origins)))))))

; Origins that are positions in a list, replaced by the elements there.
(local
 (defun remap-origins (origins table)
   (cond ((endp origins) nil)
         ((car origins)
          (cons (nfix (nth (nfix (car origins)) (nat-list-fix table)))
                (remap-origins (cdr origins) table)))
         (t (cons nil (remap-origins (cdr origins) table))))))

(local
 (defun position-induction (classes position)
   (if (endp classes)
       position
     (position-induction (cdr classes) (+ 1 (nfix position))))))

(defruledl len-of-bidi-kept-positions-of-position
  (implies (syntaxp (not (equal position ''0)))
           (equal (len (bidi-kept-positions classes position))
                  (len (bidi-kept-positions classes 0))))
  :induct (two-positions classes position 0)
  :enable len
  :prep-lemmas
  ((defun two-positions (classes a b)
     (if (endp classes)
         (list a b)
       (two-positions (cdr classes) (+ 1 (nfix a)) (+ 1 (nfix b)))))
   (defrule generalized
     (equal (equal (len (bidi-kept-positions classes a))
                   (len (bidi-kept-positions classes b)))
            t)
     :induct (two-positions classes a b)
     :enable len)))

(defrulel len-of-keep-origins
  (equal (len (keep-origins classes origins))
         (len (bidi-kept-positions classes 0)))
  :induct (keep-origins classes origins)
  :enable (len len-of-bidi-kept-positions-of-position))

(defrulel source-origin-listp-of-keep-origins
  (implies (source-origin-listp origins)
           (source-origin-listp (keep-origins classes origins)))
  :induct (keep-origins classes origins))

(defrulel source-origin-listp-of-remap-origins
  (source-origin-listp (remap-origins origins table))
  :induct (remap-origins origins table))

(local
 (defun keep-induction (classes position p)
   (cond ((endp classes) (list position p))
         ((bidi-class-removed-p (car classes))
          (keep-induction (cdr classes) (+ 1 position) p))
         ((zp p) nil)
         (t (keep-induction (cdr classes) (+ 1 position) (- p 1))))))

(defruledl nth-of-keep-origins-when-below
  (implies (and (natp position)
                (natp p)
                (< p (len (bidi-kept-positions classes position))))
           (equal (nth (nth p (bidi-kept-positions classes position))
                       origins)
                  (nth p (keep-origins classes (nthcdr position origins)))))
  :induct (keep-induction classes position p)
  :enable (len nth nthcdr-of-+-of-1 zp))

(defrulel nth-when-not-below
  (implies (and (natp p)
                (<= (len x) p))
           (equal (nth p x) nil))
  :induct (nth p x)
  :enable (nth len))

; The origin of a position among the characters that rule X9 keeps.
; A position after the end gives position 0, whose origin is NIL.
(defrulel nth-of-keep-origins
  (implies (and (natp p)
                (not (car origins)))
           (equal (nth (nfix (nth p (bidi-kept-positions classes 0)))
                       origins)
                  (nth p (keep-origins classes origins))))
  :cases ((< p (len (bidi-kept-positions classes 0))))
  :use (:instance nth-of-keep-origins-when-below (position 0))
  :enable nth
  :disable bidi-kept-positions)

(defrulel source-origins-of-positions-of-bidi-original-positions
  (implies (and (source-origin-listp origins)
                (not (car origins))
                (nat-listp positions))
           (equal (source-origins-of-positions
                   (bidi-original-positions positions
                                            (bidi-kept-positions classes 0))
                   origins)
                  (source-origins-of-positions
                   positions
                   (keep-origins classes origins))))
  :induct (len positions)
  :enable (len nat-listp source-origins-of-positions
               bidi-original-positions)
  :disable (keep-origins bidi-kept-positions))

(defrulel nth-of-remap-origins
  (equal (nth p (remap-origins origins table))
         (if (nth p origins)
             (nfix (nth (nfix (nth p origins)) (nat-list-fix table)))
           nil))
  :induct (nth p origins)
  :enable nth)

(defrulel source-origins-of-positions-of-remap-origins
  (implies (source-origin-listp origins)
           (equal (source-origins-of-positions positions
                                               (remap-origins origins table))
                  (bidi-original-positions
                   (source-origins-of-positions positions origins)
                   table)))
  :induct (len positions)
  :enable (len source-origins-of-positions bidi-original-positions)
  :disable remap-origins)

;;;;;;;;;;;;;;;;;;;; a text that is one paragraph

(local
 (defun no-separator-p (chars)
   (or (endp chars)
       (and (not (equal (bidi-class-kind (bidi-char->class (car chars)))
                        :paragraph-separator))
            (no-separator-p (cdr chars))))))

(defrulel bidi-paragraph-length-when-no-separator-p
  (implies (no-separator-p chars)
           (equal (bidi-paragraph-length chars)
                  (len chars)))
  :induct (len chars)
  :enable (len bidi-paragraph-length))

(defrulel nat-list-add-of-0
  (equal (nat-list-add list 0)
         (nat-list-fix list))
  :induct (len list)
  :enable (len nat-list-add nat-list-fix))

(defrulel no-separator-p-of-bidi-char-list-fix
  (equal (no-separator-p (bidi-char-list-fix chars))
         (no-separator-p chars))
  :induct (len chars)
  :enable (len bidi-char-list-fix))

(defrulel not-consp-of-nthcdr-of-len
  (not (consp (nthcdr (len x) x)))
  :induct (len x)
  :enable (len nthcdr))

(defrulel bidi-order-of-chars-of-nthcdr-of-len
  (equal (bidi-order-of-chars (nthcdr (len chars) chars) direction offset)
         nil)
  :enable bidi-order-of-chars)

(defruledl bidi-order-of-chars-when-no-separator-p
  (implies (and (no-separator-p chars)
                (consp chars))
           (equal (bidi-order-of-chars chars direction 0)
                  (bidi-paragraph-order
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :expand ((bidi-order-of-chars chars direction 0)
           (:free (o) (bidi-order-of-chars nil direction o))))

(defrulel bidi-levels-of-chars-of-nthcdr-of-len
  (equal (bidi-levels-of-chars (nthcdr (len chars) chars) direction)
         nil)
  :enable bidi-levels-of-chars)

(defruledl bidi-levels-of-chars-when-no-separator-p
  (implies (and (no-separator-p chars)
                (consp chars))
           (equal (bidi-levels-of-chars chars direction)
                  (bidi-paragraph-levels
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :expand ((bidi-levels-of-chars chars direction)
           (bidi-levels-of-chars nil direction)))

(defrulel no-separator-p-of-append
  (equal (no-separator-p (append x y))
         (and (no-separator-p x)
              (no-separator-p y)))
  :induct (len x)
  :enable (len append))

(defrulel no-separator-p-when-classes-without-separator
  (implies (bidi-classes-without-separator-p (bidi-char-list-classes chars))
           (no-separator-p chars))
  :induct (len chars)
  :enable (len bidi-classes-without-separator-p bidi-char-list-classes))

(defrulel bidi-paragraph-levels-when-not-consp
  (implies (not (consp chars))
           (equal (bidi-paragraph-levels chars paragraph-level)
                  nil))
  :enable (bidi-paragraph-levels
           bidi-char-list-classes
           bidi-explicit-levels
           bidi-explicit-levels-from
           bidi-leveled-chars
           bidi-remove-by-x9
           bidi-resolve-sequences-from
           bidi-reset-levels
           bidi-expand-levels))

; The order and the levels of a text without class B.
(defruled bidi-order-of-chars-when-one-paragraph
  (implies (bidi-classes-without-separator-p (bidi-char-list-classes chars))
           (equal (bidi-order-of-chars chars direction 0)
                  (bidi-paragraph-order
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :cases ((consp chars))
  :enable (bidi-order-of-chars-when-no-separator-p bidi-paragraph-order)
  :expand ((bidi-order-of-chars chars direction 0)))

(defruled bidi-levels-of-chars-when-one-paragraph
  (implies (bidi-classes-without-separator-p (bidi-char-list-classes chars))
           (equal (bidi-levels-of-chars chars direction)
                  (bidi-paragraph-levels
                   chars
                   (bidi-paragraph-embedding-level chars direction))))
  :cases ((consp chars))
  :enable bidi-levels-of-chars-when-no-separator-p
  :expand ((bidi-levels-of-chars chars direction)))

(local (in-theory (enable bidi-block-p
                          bidi-block-listp
                          bidi-blocks-chars
                          bidi-line-chars
                          bidi-blocks-closed-p)))

(defrulel no-separator-p-of-blocks-chars
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (no-separator-p (bidi-blocks-chars blocks pdi)))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-class-isolate-initiator-p
           bidi-classes-without-separator-p-when-bidi-closed-classes-p))

(defrulel no-separator-p-of-line-chars
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (and (no-separator-p (bidi-line-chars ai blocks pdi))
                (consp (bidi-line-chars ai blocks pdi))))
  :enable bidi-class-isolate-initiator-p
  :disable bidi-blocks-chars)

;;;;;;;;;;;;;;;;;;;; the paragraph embedding level of the line

(defrulel bidi-char-list-classes-of-append
  (equal (bidi-char-list-classes (append x y))
         (append (bidi-char-list-classes x)
                 (bidi-char-list-classes y)))
  :induct (len x)
  :enable (len append bidi-char-list-classes))

(defrulel bidi-char-list-classes-of-cons
  (equal (bidi-char-list-classes (cons a x))
         (cons (bidi-char->class a)
               (bidi-char-list-classes x)))
  :enable bidi-char-list-classes)

(defrulel bidi-char-list-classes-of-bidi-char-list-fix
  (equal (bidi-char-list-classes (bidi-char-list-fix x))
         (bidi-char-list-classes x)))

(defrulel bidi-first-strong-of-append-of-blocks
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (posp depth))
           (equal (bidi-first-strong
                   (append (bidi-char-list-classes
                            (bidi-blocks-chars blocks pdi))
                           rest)
                   depth
                   in)
                  (bidi-first-strong rest depth in)))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-class-isolate-initiator-p
           bidi-first-strong-of-append-of-matched-inside
           bidi-classes-matched-p-when-bidi-closed-classes-p)
  :expand ((:free (a b d) (bidi-first-strong (cons a b) d in))))

(defruled bidi-paragraph-embedding-level-of-closed-line
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-paragraph-embedding-level
                   (bidi-line-chars ai blocks pdi)
                   direction)
                  (bidi-line-paragraph-level direction)))
  :enable (bidi-paragraph-embedding-level
           bidi-line-paragraph-level
           bidi-first-strong-level
           bidi-class-isolate-initiator-p)
  :disable bidi-blocks-chars
  :expand ((:free (a b d in) (bidi-first-strong (cons a b) d in))
           (:free (d in) (bidi-first-strong nil d in))))

;;;;;;;;;;;;;;;;;;;; lengths

; The number of the classes of a list that rule X9 does not remove.
(local
 (defun kept-count (classes)
   (cond ((endp classes) 0)
         ((bidi-class-removed-p (car classes)) (kept-count (cdr classes)))
         (t (+ 1 (kept-count (cdr classes)))))))

(defrulel len-of-bidi-kept-positions-is-kept-count
  (equal (len (bidi-kept-positions classes position))
         (kept-count classes))
  :induct (position-induction classes position)
  :enable len)

(defrulel kept-count-of-append
  (equal (kept-count (append x y))
         (+ (kept-count x) (kept-count y)))
  :induct (len x)
  :enable (len append))

(defrulel len-of-bidi-kept-chars
  (equal (len (bidi-kept-chars chars))
         (kept-count (bidi-char-list-classes chars)))
  :induct (len chars)
  :enable (len bidi-kept-chars bidi-char-list-classes))

(local
 (defun two-lists (x y)
   (if (or (atom x) (atom y))
       (list x y)
     (two-lists (cdr x) (cdr y)))))

(defrulel len-of-bidi-reset-classes-local
  (implies (equal (len levels) (len classes))
           (equal (len (bidi-reset-classes classes levels pl flag))
                  (len classes)))
  :induct (two-lists classes levels)
  :enable (len bidi-reset-classes))

(defrulel len-of-bidi-fix-resolved-local
  (equal (len (bidi-fix-resolved classes levels level))
         (len classes))
  :induct (bidi-fix-resolved classes levels level)
  :enable (bidi-fix-resolved len))

(defrulel len-of-nat-list-add-local-3
  (equal (len (nat-list-add list offset))
         (len list))
  :induct (len list)
  :enable (len nat-list-add))

(defrulel cdr-of-bidi-block-seg-2
  (equal (cdr (bidi-block-seg block))
         (bidi-kept-chars (cdr block)))
  :enable bidi-block-seg)

(defrulel len-of-bidi-seg-final-2
  (equal (len (bidi-seg-final seg))
         (len (cdr seg)))
  :enable (bidi-seg-final bidi-seg-alone-resolved))

(defrulel len-of-bidi-seg-resolved-2
  (equal (len (bidi-seg-resolved lout seg))
         (len (cdr seg)))
  :enable (bidi-seg-resolved bidi-seg-alone-resolved))

; The number of the characters of the blocks that rule X9 keeps,
; with their isolate initiators and PDIs.
(local
 (defun blocks-kept-count (blocks)
   (if (endp blocks)
       0
     (+ 2
        (kept-count (bidi-char-list-classes (cdar blocks)))
        (blocks-kept-count (cdr blocks))))))

(defrulel len-of-bidi-segs-final-of-blocks
  (equal (len (bidi-segs-final (bidi-blocks-segs blocks) lout pl flag))
         (blocks-kept-count blocks))
  :induct (len blocks)
  :enable (len bidi-blocks-segs bidi-segs-final))

(defrulel kept-count-of-blocks-chars
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (kept-count (bidi-char-list-classes
                               (bidi-blocks-chars blocks pdi)))
                  (blocks-kept-count blocks)))
  :induct (len blocks)
  :enable (len
           bidi-block-closed-p
           bidi-class-removed-p
           bidi-class-isolate-initiator-p))

(defrulel len-of-bidi-segs-line-final
  (equal (len (bidi-segs-line-final segs lout pl))
         (+ 2 (len (bidi-segs-final segs lout pl t))))
  :enable (len bidi-segs-line-final))

(defrulel kept-count-of-line-chars
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (kept-count (bidi-char-list-classes
                               (bidi-line-chars ai blocks pdi)))
                  (+ 2 (blocks-kept-count blocks))))
  :enable (bidi-class-removed-p
           bidi-class-isolate-initiator-p)
  :disable bidi-blocks-chars)

;;;;;;;;;;;;;;;;;;;; the order and the levels of the line

(local (in-theory (disable bidi-kept-positions bidi-line-chars)))

(defrulel line-paragraph-level-bound
  (and (natp (bidi-line-paragraph-level direction))
       (<= (bidi-line-paragraph-level direction) 1))
  :rule-classes ((:type-prescription
                  :corollary (natp (bidi-line-paragraph-level direction)))
                 (:linear
                  :corollary (<= (bidi-line-paragraph-level direction) 1)))
  :enable bidi-line-paragraph-level)

(defruledl bidi-levels-of-chars-of-closed-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-levels-of-chars (bidi-line-chars ai blocks pdi)
                                        direction)
                  (bidi-expand-levels
                   (bidi-char-list-classes (bidi-line-chars ai blocks pdi))
                   (bidi-segs-line-final
                    (bidi-blocks-segs blocks)
                    (bidi-line-outer-level (bidi-line-paragraph-level direction)
                                           ai)
                    (bidi-line-paragraph-level direction)))))
  :enable (bidi-paragraph-embedding-level-of-closed-line
           bidi-paragraph-levels-of-closed-line
           bidi-class-isolate-initiator-p
           bidi-levels-of-chars-when-no-separator-p))

(defruledl bidi-order-of-chars-of-closed-line
  (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                              '(:left-to-right-isolate :right-to-left-isolate))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (bidi-order-of-chars (bidi-line-chars ai blocks pdi)
                                       direction
                                       0)
                  (bidi-original-positions
                   (bidi-order-of-levels
                    (bidi-segs-line-final
                     (bidi-blocks-segs blocks)
                     (bidi-line-outer-level
                      (bidi-line-paragraph-level direction)
                      ai)
                     (bidi-line-paragraph-level direction)))
                   (bidi-kept-positions
                    (bidi-char-list-classes (bidi-line-chars ai blocks pdi))
                    0))))
  :enable (bidi-paragraph-order
           bidi-paragraph-embedding-level-of-closed-line
           bidi-paragraph-levels-of-closed-line
           bidi-class-isolate-initiator-p
           bidi-order-of-chars-when-no-separator-p
           bidi-order-of-levels-of-bidi-expand-levels))

; The order of the content of a block as a paragraph of its own.
(defruledl bidi-paragraph-order-of-closed-content
  (implies (bidi-block-closed-p block)
           (equal (bidi-paragraph-order (cdr block)
                                        (bidi-block-paragraph-level block))
                  (bidi-original-positions
                   (bidi-order-of-levels
                    (bidi-seg-final (bidi-block-seg block)))
                   (bidi-kept-positions (bidi-char-list-classes (cdr block))
                                        0))))
  :enable (bidi-paragraph-order
           bidi-paragraph-levels-of-closed-content
           bidi-order-of-levels-of-bidi-expand-levels))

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

(defruledl below-p-by-witness
  (implies (not (below-p positions bound))
           (and (member-equal (below-witness positions bound) positions)
                (not (< (below-witness positions bound) bound))))
  :induct (below-p positions bound))

(defrulel member-of-bidi-positions-with-level-when-nat-listp
  (implies (and (nat-listp levels)
                (natp s))
           (iff (member-equal x (bidi-positions-with-level levels s))
                (and (natp x)
                     (<= s x)
                     (< x (+ s (len levels))))))
  :induct (bidi-positions-with-level levels s)
  :enable (bidi-positions-with-level len nat-listp))

(defrulel member-of-bidi-order-of-levels-when-nat-listp
  (implies (nat-listp levels)
           (iff (member-equal x (bidi-order-of-levels levels))
                (and (natp x)
                     (< x (len levels))))))

(defrulel below-p-of-bidi-order-of-levels
  (implies (and (nat-listp levels)
                (equal n (len levels)))
           (below-p (bidi-order-of-levels levels) n))
  :use ((:instance below-p-by-witness
                   (positions (bidi-order-of-levels levels))
                   (bound (len levels)))))

;;;;;;;;;;;;;;;;;;;; the original positions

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
  :enable (len nat-listp bidi-original-positions))

(defrulel bidi-original-positions-of-nat-list-add-of-len
  (implies (equal k (len x))
           (equal (bidi-original-positions (nat-list-add positions k)
                                           (append x y))
                  (bidi-original-positions positions y)))
  :induct (len positions)
  :enable (len nat-list-add bidi-original-positions))

(defrulel nth-of-nat-list-add-when-below
  (implies (< (nfix n) (len x))
           (equal (nth n (nat-list-add x offset))
                  (+ (nfix (nth n x)) (nfix offset))))
  :induct (nth n x)
  :enable (nth len nat-list-add))

(defrulel nat-list-fix-of-nat-list-add
  (equal (nat-list-fix (nat-list-add x offset))
         (nat-list-add x offset)))

(defruledl bidi-original-positions-of-nat-list-add-kept
  (implies (and (below-p positions (len kept))
                (nat-listp positions))
           (equal (bidi-original-positions positions
                                           (nat-list-add kept offset))
                  (nat-list-add (bidi-original-positions positions kept)
                                offset)))
  :induct (len positions)
  :enable (len nat-listp nat-list-add bidi-original-positions))

(defruledl bidi-kept-positions-of-+
  (implies (and (natp a)
                (natp b))
           (equal (bidi-kept-positions classes (+ a b))
                  (nat-list-add (bidi-kept-positions classes a) b)))
  :induct (bidi-kept-positions classes a)
  :enable (bidi-kept-positions nat-list-add nfix))

(defruledl bidi-kept-positions-in-terms-of-zero
  (implies (natp position)
           (equal (bidi-kept-positions classes position)
                  (nat-list-add (bidi-kept-positions classes 0) position)))
  :use (:instance bidi-kept-positions-of-+
                  (a 0)
                  (b position)))

; The order of a content, with the positions of its characters in the line.
(defruledl nat-list-add-of-bidi-original-positions-of-bidi-kept-positions
  (implies (and (below-p positions (kept-count classes))
                (nat-listp positions)
                (natp s))
           (equal (nat-list-add
                   (bidi-original-positions positions
                                            (bidi-kept-positions classes 0))
                   s)
                  (bidi-original-positions positions
                                           (bidi-kept-positions classes s))))
  :use ((:instance bidi-kept-positions-in-terms-of-zero (position s))
        (:instance bidi-original-positions-of-nat-list-add-kept
                   (kept (bidi-kept-positions classes 0))
                   (offset s))))

;;;;;;;;;;;;;;;;;;;; the basic ordering of blocks with closed contents

; The origins of the characters of the blocks in the line.
(define bidi-blocks-origins ((blocks bidi-block-listp) (position natp))
  :returns (origins source-origin-listp)
  (b* (((when (endp blocks)) nil)
       (position (lnfix position))
       (n (len (cdar blocks))))
    (cons nil
          (append (source-origins-from n position)
                  (cons nil
                        (bidi-blocks-origins (cdr blocks) (+ position n))))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

; The order of the characters of the contents:
; each content in its order as a paragraph of its own,
; the blocks from left to right or from right to left.
(define bidi-closed-blocks-order ((blocks bidi-block-listp)
                                  (rtl booleanp)
                                  (position natp))
  :returns (positions nat-listp)
  (b* (((when (endp blocks)) nil)
       (position (lnfix position))
       (content (cdar blocks))
       (first (nat-list-add
               (bidi-paragraph-order
                content
                (bidi-block-paragraph-level (car blocks)))
               position))
       (rest (bidi-closed-blocks-order (cdr blocks)
                                       rtl
                                       (+ position (len content)))))
    (if rtl
        (append rest first)
      (append first rest)))
  :verify-guards :after-returns
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

; The levels of the characters of the contents,
; each content being a paragraph of its own.
(define bidi-closed-blocks-levels ((blocks bidi-block-listp))
  :returns (levels bidi-level-option-listp)
  (if (endp blocks)
      nil
    (append (bidi-paragraph-levels (cdar blocks)
                                   (bidi-block-paragraph-level (car blocks)))
            (bidi-closed-blocks-levels (cdr blocks))))
  :guard-hints (("Goal" :in-theory (enable bidi-block-listp bidi-block-p)))
  :hooks nil)

(local (in-theory (enable bidi-blocks-origins
                          bidi-closed-blocks-order
                          bidi-closed-blocks-levels)))

; The positions, in the contents one after the other,
; of the characters that rule X9 keeps.
(local
 (defun blocks-table (blocks position)
   (if (endp blocks)
       nil
     (append (bidi-kept-positions (bidi-char-list-classes (cdar blocks))
                                  position)
             (blocks-table (cdr blocks)
                           (+ position (len (cdar blocks))))))))

(local
 (defun blocks-induction (blocks s pre)
   (if (endp blocks)
       (list s pre)
     (blocks-induction
      (cdr blocks)
      (+ s (len (cdar blocks)))
      (append pre
              (bidi-kept-positions (bidi-char-list-classes (cdar blocks))
                                   s))))))

;;;;;;;;;; the origins

(defrulel keep-origins-of-append
  (implies (equal (len origins1) (len classes1))
           (equal (keep-origins (append classes1 classes2)
                                (append origins1 origins2))
                  (append (keep-origins classes1 origins1)
                          (keep-origins classes2 origins2))))
  :induct (keep-origins classes1 origins1)
  :enable (len append))

(defruledl keep-origins-of-source-origins-from-of-len
  (implies (natp position)
           (equal (keep-origins classes
                                (source-origins-from (len classes) position))
                  (bidi-kept-positions classes position)))
  :induct (bidi-kept-positions classes position)
  :enable (len bidi-kept-positions)
  :expand ((:free (n) (source-origins-from n position))))

(defrulel keep-origins-of-source-origins-from
  (implies (and (natp position)
                (equal n (len classes)))
           (equal (keep-origins classes (source-origins-from n position))
                  (bidi-kept-positions classes position)))
  :enable keep-origins-of-source-origins-from-of-len
  :disable keep-origins)

(defrulel remap-origins-of-append
  (equal (remap-origins (append x y) table)
         (append (remap-origins x table)
                 (remap-origins y table)))
  :induct (len x)
  :enable (len append))

(defruledl remap-origins-of-source-origins-from-lemma
  (implies (and (natp q)
                (<= (+ q (nfix n)) (len table)))
           (equal (remap-origins (source-origins-from n q) table)
                  (take n (nthcdr q (nat-list-fix table)))))
  :induct (source-origins-from n q)
  :enable (source-origins-from take nthcdr-of-+-of-1 nfix))

(defruledl nthcdr-of-len-of-append-lemma
  (equal (nthcdr (len x) (append x y))
         y)
  :induct (len x)
  :enable (len append nthcdr))

(defrulel nthcdr-of-len-of-append
  (implies (equal n (len x))
           (equal (nthcdr n (append x y))
                  y))
  :enable nthcdr-of-len-of-append-lemma)

(defruledl take-of-len-of-append-lemma
  (equal (take (len x) (append x y))
         (true-list-fix x))
  :induct (len x)
  :enable (len append take))

(defrulel take-of-len-of-append
  (implies (equal n (len x))
           (equal (take n (append x y))
                  (true-list-fix x)))
  :enable take-of-len-of-append-lemma)

(defrulel remap-origins-of-source-origins-from
  (implies (and (nat-listp y)
                (equal n (len y))
                (equal k (len x)))
           (equal (remap-origins (source-origins-from n k)
                                 (append x y z))
                  y))
  :enable remap-origins-of-source-origins-from-lemma
  :disable remap-origins)

(defrulel len-of-source-origins-from-local
  (equal (len (source-origins-from n position))
         (nfix n)))

(defruledl keep-origins-of-bidi-blocks-origins
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp s)
                (nat-listp pre))
           (equal (keep-origins (bidi-char-list-classes
                                 (bidi-blocks-chars blocks pdi))
                                (bidi-blocks-origins blocks s))
                  (remap-origins
                   (bidi-segs-origins (bidi-blocks-segs blocks) (len pre))
                   (append pre (blocks-table blocks s)))))
  :induct (blocks-induction blocks s pre)
  :enable (len
           bidi-blocks-segs
           bidi-segs-origins
           bidi-block-closed-p
           bidi-class-removed-p
           bidi-class-isolate-initiator-p)
  :disable (keep-origins-of-source-origins-from
            remap-origins-of-source-origins-from)
  :hints ('(:use ((:instance keep-origins-of-source-origins-from
                             (classes (bidi-char-list-classes (cdar blocks)))
                             (n (len (cdar blocks)))
                             (position s))
                  (:instance remap-origins-of-source-origins-from
                             (n (kept-count
                                 (bidi-char-list-classes (cdar blocks))))
                             (k (len pre))
                             (x pre)
                             (y (bidi-kept-positions
                                 (bidi-char-list-classes (cdar blocks))
                                 s))
                             (z (blocks-table (cdr blocks)
                                              (+ s (len (cdar blocks))))))))))

;;;;;;;;;; the order

(defruledl bidi-closed-blocks-order-in-terms-of-segs
  (implies (and (bidi-blocks-closed-p blocks)
                (natp s)
                (nat-listp pre))
           (equal (bidi-closed-blocks-order blocks rtl s)
                  (bidi-original-positions
                   (bidi-segs-order (bidi-blocks-segs blocks) rtl (len pre))
                   (append pre (blocks-table blocks s)))))
  :induct (blocks-induction blocks s pre)
  :enable (len
           bidi-blocks-segs
           bidi-segs-order
           bidi-paragraph-order-of-closed-content
           nat-list-add-of-bidi-original-positions-of-bidi-kept-positions))

; The number of the characters of the blocks,
; with their isolate initiators and PDIs.
(local
 (defun blocks-len (blocks)
   (if (endp blocks)
       0
     (+ 2 (len (cdar blocks)) (blocks-len (cdr blocks))))))

(defrulel len-of-bidi-blocks-origins
  (equal (len (bidi-blocks-origins blocks s))
         (blocks-len blocks))
  :induct (bidi-blocks-origins blocks s)
  :enable len)

(defrulel len-of-bidi-blocks-chars
  (equal (len (bidi-blocks-chars blocks pdi))
         (blocks-len blocks))
  :induct (len blocks)
  :enable len)

; The origins of the characters of the line that rule X9 keeps.
(defruledl keep-origins-of-line-origins
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate))
           (equal (keep-origins
                   (bidi-char-list-classes (bidi-line-chars ai blocks pdi))
                   (cons nil
                         (append (bidi-blocks-origins blocks 0)
                                 (list nil))))
                  (remap-origins
                   (cons nil
                         (append (bidi-segs-origins (bidi-blocks-segs blocks)
                                                    0)
                                 (list nil)))
                   (blocks-table blocks 0))))
  :enable (bidi-line-chars
           bidi-class-removed-p
           bidi-class-isolate-initiator-p)
  :use ((:instance keep-origins-of-bidi-blocks-origins
                   (s 0)
                   (pre nil)))
  :disable (bidi-blocks-chars bidi-blocks-origins blocks-table))

(defrulel bidi-line-outer-level-facts
  (implies (natp pl)
           (and (natp (bidi-line-outer-level pl ai))
                (< pl (bidi-line-outer-level pl ai))
                (equal (evenp (bidi-line-outer-level pl ai))
                       (not (equal (bidi-class-kind (bidi-char->class ai))
                                   :right-to-left-isolate)))))
  :enable (bidi-line-outer-level least-greater-level))

; The first theorem of this book.
(defruled bidi-closed-blocks-order-of-line
  (b* ((rtl (equal (bidi-class-kind (bidi-char->class ai))
                   :right-to-left-isolate))
       (pl (bidi-line-paragraph-level direction)))
    (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                                '(:left-to-right-isolate
                                  :right-to-left-isolate))
                  (bidi-blocks-closed-p blocks)
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (bidi-segs-agree-p (bidi-blocks-segs blocks) pl rtl t))
             (equal (source-origins-of-positions
                     (bidi-order-of-chars (bidi-line-chars ai blocks pdi)
                                          direction
                                          0)
                     (cons nil
                           (append (bidi-blocks-origins blocks 0)
                                   (list nil))))
                    (bidi-closed-blocks-order blocks rtl 0))))
  :enable (bidi-order-of-chars-of-closed-line
           keep-origins-of-line-origins
           bidi-segs-order-of-line
           bidi-class-isolate-initiator-p)
  :use ((:instance bidi-closed-blocks-order-in-terms-of-segs
                   (s 0)
                   (pre nil)
                   (rtl (equal (bidi-class-kind (bidi-char->class ai))
                               :right-to-left-isolate))))
  :disable (remap-origins
            remap-origins-of-append
            keep-origins
            bidi-blocks-origins
            bidi-closed-blocks-order
            blocks-table))

;;;;;;;;;; the levels

(defrulel bidi-expand-levels-of-append
  (implies (equal (len levels1) (kept-count classes1))
           (equal (bidi-expand-levels (append classes1 classes2)
                                      (append levels1 levels2))
                  (append (bidi-expand-levels classes1 levels1)
                          (bidi-expand-levels classes2 levels2))))
  :induct (expand-induction classes1 levels1 0)
  :enable (len append bidi-expand-levels))

(defrulel source-levels-of-originals-of-append
  (implies (equal (len levels1) (len origins1))
           (equal (source-levels-of-originals (append levels1 levels2)
                                              (append origins1 origins2))
                  (append (source-levels-of-originals levels1 origins1)
                          (source-levels-of-originals levels2 origins2))))
  :induct (source-levels-of-originals levels1 origins1)
  :enable (source-levels-of-originals len append))

(defruledl source-levels-of-originals-of-source-origins-from-of-len
  (implies (and (bidi-level-option-listp levels)
                (natp position))
           (equal (source-levels-of-originals
                   levels
                   (source-origins-from (len levels) position))
                  levels))
  :induct (levels-induction levels position)
  :enable (source-levels-of-originals len)
  :expand ((:free (n) (source-origins-from n position)))
  :prep-lemmas
  ((defun levels-induction (levels position)
     (if (endp levels)
         position
       (levels-induction (cdr levels) (+ 1 position))))))

(defrulel source-levels-of-originals-of-source-origins-from
  (implies (and (bidi-level-option-listp levels)
                (natp position)
                (equal n (len levels)))
           (equal (source-levels-of-originals
                   levels
                   (source-origins-from n position))
                  levels))
  :enable source-levels-of-originals-of-source-origins-from-of-len)

(defrulel source-levels-same-directions-p-of-append
  (implies (and (source-levels-same-directions-p a1 b1)
                (source-levels-same-directions-p a2 b2))
           (source-levels-same-directions-p (append a1 a2)
                                            (append b1 b2)))
  :induct (source-levels-same-directions-p a1 b1)
  :enable (source-levels-same-directions-p append))

(local
 (defun expand-two (classes x y)
   (cond ((endp classes) (list x y))
         ((bidi-class-removed-p (car classes))
          (expand-two (cdr classes) x y))
         (t (expand-two (cdr classes) (cdr x) (cdr y))))))

; The levels of all the characters have the same directions
; when those of the characters that rule X9 keeps have.
(defrulel source-levels-same-directions-p-of-bidi-expand-levels
  (implies (and (source-levels-same-directions-p x y)
                (nat-listp x)
                (nat-listp y))
           (source-levels-same-directions-p (bidi-expand-levels classes x)
                                            (bidi-expand-levels classes y)))
  :induct (expand-two classes x y)
  :enable (bidi-expand-levels source-levels-same-directions-p nat-listp))

(defrulel len-of-bidi-expand-levels-local
  (equal (len (bidi-expand-levels classes levels))
         (len classes))
  :induct (bidi-expand-levels classes levels)
  :enable (bidi-expand-levels len))

(defrulel bidi-seg-paragraph-level-of-bidi-block-seg-2
  (equal (bidi-seg-paragraph-level (bidi-block-seg block))
         (bidi-block-paragraph-level block))
  :enable (bidi-seg-paragraph-level
           bidi-block-seg
           bidi-block-paragraph-level))

(defruledl levels-of-blocks-in-line
  (implies (and (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (bidi-segs-agree-p (bidi-blocks-segs blocks) pl rtl flag)
                (natp lout)
                (natp pl)
                (natp s))
           (source-levels-same-directions-p
            (source-levels-of-originals
             (bidi-expand-levels
              (bidi-char-list-classes (bidi-blocks-chars blocks pdi))
              (bidi-segs-final (bidi-blocks-segs blocks) lout pl flag))
             (bidi-blocks-origins blocks s))
            (bidi-closed-blocks-levels blocks)))
  :induct (bidi-blocks-origins blocks s)
  :enable (len
           bidi-blocks-segs
           bidi-segs-final
           bidi-segs-agree-p
           bidi-segs-trailing-flag
           bidi-block-closed-p
           bidi-expand-levels
           source-levels-of-originals
           bidi-class-removed-p
           bidi-class-isolate-initiator-p
           bidi-paragraph-levels-of-closed-content)
  :disable bidi-reset-in-classes-p
  :hints ('(:use ((:instance source-levels-same-directions-p-of-seg
                             (seg (bidi-block-seg (car blocks)))
                             (flag (bidi-segs-trailing-flag
                                    (bidi-blocks-segs (cdr blocks))
                                    flag)))))))

(defruledl bidi-expand-levels-of-line
  (implies (and (bidi-class-isolate-initiator-p (bidi-char->class ai))
                (bidi-blocks-closed-p blocks)
                (equal (bidi-class-kind (bidi-char->class pdi))
                       :pop-directional-isolate)
                (natp pl))
           (equal (bidi-expand-levels
                   (bidi-char-list-classes (bidi-line-chars ai blocks pdi))
                   (bidi-segs-line-final (bidi-blocks-segs blocks) lout pl))
                  (cons pl
                        (append (bidi-expand-levels
                                 (bidi-char-list-classes
                                  (bidi-blocks-chars blocks pdi))
                                 (bidi-segs-final (bidi-blocks-segs blocks)
                                                  lout
                                                  pl
                                                  t))
                                (list pl)))))
  :enable (bidi-line-chars
           bidi-segs-line-final
           bidi-expand-levels
           bidi-class-removed-p
           bidi-class-isolate-initiator-p)
  :disable bidi-blocks-chars)

; The second theorem of this book.
(defruled bidi-closed-blocks-levels-of-line
  (b* ((rtl (equal (bidi-class-kind (bidi-char->class ai))
                   :right-to-left-isolate))
       (pl (bidi-line-paragraph-level direction)))
    (implies (and (member-equal (bidi-class-kind (bidi-char->class ai))
                                '(:left-to-right-isolate
                                  :right-to-left-isolate))
                  (bidi-blocks-closed-p blocks)
                  (equal (bidi-class-kind (bidi-char->class pdi))
                         :pop-directional-isolate)
                  (bidi-segs-agree-p (bidi-blocks-segs blocks) pl rtl t))
             (source-levels-same-directions-p
              (source-levels-of-originals
               (bidi-levels-of-chars (bidi-line-chars ai blocks pdi)
                                     direction)
               (cons nil
                     (append (bidi-blocks-origins blocks 0)
                             (list nil))))
              (bidi-closed-blocks-levels blocks))))
  :enable (bidi-levels-of-chars-of-closed-line
           bidi-expand-levels-of-line
           source-levels-of-originals
           bidi-class-isolate-initiator-p)
  :use ((:instance levels-of-blocks-in-line
                   (s 0)
                   (flag t)
                   (pl (bidi-line-paragraph-level direction))
                   (lout (bidi-line-outer-level
                          (bidi-line-paragraph-level direction)
                          ai))
                   (rtl (equal (bidi-class-kind (bidi-char->class ai))
                               :right-to-left-isolate))))
  :disable (bidi-blocks-chars
            bidi-blocks-origins
            bidi-closed-blocks-levels
            bidi-segs-agree-p))
