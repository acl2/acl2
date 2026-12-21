; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-insertion")
(include-book "bidi-display")

(local (include-book "bidi-insertion-lists"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/even-and-odd" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable fix nfix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorems of the book
; bidi-canonical-theorem.lisp, which includes it locally.
;
; It proves that, when the levels of a paragraph are given,
; a character inserted right after another one, at its level,
; is displayed right after it by rules L2 and L3,
; if the inserted character is a combining mark or its level is even
; (see pos-display-of-insert-after-nth at the end).
;
; Rules L2 and L3 look only at the levels of the characters
; and at which of them are combining marks.
; So the proof is on lists of positions in the paragraph:
; the level of a position is its element of the list of levels,
; and the character at a position is its element of the list of code points.
; The order of display is a list of positions (see pos-display),
; and the inserted character changes it as pos-expand says:
; the position of the character before it becomes the two positions,
; and the positions after it go up by one.
; Rule L2 keeps the two characters next to each other,
; in the order in which they are stored at an even level
; and in the other order at an odd level;
; rule L3 puts a mark at an odd level back after the character before it.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The definitions that the other books of the proofs use.

; The characters at a list of positions, each with its level.

(define pos-shown ((ps nat-listp) (cps code-point-listp) (levels nat-listp))
  :returns (shown bidi-shown-char-listp)
  (if (endp ps)
      nil
    (cons (make-bidi-shown-char :code-point (nth (lnfix (car ps)) cps)
                                :level (nth (lnfix (car ps)) levels))
          (pos-shown (cdr ps) cps levels)))
  :verify-guards nil
  :hooks nil)

; Rule L3 on positions: see bidi-move-marks.

(define pos-move-marks ((ps nat-listp)
                        (pending nat-listp)
                        (cps code-point-listp)
                        (levels nat-listp)
                        (ver versionp))
  :returns (new-ps nat-listp)
  (b* (((when (endp ps)) (nat-list-fix pending))
       (pending (nat-list-fix pending))
       (p (lnfix (car ps)))
       (level (lnfix (nth p levels)))
       (mark (and (oddp level)
                  (bidi-combining-mark-p (nth p cps) ver)))
       (same (and (consp pending)
                  (equal (lnfix (nth (car pending) levels)) level)))
       ((when (and mark
                   (or (endp pending)
                       same)))
        (pos-move-marks (cdr ps) (cons p pending) cps levels ver))
       ((when mark)
        (append pending
                (pos-move-marks (cdr ps) (list p) cps levels ver)))
       ((when same)
        (cons p
              (append pending
                      (pos-move-marks (cdr ps) nil cps levels ver)))))
    (append pending
            (cons p
                  (pos-move-marks (cdr ps) nil cps levels ver))))
  :verify-guards nil
  :hooks nil)

; The order of display of a paragraph, as a list of positions,
; when its code points and their levels are given:
; see bidi-arrange-with-levels.

(define pos-display ((cps code-point-listp)
                     (levels nat-listp)
                     (ver versionp))
  :returns (ps nat-listp)
  (pos-move-marks (bidi-order-of-levels levels) nil cps levels ver)
  :verify-guards nil
  :hooks nil)

; The two positions that a position becomes when a character is inserted
; after it: in their order, or in the other order if FLIP is true.

(define pos-twin ((j natp) (flip booleanp))
  :returns (pair nat-listp)
  (if flip
      (list (+ 1 (lnfix j)) (lnfix j))
    (list (lnfix j) (+ 1 (lnfix j))))
  :hooks nil)

; The positions of a list after a character is inserted after position J.

(define pos-expand ((ps nat-listp) (j natp) (flip booleanp))
  :returns (new-ps nat-listp)
  (b* (((when (endp ps)) nil)
       (rest (pos-expand (cdr ps) j flip))
       (p (lnfix (car ps)))
       (j (lnfix j)))
    (cond ((equal p j) (append (pos-twin j flip) rest))
          ((< j p) (cons (+ 1 p) rest))
          (t (cons p rest))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of positions.

(defrulel natp-of-car-when-nat-listp
  (implies (and (nat-listp x)
                (consp x))
           (natp (car x)))
  :rule-classes (:rewrite :type-prescription))

(defrulel nat-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (nat-list-fix x)
                  nil))
  :enable nat-list-fix)

(defrule pos-shown-of-cons
  (equal (pos-shown (cons p ps) cps levels)
         (cons (make-bidi-shown-char :code-point (nth (nfix p) cps)
                                     :level (nth (nfix p) levels))
               (pos-shown ps cps levels)))
  :enable pos-shown)

(defrule pos-shown-when-not-consp
  (implies (not (consp ps))
           (equal (pos-shown ps cps levels)
                  nil))
  :enable pos-shown)

(defrule consp-of-pos-shown
  (equal (consp (pos-shown ps cps levels))
         (consp ps))
  :expand ((pos-shown ps cps levels)))

(defrule car-of-pos-shown
  (implies (consp ps)
           (equal (car (pos-shown ps cps levels))
                  (make-bidi-shown-char :code-point (nth (nfix (car ps)) cps)
                                        :level (nth (nfix (car ps)) levels))))
  :expand ((pos-shown ps cps levels)))

(defrule cdr-of-pos-shown
  (equal (cdr (pos-shown ps cps levels))
         (pos-shown (cdr ps) cps levels))
  :enable pos-shown)

(defrule pos-shown-of-append
  (equal (pos-shown (append x y) cps levels)
         (append (pos-shown x cps levels) (pos-shown y cps levels)))
  :induct (len x)
  :enable len)

(defrule pos-shown-of-nat-list-fix
  (equal (pos-shown (nat-list-fix ps) cps levels)
         (pos-shown ps cps levels))
  :induct (len ps)
  :enable len)

(defrulel bidi-shown-char-list-fix-of-pos-shown
  (equal (bidi-shown-char-list-fix (pos-shown ps cps levels))
         (pos-shown ps cps levels))
  :induct (len ps)
  :enable len)

(defrule pos-twin-of-not
  (equal (pos-twin j (not flip))
         (rev (pos-twin j flip)))
  :enable pos-twin)

(defrule pos-expand-of-cons
  (equal (pos-expand (cons p ps) j flip)
         (cond ((equal (nfix p) (nfix j))
                (append (pos-twin j flip) (pos-expand ps j flip)))
               ((< (nfix j) (nfix p))
                (cons (+ 1 (nfix p)) (pos-expand ps j flip)))
               (t (cons (nfix p) (pos-expand ps j flip)))))
  :enable (pos-expand pos-twin))

(defrule pos-expand-when-not-consp
  (implies (not (consp ps))
           (equal (pos-expand ps j flip)
                  nil))
  :enable pos-expand)

(defrule pos-expand-of-append
  (equal (pos-expand (append x y) j flip)
         (append (pos-expand x j flip) (pos-expand y j flip)))
  :induct (len x)
  :enable len)

(defrulel nat-list-fix-of-pos-expand
  (equal (nat-list-fix (pos-expand ps j flip))
         (pos-expand ps j flip)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule L3.

(defrulel pos-move-marks-when-not-consp
  (implies (not (consp ps))
           (equal (pos-move-marks ps pending cps levels ver)
                  (nat-list-fix pending)))
  :enable pos-move-marks)

(defrule bidi-move-marks-of-pos-shown
  (equal (bidi-move-marks (pos-shown ps cps levels)
                          (pos-shown pending cps levels)
                          ver)
         (pos-shown (pos-move-marks ps pending cps levels ver) cps levels))
  :induct (pos-move-marks ps pending cps levels ver)
  :enable ((:induction pos-move-marks))
  :expand ((:free (pend) (pos-move-marks ps pend cps levels ver))
           (:free (p) (bidi-move-marks (pos-shown ps cps levels) p ver))
           (:free (a b p) (bidi-move-marks (cons a b) p ver))
           (:free (p) (bidi-move-marks nil p ver))))

; The facts about the code points and levels after the insertion
; that the proofs below use.

(defrulel nth-of-insert-after-nth-shifted
  (implies (and (natp p)
                (natp j)
                (< j p)
                (< j (len x)))
           (equal (nth (+ 1 p) (insert-after-nth j c x))
                  (nth p x))))

(defrulel nth-of-insert-after-nth-next
  (implies (and (natp j)
                (< j (len x)))
           (equal (nth (+ 1 j) (insert-after-nth j c x))
                  c)))

(defrulel nth-of-insert-after-nth-below
  (implies (and (natp p)
                (natp j)
                (<= p j))
           (equal (nth p (insert-after-nth j c x))
                  (nth p x))))

(defrulel nth-of-dup-nth-shifted
  (implies (and (natp p)
                (natp j)
                (< j p)
                (< j (len x)))
           (equal (nth (+ 1 p) (dup-nth j x))
                  (nth p x))))

(defrulel nth-of-dup-nth-next
  (implies (and (natp j)
                (< j (len x)))
           (equal (nth (+ 1 j) (dup-nth j x))
                  (nth j x))))

(defrulel nth-of-dup-nth-below
  (implies (and (natp p)
                (natp j)
                (<= p j))
           (equal (nth p (dup-nth j x))
                  (nth p x))))

(defrulel consp-of-pos-expand
  (equal (consp (pos-expand ps j flip))
         (consp ps))
  :expand ((pos-expand ps j flip))
  :enable pos-twin)

(defrulel car-of-pos-expand
  (implies (and (consp ps)
                (natp (car ps))
                (natp j))
           (equal (car (pos-expand ps j flip))
                  (cond ((equal (car ps) j) (if flip (+ 1 j) j))
                        ((< j (car ps)) (+ 1 (car ps)))
                        (t (car ps)))))
  :expand ((pos-expand ps j flip))
  :enable pos-twin)

; Every position of a list is at an odd level.

(define pos-odd-p ((ps nat-listp) (levels nat-listp))
  :returns (yes/no booleanp)
  (or (endp ps)
      (and (oddp (lnfix (nth (lnfix (car ps)) levels)))
           (pos-odd-p (cdr ps) levels)))
  :verify-guards nil
  :hooks nil)

(defrulel pos-odd-p-when-not-consp
  (implies (not (consp ps))
           (pos-odd-p ps levels))
  :enable pos-odd-p)

(defrulel pos-odd-p-of-cons
  (equal (pos-odd-p (cons p ps) levels)
         (and (oddp (nfix (nth (nfix p) levels)))
              (pos-odd-p ps levels)))
  :enable pos-odd-p)

; Rule L3 with the two characters at an odd level:
; rule L2 has put the inserted mark before the character before it,
; and rule L3 puts it back after that character.

(defrulel pos-move-marks-of-pos-expand-at-odd-level
  (implies (and (nat-listp ps)
                (nat-listp pending)
                (natp j)
                (< j (len cps))
                (< j (len levels))
                (oddp (nfix (nth j levels)))
                (bidi-combining-mark-p c ver))
           (equal (pos-move-marks (pos-expand ps j t)
                                  (pos-expand pending j nil)
                                  (insert-after-nth j c cps)
                                  (dup-nth j levels)
                                  ver)
                  (pos-expand (pos-move-marks ps pending cps levels ver)
                              j
                              nil)))
  :induct (pos-move-marks ps pending cps levels ver)
  :enable (pos-twin (:induction pos-move-marks))
  :disable (nth-of-dup-nth
            nth-of-insert-after-nth
            acl2::nth-when-too-large-cheap
            acl2::nth-when-zp)
  :expand ((pos-expand ps j t)
           (:free (pend) (pos-move-marks ps pend cps levels ver))
           (:free (x y p k) (pos-move-marks (cons x y)
                                            p
                                            (insert-after-nth k c cps)
                                            (dup-nth k levels)
                                            ver))))

; Rule L3 with the two characters at an even level:
; rule L2 has kept them in their order, and rule L3 does not move them.

(defrulel pos-move-marks-of-pos-expand-at-even-level
  (implies (and (nat-listp ps)
                (nat-listp pending)
                (natp j)
                (< j (len cps))
                (< j (len levels))
                (not (oddp (nfix (nth j levels))))
                (pos-odd-p pending levels))
           (equal (pos-move-marks (pos-expand ps j nil)
                                  (pos-expand pending j nil)
                                  (insert-after-nth j c cps)
                                  (dup-nth j levels)
                                  ver)
                  (pos-expand (pos-move-marks ps pending cps levels ver)
                              j
                              nil)))
  :induct (pos-move-marks ps pending cps levels ver)
  :enable (pos-twin (:induction pos-move-marks))
  :disable (nth-of-dup-nth
            nth-of-insert-after-nth
            acl2::nth-when-too-large-cheap
            acl2::nth-when-zp)
  :expand ((pos-expand ps j nil)
           (:free (pend) (pos-move-marks ps pend cps levels ver))
           (:free (x y p k) (pos-move-marks (cons x y)
                                            p
                                            (insert-after-nth k c cps)
                                            (dup-nth k levels)
                                            ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Rule L2 on positions.

; The characters to display at a list of positions, each with its level.

(define pos-items ((ps nat-listp) (levels nat-listp))
  :returns (items bidi-display-item-listp)
  (if (endp ps)
      nil
    (cons (make-bidi-display-item :position (car ps)
                                  :level (nth (lnfix (car ps)) levels))
          (pos-items (cdr ps) levels)))
  :verify-guards nil
  :hooks nil)

; See bidi-reverse-runs.

(define pos-reverse-runs ((ps nat-listp)
                          (level natp)
                          (run nat-listp)
                          (levels nat-listp))
  :returns (new-ps nat-listp)
  (b* (((when (endp ps)) (nat-list-fix run))
       (p (lnfix (car ps)))
       ((when (>= (lnfix (nth p levels)) (lnfix level)))
        (pos-reverse-runs (cdr ps) level (cons p run) levels)))
    (append (nat-list-fix run)
            (cons p (pos-reverse-runs (cdr ps) level nil levels))))
  :verify-guards nil
  :hooks nil)

; See bidi-reorder-items.

(define pos-reorder ((ps nat-listp)
                     (level natp)
                     (lowest natp)
                     (levels nat-listp))
  :returns (new-ps nat-listp)
  (b* ((level (lnfix level))
       ((when (or (equal level 0)
                  (< level (lnfix lowest))))
        (nat-list-fix ps)))
    (pos-reorder (pos-reverse-runs ps level nil levels)
                 (- level 1)
                 lowest
                 levels))
  :measure (nfix level)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :hooks nil)

; The positions from a position on.

(define pos-range ((start natp) (n natp))
  :returns (ps nat-listp)
  (if (zp n)
      nil
    (cons (lnfix start)
          (pos-range (+ 1 (lnfix start)) (- n 1))))
  :hooks nil)

(defrulel pos-items-of-cons
  (equal (pos-items (cons p ps) levels)
         (cons (make-bidi-display-item :position p
                                       :level (nth (nfix p) levels))
               (pos-items ps levels)))
  :enable pos-items)

(defrulel pos-items-when-not-consp
  (implies (not (consp ps))
           (equal (pos-items ps levels)
                  nil))
  :enable pos-items)

(defrulel consp-of-pos-items
  (equal (consp (pos-items ps levels))
         (consp ps))
  :expand ((pos-items ps levels)))

(defrulel car-of-pos-items
  (implies (consp ps)
           (equal (car (pos-items ps levels))
                  (make-bidi-display-item :position (car ps)
                                          :level (nth (nfix (car ps))
                                                      levels))))
  :expand ((pos-items ps levels)))

(defrulel cdr-of-pos-items
  (equal (cdr (pos-items ps levels))
         (pos-items (cdr ps) levels))
  :enable pos-items)

(defrulel pos-items-of-append
  (equal (pos-items (append x y) levels)
         (append (pos-items x levels) (pos-items y levels)))
  :induct (len x)
  :enable len)

(defrulel bidi-display-item-list-fix-of-pos-items
  (equal (bidi-display-item-list-fix (pos-items ps levels))
         (pos-items ps levels))
  :induct (len ps)
  :enable len)

(defrulel bidi-display-item-list-positions-of-pos-items
  (equal (bidi-display-item-list-positions (pos-items ps levels))
         (nat-list-fix ps))
  :induct (len ps)
  :enable (bidi-display-item-list-positions len))

(defrulel bidi-reverse-runs-of-pos-items
  (implies (and (nat-listp ps)
                (nat-listp run))
           (equal (bidi-reverse-runs (pos-items ps levels)
                                     level
                                     (pos-items run levels))
                  (pos-items (pos-reverse-runs ps level run levels) levels)))
  :induct (pos-reverse-runs ps level run levels)
  :enable pos-reverse-runs
  :expand ((:free (r) (bidi-reverse-runs (pos-items ps levels) level r))
           (:free (r) (bidi-reverse-runs nil level r))))

(defrulel bidi-reverse-runs-of-pos-items-and-nil
  (implies (nat-listp ps)
           (equal (bidi-reverse-runs (pos-items ps levels) level nil)
                  (pos-items (pos-reverse-runs ps level nil levels) levels)))
  :use (:instance bidi-reverse-runs-of-pos-items (run nil)))

(defrulel bidi-reorder-items-of-pos-items
  (implies (nat-listp ps)
           (equal (bidi-reorder-items (pos-items ps levels) level lowest)
                  (pos-items (pos-reorder ps level lowest levels) levels)))
  :induct (pos-reorder ps level lowest levels)
  :enable pos-reorder
  :expand ((:free (level) (bidi-reorder-items (pos-items ps levels)
                                              level
                                              lowest))))

(local
 (defun nthcdr-induct (pos levels)
   (declare (xargs :measure (nfix (- (len levels) (nfix pos)))
                   :hints (("Goal" :in-theory (enable o-p o-finp o<)))))
   (if (< (nfix pos) (len levels))
       (nthcdr-induct (+ 1 (nfix pos)) levels)
     (list pos levels))))

(defrulel nthcdr-when-at-least-len
  (implies (and (true-listp x)
                (<= (len x) (nfix n)))
           (equal (nthcdr n x)
                  nil))
  :induct (nthcdr n x)
  :enable (nthcdr len))

(defrulel natp-of-nth-when-nat-listp
  (implies (and (nat-listp x)
                (< (nfix n) (len x)))
           (natp (nth n x)))
  :induct (nth n x)
  :enable (nth len))

(defrulel integerp-of-nth-when-nat-listp
  (implies (and (nat-listp x)
                (< (nfix n) (len x)))
           (and (integerp (nth n x))
                (<= 0 (nth n x))))
  :use natp-of-nth-when-nat-listp
  :disable natp-of-nth-when-nat-listp)

(defrulel nth-when-nat-listp
  (implies (and (nat-listp x)
                (< (nfix n) (len x)))
           (nth n x))
  :use natp-of-nth-when-nat-listp
  :disable natp-of-nth-when-nat-listp)

(defrulel cdr-of-nthcdr-local
  (equal (cdr (nthcdr n x))
         (nthcdr (+ 1 (nfix n)) x))
  :induct (nthcdr n x)
  :enable nthcdr)

(defrulel bidi-display-items-of-nthcdr
  (implies (and (nat-listp levels)
                (natp pos)
                (<= pos (len levels)))
           (equal (bidi-display-items (nthcdr pos levels) pos)
                  (pos-items (pos-range pos (- (len levels) pos)) levels)))
  :induct (nthcdr-induct pos levels)
  :enable pos-range
  :expand ((bidi-display-items (nthcdr pos levels) pos)
           (:free (pos) (bidi-display-items nil pos))))

(defrulel bidi-display-items-in-terms-of-pos-items
  (implies (nat-listp levels)
           (equal (bidi-display-items levels 0)
                  (pos-items (pos-range 0 (len levels)) levels)))
  :use (:instance bidi-display-items-of-nthcdr (pos 0)))

;;;;;;;;;;;;;;;;;;;;

; Rule L2 with the inserted character:
; the two characters stay next to each other,
; and each step that reverses them changes their order.

(defrulel pos-reverse-runs-of-pos-expand
  (implies (and (nat-listp ps)
                (nat-listp run)
                (natp j)
                (< j (len levels))
                (booleanp flip))
           (b* ((flip1 (if (<= (nfix level) (nfix (nth j levels)))
                           (not flip)
                         flip)))
             (equal (pos-reverse-runs (pos-expand ps j flip)
                                      level
                                      (pos-expand run j flip1)
                                      (dup-nth j levels))
                    (pos-expand (pos-reverse-runs ps level run levels)
                                j
                                flip1))))
  :induct (pos-reverse-runs ps level run levels)
  :enable (pos-reverse-runs pos-twin)
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :expand ((pos-expand ps j flip)
           (:free (x y r) (pos-reverse-runs (cons x y)
                                            level
                                            r
                                            (dup-nth j levels)))))

(defrulel pos-reverse-runs-of-pos-expand-and-nil
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len levels))
                (booleanp flip))
           (equal (pos-reverse-runs (pos-expand ps j flip)
                                    level
                                    nil
                                    (dup-nth j levels))
                  (pos-expand (pos-reverse-runs ps level nil levels)
                              j
                              (if (<= (nfix level) (nfix (nth j levels)))
                                  (not flip)
                                flip))))
  :use (:instance pos-reverse-runs-of-pos-expand
                  (run nil)
                  (flip flip)))

; The order of the two characters after rule L2,
; from a level down to the lowest odd level.

(define twin-flip ((flip booleanp) (level natp) (lowest natp) (lj natp))
  :returns (new-flip booleanp)
  (b* ((flip (if flip t nil))
       (level (lnfix level))
       ((when (or (equal level 0)
                  (< level (lnfix lowest))))
        flip))
    (twin-flip (if (<= level (lnfix lj)) (not flip) flip)
               (- level 1)
               lowest
               lj))
  :measure (nfix level)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks nil)

(defrulel pos-reorder-when-done
  (implies (or (zp level)
               (< level (nfix lowest)))
           (equal (pos-reorder ps level lowest levels)
                  (nat-list-fix ps)))
  :expand ((pos-reorder ps level lowest levels)))

(defrulel twin-flip-when-done
  (implies (or (zp level)
               (< level (nfix lowest)))
           (equal (twin-flip flip level lowest lj)
                  (if flip t nil)))
  :expand ((twin-flip flip level lowest lj)))

(local
 (defun reorder-induct (ps level lowest levels flip lj)
   (declare (xargs :measure (nfix level)
                   :hints (("Goal" :in-theory (enable o-p o-finp o<)))))
   (let ((level (nfix level)))
     (if (or (equal level 0)
             (< level (nfix lowest)))
         (list ps flip)
       (reorder-induct (pos-reverse-runs ps level nil levels)
                       (- level 1)
                       lowest
                       levels
                       (if (<= level (nfix lj)) (not flip) flip)
                       lj)))))

(defrulel pos-reorder-of-pos-expand
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len levels))
                (booleanp flip))
           (equal (pos-reorder (pos-expand ps j flip)
                               level
                               lowest
                               (dup-nth j levels))
                  (pos-expand (pos-reorder ps level lowest levels)
                              j
                              (twin-flip flip
                                         level
                                         lowest
                                         (nfix (nth j levels))))))
  :induct (reorder-induct ps level lowest levels flip (nfix (nth j levels)))
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :expand ((pos-reorder (pos-expand ps j flip) level lowest (dup-nth j levels))
           (pos-reorder ps level lowest levels)
           (:free (lj) (twin-flip flip level lowest lj))))

; From a level at most that of the two characters,
; each step reverses them.

(defrulel twin-flip-when-at-most
  (implies (and (natp level)
                (natp lj)
                (<= level lj)
                (posp lowest)
                (booleanp flip))
           (equal (twin-flip flip level lowest lj)
                  (if (and (<= lowest level)
                           (evenp (- level lowest)))
                      (not flip)
                    flip)))
  :induct (twin-flip flip level lowest lj)
  :enable twin-flip)

; Above the level of the two characters, no step reverses them.

(defrulel twin-flip-when-above
  (implies (and (natp level)
                (natp lj)
                (< lj level)
                (booleanp flip))
           (equal (twin-flip flip level lowest lj)
                  (twin-flip flip lj lowest lj)))
  :induct (twin-flip flip level lowest lj)
  :enable twin-flip
  :expand ((twin-flip flip lj lowest lj)))

(defrulel twin-flip-of-nil
  (implies (and (natp highest)
                (natp lj)
                (<= lj highest)
                (natp lowest)
                (oddp lowest)
                (implies (oddp lj) (<= lowest lj)))
           (equal (twin-flip nil highest lowest lj)
                  (oddp lj)))
  :enable oddp
  :disable twin-flip-when-at-most
  :use (:instance twin-flip-when-at-most
                  (flip nil)
                  (level lj))
  :cases ((equal highest lj)))

;;;;;;;;;;;;;;;;;;;;

; The highest level and the lowest odd level do not change.

(defrulel bidi-highest-level-of-pos-items-of-pos-expand
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len levels)))
           (equal (bidi-highest-level
                   (pos-items (pos-expand ps j flip) (dup-nth j levels)))
                  (bidi-highest-level (pos-items ps levels))))
  :induct (len ps)
  :enable (len pos-twin max)
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :expand ((pos-expand ps j flip)
           (bidi-highest-level (pos-items ps levels))
           (:free (a b) (bidi-highest-level (cons a b)))))

(defrulel bidi-lowest-odd-level-of-pos-items-of-pos-expand
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len levels)))
           (equal (bidi-lowest-odd-level
                   (pos-items (pos-expand ps j flip) (dup-nth j levels)))
                  (bidi-lowest-odd-level (pos-items ps levels))))
  :induct (len ps)
  :enable (len pos-twin min)
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :expand ((pos-expand ps j flip)
           (bidi-lowest-odd-level (pos-items ps levels))
           (:free (a b) (bidi-lowest-odd-level (cons a b)))))

(defrulel bidi-highest-level-of-pos-items-bound
  (implies (and (nat-listp ps)
                (member-equal j ps))
           (<= (nfix (nth j levels))
               (bidi-highest-level (pos-items ps levels))))
  :rule-classes :linear
  :induct (len ps)
  :enable (len max member-equal)
  :expand ((bidi-highest-level (pos-items ps levels))))

(defrulel natp-of-bidi-lowest-odd-level
  (implies (bidi-lowest-odd-level items)
           (and (natp (bidi-lowest-odd-level items))
                (oddp (bidi-lowest-odd-level items))))
  :induct (len items)
  :enable (len oddp min)
  :expand ((bidi-lowest-odd-level items)))

(defrulel bidi-lowest-odd-level-of-pos-items-bound
  (implies (and (nat-listp ps)
                (member-equal j ps)
                (oddp (nfix (nth j levels))))
           (and (bidi-lowest-odd-level (pos-items ps levels))
                (<= (bidi-lowest-odd-level (pos-items ps levels))
                    (nfix (nth j levels)))))
  :induct (len ps)
  :enable (len oddp min member-equal)
  :expand ((bidi-lowest-odd-level (pos-items ps levels))))

; The positions of a paragraph, with one character inserted.

(defrulel member-equal-of-pos-range
  (implies (and (natp s)
                (natp j)
                (<= s j)
                (< j (+ s (nfix n))))
           (member-equal j (pos-range s n)))
  :induct (pos-range s n)
  :enable pos-range)

(defrulel pos-expand-of-pos-range-when-above
  (implies (and (natp s)
                (natp j)
                (< j s))
           (equal (pos-expand (pos-range s n) j flip)
                  (pos-range (+ 1 s) n)))
  :induct (pos-range s n)
  :enable pos-range)

(defrulel pos-range-in-terms-of-pos-expand
  (implies (and (natp s)
                (natp n)
                (natp j)
                (<= s j)
                (< j (+ s n)))
           (equal (pos-range s (+ 1 n))
                  (pos-expand (pos-range s n) j nil)))
  :induct (pos-range s n)
  :enable (pos-range pos-twin))

(defrulel nat-listp-of-dup-nth
  (implies (nat-listp x)
           (nat-listp (dup-nth n x)))
  :induct (dup-nth n x)
  :enable dup-nth)

; Rule L2 with the inserted character:
; it comes right after the character before it at an even level,
; and right before it at an odd level.

(defrule bidi-order-of-levels-of-dup-nth
  (implies (and (nat-listp levels)
                (natp j)
                (< j (len levels)))
           (equal (bidi-order-of-levels (dup-nth j levels))
                  (pos-expand (bidi-order-of-levels levels)
                              j
                              (oddp (nth j levels)))))
  :enable bidi-order-of-levels
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :use ((:instance bidi-lowest-odd-level-of-pos-items-bound
                   (ps (pos-range 0 (len levels))))
        (:instance bidi-highest-level-of-pos-items-bound
                   (ps (pos-range 0 (len levels))))
        (:instance natp-of-nth-when-nat-listp (x levels) (n j))))

;;;;;;;;;;;;;;;;;;;;

; Rules L2 and L3 with the inserted character.

(defrulel pos-move-marks-of-pos-expand-at-odd-level-and-nil
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len cps))
                (< j (len levels))
                (oddp (nfix (nth j levels)))
                (bidi-combining-mark-p c ver))
           (equal (pos-move-marks (pos-expand ps j t)
                                  nil
                                  (insert-after-nth j c cps)
                                  (dup-nth j levels)
                                  ver)
                  (pos-expand (pos-move-marks ps nil cps levels ver) j nil)))
  :use (:instance pos-move-marks-of-pos-expand-at-odd-level (pending nil)))

(defrulel pos-move-marks-of-pos-expand-at-even-level-and-nil
  (implies (and (nat-listp ps)
                (natp j)
                (< j (len cps))
                (< j (len levels))
                (not (oddp (nfix (nth j levels)))))
           (equal (pos-move-marks (pos-expand ps j nil)
                                  nil
                                  (insert-after-nth j c cps)
                                  (dup-nth j levels)
                                  ver)
                  (pos-expand (pos-move-marks ps nil cps levels ver) j nil)))
  :use (:instance pos-move-marks-of-pos-expand-at-even-level (pending nil)))

(defrule pos-display-of-insert-after-nth
  (implies (and (nat-listp levels)
                (natp j)
                (< j (len levels))
                (< j (len cps))
                (or (bidi-combining-mark-p c ver)
                    (not (oddp (nth j levels)))))
           (equal (pos-display (insert-after-nth j c cps)
                               (dup-nth j levels)
                               ver)
                  (pos-expand (pos-display cps levels ver) j nil)))
  :enable pos-display
  :disable (nth-of-dup-nth nth-of-insert-after-nth)
  :use ((:instance natp-of-nth-when-nat-listp (x levels) (n j))
        (:instance pos-move-marks-of-pos-expand-at-even-level-and-nil
                   (ps (bidi-order-of-levels levels)))))

; Rules L2 and L3 do not look at a character
; other than to check whether it is a combining mark.

(defrule pos-move-marks-of-update-nth
  (implies (and (natp j)
                (< j (len cps))
                (equal (bidi-combining-mark-p d ver)
                       (bidi-combining-mark-p (nth j cps) ver)))
           (equal (pos-move-marks ps pending (update-nth j d cps) levels ver)
                  (pos-move-marks ps pending cps levels ver)))
  :induct (pos-move-marks ps pending cps levels ver)
  :enable pos-move-marks)

(defrule pos-display-of-update-nth
  (implies (and (natp j)
                (< j (len cps))
                (equal (bidi-combining-mark-p d ver)
                       (bidi-combining-mark-p (nth j cps) ver)))
           (equal (pos-display (update-nth j d cps) levels ver)
                  (pos-display cps levels ver)))
  :enable pos-display)

;;;;;;;;;;;;;;;;;;;;

; The display of a paragraph in terms of its order of display.

(local
 (defun nth-induct (p cps levels)
   (if (or (zp p)
           (endp cps))
       (list p cps levels)
     (nth-induct (- p 1) (cdr cps) (cdr levels)))))

(defrulel bidi-shown-char-at-of-bidi-shown-chars
  (implies (equal (len levels) (len cps))
           (equal (bidi-shown-char-at p (bidi-shown-chars cps levels))
                  (make-bidi-shown-char :code-point (nth (nfix p) cps)
                                        :level (nth (nfix p) levels))))
  :induct (nth-induct p cps levels)
  :enable (len nth default-car default-cdr)
  :expand ((bidi-shown-chars cps levels)
           (:free (x) (bidi-shown-char-at p x))))

(defrulel bidi-shown-chars-at-in-terms-of-pos-shown
  (implies (equal (len levels) (len cps))
           (equal (bidi-shown-chars-at ps (bidi-shown-chars cps levels))
                  (pos-shown ps cps levels)))
  :induct (len ps)
  :enable (bidi-shown-chars-at len)
  :expand ((pos-shown ps cps levels)))

(defrulel bidi-move-marks-of-pos-shown-and-nil
  (equal (bidi-move-marks (pos-shown ps cps levels) nil ver)
         (pos-shown (pos-move-marks ps nil cps levels ver) cps levels))
  :use (:instance bidi-move-marks-of-pos-shown (pending nil))
  :disable bidi-move-marks-of-pos-shown)

(defrule bidi-arrange-with-levels-in-terms-of-pos-display
  (implies (and (code-point-listp cps)
                (nat-listp levels)
                (equal (len levels) (len cps)))
           (equal (bidi-arrange-with-levels cps levels ver)
                  (pos-shown (pos-display cps levels ver) cps levels)))
  :enable (bidi-arrange-with-levels pos-display))
