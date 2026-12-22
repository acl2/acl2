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
(include-book "bidi-boundary-neutrals")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book is a step of the proof of the theorem
; of the book source-code-ordering-theorem.lisp, which includes it locally.
; See that book for the outline of the proof.
;
; The book bidi-boundary-neutrals.lisp proves that the characters
; of the bidirectional class BN (Boundary Neutral) do not change
; the order in which the algorithm displays the other characters of a text.
; This book proves the same of the two orders of a line of source code:
; the basic ordering (function BASIC-ORDERING-ORDER) and the order
; of the line with the isolates inserted, displayed by the algorithm
; (function BASIC-ORDERING-WITH-ISOLATES-ORDER).
; Each of the two orders of a line is the same order of the line
; whose atoms are without their characters of the class BN
; (function SOURCE-ATOM-LIST-WITHOUT-BOUNDARY-NEUTRALS),
; with each position replaced by the position of the same character
; in the line (theorems
; BASIC-ORDERING-ORDER-IN-TERMS-OF-WITHOUT-BOUNDARY-NEUTRALS and
; BASIC-ORDERING-WITH-ISOLATES-ORDER-IN-TERMS-OF-WITHOUT-BOUNDARY-NEUTRALS).
; The two theorems hold for every line.
; So the two orders of a line are the same
; when those of the line without the characters of the class BN are.
;
; - The basic ordering.  The order of each atom comes from the theorem
;   BIDI-ORDER-OF-PART-IN-TERMS-OF-BIDI-REMOVE-BOUNDARY-NEUTRALS,
;   which is about a text that is a part of a longer one,
;   and the atoms are put one after the other in both lines.
;
; - The line with the isolates.  The inserted characters are not
;   of the class BN, and the number of PDI after an atom does not depend
;   on the characters of that class.  So the line with the isolates
;   of the atoms without those characters is the line with the isolates
;   without those characters, and the theorem of the other book
;   gives its order.  The origins of the characters, which say
;   where each character was before the isolates were inserted
;   (function BASIC-ORDERING-WITH-ISOLATES-ORIGINS),
;   are compared atom by atom.

(local (in-theory (enable fix)))

(defrulel nfix-when-natp-local
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

;;;;;;;;;;;;;;;;;;;; the atoms without their characters of class BN

(define source-atom-without-boundary-neutrals ((atom source-atom-p)
                                               (ver versionp))
  :returns (new-atom source-atom-p)
  (change-source-atom atom
                      :code-points
                      (bidi-remove-boundary-neutral-code-points
                       (source-atom->code-points atom)
                       ver))
  :hooks nil)

(define source-atom-list-without-boundary-neutrals ((atoms source-atom-listp)
                                                    (ver versionp))
  :returns (new-atoms source-atom-listp)
  (if (endp atoms)
      nil
    (cons (source-atom-without-boundary-neutrals (car atoms) ver)
          (source-atom-list-without-boundary-neutrals (cdr atoms) ver)))
  :hooks nil)

(defrulel source-atom-list-without-boundary-neutrals-when-not-consp
  (implies (not (consp atoms))
           (equal (source-atom-list-without-boundary-neutrals atoms ver)
                  nil))
  :enable source-atom-list-without-boundary-neutrals)

(defrulel source-atom-list-without-boundary-neutrals-when-consp
  (implies (consp atoms)
           (equal (source-atom-list-without-boundary-neutrals atoms ver)
                  (cons (source-atom-without-boundary-neutrals (car atoms) ver)
                        (source-atom-list-without-boundary-neutrals
                         (cdr atoms)
                         ver))))
  :enable source-atom-list-without-boundary-neutrals)

(defrule source-atom->code-points-of-source-atom-without-boundary-neutrals
  (equal (source-atom->code-points
          (source-atom-without-boundary-neutrals atom ver))
         (bidi-remove-boundary-neutral-code-points
          (source-atom->code-points atom)
          ver))
  :enable source-atom-without-boundary-neutrals)

(defrule source-atom->kind-of-source-atom-without-boundary-neutrals
  (equal (source-atom->kind (source-atom-without-boundary-neutrals atom ver))
         (source-atom->kind atom))
  :enable source-atom-without-boundary-neutrals)

(defrule source-atom-direction-of-source-atom-without-boundary-neutrals
  (equal (source-atom-direction
          (source-atom-without-boundary-neutrals atom ver)
          order)
         (source-atom-direction atom order))
  :enable source-atom-direction)

(defrule source-atom-isolate-of-source-atom-without-boundary-neutrals
  (equal (source-atom-isolate
          (source-atom-without-boundary-neutrals atom ver)
          order)
         (source-atom-isolate atom order))
  :enable source-atom-isolate)

;;;;;;;;;;;;;;;;;;;; code points and characters

(defrulel code-points-to-bidi-chars-of-append
  (equal (code-points-to-bidi-chars (append x y) ver)
         (append (code-points-to-bidi-chars x ver)
                 (code-points-to-bidi-chars y ver)))
  :induct (len x)
  :enable (len append code-points-to-bidi-chars))

(defrulel code-points-to-bidi-chars-when-not-consp
  (implies (not (consp cps))
           (equal (code-points-to-bidi-chars cps ver)
                  nil))
  :enable code-points-to-bidi-chars)

(defrulel code-points-to-bidi-chars-of-cons
  (equal (code-points-to-bidi-chars (cons cp cps) ver)
         (cons (code-point-bidi-char cp ver)
               (code-points-to-bidi-chars cps ver)))
  :enable code-points-to-bidi-chars)

(defrulel bidi-char->class-of-code-point-bidi-char
  (equal (bidi-char->class (code-point-bidi-char cp ver))
         (code-point-bidi-class cp ver))
  :enable code-point-bidi-char)

(defrulel len-of-bidi-remove-boundary-neutral-code-points
  (equal (len (bidi-remove-boundary-neutral-code-points cps ver))
         (len (bidi-remove-boundary-neutrals
               (code-points-to-bidi-chars cps ver))))
  :use (:instance len-of-code-points-to-bidi-chars
                  (cps (bidi-remove-boundary-neutral-code-points cps ver)))
  :disable len-of-code-points-to-bidi-chars)

(defrulel bidi-remove-boundary-neutral-code-points-of-append
  (equal (bidi-remove-boundary-neutral-code-points (append x y) ver)
         (append (bidi-remove-boundary-neutral-code-points x ver)
                 (bidi-remove-boundary-neutral-code-points y ver)))
  :induct (len x)
  :enable (len append bidi-remove-boundary-neutral-code-points))

(defrule source-atom-list-code-points-of-without-boundary-neutrals
  (equal (source-atom-list-code-points
          (source-atom-list-without-boundary-neutrals atoms ver))
         (bidi-remove-boundary-neutral-code-points
          (source-atom-list-code-points atoms)
          ver))
  :induct (len atoms)
  :enable (len
           source-atom-list-code-points
           bidi-remove-boundary-neutral-code-points))

(defrulel classes-of-isolates-at-version-fix
  (b* ((ver (version-fix ver)))
    (and (equal (bidi-class-kind (code-point-bidi-class #x2066 ver))
                :left-to-right-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2067 ver))
                :right-to-left-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
                :first-strong-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
                :pop-directional-isolate)))
  :rule-classes nil
  :enable version-fix-in-terms-of-version-case)

(defrulel classes-of-isolates
  (and (equal (bidi-class-kind (code-point-bidi-class #x2066 ver))
              :left-to-right-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2067 ver))
              :right-to-left-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
              :first-strong-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
              :pop-directional-isolate))
  :use classes-of-isolates-at-version-fix)

(defrulel class-of-atom-order-isolate
  (not (equal (bidi-class-kind
               (code-point-bidi-class (atom-order-isolate order) ver))
              :boundary-neutral))
  :enable atom-order-isolate)

(defrulel class-of-source-atom-isolate
  (not (equal (bidi-class-kind
               (code-point-bidi-class (source-atom-isolate atom order) ver))
              :boundary-neutral))
  :enable source-atom-isolate)

;;;;;;;;;;;;;;;;;;;; the basic ordering

(defrulel nat-list-add-when-not-consp
  (implies (not (consp x))
           (equal (nat-list-add x offset)
                  nil))
  :enable nat-list-add)

(defrulel nat-list-add-of-append
  (equal (nat-list-add (append x y) offset)
         (append (nat-list-add x offset)
                 (nat-list-add y offset)))
  :induct (len x)
  :enable (len append nat-list-add))

(defrulel nat-list-add-of-nat-list-add
  (implies (and (natp a)
                (natp b))
           (equal (nat-list-add (nat-list-add x a) b)
                  (nat-list-add x (+ a b))))
  :induct (len x)
  :enable (len nat-list-add))

(defruledl nat-list-add-of-bidi-order-of-chars
  (implies (and (natp a)
                (natp b))
           (equal (nat-list-add (bidi-order-of-chars chars direction a) b)
                  (bidi-order-of-chars chars direction (+ a b))))
  :induct (bidi-order-of-chars chars direction a)
  :enable ((:induction bidi-order-of-chars))
  :expand ((:free (offset) (bidi-order-of-chars chars direction offset))))

(defrulel nat-list-add-of-bidi-order-of-chars-of-zero
  (implies (natp offset)
           (equal (nat-list-add (bidi-order-of-chars chars direction 0) offset)
                  (bidi-order-of-chars chars direction offset)))
  :use (:instance nat-list-add-of-bidi-order-of-chars (a 0) (b offset)))

; The order of display of an atom, at its position in the line.
(defrulel bidi-original-positions-of-bidi-display-order
  (implies (natp position)
           (equal (bidi-original-positions
                   (nat-list-add
                    (bidi-display-order
                     (bidi-remove-boundary-neutral-code-points cps ver)
                     direction
                     ver)
                    (len prefix))
                   (append prefix
                           (bidi-positions-without-boundary-neutrals
                            (code-points-to-bidi-chars cps ver)
                            position)
                           suffix))
                  (nat-list-add (bidi-display-order cps direction ver)
                                position)))
  :enable bidi-display-order
  :use (:instance bidi-order-of-part-in-terms-of-bidi-remove-boundary-neutrals
                  (chars (code-points-to-bidi-chars cps ver))
                  (offset position)))

(local
 (defun atoms-induction (atoms position prefix ver)
   (if (endp atoms)
       (list position prefix ver)
     (atoms-induction
      (cdr atoms)
      (+ position (len (source-atom->code-points (car atoms))))
      (append prefix
              (bidi-positions-without-boundary-neutrals
               (code-points-to-bidi-chars
                (source-atom->code-points (car atoms))
                ver)
               position))
      ver))))

(defruledl basic-ordering-order-from-and-boundary-neutrals
  (implies (natp position)
           (equal (basic-ordering-order-from atoms order position ver)
                  (bidi-original-positions
                   (basic-ordering-order-from
                    (source-atom-list-without-boundary-neutrals atoms ver)
                    order
                    (len prefix)
                    ver)
                   (append prefix
                           (bidi-positions-without-boundary-neutrals
                            (code-points-to-bidi-chars
                             (source-atom-list-code-points atoms)
                             ver)
                            position)))))
  :induct (atoms-induction atoms position prefix ver)
  :enable (basic-ordering-order-from source-atom-list-code-points)
  :disable (atom-order-fix-when-left-to-right
            atom-order-fix-when-right-to-left))

(defruled basic-ordering-order-in-terms-of-without-boundary-neutrals
  (equal (basic-ordering-order atoms order ver)
         (bidi-original-positions
          (basic-ordering-order
           (source-atom-list-without-boundary-neutrals atoms ver)
           order
           ver)
          (bidi-positions-without-boundary-neutrals
           (code-points-to-bidi-chars (source-atom-list-code-points atoms)
                                      ver)
           0)))
  :enable basic-ordering-order
  :use (:instance basic-ordering-order-from-and-boundary-neutrals
                  (position 0)
                  (prefix nil)))

;;;;;;;;;;;;;;;;;;;; the line with the isolates

(defrulel bidi-remove-boundary-neutral-code-points-of-repeat-of-pdi
  (equal (bidi-remove-boundary-neutral-code-points (repeat n #x2069) ver)
         (repeat n #x2069))
  :induct (repeat n #x2069)
  :enable (repeat bidi-remove-boundary-neutral-code-points))

(defrulel unmatched-isolate-initiators-of-remove-boundary-neutrals
  (equal (unmatched-isolate-initiators
          (bidi-remove-boundary-neutral-code-points cps ver)
          open
          ver)
         (unmatched-isolate-initiators cps open ver))
  :induct (unmatched-isolate-initiators cps open ver)
  :enable (unmatched-isolate-initiators
           bidi-remove-boundary-neutral-code-points
           bidi-class-isolate-initiator-p))

(defrulel bidi-remove-boundary-neutral-code-points-of-cons
  (equal (bidi-remove-boundary-neutral-code-points (cons cp cps) ver)
         (if (equal (bidi-class-kind (code-point-bidi-class cp ver))
                    :boundary-neutral)
             (bidi-remove-boundary-neutral-code-points cps ver)
           (cons (code-point-fix cp)
                 (bidi-remove-boundary-neutral-code-points cps ver))))
  :enable bidi-remove-boundary-neutral-code-points)

(defrulel bidi-remove-boundary-neutral-code-points-when-not-consp
  (implies (not (consp cps))
           (equal (bidi-remove-boundary-neutral-code-points cps ver)
                  nil))
  :enable bidi-remove-boundary-neutral-code-points)

(defrulel source-atom-with-isolates-of-source-atom-without-boundary-neutrals
  (equal (source-atom-with-isolates
          (source-atom-without-boundary-neutrals atom ver)
          order
          ver)
         (bidi-remove-boundary-neutral-code-points
          (source-atom-with-isolates atom order ver)
          ver))
  :enable source-atom-with-isolates)

(defrulel source-atom-list-with-isolates-of-without-boundary-neutrals
  (equal (source-atom-list-with-isolates
          (source-atom-list-without-boundary-neutrals atoms ver)
          order
          ver)
         (bidi-remove-boundary-neutral-code-points
          (source-atom-list-with-isolates atoms order ver)
          ver))
  :induct (len atoms)
  :enable (len source-atom-list-with-isolates))

(defrule basic-ordering-with-isolates-of-without-boundary-neutrals
  (equal (basic-ordering-with-isolates
          (source-atom-list-without-boundary-neutrals atoms ver)
          order
          ver)
         (bidi-remove-boundary-neutral-code-points
          (basic-ordering-with-isolates atoms order ver)
          ver))
  :enable basic-ordering-with-isolates)

;;;;;;;;;;;;;;;;;;;; the origins

; The origins of the characters that are not of class BN.
(local
 (defun keep-origins (chars origins)
   (cond ((endp chars) nil)
         ((equal (bidi-class-kind (bidi-char->class (car chars)))
                 :boundary-neutral)
          (keep-origins (cdr chars) (cdr origins)))
         (t (cons (car origins)
                  (keep-origins (cdr chars) (cdr origins)))))))

; Origins that are positions in a list, replaced by the elements there.
(local
 (defun remap-origins (origins table)
   (cond ((endp origins) nil)
         ((car origins)
          (cons (nfix (nth (nfix (car origins)) (nat-list-fix table)))
                (remap-origins (cdr origins) table)))
         (t (cons nil (remap-origins (cdr origins) table))))))

(defrulel len-of-keep-origins
  (equal (len (keep-origins chars origins))
         (len (bidi-remove-boundary-neutrals chars)))
  :induct (keep-origins chars origins)
  :enable (len bidi-remove-boundary-neutrals))

(defrulel source-origin-listp-of-keep-origins
  (implies (source-origin-listp origins)
           (source-origin-listp (keep-origins chars origins)))
  :induct (keep-origins chars origins))

(defrulel source-origin-listp-of-remap-origins
  (source-origin-listp (remap-origins origins table))
  :induct (remap-origins origins table))

(defruledl nthcdr-of-+-of-1
  (implies (natp a)
           (equal (nthcdr (+ 1 a) l)
                  (cdr (nthcdr a l))))
  :induct (nthcdr a l)
  :enable (nthcdr natp))

(local
 (defun keep-induction (chars position p)
   (cond ((endp chars) (list position p))
         ((equal (bidi-class-kind (bidi-char->class (car chars)))
                 :boundary-neutral)
          (keep-induction (cdr chars) (+ 1 position) p))
         ((zp p) nil)
         (t (keep-induction (cdr chars) (+ 1 position) (- p 1))))))

(defruledl nth-of-keep-origins-when-below
  (implies (and (natp position)
                (natp p)
                (< p (len (bidi-remove-boundary-neutrals chars))))
           (equal (nth (nth p
                            (bidi-positions-without-boundary-neutrals
                             chars
                             position))
                       origins)
                  (nth p (keep-origins chars (nthcdr position origins)))))
  :induct (keep-induction chars position p)
  :enable (len nth bidi-remove-boundary-neutrals
               bidi-positions-without-boundary-neutrals
               nthcdr-of-+-of-1 zp))

(defrulel nth-when-not-below
  (implies (and (natp p)
                (<= (len x) p))
           (equal (nth p x) nil))
  :induct (nth p x)
  :enable (nth len))

; The origin of a position of the line without the characters of class BN.
; A position after the end gives position 0, whose origin is NIL.
(defrulel nth-of-keep-origins
  (implies (and (natp p)
                (not (car origins)))
           (equal (nth (nfix (nth p
                                  (bidi-positions-without-boundary-neutrals
                                   chars
                                   0)))
                       origins)
                  (nth p (keep-origins chars origins))))
  :cases ((< p (len (bidi-remove-boundary-neutrals chars))))
  :use (:instance nth-of-keep-origins-when-below (position 0))
  :enable nth)

(defrulel source-origins-of-positions-of-bidi-original-positions
  (implies (and (source-origin-listp origins)
                (not (car origins))
                (nat-listp positions))
           (equal (source-origins-of-positions
                   (bidi-original-positions
                    positions
                    (bidi-positions-without-boundary-neutrals chars 0))
                   origins)
                  (source-origins-of-positions positions
                                               (keep-origins chars origins))))
  :induct (len positions)
  :enable (len nat-listp source-origins-of-positions
               bidi-original-positions)
  :disable keep-origins)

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

;;;;;;;;;;;;;;;;;;;; the origins of the line with the isolates

(defrulel keep-origins-of-append
  (implies (equal (len origins1) (len chars1))
           (equal (keep-origins (append chars1 chars2)
                                (append origins1 origins2))
                  (append (keep-origins chars1 origins1)
                          (keep-origins chars2 origins2))))
  :induct (keep-origins chars1 origins1)
  :enable (len append))

(defrulel keep-origins-of-pdis
  (equal (keep-origins (code-points-to-bidi-chars (repeat n #x2069) ver)
                       (repeat n nil))
         (repeat n nil))
  :induct (repeat n nil)
  :enable repeat)

(defruledl keep-origins-of-source-origins-from-of-len
  (implies (natp position)
           (equal (keep-origins chars
                                (source-origins-from (len chars) position))
                  (bidi-positions-without-boundary-neutrals chars position)))
  :induct (bidi-positions-without-boundary-neutrals chars position)
  :enable (len bidi-positions-without-boundary-neutrals)
  :expand ((:free (n) (source-origins-from n position))))

(defrulel keep-origins-of-source-origins-from
  (implies (and (natp position)
                (equal n (len chars)))
           (equal (keep-origins chars (source-origins-from n position))
                  (bidi-positions-without-boundary-neutrals chars position)))
  :enable keep-origins-of-source-origins-from-of-len
  :disable keep-origins)

(defrulel remap-origins-of-append
  (equal (remap-origins (append x y) table)
         (append (remap-origins x table)
                 (remap-origins y table)))
  :induct (len x)
  :enable (len append))

(defrulel remap-origins-of-repeat-of-nil
  (equal (remap-origins (repeat n nil) table)
         (repeat n nil))
  :induct (repeat n nil)
  :enable repeat)

(defrulel natp-of-nth-of-nat-list-fix
  (implies (< (nfix q) (len x))
           (natp (nth q (nat-list-fix x))))
  :induct (nth q x)
  :enable (nth len nat-list-fix)
  :rule-classes (:rewrite :type-prescription))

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
                (equal n (len y)))
           (equal (remap-origins (source-origins-from n (len x))
                                 (append x y z))
                  y))
  :enable remap-origins-of-source-origins-from-lemma
  :disable remap-origins)

; The number of characters of the atoms with their isolates.
(local
 (defun isolates-length (atoms ver)
   (if (endp atoms)
       0
     (+ 2
        (len (source-atom->code-points (car atoms)))
        (unmatched-isolate-initiators
         (source-atom->code-points (car atoms))
         0
         ver)
        (isolates-length (cdr atoms) ver)))))

(defrulel len-of-source-atom-list-with-isolates
  (equal (len (source-atom-list-with-isolates atoms order ver))
         (isolates-length atoms ver))
  :induct (len atoms)
  :enable (len source-atom-list-with-isolates source-atom-with-isolates))

(defrulel len-of-source-atom-list-with-isolates-origins
  (equal (len (source-atom-list-with-isolates-origins atoms position ver))
         (isolates-length atoms ver))
  :induct (source-atom-list-with-isolates-origins atoms position ver)
  :enable (len source-atom-list-with-isolates-origins
               source-atom-with-isolates-origins))

(defruledl keep-origins-of-source-atom-list-with-isolates-origins
  (implies (natp position)
           (equal (keep-origins
                   (code-points-to-bidi-chars
                    (source-atom-list-with-isolates atoms order ver)
                    ver)
                   (source-atom-list-with-isolates-origins atoms position ver))
                  (remap-origins
                   (source-atom-list-with-isolates-origins
                    (source-atom-list-without-boundary-neutrals atoms ver)
                    (len prefix)
                    ver)
                   (append prefix
                           (bidi-positions-without-boundary-neutrals
                            (code-points-to-bidi-chars
                             (source-atom-list-code-points atoms)
                             ver)
                            position)))))
  :induct (atoms-induction atoms position prefix ver)
  :enable (source-atom-list-with-isolates
           source-atom-with-isolates
           source-atom-list-with-isolates-origins
           source-atom-with-isolates-origins
           source-atom-list-code-points))

(defrulel car-of-basic-ordering-with-isolates-origins
  (equal (car (basic-ordering-with-isolates-origins atoms ver))
         nil)
  :enable basic-ordering-with-isolates-origins)

(defrulel keep-origins-of-basic-ordering-with-isolates-origins
  (equal (keep-origins
          (code-points-to-bidi-chars
           (basic-ordering-with-isolates atoms order ver)
           ver)
          (basic-ordering-with-isolates-origins atoms ver))
         (remap-origins
          (basic-ordering-with-isolates-origins
           (source-atom-list-without-boundary-neutrals atoms ver)
           ver)
          (bidi-positions-without-boundary-neutrals
           (code-points-to-bidi-chars (source-atom-list-code-points atoms)
                                      ver)
           0)))
  :enable (basic-ordering-with-isolates
           basic-ordering-with-isolates-origins)
  :use (:instance keep-origins-of-source-atom-list-with-isolates-origins
                  (position 0)
                  (prefix nil)))

;;;;;;;;;;;;;;;;;;;; the order of the line with the isolates

(defruledl bidi-display-order-and-boundary-neutrals
  (implies (syntaxp (not (and (consp cps)
                              (eq (car cps)
                                  'bidi-remove-boundary-neutral-code-points))))
           (equal (bidi-display-order cps direction ver)
                  (bidi-original-positions
                   (bidi-display-order
                    (bidi-remove-boundary-neutral-code-points cps ver)
                    direction
                    ver)
                   (bidi-positions-without-boundary-neutrals
                    (code-points-to-bidi-chars cps ver)
                    0))))
  :use
  bidi-display-order-in-terms-of-bidi-remove-boundary-neutral-code-points)

(defruled
  basic-ordering-with-isolates-order-in-terms-of-without-boundary-neutrals
  (equal (basic-ordering-with-isolates-order atoms order direction ver)
         (bidi-original-positions
          (basic-ordering-with-isolates-order
           (source-atom-list-without-boundary-neutrals atoms ver)
           order
           direction
           ver)
          (bidi-positions-without-boundary-neutrals
           (code-points-to-bidi-chars (source-atom-list-code-points atoms)
                                      ver)
           0)))
  :enable (basic-ordering-with-isolates-order
           bidi-display-order-and-boundary-neutrals)
  :disable (keep-origins remap-origins))

;;;;;;;;;;;;;;;;;;;; the levels in the basic ordering

(defrulel len-of-bidi-levels-of-chars-when-bidi-char-listp
  (implies (bidi-char-listp chars)
           (equal (len (bidi-levels-of-chars chars direction))
                  (len chars)))
  :induct (bidi-levels-of-chars chars direction)
  :enable ((:induction bidi-levels-of-chars) nfix)
  :expand ((bidi-levels-of-chars chars direction)
           (bidi-levels-of-chars nil direction)))

(defrulel len-of-bidi-levels
  (equal (len (bidi-levels cps direction ver))
         (len cps))
  :enable bidi-levels)

(defruledl bidi-levels-and-boundary-neutrals
  (implies (syntaxp (not (and (consp cps)
                              (eq (car cps)
                                  'bidi-remove-boundary-neutral-code-points))))
           (equal (bidi-levels cps direction ver)
                  (bidi-restore-boundary-neutrals
                   (code-points-to-bidi-chars cps ver)
                   (bidi-levels
                    (bidi-remove-boundary-neutral-code-points cps ver)
                    direction
                    ver))))
  :use bidi-levels-in-terms-of-bidi-remove-boundary-neutral-code-points)

(defruled basic-ordering-levels-in-terms-of-without-boundary-neutrals
  (equal (basic-ordering-levels atoms order ver)
         (bidi-restore-boundary-neutrals
          (code-points-to-bidi-chars (source-atom-list-code-points atoms)
                                     ver)
          (basic-ordering-levels
           (source-atom-list-without-boundary-neutrals atoms ver)
           order
           ver)))
  :induct (len atoms)
  :enable (len
           basic-ordering-levels
           source-atom-list-code-points
           bidi-levels-and-boundary-neutrals))

;;;;;;;;;;;;;;;;;;;; the levels of the line with the isolates

; The characters that were in the line.
(local
 (defun origin-chars (chars origins)
   (cond ((endp chars) nil)
         ((acl2::maybe-natp-fix (car origins))
          (cons (bidi-char-fix (car chars))
                (origin-chars (cdr chars) (cdr origins))))
         (t (origin-chars (cdr chars) (cdr origins))))))

(local
 (defun levels-induction (chars levels origins)
   (cond ((endp chars) (list levels origins))
         ((equal (bidi-class-kind (bidi-char->class (car chars)))
                 :boundary-neutral)
          (levels-induction (cdr chars) levels (cdr origins)))
         (t (levels-induction (cdr chars) (cdr levels) (cdr origins))))))

(defrulel source-levels-of-originals-of-bidi-restore-boundary-neutrals
  (implies (and (equal (len origins) (len chars))
                (equal (len levels)
                       (len (bidi-remove-boundary-neutrals chars))))
           (equal (source-levels-of-originals
                   (bidi-restore-boundary-neutrals chars levels)
                   origins)
                  (bidi-restore-boundary-neutrals
                   (origin-chars chars origins)
                   (source-levels-of-originals levels
                                               (keep-origins chars origins)))))
  :induct (levels-induction chars levels origins)
  :enable (len
           source-levels-of-originals
           bidi-restore-boundary-neutrals
           bidi-remove-boundary-neutrals))

(defrulel source-levels-of-originals-of-remap-origins
  (implies (source-origin-listp origins)
           (equal (source-levels-of-originals levels
                                              (remap-origins origins table))
                  (source-levels-of-originals levels origins)))
  :induct (source-levels-of-originals levels origins)
  :enable source-levels-of-originals)

(defrulel origin-chars-of-append
  (implies (equal (len origins1) (len chars1))
           (equal (origin-chars (append chars1 chars2)
                                (append origins1 origins2))
                  (append (origin-chars chars1 origins1)
                          (origin-chars chars2 origins2))))
  :induct (origin-chars chars1 origins1)
  :enable (len append))

(defrulel origin-chars-of-pdis
  (equal (origin-chars (code-points-to-bidi-chars (repeat n #x2069) ver)
                       (repeat n nil))
         nil)
  :induct (repeat n nil)
  :enable repeat)

(local
 (defun origins-induction (chars position)
   (if (endp chars)
       position
     (origins-induction (cdr chars) (+ 1 position)))))

(defruledl origin-chars-of-source-origins-from-of-len
  (implies (natp position)
           (equal (origin-chars chars
                                (source-origins-from (len chars) position))
                  (bidi-char-list-fix chars)))
  :induct (origins-induction chars position)
  :enable (len bidi-char-list-fix)
  :expand ((:free (n) (source-origins-from n position))))

(defrulel origin-chars-of-source-origins-from
  (implies (and (natp position)
                (equal n (len chars)))
           (equal (origin-chars chars (source-origins-from n position))
                  (bidi-char-list-fix chars)))
  :enable origin-chars-of-source-origins-from-of-len
  :disable origin-chars)

(defrulel origin-chars-of-source-atom-list-with-isolates-origins
  (implies (natp position)
           (equal (origin-chars
                   (code-points-to-bidi-chars
                    (source-atom-list-with-isolates atoms order ver)
                    ver)
                   (source-atom-list-with-isolates-origins atoms position ver))
                  (code-points-to-bidi-chars
                   (source-atom-list-code-points atoms)
                   ver)))
  :induct (source-atom-list-with-isolates-origins atoms position ver)
  :enable (source-atom-list-with-isolates
           source-atom-with-isolates
           source-atom-list-with-isolates-origins
           source-atom-with-isolates-origins
           source-atom-list-code-points))

(defrulel origin-chars-of-basic-ordering-with-isolates-origins
  (equal (origin-chars
          (code-points-to-bidi-chars
           (basic-ordering-with-isolates atoms order ver)
           ver)
          (basic-ordering-with-isolates-origins atoms ver))
         (code-points-to-bidi-chars (source-atom-list-code-points atoms)
                                    ver))
  :enable (basic-ordering-with-isolates
           basic-ordering-with-isolates-origins))

(defrulel len-of-basic-ordering-with-isolates
  (equal (len (basic-ordering-with-isolates atoms order ver))
         (+ 2 (isolates-length atoms ver)))
  :enable basic-ordering-with-isolates)

(defrulel len-of-basic-ordering-with-isolates-origins
  (equal (len (basic-ordering-with-isolates-origins atoms ver))
         (+ 2 (isolates-length atoms ver)))
  :enable basic-ordering-with-isolates-origins)

(defruled
  basic-ordering-with-isolates-levels-in-terms-of-without-boundary-neutrals
  (equal (basic-ordering-with-isolates-levels atoms order direction ver)
         (bidi-restore-boundary-neutrals
          (code-points-to-bidi-chars (source-atom-list-code-points atoms)
                                     ver)
          (basic-ordering-with-isolates-levels
           (source-atom-list-without-boundary-neutrals atoms ver)
           order
           direction
           ver)))
  :enable (basic-ordering-with-isolates-levels
           bidi-levels-and-boundary-neutrals)
  :disable (keep-origins remap-origins origin-chars))
