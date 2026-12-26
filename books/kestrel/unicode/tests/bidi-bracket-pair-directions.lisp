; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the bracket pairs of a paragraph with the directions
; that rule N0 of the Unicode Bidirectional Algorithm gives them,
; and a comparison of those directions with the levels of the brackets.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../bidi-bracket-pair-directions")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defconst *ltr* (paragraph-direction-left-to-right))

(defconst *rtl* (paragraph-direction-right-to-left))

; The bracket pairs of a paragraph of code points,
; each as the positions of its two brackets and the keyword
; of its direction, or nil.

(defun shown-pairs (dpairs)
  (if (endp dpairs)
      nil
    (b* (((directed-bracket-pair dpair) (car dpairs)))
      (cons (list dpair.open
                  dpair.close
                  (and dpair.direction (bidi-class-kind dpair.direction)))
            (shown-pairs (cdr dpairs))))))

(defun pairs-of (cps direction ver)
  (b* ((chars (code-points-to-bidi-chars cps ver))
       (level (bidi-paragraph-embedding-level chars direction)))
    (shown-pairs (bidi-paragraph-directed-pairs chars level))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; In a paragraph from left to right.
; (a): a character inside has the embedding direction.
; a(U+05D0): the character inside has the opposite direction,
; and the character before the pair does not.
; U+05D0(U+05D1): the character before the pair has it too.
; ( ): no character inside has a direction.

(assert-in-all-versions
 (and (equal (pairs-of '(#x28 #x61 #x29) *ltr* ver)
             '((0 2 :left-to-right)))
      (equal (pairs-of '(#x61 #x28 #x5D0 #x29) *ltr* ver)
             '((1 3 :left-to-right)))
      (equal (pairs-of '(#x5D0 #x28 #x5D1 #x29) *ltr* ver)
             '((1 3 :right-to-left)))
      (equal (pairs-of '(#x28 #x20 #x29) *ltr* ver)
             '((0 2 nil)))))

; (a) in a paragraph from right to left: the letter has the opposite
; direction, and the start of the paragraph does not.

(assert-in-all-versions
 (equal (pairs-of '(#x28 #x61 #x29) *rtl* ver)
        '((0 2 :right-to-left))))

; A pair inside another: a(U+05D0[U+05D1]).
; The outer pair comes first.

(assert-in-all-versions
 (equal (pairs-of '(#x61 #x28 #x5D0 #x5B #x5D1 #x5D #x29) *ltr* ver)
        '((1 6 :left-to-right) (3 5 :right-to-left))))

; (U+05D0[)]: the closing parenthesis ends the pair of the opening one,
; and the square brackets are not a pair [UAX #9, BD16].

(assert-in-all-versions
 (equal (pairs-of '(#x28 #x5D0 #x5B #x29 #x5D) *ltr* ver)
        '((0 3 :left-to-right))))

; The positions count the characters that rule X9 removes:
; U+200B ZERO WIDTH SPACE has the class BN.

(assert-in-all-versions
 (equal (pairs-of '(#x5D0 #x200B #x28 #x5D1 #x29) *ltr* ver)
        '((2 4 :right-to-left))))

; A pair inside an isolate from right to left,
; U+2067 RIGHT-TO-LEFT ISOLATE to U+2069 POP DIRECTIONAL ISOLATE:
; the embedding direction is R there.

(assert-in-all-versions
 (equal (pairs-of '(#x61 #x2067 #x28 #x5D1 #x29 #x2069) *ltr* ver)
        '((2 4 :right-to-left))))

; A pair around an isolate and a pair inside it are in two
; isolating run sequences: (a RLI [U+05D1] PDI).
; The sequence that starts first comes first.

(assert-in-all-versions
 (equal (pairs-of '(#x28 #x61 #x2067 #x5B #x5D1 #x5D #x2069 #x29) *ltr* ver)
        '((0 7 :left-to-right) (3 5 :right-to-left))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The directions against the levels of the algorithm.
; Rules N1 and N2 leave a bracket that rule N0 has set to L or R,
; and rules I1 and I2 put a character with the direction R at an odd level
; and one with the direction L at an even level.
; So each bracket of a pair with a direction is at an odd level
; if the direction is R and at an even level if it is L.
; The check also looks at the two characters of each pair:
; an opening and a closing parenthesis, or two square brackets.

(defun pairs-agree-p (dpairs cps levels)
  (if (endp dpairs)
      t
    (b* (((directed-bracket-pair dpair) (car dpairs))
         (open (nth dpair.open cps))
         (close (nth dpair.close cps))
         (open-level (nth dpair.open levels))
         (close-level (nth dpair.close levels))
         (rtl (equal dpair.direction (bidi-class-right-to-left))))
      (and (< dpair.open dpair.close)
           (or (and (equal open #x28) (equal close #x29))
               (and (equal open #x5B) (equal close #x5D)))
           (or (not dpair.direction)
               (and (natp open-level)
                    (natp close-level)
                    (equal (oddp open-level) rtl)
                    (equal (oddp close-level) rtl)))
           (pairs-agree-p (cdr dpairs) cps levels)))))

(defun paragraph-agrees-p (cps direction ver)
  (b* ((chars (code-points-to-bidi-chars cps ver))
       (level (bidi-paragraph-embedding-level chars direction)))
    (pairs-agree-p (bidi-paragraph-directed-pairs chars level)
                   cps
                   (bidi-paragraph-levels chars level))))

(defun paragraph-pairs (cps direction ver)
  (b* ((chars (code-points-to-bidi-chars cps ver))
       (level (bidi-paragraph-embedding-level chars direction)))
    (len (bidi-paragraph-directed-pairs chars level))))

; The paragraphs that start with the characters of a list
; (in the opposite order) and go on with at most COUNT characters
; of an alphabet, each in the two directions.
; The result is the list of the number of paragraphs,
; the number of those for which the check fails in one direction,
; and the number of bracket pairs in the two directions.

(mutual-recursion

 (defun paragraphs-agree (start count alphabet ver totals)
   (b* ((cps (reverse start))
        (totals (list (+ 1 (first totals))
                      (+ (second totals)
                         (if (and (paragraph-agrees-p cps *ltr* ver)
                                  (paragraph-agrees-p cps *rtl* ver))
                             0
                           1))
                      (+ (third totals)
                         (paragraph-pairs cps *ltr* ver)
                         (paragraph-pairs cps *rtl* ver)))))
     (if (zp count)
         totals
       (paragraphs-agree-next start count alphabet alphabet ver totals))))

 (defun paragraphs-agree-next (start count rest alphabet ver totals)
   (if (endp rest)
       totals
     (paragraphs-agree-next
      start count (cdr rest) alphabet ver
      (paragraphs-agree (cons (car rest) start)
                        (1- count)
                        alphabet
                        ver
                        totals)))))

; The letter a, U+05D0 HEBREW LETTER ALEF, the parentheses,
; the square brackets, the digit 1, U+2067 RIGHT-TO-LEFT ISOLATE,
; U+2069 POP DIRECTIONAL ISOLATE and U+202B RIGHT-TO-LEFT EMBEDDING,
; which rule X9 removes.

(defconst *pair-test-alphabet*
  '(#x61 #x5D0 #x28 #x29 #x5B #x5D #x31 #x2067 #x2069 #x202B))

(local (comp t))

; The 11,111 paragraphs of at most four characters, in each version:
; none fails, and they have 1,932 bracket pairs.

(assert-in-all-versions
 (equal (paragraphs-agree nil 4 *pair-test-alphabet* ver '(0 0 0))
        '(11111 0 1932)))

; The 111,111 paragraphs of at most five characters, in the newest version:
; none fails, and they have 28,892 bracket pairs.

(assert-event
 (equal (paragraphs-agree nil
                          5
                          *pair-test-alphabet*
                          (version-v18.0.0)
                          '(0 0 0))
        '(111111 0 28892)))
