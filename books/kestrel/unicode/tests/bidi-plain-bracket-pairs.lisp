; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The two theorems about the bracket pairs of a plain paragraph,
; evaluated on small paragraphs, and a paragraph that is not plain
; for which their conclusions do not hold.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../bidi-plain-bracket-pairs")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; The two sides of the first theorem, for a paragraph of code points
; at a paragraph embedding level: the bracket pairs with directions,
; without the directions, and the bracket pairs of the characters
; as one isolating run sequence.

(defun pairs-in-sequences (cps level ver)
  (directed-bracket-pair-list-pairs
   (bidi-paragraph-directed-pairs (code-points-to-bidi-chars cps ver)
                                  level)))

(defun pairs-in-one-sequence (cps ver)
  (b* ((chars (code-points-to-bidi-chars cps ver)))
    (bidi-bracket-pairs (bidi-char-list-classes chars)
                        (bidi-char-list-brackets chars))))

; The two sides of the second theorem.

(defun overflow-in-sequences (cps level ver)
  (bidi-paragraph-bracket-overflow-p (code-points-to-bidi-chars cps ver)
                                     level))

(defun overflow-in-one-sequence (cps ver)
  (b* ((chars (code-points-to-bidi-chars cps ver)))
    (bidi-bracket-pairs-overflow-p (bidi-char-list-classes chars)
                                   (bidi-char-list-brackets chars))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The plain paragraph a[U+05D0(b)]: two pairs, one inside the other,
; at the paragraph embedding levels 0 and 1.

(defconst *nested* '(#x61 #x5B #x5D0 #x28 #x62 #x29 #x5D))

(assert-in-all-versions
 (and (bidi-plain-p *nested* ver)
      (equal (pairs-in-one-sequence *nested* ver)
             (list (make-bracket-pair :open 1 :close 6)
                   (make-bracket-pair :open 3 :close 5)))
      (equal (pairs-in-sequences *nested* 0 ver)
             (pairs-in-one-sequence *nested* ver))
      (equal (pairs-in-sequences *nested* 1 ver)
             (pairs-in-one-sequence *nested* ver))
      (not (overflow-in-sequences *nested* 0 ver))
      (not (overflow-in-one-sequence *nested* ver))))

; A paragraph that is not plain:
; ( U+2067 RIGHT-TO-LEFT ISOLATE ) U+2069 POP DIRECTIONAL ISOLATE.
; The closing parenthesis is in the isolate,
; which is an isolating run sequence of its own,
; so the paragraph has no bracket pair;
; the characters taken as one sequence have one.

(defconst *isolate* '(#x28 #x2067 #x29 #x2069))

(assert-in-all-versions
 (and (not (bidi-plain-p *isolate* ver))
      (equal (pairs-in-sequences *isolate* 0 ver) nil)
      (equal (pairs-in-one-sequence *isolate* ver)
             (list (make-bracket-pair :open 0 :close 2)))))

; The search gives up at the 64th opening bracket that waits:
; a plain paragraph of 64 opening parentheses, and one of 63.

(defun opening-parentheses (count)
  (if (zp count)
      nil
    (cons #x28 (opening-parentheses (1- count)))))

(assert-in-all-versions
 (and (overflow-in-sequences (opening-parentheses 64) 0 ver)
      (overflow-in-one-sequence (opening-parentheses 64) ver)
      (not (overflow-in-sequences (opening-parentheses 63) 0 ver))
      (not (overflow-in-one-sequence (opening-parentheses 63) ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The two theorems on every paragraph of at most COUNT characters
; of an alphabet, at the paragraph embedding levels 0 and 1.
; The result is the list of the number of paragraphs,
; the number of those that are plain,
; and the number of plain ones for which a theorem fails.

(defun plain-paragraph-agrees-p (cps ver)
  (b* ((pairs (pairs-in-one-sequence cps ver))
       (overflow (overflow-in-one-sequence cps ver)))
    (and (equal (pairs-in-sequences cps 0 ver) pairs)
         (equal (pairs-in-sequences cps 1 ver) pairs)
         (equal (overflow-in-sequences cps 0 ver) overflow)
         (equal (overflow-in-sequences cps 1 ver) overflow))))

(mutual-recursion

 (defun plain-paragraphs (start count alphabet ver totals)
   (b* ((cps (reverse start))
        (plain (bidi-plain-p cps ver))
        (totals (list (+ 1 (first totals))
                      (+ (second totals) (if plain 1 0))
                      (+ (third totals)
                         (if (and plain
                                  (not (plain-paragraph-agrees-p cps ver)))
                             1
                           0)))))
     (if (zp count)
         totals
       (plain-paragraphs-next start count alphabet alphabet ver totals))))

 (defun plain-paragraphs-next (start count rest alphabet ver totals)
   (if (endp rest)
       totals
     (plain-paragraphs-next
      start count (cdr rest) alphabet ver
      (plain-paragraphs (cons (car rest) start)
                        (1- count)
                        alphabet
                        ver
                        totals)))))

; The letter a, U+05D0 HEBREW LETTER ALEF, the parentheses,
; the square brackets, the digit 1, U+0661 ARABIC-INDIC DIGIT ONE,
; U+0300 COMBINING GRAVE ACCENT, and U+2067 RIGHT-TO-LEFT ISOLATE,
; with which a paragraph is not plain.

(defconst *plain-test-alphabet*
  '(#x61 #x5D0 #x28 #x29 #x5B #x5D #x31 #x661 #x300 #x2067))

(local (comp t))

; The 11,111 paragraphs of at most four characters, in each version:
; 7,381 are plain, and the theorems fail on none of them.

(assert-in-all-versions
 (equal (plain-paragraphs nil 4 *plain-test-alphabet* ver '(0 0 0))
        '(11111 7381 0)))
