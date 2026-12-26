; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the three named iterations over the matches
; of a regular expression in a text: the texts on which they differ,
; and some on which they do not; and the theorems about them,
; evaluated on small texts.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../regular-expression-match-iterations")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

(defconst *retrying* (match-iteration-retrying))

(defconst *advancing* (match-iteration-advancing))

(defconst *skipping* (match-iteration-skipping))

; The matches of a regular expression in a text, in an iteration
; and in the :ending order, each as a list of its start and its end.
; No repetition of the examples is on a part that can match
; the empty stretch, so the three orders are the same for them.

(defun shown-matches (matches)
  (declare (xargs :guard (match-stretch-listp matches)))
  (if (endp matches)
      nil
    (cons (list (match-stretch->start (car matches))
                (match-stretch->end (car matches)))
          (shown-matches (cdr matches)))))

(defun matches (iteration regex text ver)
  (declare (xargs :guard (and (match-iteration-p iteration)
                              (regular-expression-p regex)
                              (code-point-listp text)
                              (versionp ver))))
  (shown-matches (regular-expression-all-matches iteration
                                                 (match-order-ending)
                                                 regex
                                                 text
                                                 ver)))

(defconst *a* (regular-expression-literal '(#x61)))

(defconst *b* (regular-expression-literal '(#x62)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The first example of the topic regular-expression-match-iterations:
; a* in the text baaac.
; The :skipping iteration does not have the empty stretch at 4,
; where the match of the three letters ends.

(assert-in-all-versions
 (b* ((regex (regular-expression-star *a*))
      (text '(#x62 #x61 #x61 #x61 #x63)))
   (and (equal (matches *retrying* regex text ver)
               '((0 0) (1 4) (4 4) (5 5)))
        (equal (matches *advancing* regex text ver)
               '((0 0) (1 4) (4 4) (5 5)))
        (equal (matches *skipping* regex text ver)
               '((0 0) (1 4) (5 5))))))

; The second example of the topic: a choice between the empty
; regular expression and the letter a, in the text a.
; After the empty match at 0, the :retrying iteration has the letter.

(assert-in-all-versions
 (b* ((regex (regular-expression-alt (regular-expression-empty) *a*))
      (text '(#x61)))
   (and (equal (matches *retrying* regex text ver)
               '((0 0) (0 1) (1 1)))
        (equal (matches *advancing* regex text ver)
               '((0 0) (1 1)))
        (equal (matches *skipping* regex text ver)
               '((0 0) (1 1))))))

; The choice in the other order: the letter, then the empty stretch at 1,
; which the :skipping iteration does not have.

(assert-in-all-versions
 (b* ((regex (regular-expression-alt *a* (regular-expression-empty)))
      (text '(#x61)))
   (and (equal (matches *retrying* regex text ver)
               '((0 1) (1 1)))
        (equal (matches *advancing* regex text ver)
               '((0 1) (1 1)))
        (equal (matches *skipping* regex text ver)
               '((0 1))))))

; A text on which the three differ: a* or b, in the text aab.
; After the two letters a, the first match at 2 is the empty stretch.
; The :retrying iteration has it and then the letter b;
; the :advancing iteration has it and goes on from 3;
; the :skipping iteration does not have it, and goes on from 3.

(assert-in-all-versions
 (b* ((regex (regular-expression-alt (regular-expression-star *a*) *b*))
      (text '(#x61 #x61 #x62)))
   (and (equal (matches *retrying* regex text ver)
               '((0 2) (2 2) (2 3) (3 3)))
        (equal (matches *advancing* regex text ver)
               '((0 2) (2 2) (3 3)))
        (equal (matches *skipping* regex text ver)
               '((0 2) (3 3))))))

; The lazy optional letter a, in the text aa:
; its first match at each position is the empty stretch.

(assert-in-all-versions
 (b* ((regex (regular-expression-repeat *a* 0 1 nil))
      (text '(#x61 #x61)))
   (and (equal (matches *retrying* regex text ver)
               '((0 0) (0 1) (1 1) (1 2) (2 2)))
        (equal (matches *advancing* regex text ver)
               '((0 0) (1 1) (2 2)))
        (equal (matches *skipping* regex text ver)
               '((0 0) (1 1) (2 2))))))

; A regular expression that cannot match the empty stretch:
; one list for the three iterations.
; No match, and the empty text.

(assert-in-all-versions
 (b* ((regex (regular-expression-plus *a* t))
      (text '(#x61 #x61 #x62 #x61)))
   (and (not (regular-expression-nullable-p regex))
        (equal (matches *retrying* regex text ver) '((0 2) (3 4)))
        (equal (matches *advancing* regex text ver) '((0 2) (3 4)))
        (equal (matches *skipping* regex text ver) '((0 2) (3 4)))
        (equal (matches *retrying* regex '(#x62) ver) nil)
        (equal (matches *skipping* regex nil ver) nil)
        (equal (matches *skipping* (regular-expression-star *a*) nil ver)
               '((0 0))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions of the theorems.

; The check of the order: a list that overlaps, and a list
; with the same empty stretch twice.

(assert-event
 (and (match-stretches-in-order-p (list (make-match-stretch :start 0 :end 2)
                                        (make-match-stretch :start 2 :end 2)
                                        (make-match-stretch :start 2 :end 3))
                                  0
                                  nil)
      (not (match-stretches-in-order-p
            (list (make-match-stretch :start 0 :end 2)
                  (make-match-stretch :start 1 :end 3))
            0
            nil))
      (not (match-stretches-in-order-p
            (list (make-match-stretch :start 1 :end 1)
                  (make-match-stretch :start 1 :end 1))
            0
            nil))))

; A list without its empty stretches that start
; where the stretch before ends: the first is kept.

(assert-event
 (equal (match-stretches-without-adjacent-empty
         (list (make-match-stretch :start 0 :end 0)
               (make-match-stretch :start 1 :end 4)
               (make-match-stretch :start 4 :end 4)
               (make-match-stretch :start 5 :end 5))
         0
         nil)
        (list (make-match-stretch :start 0 :end 0)
              (make-match-stretch :start 1 :end 4)
              (make-match-stretch :start 5 :end 5))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The theorems on every text of at most COUNT characters of an alphabet,
; for a list of regular expressions, in each order.
; For each text and each regular expression:
; the lists of the three iterations are in order;
; the list of the :skipping iteration is that of the :advancing
; iteration without its empty stretches after a match;
; and the three lists are the same if the regular expression
; cannot match the empty stretch, as far as its form says.
; The result is the list of the number of the checks
; and the number of those that fail.

(defun text-agrees-p (order regex text ver)
  (declare (xargs :mode :program))
  (b* ((retrying (regular-expression-all-matches *retrying* order regex
                                                 text ver))
       (advancing (regular-expression-all-matches *advancing* order regex
                                                  text ver))
       (skipping (regular-expression-all-matches *skipping* order regex
                                                 text ver)))
    (and (match-stretches-in-order-p retrying 0 nil)
         (match-stretches-in-order-p advancing 0 nil)
         (match-stretches-in-order-p skipping 0 nil)
         (equal skipping
                (match-stretches-without-adjacent-empty advancing 0 nil))
         (or (regular-expression-nullable-p regex)
             (and (equal retrying advancing)
                  (equal advancing skipping))))))

(defun text-agrees (regexes text ver totals)
  (declare (xargs :mode :program))
  (b* (((when (endp regexes)) totals)
       (regex (car regexes))
       (ok (and (text-agrees-p (match-order-passing) regex text ver)
                (text-agrees-p (match-order-ending) regex text ver)
                (text-agrees-p (match-order-rejecting) regex text ver))))
    (text-agrees (cdr regexes)
                 text
                 ver
                 (list (+ 1 (first totals))
                       (+ (second totals) (if ok 0 1))))))

(mutual-recursion

 (defun texts-agree (start count alphabet regexes ver totals)
   (declare (xargs :mode :program))
   (b* ((totals (text-agrees regexes (reverse start) ver totals)))
     (if (zp count)
         totals
       (texts-agree-next start count alphabet alphabet regexes ver
                         totals))))

 (defun texts-agree-next (start count rest alphabet regexes ver totals)
   (declare (xargs :mode :program))
   (if (endp rest)
       totals
     (texts-agree-next
      start count (cdr rest) alphabet regexes ver
      (texts-agree (cons (car rest) start)
                   (1- count)
                   alphabet
                   regexes
                   ver
                   totals)))))

; Eight regular expressions: a*; a* or b; the empty regular expression
; or a; a or the empty regular expression; the lazy optional a;
; a+; ab or a; and the repetition (a or the empty regular expression)*,
; for which the three orders are not the same.

(defconst *test-regexes*
  (list (regular-expression-star *a*)
        (regular-expression-alt (regular-expression-star *a*) *b*)
        (regular-expression-alt (regular-expression-empty) *a*)
        (regular-expression-alt *a* (regular-expression-empty))
        (regular-expression-repeat *a* 0 1 nil)
        (regular-expression-plus *a* t)
        (regular-expression-alt (regular-expression-concat *a* *b*) *a*)
        (regular-expression-star
         (regular-expression-alt *a* (regular-expression-empty)))))

(local (comp t))

; The 364 texts of at most five characters among the letters a and b
; and the space, in each version: 2,912 checks, and none fails.

(assert-in-all-versions
 (equal (texts-agree nil 5 '(#x61 #x62 #x20) *test-regexes* ver '(0 0))
        '(2912 0)))
