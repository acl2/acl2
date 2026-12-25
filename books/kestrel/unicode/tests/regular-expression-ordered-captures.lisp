; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the captures of the groups of a regular expression
; in the three named orders of the matches.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../regular-expression-ordered-captures")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; The regular expression of one code point, and the repetitions
; X*, X+ and X? as repetitions with numbers, which is how
; the :rejecting order has a rule of its own for them.

(defun letter (cp)
  (declare (xargs :guard (code-point-p cp)))
  (regular-expression-class (character-class-of-code-point cp)))

(defun star (regex)
  (declare (xargs :guard (regular-expression-p regex)))
  (regular-expression-repeat regex 0 nil t))

(defun plus (regex)
  (declare (xargs :guard (regular-expression-p regex)))
  (regular-expression-repeat regex 1 nil t))

(defun option (regex)
  (declare (xargs :guard (regular-expression-p regex)))
  (regular-expression-repeat regex 0 1 t))

; The stretches of the groups from the number K to the number N,
; from a list of captures: the start and the end, or nil.

(defun stretches (captures k n)
  (declare (xargs :guard (and (group-capture-listp captures)
                              (natp k)
                              (natp n))
                  :measure (nfix (- (+ 1 (nfix n)) (nfix k)))))
  (if (or (not (mbt (and (natp k) (natp n))))
          (< n k))
      nil
    (cons (b* ((capture? (group-capture-with-index k captures)))
            (and capture?
                 (list (group-capture->start capture?)
                       (group-capture->end capture?))))
          (stretches captures (+ 1 k) n))))

; The first match of a regular expression with N groups in a text,
; in an order: nil, or the start, the end, and the stretch of each group.

(defun found (order regex n text ver)
  (declare (xargs :guard (and (match-order-p order)
                              (regular-expression-p regex)
                              (natp n)
                              (code-point-listp text)
                              (versionp ver))))
  (mv-let (found start end captures)
      (regular-expression-ordered-search-captures order regex text ver)
    (and found
         (list* start end (stretches captures 1 n)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; (?:(a)|b)* in the text ab.  The three orders match the whole text.
; In the :passing order and in the :ending order the group has the letter a,
; which it matched in the first repetition.  In the :rejecting order
; it has no capture: the second repetition started without it.

(defconst *group-or-letter*
  (star (regular-expression-alt
         (regular-expression-group 1 (letter #x61))
         (letter #x62))))

(assert-in-all-versions
 (and (equal (found (match-order-passing) *group-or-letter* 1 '(#x61 #x62)
                    ver)
             '(0 2 (0 1)))
      (equal (found (match-order-ending) *group-or-letter* 1 '(#x61 #x62)
                    ver)
             '(0 2 (0 1)))
      (equal (found (match-order-rejecting) *group-or-letter* 1
                    '(#x61 #x62) ver)
             '(0 2 nil))))

; In the text ba the group matches in the last repetition,
; and it has the letter a in the three orders.

(assert-in-all-versions
 (and (equal (found (match-order-passing) *group-or-letter* 1 '(#x62 #x61)
                    ver)
             '(0 2 (1 2)))
      (equal (found (match-order-ending) *group-or-letter* 1 '(#x62 #x61)
                    ver)
             '(0 2 (1 2)))
      (equal (found (match-order-rejecting) *group-or-letter* 1
                    '(#x62 #x61) ver)
             '(0 2 (1 2)))))

; (a(b)?)+ in the text aba.  The first group has the last letter a.
; The second group matched in the first repetition and not in the second:
; it has the letter b in the first two orders,
; and no capture in the :rejecting order.

(defconst *nested-groups*
  (plus (regular-expression-group
         1
         (regular-expression-concat
          (letter #x61)
          (option (regular-expression-group 2 (letter #x62)))))))

(assert-in-all-versions
 (and (equal (found (match-order-passing) *nested-groups* 2
                    '(#x61 #x62 #x61) ver)
             '(0 3 (2 3) (1 2)))
      (equal (found (match-order-ending) *nested-groups* 2
                    '(#x61 #x62 #x61) ver)
             '(0 3 (2 3) (1 2)))
      (equal (found (match-order-rejecting) *nested-groups* 2
                    '(#x61 #x62 #x61) ver)
             '(0 3 (2 3) nil))))

; (a*)* in the text b, which is an example of [ECMA-262]
; in the notes of the operation RepeatMatcher.
; The three orders match the empty stretch at the start.
; In the first two the group has that empty stretch.
; In the :rejecting order the repetition that matches the empty stretch
; is rejected, and the group has no capture.

(defconst *star-of-star*
  (star (regular-expression-group 1 (star (letter #x61)))))

(assert-in-all-versions
 (and (equal (found (match-order-passing) *star-of-star* 1 '(#x62) ver)
             '(0 0 (0 0)))
      (equal (found (match-order-ending) *star-of-star* 1 '(#x62) ver)
             '(0 0 (0 0)))
      (equal (found (match-order-rejecting) *star-of-star* 1 '(#x62) ver)
             '(0 0 nil))))

; (z)((a+)?(b+)?(c))* in the text zaacbbbcac, which is another example
; of the same notes.  The whole text is matched.
; In the :rejecting order the groups have z, ac, a, nothing and c,
; as the notes say: the fourth group matched bbb in the second repetition,
; and the third repetition started without that capture.
; In the first two orders the fourth group has bbb.

(defconst *five-groups*
  (regular-expression-concat
   (regular-expression-group 1 (letter #x7A))
   (star (regular-expression-group
          2
          (regular-expression-concat*
           (option (regular-expression-group 3 (plus (letter #x61))))
           (option (regular-expression-group 4 (plus (letter #x62))))
           (regular-expression-group 5 (letter #x63)))))))

(defconst *five-groups-text*
  '(#x7A #x61 #x61 #x63 #x62 #x62 #x62 #x63 #x61 #x63))

(assert-in-all-versions
 (and (equal (found (match-order-rejecting) *five-groups* 5
                    *five-groups-text* ver)
             '(0 10 (0 1) (8 10) (8 9) nil (9 10)))
      (equal (found (match-order-ending) *five-groups* 5
                    *five-groups-text* ver)
             '(0 10 (0 1) (8 10) (8 9) (4 7) (9 10)))
      (equal (found (match-order-passing) *five-groups* 5
                    *five-groups-text* ver)
             '(0 10 (0 1) (8 10) (8 9) (4 7) (9 10)))))

; A repetition with a greatest number: ((a)|b){2} in the text ab.
; The second group has the letter a in the first two orders,
; where the repetition is two copies, and none in the :rejecting order.

(assert-in-all-versions
 (b* ((regex (regular-expression-repeat
              (regular-expression-group
               1
               (regular-expression-alt
                (regular-expression-group 2 (letter #x61))
                (letter #x62)))
              2 2 t)))
   (and (equal (found (match-order-ending) regex 2 '(#x61 #x62) ver)
               '(0 2 (1 2) (0 1)))
        (equal (found (match-order-rejecting) regex 2 '(#x61 #x62) ver)
               '(0 2 (1 2) nil)))))

; A repetition that is not made keeps the captures:
; (a)(?:(b))* in the text a.  And the captures of a match
; are those of the way that leads to it:
; (?:(a)b|(a))c in the text ac has the second group and not the first.

(assert-in-all-versions
 (and (equal (found (match-order-rejecting)
                    (regular-expression-concat
                     (regular-expression-group 1 (letter #x61))
                     (star (regular-expression-group 2 (letter #x62))))
                    2 '(#x61) ver)
             '(0 1 (0 1) nil))
      (equal (found (match-order-rejecting)
                    (regular-expression-concat
                     (regular-expression-alt
                      (regular-expression-concat
                       (regular-expression-group 1 (letter #x61))
                       (letter #x62))
                      (regular-expression-group 2 (letter #x61)))
                     (letter #x63))
                    2 '(#x61 #x63) ver)
             '(0 2 nil (0 1)))))

; (?:b|(a))* in the text ab: the group is in the second alternative,
; and the captures are those of (?:(a)|b)*.

(assert-in-all-versions
 (b* ((regex (star (regular-expression-alt
                    (letter #x62)
                    (regular-expression-group 1 (letter #x61))))))
   (and (equal (found (match-order-passing) regex 1 '(#x61 #x62) ver)
               '(0 2 (0 1)))
        (equal (found (match-order-ending) regex 1 '(#x61 #x62) ver)
               '(0 2 (0 1)))
        (equal (found (match-order-rejecting) regex 1 '(#x61 #x62) ver)
               '(0 2 nil)))))

; (?:(^)|a)+b in the text ab.  In the :ending order the repetition
; that matches the empty stretch at the start ends the X+,
; so the match is the one whose first repetition is the letter a,
; and the group has no capture.  With X followed by X* in place of X+,
; the first X matches the empty stretch, and the group has it.
; In the :rejecting order the group of X+ has no capture.

(defconst *start-or-letter*
  (regular-expression-alt
   (regular-expression-group 1 (regular-expression-start-of-text))
   (letter #x61)))

(assert-in-all-versions
 (b* ((x+ (regular-expression-concat (plus *start-or-letter*)
                                     (letter #x62)))
      (xx* (regular-expression-concat*
            *start-or-letter*
            (star *start-or-letter*)
            (letter #x62))))
   (and (equal (found (match-order-ending) x+ 1 '(#x61 #x62) ver)
               '(0 2 nil))
        (equal (found (match-order-ending) xx* 1 '(#x61 #x62) ver)
               '(0 2 (0 0)))
        (equal (found (match-order-rejecting) x+ 1 '(#x61 #x62) ver)
               '(0 2 nil)))))

; (?:b|^){0}a in the text of a space and the letter a:
; a part that is repeated zero times takes no part in a match,
; and the three orders find the letter.

(assert-in-all-versions
 (b* ((regex (regular-expression-concat
              (regular-expression-repeat
               (regular-expression-alt (letter #x62)
                                       (regular-expression-start-of-text))
               0 0 t)
              (letter #x61))))
   (and (equal (found (match-order-passing) regex 0 '(#x20 #x61) ver)
               '(1 2))
        (equal (found (match-order-ending) regex 0 '(#x20 #x61) ver)
               '(1 2))
        (equal (found (match-order-rejecting) regex 0 '(#x20 #x61) ver)
               '(1 2)))))

; The numbers of the groups of a regular expression,
; and a list of captures without those of some groups.

(assert-event
 (and (equal (regular-expression-group-indices *five-groups*)
             '(1 2 3 4 5))
      (equal (regular-expression-group-indices *group-or-letter*) '(1))
      (equal (group-captures-without
              '(2 3)
              (list (group-capture 3 4 5)
                    (group-capture 1 0 1)
                    (group-capture 2 1 2)
                    (group-capture 1 0 0)))
             (list (group-capture 1 0 1)
                   (group-capture 1 0 0)))))

; The first match with captures is the first match of the order:
; the three first results of the two searches are the same.

(assert-in-all-versions
 (b* (((mv found1 start1 end1 &)
       (regular-expression-ordered-search-captures (match-order-ending)
                                                   *five-groups*
                                                   *five-groups-text*
                                                   ver))
      ((mv found2 start2 end2)
       (regular-expression-ordered-search (match-order-ending)
                                          *five-groups*
                                          *five-groups-text*
                                          ver)))
   (and found1
        found2
        (equal (list start1 end1) (list start2 end2)))))
