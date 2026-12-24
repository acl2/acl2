; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the two named orders of the matches of a regular expression:
; the texts on which they differ, and some on which they do not.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../regular-expression-match-orders")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; The first match in an order, as a list of the start and the end,
; or nil if there is none.

(defun first-match (order regex text ver)
  (declare (xargs :guard (and (match-order-p order)
                              (regular-expression-p regex)
                              (code-point-listp text)
                              (versionp ver))))
  (mv-let (found start end)
      (regular-expression-ordered-search order regex text ver)
    (and found (list start end))))

(defconst *passing* (match-order-passing))

(defconst *ending* (match-order-ending))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The example of the topic regular-expression-match-orders.
; X is a choice between a position that is not a boundary of the class
; of the letter a, and that letter; the text is aa.
; X matches the first letter, and then the empty stretch at 1.
; In the :passing order that empty match is passed over,
; and X+ goes on to the whole text;
; in the :ending order it ends the repetition after the first letter.
; X followed by X* has the first letter in both orders.

(assert-in-all-versions
 (b* ((class (character-class-of-code-point #x61))
      (x (regular-expression-alt
          (regular-expression-not-class-boundary class)
          (regular-expression-class class)))
      (x+ (regular-expression-plus x t))
      (xx* (regular-expression-concat x (regular-expression-star x)))
      (text '(#x61 #x61)))
   (and (equal (regular-expression-match-ends x+ text 0 ver)
               '(2 1))
        (equal (regular-expression-ending-match-ends x+ text 0 ver)
               '(1 2 1))
        (equal (first-match *passing* x+ text ver) '(0 2))
        (equal (first-match *ending* x+ text ver) '(0 1))
        (equal (first-match *passing* xx* text ver) '(0 1))
        (equal (first-match *ending* xx* text ver) '(0 1))
        (not (regular-expression-repetitions-nonempty-p x+)))))

; The function for a named order is the function of that order.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (regex (regular-expression-star (regular-expression-optional a)))
      (text '(#x61 #x61)))
   (and (equal (regular-expression-ordered-match-ends *passing* regex text
                                                      0 ver)
               (regular-expression-match-ends regex text 0 ver))
        (equal (regular-expression-ordered-match-ends *ending* regex text
                                                      0 ver)
               (regular-expression-ending-match-ends regex text 0 ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; More texts on which the two orders differ.
; The class of the boundary is that of the letter a,
; and the dot is every code point.

; (\B|.)* in aaa: the whole text, and the first letter.

(assert-in-all-versions
 (b* ((class (character-class-of-code-point #x61))
      (dot (regular-expression-class (character-class-property "Any")))
      (regex (regular-expression-star
              (regular-expression-alt
               (regular-expression-not-class-boundary class)
               dot)))
      (text '(#x61 #x61 #x61)))
   (and (equal (first-match *passing* regex text ver) '(0 3))
        (equal (first-match *ending* regex text ver) '(0 1)))))

; (a*b??)+ in ab: the whole text, and the letter a.
; After a, the second repetition matches the empty stretch.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (regex (regular-expression-plus
              (regular-expression-concat
               (regular-expression-star a)
               (regular-expression-lazy-optional b))
              t))
      (text '(#x61 #x62)))
   (and (equal (first-match *passing* regex text ver) '(0 2))
        (equal (first-match *ending* regex text ver) '(0 1)))))

; (.*?)*a in a space and aa: up to the second a, and up to the first.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (dot (regular-expression-class (character-class-property "Any")))
      (regex (regular-expression-concat
              (regular-expression-star (regular-expression-lazy-star dot))
              a))
      (text '(#x20 #x61 #x61)))
   (and (equal (first-match *passing* regex text ver) '(0 3))
        (equal (first-match *ending* regex text ver) '(0 2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Texts on which the two orders do not differ.

; (|a)+ in a: the empty stretch at 0 in both orders,
; because the first match of what is repeated is empty.
; The ends are the same positions; the :ending order lists 1 twice.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (regex (regular-expression-plus
              (regular-expression-alt (regular-expression-empty) a)
              t))
      (text '(#x61)))
   (and (equal (regular-expression-match-ends regex text 0 ver)
               '(0 1))
        (equal (regular-expression-ending-match-ends regex text 0 ver)
               '(0 1 1))
        (equal (first-match *passing* regex text ver) '(0 0))
        (equal (first-match *ending* regex text ver) '(0 0)))))

; (|a)? in a: the empty stretch at 0 in both orders.
; The optional part is a choice between (|a) and the empty stretch,
; and the first match of (|a) is empty.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (regex (regular-expression-optional
              (regular-expression-alt (regular-expression-empty) a)))
      (text '(#x61)))
   (and (equal (first-match *passing* regex text ver) '(0 0))
        (equal (first-match *ending* regex text ver) '(0 0))
        (regular-expression-repetitions-nonempty-p regex))))

; No repetition of (ab|a)+b* repeats a part that can match
; the empty stretch, so the ends are the same list in both orders.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (regex (regular-expression-concat
              (regular-expression-plus
               (regular-expression-alt (regular-expression-concat a b) a)
               t)
              (regular-expression-star b)))
      (text '(#x61 #x62 #x61 #x62 #x62)))
   (and (regular-expression-repetitions-nonempty-p regex)
        (equal (regular-expression-ending-match-ends regex text 0 ver)
               (regular-expression-match-ends regex text 0 ver))
        (equal (first-match *passing* regex text ver) '(0 5))
        (equal (first-match *ending* regex text ver) '(0 5)))))

; A repetition with numbers is made of copies,
; so a copy that matches the empty stretch does not end it:
; (a|^){2}b, (a|^){2,}b, (a|^){2,3}b and (a|^){1,2}b match ab,
; as (a|^)(a|^)b does,
; with the start of the text for the first copy and a for the second.

(assert-in-all-versions
 (b* ((a (regular-expression-literal '(#x61)))
      (b (regular-expression-literal '(#x62)))
      (x (regular-expression-alt a (regular-expression-start-of-text)))
      (twice (regular-expression-concat
              (regular-expression-repeat-exactly x 2)
              b))
      (twice-or-more (regular-expression-concat
                      (regular-expression-repeat-at-least x 2 t)
                      b))
      (twice-or-thrice (regular-expression-concat
                        (regular-expression-repeat-between x 2 3 t)
                        b))
      (once-or-twice (regular-expression-concat
                      (regular-expression-repeat-between x 1 2 t)
                      b))
      (copies (regular-expression-concat
               x
               (regular-expression-concat x b)))
      (text '(#x61 #x62)))
   (and (equal (first-match *passing* twice text ver) '(0 2))
        (equal (first-match *ending* twice text ver) '(0 2))
        (equal (first-match *passing* twice-or-more text ver) '(0 2))
        (equal (first-match *ending* twice-or-more text ver) '(0 2))
        (equal (first-match *passing* twice-or-thrice text ver) '(0 2))
        (equal (first-match *ending* twice-or-thrice text ver) '(0 2))
        (equal (first-match *passing* once-or-twice text ver) '(0 2))
        (equal (first-match *ending* once-or-twice text ver) '(0 2))
        (equal (first-match *passing* copies text ver) '(0 2))
        (equal (first-match *ending* copies text ver) '(0 2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The empty text has one position, which is not a boundary of a class:
; the assertion for a boundary does not hold there, and its negation does.
; The comparison of the orders with other implementations has no empty text,
; because one of them has neither of the two there.

(assert-in-all-versions
 (b* ((class (character-class-of-code-point #x61))
      (boundary (regular-expression-class-boundary class))
      (not-boundary (regular-expression-not-class-boundary class)))
   (and (not (regular-expression-match-p boundary nil 0 0 ver))
        (regular-expression-match-p not-boundary nil 0 0 ver)
        (equal (first-match *passing* not-boundary nil ver) '(0 0))
        (equal (first-match *ending* not-boundary nil ver) '(0 0)))))
