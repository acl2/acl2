; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the character classes with strings, of the properties of strings,
; of the two complements and of the resolution of a class
; [UTS #18, Sections 1.2.1, 1.3 and 2.2.1 and Annexes D and E].

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../string-classes")
(include-book "../regular-expression-match-orders")

; The lists of the emoji sequences are long.
(local (comp t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; The class of the code points from one to another.

(defun from-to (min max)
  (declare (xargs :guard (and (code-point-p min) (code-point-p max))))
  (string-class-characters
   (character-class-range-list (list (make-range :min min :max max)))))

; The union of one or more classes.

(defmacro union-of (class &rest classes)
  (if (endp classes)
      class
    `(string-class-union ,class (union-of ,@classes))))

; The strings of a list that are in a class.

(defun those-in (strings class ver)
  (declare (xargs :guard (and (code-point-list-listp strings)
                              (string-class-p class)
                              (versionp ver))))
  (cond ((endp strings) nil)
        ((string-class-contains-p class (car strings) ver)
         (cons (car strings) (those-in (cdr strings) class ver)))
        (t (those-in (cdr strings) class ver))))

; Check that two sets of strings have the same strings.
; The ranges of a set are in normal form.
; In the list of a set, a string of one code point does not count,
; and the order and the repetitions do not matter.

(defun other-strings (strings)
  (declare (xargs :guard (code-point-list-listp strings)))
  (cond ((endp strings) nil)
        ((and (consp (car strings))
              (not (consp (cdar strings))))
         (other-strings (cdr strings)))
        (t (cons (car strings) (other-strings (cdr strings))))))

(defun same-set-p (set1 set2)
  (declare (xargs :guard (and (string-set-p set1) (string-set-p set2))))
  (b* ((strings1 (other-strings (string-set->strings set1)))
       (strings2 (other-strings (string-set->strings set2))))
    (and (equal (string-set->ranges set1) (string-set->ranges set2))
         (subsetp-equal strings1 strings2)
         (subsetp-equal strings2 strings1))))

; Check that two classes resolve to the same enhanced set.

(defun same-resolution-p (class1 class2 ver)
  (declare (xargs :guard (and (string-class-p class1)
                              (string-class-p class2)
                              (versionp ver))))
  (b* (((enhanced-string-set set1) (string-class-resolve class1 ver))
       ((enhanced-string-set set2) (string-class-resolve class2 ver)))
    (and (equal set1.complemented set2.complemented)
         (same-set-p set1.set set2.set))))

; The first match of a regular expression in a text, in each named order.

(defun first-matches (regex text ver)
  (declare (xargs :guard (and (regular-expression-p regex)
                              (code-point-listp text)
                              (versionp ver))))
  (b* (((mv found1 start1 end1)
        (regular-expression-ordered-search (match-order-passing)
                                           regex text ver))
       ((mv found2 start2 end2)
        (regular-expression-ordered-search (match-order-ending)
                                           regex text ver))
       ((mv found3 start3 end3)
        (regular-expression-ordered-search (match-order-rejecting)
                                           regex text ver)))
    (list (and found1 (list start1 end1))
          (and found2 (list start2 end2))
          (and found3 (list start3 end3)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Strings in a class [UTS #18, Section 2.2.1].

; [a-m\q{ch|chh|rr|}U+03B2-U+03BE] has the code points of the two ranges,
; the three strings and the empty string.

(defconst *class-with-strings*
  (union-of (from-to #x61 #x6D)
            (string-class-strings '((#x63 #x68)
                                    (#x63 #x68 #x68)
                                    (#x72 #x72)
                                    ()))
            (from-to #x3B2 #x3BE)))

(assert-in-all-versions
 (and (string-class-valid-p *class-with-strings* ver)
      (equal (string-class-outcome *class-with-strings* ver) :strings)
      (equal (those-in '((#x61) (#x6D) (#x6E) (#x72) (#x3B1) (#x3B2) (#x3BE)
                         (#x63 #x68) (#x63 #x68 #x68) (#x72 #x72) ()
                         (#x63 #x68 #x68 #x68) (#x61 #x62) (#x68 #x63))
                       *class-with-strings*
                       ver)
             '((#x61) (#x6D) (#x3B2) (#x3BE)
               (#x63 #x68) (#x63 #x68 #x68) (#x72 #x72) ()))))

; Its regular expression is the alternation
; (chh|ch|rr|[a-mU+03B2-U+03BE]|) of [UTS #18, Section 2.2.1]:
; the strings of two or more code points, the longer ones first,
; then the class of the code points, then the empty string.

(assert-in-all-versions
 (equal (string-class-expression *class-with-strings* ver)
        (regular-expression-alt
         (regular-expression-literal '(#x63 #x68 #x68))
         (regular-expression-alt
          (regular-expression-literal '(#x63 #x68))
          (regular-expression-alt
           (regular-expression-literal '(#x72 #x72))
           (regular-expression-alt
            (regular-expression-class
             (character-class-range-list
              (list (make-range :min #x61 :max #x6D)
                    (make-range :min #x3B2 :max #x3BE))))
            (regular-expression-empty)))))))

; In the text "chhx" the first match is "chh" in each named order.
; With the shorter string first, as in (ch|chh), an order that takes
; the first choice that matches finds "ch":
; this is why the longer strings come first.

(assert-in-all-versions
 (and (equal (first-matches (string-class-expression *class-with-strings* ver)
                            '(#x63 #x68 #x68 #x78)
                            ver)
             '((0 3) (0 3) (0 3)))
      (equal (first-matches (regular-expression-alt
                             (regular-expression-literal '(#x63 #x68))
                             (regular-expression-literal '(#x63 #x68 #x68)))
                            '(#x63 #x68 #x68 #x78)
                            ver)
             '((0 2) (0 2) (0 2)))))

; In the text "x" the first match is the empty string at the start.

(assert-in-all-versions
 (equal (first-matches (string-class-expression *class-with-strings* ver)
                       '(#x78)
                       ver)
        '((0 0) (0 0) (0 0))))

; A string of one code point in \q{...} is that code point:
; [a-z\q{U+1F9D0|U+1F1EB U+1F1F7}] and [a-zU+1F9D0\q{U+1F1EB U+1F1F7}]
; are the same set.

(assert-in-all-versions
 (same-resolution-p
  (string-class-union (from-to #x61 #x7A)
                      (string-class-strings '((#x1F9D0) (#x1F1EB #x1F1F7))))
  (union-of (from-to #x61 #x7A)
            (from-to #x1F9D0 #x1F9D0)
            (string-class-strings '((#x1F1EB #x1F1F7))))
  ver))

; The strings of a list are put in order by length, the longer ones first;
; strings of the same length keep their order.

(assert-event
 (and (equal (string-list-sort-by-length '((1 2) (3) (4 5 6) () (7 8) (9)))
             '((4 5 6) (1 2) (7 8) (3) (9) ()))
      (string-list-longest-first-p '((4 5 6) (1 2) (7 8) (3) (9) ()))
      (not (string-list-longest-first-p '((1 2) (4 5 6))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Properties of strings [UTS #18, Section 2.7 and Annex E].

; \p{RGI_Emoji} has U+1F9D0 FACE WITH MONOCLE, the flag of France
; (two regional indicators), the keycap of the number sign
; and a family (five code points with two U+200D ZERO WIDTH JOINER);
; it does not have U+0023 NUMBER SIGN, nor one regional indicator,
; nor two regional indicators that are not a flag.
; The name is matched without regard to case, spaces, hyphens and underscores.

(assert-in-all-versions
 (and (equal (those-in '((#x1F9D0)
                         (#x1F1EB #x1F1F7)
                         (#x23 #xFE0F #x20E3)
                         (#x1F468 #x200D #x1F469 #x200D #x1F467)
                         (#x23)
                         (#x1F1EB)
                         (#x1F1FA #x1F1FA)
                         ())
                       (string-class-property "RGI_Emoji")
                       ver)
             '((#x1F9D0)
               (#x1F1EB #x1F1F7)
               (#x23 #xFE0F #x20E3)
               (#x1F468 #x200D #x1F469 #x200D #x1F467)))
      (string-class-contains-p (string-class-property "rgi emoji")
                               '(#x1F1EB #x1F1F7)
                               ver)
      (string-class-contains-p (string-class-property "RGI-Emoji")
                               '(#x1F1EB #x1F1F7)
                               ver)))

; Each of the other six properties has its strings and not those of the others.

(defconst *seven-strings*
  '((#x1F9D0)                                ; Basic_Emoji
    (#x2764 #xFE0F)                          ; Basic_Emoji, with U+FE0F
    (#x23 #xFE0F #x20E3)                     ; Emoji_Keycap_Sequence
    (#x1F44B #x1F3FD)                        ; RGI_Emoji_Modifier_Sequence
    (#x1F1EB #x1F1F7)                        ; RGI_Emoji_Flag_Sequence
    (#x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067 #xE007F) ; a tag sequence
    (#x1F468 #x200D #x1F469 #x200D #x1F467))) ; RGI_Emoji_ZWJ_Sequence

(assert-in-all-versions
 (and (equal (those-in *seven-strings*
                       (string-class-property "Basic_Emoji")
                       ver)
             '((#x1F9D0) (#x2764 #xFE0F)))
      (equal (those-in *seven-strings*
                       (string-class-property "Emoji_Keycap_Sequence")
                       ver)
             '((#x23 #xFE0F #x20E3)))
      (equal (those-in *seven-strings*
                       (string-class-property "RGI_Emoji_Modifier_Sequence")
                       ver)
             '((#x1F44B #x1F3FD)))
      (equal (those-in *seven-strings*
                       (string-class-property "RGI_Emoji_Flag_Sequence")
                       ver)
             '((#x1F1EB #x1F1F7)))
      (equal (those-in *seven-strings*
                       (string-class-property "RGI_Emoji_Tag_Sequence")
                       ver)
             '((#x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067 #xE007F)))
      (equal (those-in *seven-strings*
                       (string-class-property "RGI_Emoji_ZWJ_Sequence")
                       ver)
             '((#x1F468 #x200D #x1F469 #x200D #x1F467)))
      (equal (those-in *seven-strings*
                       (string-class-property "RGI_Emoji")
                       ver)
             *seven-strings*)))

; A class with a name that is not the name of a property of strings
; is not valid.  RGI_Emoji_Qualification is not here.

(assert-in-all-versions
 (and (string-class-valid-p (string-class-property "RGI_Emoji") ver)
      (not (string-class-valid-p (string-class-property "RGI_Emojis") ver))
      (not (string-class-valid-p
            (string-class-property "RGI_Emoji_Qualification")
            ver))))

; A property of strings with strings taken away:
; [\p{RGI_Emoji}--\q{U+1F1E7 U+1F1EA|U+1F1E7 U+1F1EB|U+1F1E7 U+1F1EC}]
; has the flag of France and not the flag of Belgium.

(assert-in-all-versions
 (equal (those-in '((#x1F1EB #x1F1F7) (#x1F1E7 #x1F1EA) (#x1F9D0))
                  (string-class-difference
                   (string-class-property "RGI_Emoji")
                   (string-class-strings '((#x1F1E7 #x1F1EA)
                                           (#x1F1E7 #x1F1EB)
                                           (#x1F1E7 #x1F1EC))))
                  ver)
        '((#x1F1EB #x1F1F7) (#x1F9D0))))

; [\p{Basic_Emoji}&&\p{any}] is the code points of Basic_Emoji
; [UTS #18, Annex D]: it resolves to a class with only characters.

(assert-in-all-versions
 (b* ((class (string-class-intersection
              (string-class-property "Basic_Emoji")
              (string-class-characters (character-class-property "any")))))
   (and (equal (string-class-outcome class ver) :characters)
        (equal (those-in *seven-strings* class ver) '((#x1F9D0))))))

; In the text of a family followed by "a", the first match
; of \p{RGI_Emoji_ZWJ_Sequence} is the five code points of the family,
; and the first match of \p{RGI_Emoji} is those five too,
; not U+1F468 MAN alone, which is in the class.

(assert-in-all-versions
 (and (equal (first-matches
              (string-class-expression
               (string-class-property "RGI_Emoji_ZWJ_Sequence")
               ver)
              '(#x1F468 #x200D #x1F469 #x200D #x1F467 #x61)
              ver)
             '((0 5) (0 5) (0 5)))
      (string-class-contains-p (string-class-property "RGI_Emoji")
                               '(#x1F468)
                               ver)
      (equal (first-matches
              (string-class-expression (string-class-property "RGI_Emoji")
                                       ver)
              '(#x61 #x1F468 #x200D #x1F469 #x200D #x1F467 #x61)
              ver)
             '((1 6) (1 6) (1 6)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The complement in the set of the code points [UTS #18, Annex D].

; [^\p{RGI_Emoji}] has the code points that are not in RGI_Emoji,
; and no other string: "a" is in it; "ab" is not,
; though "ab" is not in RGI_Emoji.

(assert-in-all-versions
 (b* ((class (string-class-complement (string-class-property "RGI_Emoji"))))
   (and (string-class-valid-p class ver)
        (equal (string-class-outcome class ver) :characters)
        (equal (those-in '((#x61) (#x1F9D0) (#x1F1EB #x1F1F7) (#x61 #x62) ())
                         class
                         ver)
               '((#x61))))))

; The example of [UTS #18, Section 1.3],
; [\P{Script=Greek}&&\P{Basic_Emoji}], is the code points
; that are neither Greek nor in Basic_Emoji,
; where \P{...} is the complement in the set of the code points
; [UTS #18, Section 1.2].

(defconst *neither-greek-nor-basic-emoji*
  (string-class-intersection
   (string-class-complement
    (string-class-characters
     (character-class-property-value "Script" "Greek")))
   (string-class-complement (string-class-property "Basic_Emoji"))))

(assert-in-all-versions
 (and (string-class-valid-p *neither-greek-nor-basic-emoji* ver)
      (equal (string-class-outcome *neither-greek-nor-basic-emoji* ver)
             :characters)
      (equal (those-in '((#x61) (#x3B1) (#x1F9D0) (#x2764 #xFE0F) (#x2764))
                       *neither-greek-nor-basic-emoji*
                       ver)
             '((#x61) (#x2764)))))

; With the full complement in the place of \P{...},
; which is how the list of the unary operations of [UTS #18, Annex D]
; has \P{expression}, the same class is the full complement
; of a set with strings, which is not valid.

(assert-in-all-versions
 (b* ((class (string-class-intersection
              (string-class-full-complement
               (string-class-characters
                (character-class-property-value "Script" "Greek")))
              (string-class-full-complement
               (string-class-property "Basic_Emoji")))))
   (and (not (string-class-valid-p class ver))
        (equal (string-class-outcome class ver)
               :full-complement-of-strings))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The full complement [UTS #18, Annex D].

; The five examples of the annex, with C = [a-c] for the class
; without strings and S = [a\q{ab|cd}] for the class with strings.

(defconst *c* (from-to #x61 #x63))

(defconst *s*
  (string-class-union (from-to #x61 #x61)
                      (string-class-strings '((#x61 #x62) (#x63 #x64)))))

(defconst *some-strings*
  '((#x61) (#x62) (#x63) (#x64) (#x61 #x62) (#x63 #x64) (#x62 #x63) ()))

; [!![!!S]] is S.

(assert-in-all-versions
 (b* ((class (string-class-full-complement
              (string-class-full-complement *s*))))
   (and (string-class-valid-p class ver)
        (same-resolution-p class *s* ver)
        (equal (those-in *some-strings* class ver)
               '((#x61) (#x61 #x62) (#x63 #x64))))))

; [C--S] is valid, and [C&&[!!S]] resolves to the same set:
; the code points "b" and "c".

(assert-in-all-versions
 (b* ((class1 (string-class-difference *c* *s*))
      (class2 (string-class-intersection
               *c* (string-class-full-complement *s*))))
   (and (string-class-valid-p class1 ver)
        (string-class-valid-p class2 ver)
        (equal (string-class-outcome class2 ver) :characters)
        (same-resolution-p class1 class2 ver)
        (equal (those-in *some-strings* class1 ver)
               '((#x62) (#x63))))))

; [A--[!!B]] is the strings that are in both classes.

(assert-in-all-versions
 (same-resolution-p
  (string-class-difference *s* (string-class-full-complement *c*))
  (string-class-intersection *s* *c*)
  ver))

; [!!C--S] is the full complement of a class with only characters.
; The annex calls it allowable and does not say what it matches;
; it has every string but "b" and "c", so it is not valid here.

(assert-in-all-versions
 (b* ((class (string-class-full-complement
              (string-class-difference *c* *s*))))
   (and (equal (string-class-outcome class ver)
               :full-complement-of-characters)
        (not (string-class-valid-p class ver))
        (equal (those-in *some-strings* class ver)
               '((#x61) (#x64) (#x61 #x62) (#x63 #x64) (#x62 #x63) ())))))

; [!!S--C] is the full complement of a class with a string.

(assert-in-all-versions
 (b* ((class (string-class-full-complement
              (string-class-difference *s* *c*))))
   (and (equal (string-class-outcome class ver)
               :full-complement-of-strings)
        (not (string-class-valid-p class ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The table of the operations on two enhanced sets [UTS #18, Annex D],
; with its examples: A is U+03B1 and U+03B2, B is U+03B2 and U+03B3.
; An enhanced set is written here as the strings that it has
; among U+03B1, U+03B2, U+03B3, U+03B4, the string of U+03B1 and U+03B2,
; and the empty string: the last three are in the set
; exactly when it is full-complemented.

(defun enhanced (min max complemented)
  (declare (xargs :guard (and (code-point-p min)
                              (code-point-p max)
                              (booleanp complemented))))
  (make-enhanced-string-set
   :set (make-string-set :ranges (list (make-range :min min :max max))
                         :strings nil)
   :complemented complemented))

(defun those-of (strings set)
  (declare (xargs :guard (and (code-point-list-listp strings)
                              (enhanced-string-set-p set))))
  (cond ((endp strings) nil)
        ((enhanced-string-set-contains-p (car strings) set)
         (cons (car strings) (those-of (cdr strings) set)))
        (t (those-of (cdr strings) set))))

(defconst *six-strings*
  '((#x3B1) (#x3B2) (#x3B3) (#x3B4) (#x3B1 #x3B2) ()))

(defconst *a+* (enhanced #x3B1 #x3B2 nil))
(defconst *a-* (enhanced #x3B1 #x3B2 t))
(defconst *b+* (enhanced #x3B2 #x3B3 nil))
(defconst *b-* (enhanced #x3B2 #x3B3 t))

; The union: all three; the complement of U+03B3; the complement of U+03B1;
; the complement of U+03B2.

(assert-event
 (and (equal (those-of *six-strings* (enhanced-string-set-union *a+* *b+*))
             '((#x3B1) (#x3B2) (#x3B3)))
      (equal (those-of *six-strings* (enhanced-string-set-union *a+* *b-*))
             '((#x3B1) (#x3B2) (#x3B4) (#x3B1 #x3B2) ()))
      (equal (those-of *six-strings* (enhanced-string-set-union *a-* *b+*))
             '((#x3B2) (#x3B3) (#x3B4) (#x3B1 #x3B2) ()))
      (equal (those-of *six-strings* (enhanced-string-set-union *a-* *b-*))
             '((#x3B1) (#x3B3) (#x3B4) (#x3B1 #x3B2) ()))))

; The intersection: U+03B2; U+03B1; U+03B3; the complement of all three.
; The table writes the last example result without the sign
; of the complement; its columns for the set and the flag have it right.

(assert-event
 (and (equal (those-of *six-strings*
                       (enhanced-string-set-intersection *a+* *b+*))
             '((#x3B2)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-intersection *a+* *b-*))
             '((#x3B1)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-intersection *a-* *b+*))
             '((#x3B3)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-intersection *a-* *b-*))
             '((#x3B4) (#x3B1 #x3B2) ()))
      (enhanced-string-set->complemented
       (enhanced-string-set-intersection *a-* *b-*))))

; The difference: U+03B1; U+03B2; the complement of all three; U+03B3.

(assert-event
 (and (equal (those-of *six-strings*
                       (enhanced-string-set-difference *a+* *b+*))
             '((#x3B1)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-difference *a+* *b-*))
             '((#x3B2)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-difference *a-* *b+*))
             '((#x3B4) (#x3B1 #x3B2) ()))
      (equal (those-of *six-strings*
                       (enhanced-string-set-difference *a-* *b-*))
             '((#x3B3)))))

; The symmetric difference.  The example results of the table are
; U+03B1 and U+03B3; their complement; their complement; U+03B1 and U+03B3.
; These are the results here.

(assert-event
 (and (equal (those-of *six-strings*
                       (enhanced-string-set-symmetric-difference *a+* *b+*))
             '((#x3B1) (#x3B3)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-symmetric-difference *a+* *b-*))
             '((#x3B2) (#x3B4) (#x3B1 #x3B2) ()))
      (equal (those-of *six-strings*
                       (enhanced-string-set-symmetric-difference *a-* *b+*))
             '((#x3B2) (#x3B4) (#x3B1 #x3B2) ()))
      (equal (those-of *six-strings*
                       (enhanced-string-set-symmetric-difference *a-* *b-*))
             '((#x3B1) (#x3B3)))))

; The columns of the table for the set and the flag of the result
; of the symmetric difference are those of the difference,
; which does not give these results: for the first row,
; the difference of the two sets has U+03B1 and not U+03B3.

(assert-event
 (not (equal (those-of *six-strings*
                       (enhanced-string-set-difference *a+* *b+*))
             (those-of *six-strings*
                       (enhanced-string-set-symmetric-difference *a+*
                                                                 *b+*)))))

; The complement in the set of the code points of an enhanced set:
; of A, the code points that are not U+03B1 or U+03B2;
; of the full complement of A, the code points U+03B1 and U+03B2.

(assert-event
 (and (equal (those-of *six-strings* (enhanced-string-set-complement *a+*))
             '((#x3B3) (#x3B4)))
      (equal (those-of *six-strings* (enhanced-string-set-complement *a-*))
             '((#x3B1) (#x3B2)))
      (equal (those-of *six-strings*
                       (enhanced-string-set-full-complement *a+*))
             '((#x3B3) (#x3B4) (#x3B1 #x3B2) ()))))
