; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../string-classes")
(include-book "../regular-expression-match-orders")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines two functions for the comparison of the properties
; of strings (string-property-set) and of the character classes with strings
; (string-class-contains-p and string-class-expression) with those
; of the regular expressions of JavaScript with the flag v.
; The program string-classes.js of this directory writes the results
; of JavaScript: see that program, and the section "Validation"
; of ../README.md.

; The first function writes the file of cases for that program:
; - the names of the seven properties of strings;
; - strings for the properties: each string of two or more code points
;   of RGI_Emoji, and four more made from it, which are often
;   not in the property: without its last code point,
;   without its first code point, with U+FE0F VARIATION SELECTOR-16
;   after it, and without each U+FE0F that it has;
; - the patterns of the classes of a list (*compare-string-classes-cases*);
; - strings for the classes: those of a list
;   and those that the classes have in \q{...};
; - texts for the classes, in which the program looks for the first match.
; A class with a full complement or a symmetric difference
; has no pattern, because JavaScript has neither.

; The second function compares the results.
; For each property, it compares the code points and the strings.
; For each class, it compares the strings,
; and the first match in each text with the first match
; of the regular expression of the class in each named order
; (regular-expression-ordered-search).
; It prints the numbers of the classes that the program rejected,
; and whether each is valid here.

(program)

; The code points of a list in hexadecimal, with a space before each.

(defun compare-string-classes-hex (cps)
  (if (endp cps)
      ""
    (concatenate 'string
                 " "
                 (code-point-hex (car cps))
                 (compare-string-classes-hex (cdr cps)))))

; The strings for the properties.

(defun compare-string-classes-variants (strings)
  (b* (((when (endp strings)) nil)
       (string (car strings)))
    (list* string
           (acl2::butlast string 1)
           (cdr string)
           (append string (list #xFE0F))
           (acl2::remove #xFE0F string)
           (compare-string-classes-variants (cdr strings)))))

(defun compare-string-classes-property-strings (ver)
  (b* (((mv & set) (string-property-set "RGI_Emoji" ver)))
    (compare-string-classes-variants
     (string-list-keep-longer (string-set->strings set)))))

(defconst *compare-string-classes-properties*
  '("Basic_Emoji"
    "Emoji_Keycap_Sequence"
    "RGI_Emoji_Modifier_Sequence"
    "RGI_Emoji_Flag_Sequence"
    "RGI_Emoji_Tag_Sequence"
    "RGI_Emoji_ZWJ_Sequence"
    "RGI_Emoji"))

; The classes.

(defun compare-string-classes-from-to (min max)
  (string-class-characters
   (character-class-range-list (list (make-range :min min :max max)))))

(defconst *compare-string-classes-cases*
  (b* ((a-c (compare-string-classes-from-to #x61 #x63))
       (a-z (compare-string-classes-from-to #x61 #x7A))
       (any (string-class-characters (character-class-property "Any")))
       (rgi (string-class-property "RGI_Emoji"))
       (basic (string-class-property "Basic_Emoji"))
       (zwj (string-class-property "RGI_Emoji_ZWJ_Sequence"))
       (ab-cd-a (string-class-strings '((#x61 #x62) (#x63 #x64) (#x61))))
       (ab (string-class-strings '((#x61 #x62)))))
    (list
     ;; 1: [a-m\q{ch|chh|rr|}U+03B2-U+03BE] of [UTS #18, Section 2.2.1]
     (string-class-union
      (compare-string-classes-from-to #x61 #x6D)
      (string-class-union
       (string-class-strings '((#x63 #x68) (#x63 #x68 #x68) (#x72 #x72) ()))
       (compare-string-classes-from-to #x3B2 #x3BE)))
     ;; 2: [a-z\q{U+1F9D0|U+1F1EB U+1F1F7}]
     (string-class-union
      a-z (string-class-strings '((#x1F9D0) (#x1F1EB #x1F1F7))))
     ;; 3: \p{RGI_Emoji}
     rgi
     ;; 4: \p{RGI_Emoji} without three flags
     (string-class-difference
      rgi
      (string-class-strings
       '((#x1F1E7 #x1F1EA) (#x1F1E7 #x1F1EB) (#x1F1E7 #x1F1EC))))
     ;; 5: [\p{Basic_Emoji}&&\p{Any}]
     (string-class-intersection basic any)
     ;; 6: [^\p{RGI_Emoji}]
     (string-class-complement rgi)
     ;; 7: [^[\p{RGI_Emoji}&&\p{Any}]]
     (string-class-complement (string-class-intersection rgi any))
     ;; 8: [[^\p{Script=Greek}]&&[^\p{Basic_Emoji}]],
     ;;    which is [\P{Script=Greek}&&\P{Basic_Emoji}]
     ;;    of [UTS #18, Section 1.3]
     (string-class-intersection
      (string-class-complement
       (string-class-characters
        (character-class-property-value "Script" "Greek")))
      (string-class-complement basic))
     ;; 9: the flags and the keycaps
     (string-class-union
      (string-class-property "RGI_Emoji_Flag_Sequence")
      (string-class-property "Emoji_Keycap_Sequence"))
     ;; 10: [\p{RGI_Emoji}&&\p{RGI_Emoji_ZWJ_Sequence}]
     (string-class-intersection rgi zwj)
     ;; 11: [\p{RGI_Emoji}--\p{RGI_Emoji_ZWJ_Sequence}]
     (string-class-difference rgi zwj)
     ;; 12: [\q{ab|cd|a}--[a-c]]
     (string-class-difference ab-cd-a a-c)
     ;; 13: [[a-c]--\q{ab|cd|a}]
     (string-class-difference a-c ab-cd-a)
     ;; 14: [\q{ab|cd|a}&&[a-c]]
     (string-class-intersection ab-cd-a a-c)
     ;; 15: [\q{ab|abc|abcd|b}\q{}]
     (string-class-union
      (string-class-strings
       '((#x61 #x62) (#x61 #x62 #x63) (#x61 #x62 #x63 #x64) (#x62)))
      (string-class-strings '(())))
     ;; 16: [^\q{a}]
     (string-class-complement (string-class-strings '((#x61))))
     ;; 17: [^\q{a|bc}]
     (string-class-complement (string-class-strings '((#x61) (#x62 #x63))))
     ;; 18: [^[\q{ab}--\q{ab}]]
     (string-class-complement (string-class-difference ab ab))
     ;; 19: [[\q{ab|cd}--\q{ab}]\q{ef}]
     (string-class-union
      (string-class-difference
       (string-class-strings '((#x61 #x62) (#x63 #x64))) ab)
      (string-class-strings '((#x65 #x66))))
     ;; 20: the keycaps without that of U+0023 NUMBER SIGN
     (string-class-difference
      (string-class-property "Emoji_Keycap_Sequence")
      (string-class-strings '((#x23 #xFE0F #x20E3))))
     ;; 21: [\p{RGI_Emoji_Modifier_Sequence}&&\q{U+1F44B U+1F3FD|ab}]
     (string-class-intersection
      (string-class-property "RGI_Emoji_Modifier_Sequence")
      (string-class-strings '((#x1F44B #x1F3FD) (#x61 #x62))))
     ;; 22: [\p{RGI_Emoji_Tag_Sequence}[a-c]]
     (string-class-union (string-class-property "RGI_Emoji_Tag_Sequence")
                         a-c)
     ;; 23: [[\p{Basic_Emoji}--\p{Any}]&&\q{U+2764 U+FE0F|U+1F9D0}]
     (string-class-intersection
      (string-class-difference basic any)
      (string-class-strings '((#x2764 #xFE0F) (#x1F9D0))))
     ;; 24: [^[a-c]]
     (string-class-complement a-c)
     ;; 25: [[^[a-c]]\q{ab}]
     (string-class-union (string-class-complement a-c) ab))))

; The texts for the classes.

(defconst *compare-string-classes-texts*
  '((#x63 #x68 #x68 #x78)
    (#x78 #x63 #x68 #x68)
    (#x72 #x72 #x72)
    (#x78)
    ()
    (#x61 #x62 #x63 #x64)
    (#x61 #x62 #x61 #x62)
    (#x63 #x64 #x61 #x62)
    (#x65 #x66)
    (#x7A #x65 #x66)
    (#x1F468 #x200D #x1F469 #x200D #x1F467 #x61)
    (#x61 #x1F468 #x200D #x1F469 #x200D #x1F467)
    (#x1F468 #x200D #x1F469)
    (#x1F1EB #x1F1F7 #x1F1E7 #x1F1EA)
    (#x1F1E7 #x1F1EA #x1F1EB #x1F1F7)
    (#x1F1EB)
    (#x23 #xFE0F #x20E3)
    (#x31 #xFE0F #x20E3 #x32)
    (#x23)
    (#x1F44B #x1F3FD)
    (#x1F44B)
    (#x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067 #xE007F)
    (#x1F3F4 #xE0067 #xE0062)
    (#x2764 #xFE0F)
    (#x2764)
    (#x1F9D0 #x78)
    (#x3B1 #x3B2)))

; The strings for the classes: single code points, the texts,
; and the strings that the classes have in \q{...}.

(defun compare-string-classes-strings-of (class)
  (string-class-case
   class
   :characters nil
   :strings class.strings
   :property nil
   :complement (compare-string-classes-strings-of class.class)
   :full-complement (compare-string-classes-strings-of class.class)
   :union (append (compare-string-classes-strings-of class.left)
                  (compare-string-classes-strings-of class.right))
   :intersection (append (compare-string-classes-strings-of class.left)
                         (compare-string-classes-strings-of class.right))
   :difference (append (compare-string-classes-strings-of class.left)
                       (compare-string-classes-strings-of class.right))
   :symmetric-difference
   (append (compare-string-classes-strings-of class.left)
           (compare-string-classes-strings-of class.right))))

(defun compare-string-classes-strings-of-list (classes)
  (if (endp classes)
      nil
    (append (compare-string-classes-strings-of (car classes))
            (compare-string-classes-strings-of-list (cdr classes)))))

(defun compare-string-classes-class-strings ()
  (acl2::remove-duplicates-equal
   (append '((#x61) (#x62) (#x63) (#x64) (#x6D) (#x6E) (#x7A)
             (#x3B1) (#x3B2) (#x3BE) (#x1F9D0) (#x1F468) (#x1F1FA #x1F1FA))
           *compare-string-classes-texts*
           (compare-string-classes-strings-of-list
            *compare-string-classes-cases*))))

; The pattern of a class in the syntax of JavaScript with the flag v,
; or nil if the class has none.

(defun compare-string-classes-escape (cp)
  (concatenate 'string "\\u{" (code-point-hex cp) "}"))

(defun compare-string-classes-ranges-pattern (ranges)
  (b* (((when (endp ranges)) "")
       ((range range) (car ranges)))
    (concatenate 'string
                 (compare-string-classes-escape range.min)
                 "-"
                 (compare-string-classes-escape range.max)
                 (compare-string-classes-ranges-pattern (cdr ranges)))))

(defun compare-string-classes-string-pattern (cps)
  (if (endp cps)
      ""
    (concatenate 'string
                 (compare-string-classes-escape (car cps))
                 (compare-string-classes-string-pattern (cdr cps)))))

(defun compare-string-classes-strings-pattern (strings)
  (cond ((endp strings) "")
        ((endp (cdr strings))
         (compare-string-classes-string-pattern (car strings)))
        (t (concatenate
            'string
            (compare-string-classes-string-pattern (car strings))
            "|"
            (compare-string-classes-strings-pattern (cdr strings))))))

(defun compare-string-classes-pattern (class)
  (string-class-case
   class
   :characters
   (character-class-case
    class.class
    :range-list (concatenate
                 'string
                 "["
                 (compare-string-classes-ranges-pattern class.class.ranges)
                 "]")
    :property (concatenate 'string "\\p{" class.class.name "}")
    :property-value (concatenate 'string
                                 "\\p{"
                                 class.class.name
                                 "="
                                 class.class.value
                                 "}")
    :otherwise nil)
   :strings (concatenate 'string
                         "[\\q{"
                         (compare-string-classes-strings-pattern
                          class.strings)
                         "}]")
   :property (concatenate 'string "\\p{" class.name "}")
   :complement (b* ((pattern (compare-string-classes-pattern class.class)))
                 (and pattern
                      (concatenate 'string "[^" pattern "]")))
   :full-complement nil
   :union (b* ((left (compare-string-classes-pattern class.left))
               (right (compare-string-classes-pattern class.right)))
            (and left
                 right
                 (concatenate 'string "[" left right "]")))
   :intersection (b* ((left (compare-string-classes-pattern class.left))
                      (right (compare-string-classes-pattern class.right)))
                   (and left
                        right
                        (concatenate 'string "[" left "&&" right "]")))
   :difference (b* ((left (compare-string-classes-pattern class.left))
                    (right (compare-string-classes-pattern class.right)))
                 (and left
                      right
                      (concatenate 'string "[" left "--" right "]")))
   :symmetric-difference nil))

; The lines of the file of cases.

(defun compare-string-classes-lines-of-strings (letter strings)
  (if (endp strings)
      nil
    (cons (concatenate 'string
                       letter
                       (compare-string-classes-hex (car strings)))
          (compare-string-classes-lines-of-strings letter (cdr strings)))))

(defun compare-string-classes-lines-of-names (names)
  (if (endp names)
      nil
    (cons (concatenate 'string "P " (car names))
          (compare-string-classes-lines-of-names (cdr names)))))

(defun compare-string-classes-lines-of-classes (classes number)
  (b* (((when (endp classes)) nil)
       (pattern (compare-string-classes-pattern (car classes)))
       (rest (compare-string-classes-lines-of-classes (cdr classes)
                                                      (1+ number))))
    (if pattern
        (cons (concatenate 'string
                           "C "
                           (coerce (explode-atom number 10) 'string)
                           " "
                           pattern)
              rest)
      rest)))

(defun compare-string-classes-write-lines (lines channel state)
  (declare (xargs :stobjs state))
  (if (endp lines)
      state
    (pprogn (princ$ (car lines) channel state)
            (newline channel state)
            (compare-string-classes-write-lines (cdr lines) channel state))))

; Write the file of cases.  For example:
;   (write-string-class-cases (version-v17.0.0) "/tmp/cases.txt" state)

(defun write-string-class-cases (ver filename state)
  (declare (xargs :stobjs state))
  (b* ((lines (append
               (compare-string-classes-lines-of-names
                *compare-string-classes-properties*)
               (compare-string-classes-lines-of-strings
                "S" (compare-string-classes-property-strings ver))
               (compare-string-classes-lines-of-classes
                *compare-string-classes-cases* 1)
               (compare-string-classes-lines-of-strings
                "M" (compare-string-classes-class-strings))
               (compare-string-classes-lines-of-strings
                "T" *compare-string-classes-texts*)))
       ((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (cw "Cannot write ~s0.~%" filename) state))
       (state (compare-string-classes-write-lines lines channel state))
       (state (close-output-channel channel state)))
    (prog2$ (cw "~x0 lines written to ~s1.~%" (len lines) filename)
            state)))

; The ranges of a list as pairs of numbers.

(defun compare-string-classes-pairs (ranges)
  (if (endp ranges)
      nil
    (cons (list (range->min (car ranges)) (range->max (car ranges)))
          (compare-string-classes-pairs (cdr ranges)))))

; Compare the bits of the program with the strings that are in a set
; (if the class is nil) or in a class.
; The results are the numbers of strings that are the same and different.

(defun compare-string-classes-bits (strings bits index set class ver
                                            what same different)
  (b* (((when (endp strings)) (mv same different))
       (string (car strings))
       (ours (if class
                 (string-class-contains-p class string ver)
               (string-set-contains-p string set)))
       (theirs (and (< index (length bits))
                    (eql (char bits index) #\1)))
       ((when (iff ours theirs))
        (compare-string-classes-bits (cdr strings) bits (1+ index) set class
                                     ver what (1+ same) different)))
    (prog2$ (and (< different 10)
                 (cw "~x0: the string~s1 is ~s2 here and ~s3 there.~%"
                     what
                     (compare-string-classes-hex string)
                     (if ours "in" "out")
                     (if theirs "in" "out")))
            (compare-string-classes-bits (cdr strings) bits (1+ index) set
                                         class ver what same
                                         (1+ different)))))

; Compare the first matches of the program in the texts
; with those of the regular expression of a class in the three orders.
; The results are the numbers of texts that are the same and different.

(defun compare-string-classes-search (order regex text ver)
  (mv-let (found start end)
      (regular-expression-ordered-search order regex text ver)
    (and found (list start end))))

(defun compare-string-classes-matches (texts matches regex ver number
                                             same different)
  (b* (((when (endp texts)) (mv same different))
       (text (car texts))
       (theirs (car matches))
       (ours (list (compare-string-classes-search (match-order-passing)
                                                  regex text ver)
                   (compare-string-classes-search (match-order-ending)
                                                  regex text ver)
                   (compare-string-classes-search (match-order-rejecting)
                                                  regex text ver)))
       ((when (equal ours (list theirs theirs theirs)))
        (compare-string-classes-matches (cdr texts) (cdr matches) regex ver
                                        number (1+ same) different)))
    (prog2$ (cw "Class ~x0: in the text~s1 the first match is ~x2 in the ~
                 three orders here and ~x3 there.~%"
                number (compare-string-classes-hex text) ours theirs)
            (compare-string-classes-matches (cdr texts) (cdr matches) regex
                                            ver number same
                                            (1+ different)))))

; Compare the objects of the file of results.

(defun compare-string-classes-objects (objects property-strings
                                               class-strings ver)
  (b* (((when (endp objects)) nil)
       (object (car objects))
       (rest (cdr objects))
       ((when (eq (car object) :unicode))
        (prog2$ (cw "The program has Unicode ~s0.~%" (second object))
                (compare-string-classes-objects rest property-strings
                                                class-strings ver)))
       ((when (eq (car object) :property))
        (b* ((name (second object))
             ((mv ok set) (string-property-set name ver))
             ((unless ok) (cw "No property ~x0 here.~%" name))
             (ours (compare-string-classes-pairs (string-set->ranges set)))
             (- (if (equal ours (third object))
                    (cw "~s0: the same code points, in ~x1 ranges.~%"
                        name (len ours))
                  (cw "~s0: the code points are different: ~x1 here and ~
                       ~x2 there.~%"
                      name ours (third object))))
             ((mv same different)
              (compare-string-classes-bits property-strings (fourth object)
                                           0 set nil ver name 0 0))
             (- (cw "~s0: ~x1 strings are the same and ~x2 are different.~%"
                    name same different)))
          (compare-string-classes-objects rest property-strings
                                          class-strings ver)))
       ((when (eq (car object) :class))
        (b* ((number (second object))
             (class (nth (1- number) *compare-string-classes-cases*))
             (valid (string-class-valid-p class ver))
             ((when (eq (third object) :rejected))
              (prog2$ (cw "Class ~x0: rejected there; ~s1 here.~%"
                          number (if valid "valid" "not valid"))
                      (compare-string-classes-objects rest property-strings
                                                      class-strings ver)))
             ((mv same different)
              (compare-string-classes-bits class-strings (third object) 0
                                           nil class ver number 0 0))
             ((mv same-matches different-matches)
              (compare-string-classes-matches
               *compare-string-classes-texts* (fourth object)
               (string-class-expression class ver) ver number 0 0))
             (- (cw "Class ~x0 (~s1 here): ~x2 strings are the same and ~
                     ~x3 are different; ~x4 first matches are the same and ~
                     ~x5 are different.~%"
                    number (if valid "valid" "not valid")
                    same different same-matches different-matches)))
          (compare-string-classes-objects rest property-strings
                                          class-strings ver))))
    (cw "Unknown object: ~x0.~%" object)))

; Compare the results of a file.  For example:
;   (compare-string-classes (version-v17.0.0) "/tmp/results.lsp" state)

(defun compare-string-classes (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp objects)))
        (prog2$ (cw "Cannot read the results from ~s0.~%" filename)
                state))
       (- (compare-string-classes-objects
           objects
           (compare-string-classes-property-strings ver)
           (compare-string-classes-class-strings)
           ver)))
    state))
