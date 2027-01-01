; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../display-ordering")

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the order in which the lines of source units are displayed,
; and of the findings of the display.
; A test gives the code points of a text, as strings of ASCII characters
; and as numbers.
; The Hebrew letters are U+05D0 (1488) and U+05D1 (1489).

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (unicode::version-v16.0.0))) ,form))
          (assert-event (let ((ver (unicode::version-v17.0.0))) ,form))
          (assert-event (let ((ver (unicode::version-v18.0.0))) ,form))))

(defun nats-fn (pieces)
  (cond ((atom pieces) nil)
        ((stringp (car pieces))
         (append (acl2::string=>nats (car pieces))
                 (nats-fn (cdr pieces))))
        ((natp (car pieces))
         (cons (car pieces) (nats-fn (cdr pieces))))
        (t (append (car pieces) (nats-fn (cdr pieces))))))

(defmacro nats (&rest pieces)
  `(nats-fn (list ,@pieces)))

(defun unit-fn (code-points)
  (source-unit-from-bytes (acl2::ustring=>utf8 code-points)
                          (rust::edition-2021)
                          (rust::version-1.100.0)
                          "test.rs"))

(defmacro unit (&rest pieces)
  `(unit-fn (nats ,@pieces)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The display of the lines.
; A test gives each line as it is displayed in the basic ordering,
; with the atoms from left to right,
; and each line as the Unicode Bidirectional Algorithm alone displays it,
; as a paragraph from left to right.
; It also checks, for each line, the theorem of the Unicode library:
; the line meets the third condition,
; and after the equivalent isolate insertion
; its characters are displayed in the order of the basic ordering.

(defun plain-displays (lines ver)
  (if (atom lines)
      nil
    (cons (unicode::bidi-display
           (display-atom-list-code-points (display-line->atoms (car lines)))
           (unicode::paragraph-direction-left-to-right)
           ver)
          (plain-displays (cdr lines) ver))))

(defun orders-agree (lines ver)
  (or (atom lines)
      (b* ((atoms (display-line-source-atoms (car lines)))
           (order (unicode::atom-order-left-to-right))
           (direction (unicode::paragraph-direction-left-to-right)))
        (and (unicode::isolate-insertion-reset-condition-p atoms
                                                           order
                                                           direction
                                                           ver)
             (equal (unicode::basic-ordering-with-isolates-order atoms
                                                                 order
                                                                 direction
                                                                 ver)
                    (unicode::basic-ordering-order atoms order ver))
             (orders-agree (cdr lines) ver)))))

(defun displays (unit ver)
  (if (reserrp unit)
      :error
    (b* ((lines (source-unit-display-lines unit)))
      (if (and (display-line-list-unformatted-p lines ver)
               (orders-agree lines ver))
          (list (source-unit-basic-ordering-displays
                 unit
                 (unicode::atom-order-left-to-right)
                 ver)
                (plain-displays lines ver))
        :bad))))

; A string with Hebrew text, and then a number.
; In the basic ordering the string comes before the number.
; The algorithm alone displays the number and the comma
; between the quotation marks, before the Hebrew text.

(assert-in-all-versions
 (equal (displays (unit "f(\"" 1488 1489 "\", 12);") ver)
        (list (list (nats "f(\"" 1489 1488 "\", 12);"))
              (list (nats "f(\"12 ,\"" 1489 1488 ");")))))

; A comment with Hebrew text and an exclamation mark.
; In the basic ordering the text of the comment is a paragraph
; from right to left: the exclamation mark is to the left of the letters,
; and the space that starts the text is to their right.
; The algorithm alone leaves the exclamation mark at the end of the line.

(assert-in-all-versions
 (equal (displays (unit "x; // " 1488 1489 "!") ver)
        (list (list (nats "x; //!" 1489 1488 " "))
              (list (nats "x; // " 1489 1488 "!")))))

; Two lines: a character literal, and a comment whose text
; starts with a Hebrew letter.

(assert-in-all-versions
 (equal (displays (unit "let a = '" 1488 "';" 10 "// " 1489 " b" 10) ver)
        (list (list (nats "let a = '" 1488 "';")
                    (nats "//b " 1489 " "))
              (list (nats "let a = '" 1488 "';")
                    (nats "// " 1489 " b")))))

; The atoms from right to left.
; Each bracket is displayed as its mirror image.

(assert-in-all-versions
 (equal (source-unit-basic-ordering-displays
         (unit "f(\"" 1488 1489 "\", 12);")
         (unicode::atom-order-right-to-left)
         ver)
        (list (nats ";(12 ,\"" 1489 1488 "\")f"))))

; The equivalent isolate insertion:
; U+2066 (8294) and U+2069 (8297) around each atom and around the line,
; and U+2068 (8296) before the text of the comment.

(assert-in-all-versions
 (equal (source-unit-lines-with-isolates
         (unit "x; // " 1488 "!")
         (unicode::atom-order-left-to-right)
         ver)
        (list (nats 8294
                    8294 "x" 8297
                    8294 ";" 8297
                    8294 " " 8297
                    8294 "//" 8297
                    8296 " " 1488 "!" 8297
                    8297))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The findings.
; A test gives the spans of the findings of the two lints of rustc,
; with the lint, and the spans of the findings of the display
; of the kinds :direction, :separator and :line-break;
; then the number of lines,
; and whether the lines have no explicit directional formatting character
; and no paragraph separator.
; The theorem says that they have none when the first three lists are empty.

(defun lint-findings (findings)
  (if (atom findings)
      nil
    (cons (list (if (text-direction-finding->in-comment (car findings))
                    :comment
                  :literal)
                (span->start (text-direction-finding->span (car findings)))
                (span->end (text-direction-finding->span (car findings))))
          (lint-findings (cdr findings)))))

(defun spans (lexemes)
  (if (atom lexemes)
      nil
    (cons (list (span->start (lexeme+span->span (car lexemes)))
                (span->end (lexeme+span->span (car lexemes))))
          (spans (cdr lexemes)))))

(defun findings (unit ver)
  (if (reserrp unit)
      :error
    (b* ((lines (source-unit-display-lines unit))
         (lints (source-unit-text-direction-findings unit))
         (directions (source-unit-display-findings
                      unit
                      (display-finding-kind-direction)))
         (separators (source-unit-display-findings
                      unit
                      (display-finding-kind-separator)))
         (line-breaks (source-unit-display-findings
                       unit
                       (display-finding-kind-line-break)))
         (unformatted (display-line-list-unformatted-p lines ver)))
      (if (and (source-unit-wfp unit)
               (or lints directions separators unformatted))
          (list (lint-findings lints)
                (spans directions)
                (spans separators)
                (spans line-breaks)
                (len lines)
                unformatted)
        :bad))))

; No findings.

(assert-in-all-versions
 (equal (findings (unit "f(\"" 1488 1489 "\", 12); // " 1488 10) ver)
        '(nil nil nil nil 1 t)))

; A line comment with U+2028 LINE SEPARATOR.
; The display has three lines, and the second one is the text c();
; which is still part of the comment.

(assert-in-all-versions
 (equal (findings (unit "a; // b" #x2028 "c();" 10 "d;") ver)
        '(nil nil nil ((3 12)) 3 t)))

(assert-in-all-versions
 (equal (displays (unit "a; // b" #x2028 "c();" 10 "d;") ver)
        (list (list (nats "a; // b") (nats "c();") (nats "d;"))
              (list (nats "a; // b") (nats "c();") (nats "d;")))))

; A string with U+0085 NEXT LINE, a block comment with U+000B,
; a shebang with U+000C, and a line comment with U+000D.

(assert-in-all-versions
 (equal (findings (unit "\"a" #x85 "b\";") ver)
        '(nil nil nil ((0 5)) 2 t)))

(assert-in-all-versions
 (equal (findings (unit "/* a" 11 "b */ x") ver)
        '(nil nil nil ((0 9)) 2 t)))

(assert-in-all-versions
 (equal (findings (unit "#!/x" 12 "y" 10 "fn main() {}") ver)
        '(nil nil nil ((0 6)) 3 t)))

(assert-in-all-versions
 (equal (findings (unit "a; // b" 13 "c();" 10) ver)
        '(nil nil nil ((3 12)) 2 t)))

; U+2028 between two tokens is white space:
; the display has two lines, and there is no finding.

(assert-in-all-versions
 (equal (findings (unit "a;" #x2028 "b;") ver)
        '(nil nil nil nil 2 t)))

; A line comment with U+001C: a finding of the kind :separator,
; and no finding of the lints.

(assert-in-all-versions
 (equal (findings (unit "a; // b" #x1c "c") ver)
        '(nil nil ((3 9)) nil 1 nil)))

; U+202E RIGHT-TO-LEFT OVERRIDE in a shebang, which the lints do not look at:
; a finding of the kind :direction.

(assert-in-all-versions
 (equal (findings (unit "#!/x" #x202e "y" 10 "fn main() {}") ver)
        '(nil ((0 6)) nil nil 2 nil)))

; U+202E in a comment and in a string: findings of the lints.

(assert-in-all-versions
 (equal (findings (unit "a; // b" #x202e "c") ver)
        '(((:comment 3 9)) nil nil nil 1 nil)))

(assert-in-all-versions
 (equal (findings (unit "\"a" #x202e "b\";") ver)
        '(((:literal 0 5)) nil nil nil 1 nil)))

; With U+202E in a string,
; the algorithm alone displays the semicolon inside the string.
; In the basic ordering the string stays whole.

(assert-in-all-versions
 (b* ((unit (unit "\"a" #x202e "b\";"))
      (lines (source-unit-display-lines unit)))
   (and (equal (source-unit-basic-ordering-displays
                unit
                (unicode::atom-order-left-to-right)
                ver)
               (list (nats "\"a" #x202e "b\";")))
        (equal (plain-displays lines ver)
               (list (nats "\"a" #x202e ";\"b"))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What rustc does with these characters.
; The results are those of rustc 1.97.0, in editions 2021 and 2024.
; Each file has one of nine characters, written <c> here, in one of
; nine places; <LF> is U+000A.
; In five of the places a type error follows the character:
; the file compiles only if the text after the character
; is still in the comment, the doc comment or the shebang.
;
;   line comment:       fn main() { // x<c> let _y: u8 = "s";<LF>}<LF>
;   block comment:      fn main() { /* x<c> y */ }<LF>
;   line doc comment:   /// x<c> fn f() { let _y: u8 = "s"; }<LF>
;                       fn main() {}<LF>
;   block doc comment:  /** x<c> y */<LF>fn main() {}<LF>
;   string:             fn main() { let _s = "x<c>y"; }<LF>
;   raw string:         fn main() { let _s = r"x<c>y"; }<LF>
;   character:          fn main() { let _c = '<c>'; }<LF>
;   shebang:            #!/x<c> fn main() { let _y: u8 = "s"; }<LF>
;                       fn main() {}<LF>
;   between tokens:     fn main() {<c>let _y = 1; }<LF>
;
; U+000B, U+000C, U+0085, U+2028, U+2029:
;   the file compiles, in each of the nine places.
; U+000D:
;   the file compiles with the character in a line comment,
;   in a block comment, in the shebang, and between tokens;
;   it is an error in the two doc comments, in the two strings,
;   and in the character literal.
; U+001C, U+001D, U+001E:
;   the file compiles with the character in each place
;   but between tokens, where it is an error.
