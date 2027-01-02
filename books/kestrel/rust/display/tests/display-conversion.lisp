; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../display-conversion")

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the conversion of source units to plain text
; that puts only marks into the text.
; A test gives the code points of a text, as strings of ASCII characters
; and as numbers, and what the conversion gives for it:
; the converted text, the error of each line, the note of each line,
; and whether the converted text has the tokens of the text,
; apart from their spans, when the lexer of this library lexes it
; (for Rust 1.100.0, in the edition 2021).
; The Hebrew letters are U+05D0 (1488) and U+05D1 (1489);
; U+200E LEFT-TO-RIGHT MARK is 8206
; and U+200F RIGHT-TO-LEFT MARK is 8207.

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

(defun conversion-fn (code-points ver)
  (b* ((unit (unit-fn code-points))
       ((when (reserrp unit)) :rejected)
       ((mv errors notes &) (source-unit-marks-only-conversion unit ver)))
    (list (source-unit-marks-only-text unit ver)
          errors
          notes
          (source-unit-conversion-keeps-tokens-p unit ver))))

(defmacro conversion (&rest pieces)
  `(conversion-fn (nats ,@pieces) ver))

; A line that the conversion leaves as it is,
; without an error and without a note.

(defmacro unchanged (&rest pieces)
  `(equal (conversion ,@pieces)
          (list (nats ,@pieces) '(nil) '(nil) t)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Text without characters from right to left.

(assert-in-all-versions (unchanged "let x = 1;"))
(assert-in-all-versions (unchanged "1.max(2);"))
(assert-in-all-versions (unchanged "f(\"a\", 'b', 1.5); // c"))

; A mark after a string, a character, a lifetime, a raw string
; and an identifier from right to left:
; at the start of the white space that follows,
; or before the next token.

(assert-in-all-versions
 (equal (conversion "let s = \"" 1488 1489 "\";")
        (list (nats "let s = \"" 1488 1489 "\"" 8206 ";")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "let s = \"" 1488 1489 "\" + 1;")
        (list (nats "let s = \"" 1488 1489 "\"" 8206 " + 1;")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "fn f<'" 1488 ">(x: &'" 1488 " u8) { '" 1489 "'; }")
        (list (nats "fn f<'" 1488 8206 ">(x: &'" 1488 8206 " u8) { '"
                    1489 "'" 8206 "; }")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "r#\"" 1488 1489 "\"#;")
        (list (nats "r#\"" 1488 1489 "\"#" 8206 ";")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "f(" 1488 ", 1);")
        (list (nats "f(" 1488 8206 ", 1);")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "a = " 1488 "+" 1489 ";")
        (list (nats "a = " 1488 8206 "+" 1489 8206 ";")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "m!(" 1488 " " 1489 ");")
        (list (nats "m!(" 1488 8206 " " 1489 8206 ");")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion 1488 ".f(1);")
        (list (nats 1488 8206 ".f(1);")
              '(nil) '(nil) t)))

; A suffix from right to left.
; The mark is after the suffix, which is part of the token.
; After a string, a suffix that starts with a letter from right to left
; is an error of the conversion: no mark can be put before it.

(assert-in-all-versions
 (equal (conversion "a(\"" 1488 "\", 1" 1488 ")")
        (list (nats "a(\"" 1488 "\"" 8206 ", 1" 1488 8206 ")")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "x = \"" 1488 "\"" 1489 ";")
        (list (nats "x = \"" 1488 "\"" 1489 8206 ";")
              '(t) '(nil) t)))

; A period after a plain integer: no mark is put after the period,
; where white space would make the integer and the period
; a floating-point number.

(assert-in-all-versions
 (equal (conversion "\"" 1488 "\"1.max(2)")
        (list (nats "\"" 1488 "\"" 8206 "1.max(2)")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion 1488 " = 1." 1488 ";")
        (list (nats 1488 8206 " = 1." 1488 8206 ";")
              '(nil) '(nil) t)))

; Comments are left as they are.
; A comment that is displayed from right to left in the basic ordering
; gives a note.

(assert-in-all-versions
 (equal (conversion "// " 1488 1489 "!")
        (list (nats "// " 1488 1489 "!")
              '(nil) '(t) t)))

(assert-in-all-versions
 (equal (conversion "f; // " 1488 1489 "!")
        (list (nats "f; // " 1488 1489 "!")
              '(nil) '(t) t)))

(assert-in-all-versions
 (equal (conversion "/* " 1488 1489 " */ x;")
        (list (nats "/* " 1488 1489 " */" 8206 " x;")
              '(nil) '(t) t)))

(assert-in-all-versions
 (equal (conversion "let " 1488 ": u8 = 1; // " 1489)
        (list (nats "let " 1488 8206 ": u8 = 1; // " 1489)
              '(nil) '(t) t)))

; Doc comments are tokens, and are left as they are.

(assert-in-all-versions
 (equal (conversion "/// " 1488 1489 10 "fn f() {}")
        (list (nats "/// " 1488 1489 10 "fn f() {}")
              '(nil nil) '(t nil) t)))

(assert-in-all-versions
 (equal (conversion "/** " 1488 " */ fn f() {}")
        (list (nats "/** " 1488 " */" 8206 " fn f() {}")
              '(nil) '(t) t)))

; A shebang is left as it is.

(assert-in-all-versions
 (equal (conversion "#!/bin/" 1488 10 "fn main() {}")
        (list (nats "#!/bin/" 1488 10 "fn main() {}")
              '(nil nil) '(nil nil) t)))

; Marks in white space.
; White space that is one U+200F becomes one U+200E,
; which still separates the two tokens;
; white space with a space loses its marks.

(assert-in-all-versions
 (equal (conversion "let" 8207 "x = 1;")
        (list (nats "let" 8206 "x = 1;")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "let " 8206 "x = 1;")
        (list (nats "let x = 1;")
              '(nil) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "let" 8206 8207 "x" 8207 " = 1;")
        (list (nats "let" 8206 "x = 1;")
              '(nil) '(nil) t)))

; Lines.
; A line feed is a paragraph separator: nothing is needed after it.
; U+000B is not: the mark is put on the next line.
; A string on two lines: the mark is after the string.

(assert-in-all-versions
 (equal (conversion "x = \"" 1488 "\"" 10 "+ 1;")
        (list (nats "x = \"" 1488 "\"" 10 "+ 1;")
              '(nil nil) '(nil nil) t)))

(assert-in-all-versions
 (equal (conversion "x = \"" 1488 "\"" 11 "+ 1;")
        (list (nats "x = \"" 1488 "\"" 11 8206 "+ 1;")
              '(nil nil) '(nil nil) t)))

(assert-in-all-versions
 (equal (conversion "s = \"" 1488 10 1489 "\";")
        (list (nats "s = \"" 1488 10 1489 "\"" 8206 ";")
              '(nil nil) '(nil nil) t)))

; Errors of the conversion.
; A string with U+2067 RIGHT-TO-LEFT ISOLATE (8295) that is not closed,
; before more text on the line;
; and a string whose second line, after U+000B, starts with a digit,
; where no mark can be put.

(assert-in-all-versions
 (equal (conversion "s = \"" 8295 "\"; y")
        (list (nats "s = \"" 8295 "\"; y")
              '(t) '(nil) t)))

(assert-in-all-versions
 (equal (conversion "s = \"" 1488 11 "1\";")
        (list (nats "s = \"" 1488 11 "1\"" 8206 ";")
              '(nil t) '(nil nil) t)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The spans of the lines with an error and with a note.
; The text has three lines: the second one, from offset 5 to offset 13,
; has a comment from right to left, and the third one, from 13 to 24,
; a string with an isolate that is not closed.

(defun spans-fn (code-points ver)
  (b* ((unit (unit-fn code-points))
       ((when (reserrp unit)) :rejected))
    (list (source-unit-conversion-error-spans unit ver)
          (source-unit-conversion-note-spans unit ver))))

(assert-in-all-versions
 (equal (spans-fn (nats "// a" 10
                        "f; // " 1488 10
                        "s = \"" 8295 "\"; y" 10)
                  ver)
        (list (list (make-span :start 13 :end 24))
              (list (make-span :start 5 :end 13)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Generated texts.
; Each text is up to nine pieces, one after the other,
; chosen from the list below by a linear congruential generator:
; identifiers, numbers, punctuation, strings, characters, lifetimes,
; comments, white space, marks and newline characters,
; some with Hebrew or Arabic letters.
; Of the texts that the lexer accepts, each must keep its tokens,
; apart from their spans, when it is converted.
; The last test says how many of the 3,000 texts the lexer accepts.

(defconst *pieces*
  (list (nats "x") (nats "let") (nats 1488) (nats 1488 1489)
        (nats 1575 1576) (nats "1") (nats "0x1F") (nats "1.5") (nats "2.")
        (nats "1u8") (nats "1" 1488) (nats ".") (nats "..") (nats ",")
        (nats ";") (nats "+") (nats "=") (nats "(") (nats ")") (nats "[")
        (nats "]") (nats "{") (nats "}") (nats "!") (nats "#") (nats "'")
        (nats "/") (nats "<") (nats ">") (nats "&") (nats "-")
        (nats "\"a\"") (nats "\"" 1488 1489 "\"") (nats "\"" 1488 " 1\"")
        (nats "r#\"" 1488 "\"#") (nats "'" 1488 "'") (nats "'" 1488)
        (nats "'a") (nats "b'x'") (nats "// " 1488 1489 " c")
        (nats "/// " 1488) (nats "/* " 1488 1489 " */")
        (nats "/** " 1488 " 1 */") (nats "/* a */") (nats "// a")
        (nats " ") (nats "  ") (nats 10) (nats 9) (nats 11) (nats 12)
        (nats 13 10) (nats 133) (nats 8232) (nats 8233) (nats 8206)
        (nats 8207) (nats 8206 8207) (nats " " 8207) (nats 8207 " ")
        (nats "r") (nats "b") (nats "_") (nats "e") (nats "#!")
        (nats "\"") (nats "*/") (nats 1632 1633) (nats 8294) (nats 8297)
        (nats 28)))

(defun next-seed (seed)
  (mod (+ (* seed 6364136223846793005) 1442695040888963407)
       18446744073709551616))

(defun generated-text (n seed text)
  (declare (xargs :mode :program))
  (if (zp n)
      (mv text seed)
    (b* ((seed (next-seed seed))
         (i (mod (floor seed 4294967296) (len *pieces*))))
      (generated-text (1- n) seed (append (nth i *pieces*) text)))))

(defun generated-texts-keep-tokens (count seed accepted ver)
  (declare (xargs :mode :program))
  (if (zp count)
      (mv nil accepted seed)
    (b* ((seed (next-seed seed))
         (n (+ 1 (mod (floor seed 4294967296) 9)))
         ((mv text seed) (generated-text n seed nil))
         (unit (unit-fn text))
         ((when (reserrp unit))
          (generated-texts-keep-tokens (1- count) seed accepted ver))
         ((unless (source-unit-conversion-keeps-tokens-p unit ver))
          (mv text accepted seed)))
      (generated-texts-keep-tokens (1- count) seed (1+ accepted) ver))))

; The texts are generated in groups of 300,
; so that the recursion is not deep.

(defun generated-groups-keep-tokens (groups seed accepted ver)
  (declare (xargs :mode :program))
  (if (zp groups)
      accepted
    (b* (((mv failed accepted seed)
          (generated-texts-keep-tokens 300 seed accepted ver))
         ((when failed) failed))
      (generated-groups-keep-tokens (1- groups) seed accepted ver))))

(assert-event
 (equal (generated-groups-keep-tokens 10 12345 0 (unicode::version-v17.0.0))
        1964))
