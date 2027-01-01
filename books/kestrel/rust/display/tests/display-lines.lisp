; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../display-lines")

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the lines and atoms of source units.
; A test gives the code points of a text, as strings of ASCII characters
; and as numbers, and the lines of its source unit:
; for each line, its atoms and its terminator;
; for each atom, its kind, the start and the end of its span,
; and whether a mark can be put before it.
; The lines are shown only if they give back the text,
; no atom is empty or has a newline character,
; each line and each atom is in the text where its span says,
; and the spans of the lines tile the text.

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

(defun show-atoms (atoms)
  (if (atom atoms)
      nil
    (b* ((atom (car atoms))
         (catom (display-atom->atom atom))
         (satom (unicode::conversion-atom->atom catom)))
      (cons (list (unicode::source-atom-kind-kind
                   (unicode::source-atom->kind satom))
                  (span->start (display-atom->span atom))
                  (span->end (display-atom->span atom))
                  (unicode::conversion-atom->mark-allowed catom))
            (show-atoms (cdr atoms))))))

(defun show-lines (lines)
  (if (atom lines)
      nil
    (cons (list (show-atoms (display-line->atoms (car lines)))
                (display-line->terminator (car lines)))
          (show-lines (cdr lines)))))

(defun lines-fn (code-points)
  (b* ((unit (source-unit-from-bytes (acl2::ustring=>utf8 code-points)
                                     (rust::edition-2021)
                                     (rust::version-1.100.0)
                                     "test.rs")))
    (if (reserrp unit)
        :error
      (b* ((lines (source-unit-display-lines unit))
           (text (source-unit-text unit)))
        (if (and (equal (display-line-list-code-points lines) text)
                 (display-line-list-wfp lines)
                 (display-line-list-located-p lines text)
                 (display-line-list-tiles-p lines 0 (len text)))
            (show-lines lines)
          :bad)))))

(defmacro test-lines (pieces expected)
  `(assert-event (equal (lines-fn (nats ,@pieces)) ,expected)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A line comment with Hebrew text.

(test-lines ("f; // " #x5D0 #x5D1 "!" 10)
            '((((:other 0 1 t) (:other 1 2 t) (:whitespace 2 3 t)
                (:other 3 5 t) (:comment-content 5 9 nil))
               10)))

; A block comment on two lines; the first ends with U+000B.

(test-lines ("/* a" 11 "b */ x")
            '((((:other 0 2 t) (:comment-content 2 4 nil)) 11)
              (((:comment-content 5 7 nil) (:other 7 9 nil)
                (:whitespace 9 10 t) (:other 10 11 t))
               nil)))

; A string with a suffix that is a Hebrew letter: one token, four atoms.

(test-lines ("\"a\"" #x5D0 ";")
            '((((:other 0 1 t) (:other 1 2 nil) (:other 2 3 nil)
                (:other 3 4 nil) (:other 4 5 t))
               nil)))

; A number with an ASCII suffix is one numeric atom;
; a Hebrew suffix is an atom of its own, with no mark before it.

(test-lines ("1u8 1" #x5D0)
            '((((:numeric 0 3 t) (:whitespace 3 4 t) (:numeric 4 5 t)
                (:other 5 6 nil))
               nil)))

; No mark before the identifier after a dot that follows an integer.

(test-lines ("1.max(2)")
            '((((:numeric 0 1 t) (:other 1 2 t) (:other 2 5 nil)
                (:other 5 6 t) (:numeric 6 7 t) (:other 7 8 t))
               nil)))

; The same after a hexadecimal integer, and after the second dot of x.0.y.

(test-lines ("0xff.max; x.0.y")
            '((((:numeric 0 4 t) (:other 4 5 t) (:other 5 8 nil)
                (:other 8 9 t) (:whitespace 9 10 t) (:other 10 11 t)
                (:other 11 12 t) (:numeric 12 13 t) (:other 13 14 t)
                (:other 14 15 nil))
               nil)))

; A mark can be put after the dot
; when the number has a suffix or is a floating-point number.

(test-lines ("1u8.max; 1.0.max")
            '((((:numeric 0 3 t) (:other 3 4 t) (:other 4 7 t) (:other 7 8 t)
                (:whitespace 8 9 t) (:numeric 9 12 t) (:other 12 13 t)
                (:other 13 16 t))
               nil)))

; A shebang: two atoms, no mark before either.

(test-lines ("#!/bin/sh" 10 "fn main(){}")
            '((((:other 0 2 nil) (:comment-content 2 9 nil)) 10)
              (((:other 10 12 t) (:whitespace 12 13 t) (:other 13 17 t)
                (:other 17 18 t) (:other 18 19 t) (:other 19 20 t)
                (:other 20 21 t))
               nil)))

; A raw string, a byte string, a character, a byte and a C string.

(test-lines ("r#\"a\"# b\"x\" 'a' b'a' c\"x\"")
            '((((:other 0 3 t) (:other 3 4 nil) (:other 4 6 nil)
                (:whitespace 6 7 t) (:other 7 9 t) (:other 9 10 nil)
                (:other 10 11 nil) (:whitespace 11 12 t) (:other 12 13 t)
                (:other 13 14 nil) (:other 14 15 nil) (:whitespace 15 16 t)
                (:other 16 18 t) (:other 18 19 nil) (:other 19 20 nil)
                (:whitespace 20 21 t) (:other 21 23 t) (:other 23 24 nil)
                (:other 24 25 nil))
               nil)))

; An empty line comment, an empty string, an empty line
; and an empty block comment have no atom for their text.

(test-lines ("//" 10 "\"\"" 10 10 "/**/")
            '((((:other 0 2 t)) 10)
              (((:other 3 4 t) (:other 4 5 nil)) 10)
              (nil 10)
              (((:other 7 9 t) (:other 9 11 nil)) nil)))

; Two carriage returns and a line feed in the file
; are a carriage return and a line feed in the text:
; two ends of lines, the first inside the comment.

(test-lines ("// a" 13 13 10 "x")
            '((((:other 0 2 t) (:comment-content 2 4 nil)) 13)
              (nil 10)
              (((:other 6 7 t)) nil)))

; The three kinds of doc comments on a line, and a block doc comment.

(test-lines ("/// x" 10 "/** y */" 10 "//! z")
            '((((:other 0 3 t) (:comment-content 3 5 nil)) 10)
              (((:other 6 9 t) (:comment-content 9 12 nil) (:other 12 14 nil))
               10)
              (((:other 15 18 t) (:comment-content 18 20 nil)) nil)))

; A lifetime is one atom.

(test-lines ("fn f<'a>(){}")
            '((((:other 0 2 t) (:whitespace 2 3 t) (:other 3 4 t)
                (:other 4 5 t) (:other 5 7 t) (:other 7 8 t) (:other 8 9 t)
                (:other 9 10 t) (:other 10 11 t) (:other 11 12 t))
               nil)))

; U+200E between two identifiers is a whitespace atom.

(test-lines ("a" #x200E "b")
            '((((:other 0 1 t) (:whitespace 1 2 t) (:other 2 3 t)) nil)))

; No mark before the opening delimiter of a literal
; after a dot that follows an integer.

(test-lines ("1.b\"x\"")
            '((((:numeric 0 1 t) (:other 1 2 t) (:other 2 4 nil)
                (:other 4 5 nil) (:other 5 6 nil))
               nil)))

; The empty text has no lines.

(test-lines ("")
            nil)

; A text that ends with a line feed has no line after it.

(test-lines ("a" 10)
            '((((:other 0 1 t)) 10)))

; U+2028 is white space in Rust and ends a line.

(test-lines ("x" #x2028 "y")
            '((((:other 0 1 t)) 8232)
              (((:other 2 3 t)) nil)))

; A string on two lines: one atom for its text on each.

(test-lines ("\"a" 10 "b\"")
            '((((:other 0 1 t) (:other 1 2 nil)) 10)
              (((:other 3 4 nil) (:other 4 5 nil)) nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where a mark changes the tokens: what rustc does.
; Each line below is a whole file, without its final line feed (0a);
; e2 80 8e is U+200E LEFT-TO-RIGHT MARK in UTF-8.
; The results are those of rustc 1.87.0 and 1.100.0,
; in editions 2021 and 2024.
;
; 1. fn main() { let _ = 1.max(2); }
;    Compiles.
; 2. fn main() { let _ = 1.<U+200E>max(2); }
;    66 6e 20 6d 61 69 6e 28 29 20 7b 20 6c 65 74 20 5f 20 3d 20 31 2e
;    e2 80 8e 6d 61 78 28 32 29 3b 20 7d
;    Error: the number is the floating-point number 1.
; 3. fn main() { let _ = 0xff.<U+200E>max(2); }
;    66 6e 20 6d 61 69 6e 28 29 20 7b 20 6c 65 74 20 5f 20 3d 20 30 78
;    66 66 2e e2 80 8e 6d 61 78 28 32 29 3b 20 7d
;    Error: a hexadecimal floating-point number is not supported.
; 4. fn main() { let _ = 1u8.<U+200E>max(2); }
;    66 6e 20 6d 61 69 6e 28 29 20 7b 20 6c 65 74 20 5f 20 3d 20 31 75
;    38 2e e2 80 8e 6d 61 78 28 32 29 3b 20 7d
;    Compiles.
; 5. fn main() { let _ = 1<U+200E>.max(2); }
;    66 6e 20 6d 61 69 6e 28 29 20 7b 20 6c 65 74 20 5f 20 3d 20 31 e2
;    80 8e 2e 6d 61 78 28 32 29 3b 20 7d
;    Compiles.
; 6. #!/usr/bin/env run, a line feed, fn main() {}
;    Compiles.
; 7. <U+200E>#!/usr/bin/env run, a line feed, fn main() {}
;    e2 80 8e 23 21 2f 75 73 72 2f 62 69 6e 2f 65 6e 76 20 72 75 6e 0a
;    66 6e 20 6d 61 69 6e 28 29 20 7b 7d
;    Error: the first line is not a shebang.
; 8. fn main() { let<U+200E>x = 1; let _ = x; }
;    66 6e 20 6d 61 69 6e 28 29 20 7b 20 6c 65 74 e2 80 8e 78 20 3d 20
;    31 3b 20 6c 65 74 20 5f 20 3d 20 78 3b 20 7d
;    Compiles: the mark is white space between two tokens.
