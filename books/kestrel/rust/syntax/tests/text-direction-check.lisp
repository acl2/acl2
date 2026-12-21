; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../text-direction-check")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the text direction check.
; What is a finding, and under which of the two lints,
; is what rustc 1.87.0 reports for the same text
; (see the xdoc topic text-direction-check);
; the one exception is noted below.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Abbreviations for the tests.

; A list of code points, from its pieces:
; ASCII strings, code points, and lists of code points.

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

; The findings for a text given as code points,
; each as a list: the flag for a comment, the start, and the end;
; or :error if the text does not make a source unit.

(defun findings-list (findings)
  (if (atom findings)
      nil
    (cons (list (text-direction-finding->in-comment (car findings))
                (span->start (text-direction-finding->span (car findings)))
                (span->end (text-direction-finding->span (car findings))))
          (findings-list (cdr findings)))))

(defun findings-fn (code-points)
  (b* ((unit (source-unit-from-bytes (acl2::ustring=>utf8 code-points)
                                     (rust::edition-2021)
                                     (rust::version-1.100.0)
                                     "test.rs")))
    (if (reserrp unit)
        :error
      (findings-list (source-unit-text-direction-findings unit)))))

(defmacro test-findings (pieces expected)
  `(assert-event (equal (findings-fn (nats ,@pieces)) ,expected)))

; Three of the nine characters, and the three other characters
; that affect the direction of text.

(defconst *rlo* #x202e) ; right-to-left override
(defconst *lri* #x2066) ; left-to-right isolate
(defconst *pdi* #x2069) ; pop directional isolate
(defconst *lrm* #x200e) ; left-to-right mark
(defconst *rlm* #x200f) ; right-to-left mark
(defconst *alm* #x61c) ; Arabic letter mark

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters.

(assert-event
 (text-direction-code-points-p (list #x61 #x202a)))
(assert-event
 (text-direction-code-points-p (list #x202e #x61)))
(assert-event
 (text-direction-code-points-p (list #x2069)))
(assert-event
 (not (text-direction-code-points-p nil)))
(assert-event
 (not (text-direction-code-points-p
       (list #x61 #x200e #x200f #x61c #x2029 #x202f #x2065 #x206a #xe9))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lint for each kind of lexeme.

(assert-event
 (equal (lexeme-text-direction-lint (lexeme-comment nil " c")) :comment))
(assert-event
 (equal (lexeme-text-direction-lint (lexeme-comment t " c ")) :comment))
(assert-event
 (equal (lexeme-text-direction-lint
         (lexeme-token (token-doc-comment (doc-style-outer) nil " d")))
        :literal))
(assert-event
 (equal (lexeme-text-direction-lint
         (lexeme-token (token-doc-comment (doc-style-inner) t " d ")))
        :literal))
(assert-event
 (equal (lexeme-text-direction-lint
         (lexeme-token (token-lit (lit-str (make-str-lit :kind (str-kind-c)
                                                         :raw 1
                                                         :text "x"
                                                         :suffix "")))))
        :literal))
(assert-event
 (not (lexeme-text-direction-lint (lexeme-whitespace " "))))
(assert-event
 (not (lexeme-text-direction-lint (lexeme-shebang "/x"))))
(assert-event
 (not (lexeme-text-direction-lint
       (lexeme-token (token-ident "a" nil "a")))))
(assert-event
 (not (lexeme-text-direction-lint (lexeme-token (token-punct "+")))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Source texts without findings.

(test-findings ("") nil)
(test-findings ("fn f(){} // c") nil)
(test-findings ("/* c */ \"s\" 'c' /// d") nil)

; An escape for one of the characters is not the character.

(test-findings ("\"\\u{202E}\"") nil)

; The marks are not reported: two of them are whitespace in Rust.

(test-findings ("// a" *lrm* *rlm* *alm* "b") nil)
(test-findings ("\"" *lrm* *rlm* *alm* "\"") nil)
(test-findings ("fn" *lrm* "f" *rlm* "(){}") nil)

; A shebang is not reported.

(test-findings ("#!/x a" *rlo* "b" #xa "fn f(){}") nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments that are not doc comments: the lint for comments.

(test-findings ("// a" *rlo* "b") '((t 0 6)))
(test-findings ("// a" *rlo* "b" #xa "fn f(){}") '((t 0 6)))
(test-findings ("fn f(){} /* " *lri* " */") '((t 9 16)))
(test-findings ("/* a /* " *pdi* " */ b */") '((t 0 17)))

; Doc comments: the lint for literals.

(test-findings ("/// " *rlo*) '((nil 0 5)))
(test-findings ("//! " *rlo*) '((nil 0 5)))
(test-findings ("/** " *rlo* " */") '((nil 0 8)))
(test-findings ("/*! " *rlo* " */") '((nil 0 8)))

; Character and string literals: the lint for literals.

(test-findings ("'" *rlo* "'") '((nil 0 3)))
(test-findings ("\"a" *rlo* "b\"") '((nil 0 5)))
(test-findings ("r\"" *lri* "\"") '((nil 0 4)))
(test-findings ("r#\"" *lri* "\"#") '((nil 0 6)))
(test-findings ("c\"" *pdi* "\"") '((nil 0 4)))
(test-findings ("cr\"" *pdi* "\"") '((nil 0 5)))
(test-findings ("\"" *rlo* "\"suffix") '((nil 0 9)))

; Each of the nine characters.

(defun string-literals-with (code-points)
  (if (atom code-points)
      nil
    (append (list #x22 (car code-points) #x22 #x20)
            (string-literals-with (cdr code-points)))))

(assert-event
 (equal (findings-fn (string-literals-with
                      '(#x202a #x202b #x202c #x202d #x202e
                        #x2066 #x2067 #x2068 #x2069)))
        '((nil 0 3) (nil 4 7) (nil 8 11) (nil 12 15) (nil 16 19)
          (nil 20 23) (nil 24 27) (nil 28 31) (nil 32 35))))

; The findings are in the order of the text.

(test-findings ("\"" *rlo* "\" /* " *lri* " */ x // " *pdi*)
               '((nil 0 3) (t 4 11) (t 14 18)))

; A literal among the tokens given to a macro is reported
; (rustc 1.100.0 reports it;
; rustc 1.87.0 does not, if it is not in the expansion of the macro).

(test-findings ("m!(\"" *rlo* "\");") '((nil 3 6)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text with one of the characters elsewhere does not lex.

(test-findings ("fn f" *rlo* "(){}") :error)
(test-findings ("ab" *lri*) :error)
