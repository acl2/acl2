; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../token-positions")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The results of queries on the tables of the tokens of a text in ASCII,
; with the tables freed afterwards:
; for each query, the token, its start, and its end,
; or nil if there is none.

(defun query-result (token)
  (token+span-option-case
   token
   :some (b* ((span (token+span->span token.val)))
           (list (token+span->token token.val)
                 (span->start span)
                 (span->end span)))
   :none nil))

(defun query-results (queries tp)
  (if (atom queries)
      nil
    (b* ((offset (cadr (car queries)))
         (token (case (car (car queries))
                  (:after (token-after offset tp))
                  (:before (token-before offset tp))
                  (:starting (token-starting-at offset tp))
                  (otherwise (token-ending-at offset tp)))))
      (cons (query-result token) (query-results (cdr queries) tp)))))

(defun queries (string queries)
  (b* ((unit (source-unit-from-bytes (acl2::string=>nats string)
                                     (rust::edition-2024)
                                     (rust::version-1.100.0)
                                     "t"))
       ((when (reserrp unit)) :fail)
       (tp (source-unit-token-positions unit))
       (results (query-results queries tp)))
    (prog2$ (token-positions-free tp) results)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The text has whitespace at offsets 4, 7, 9, 14, 17, and 21:
;   #[a] fn f(#[b] x: u8) {}
;   0    5  8   12  16 19 23

(assert-event
 (equal (queries "#[a] fn f(#[b] x: u8) {}"
                 '((:after 4)       ; after whitespace: fn
                   (:after 3)       ; at the start of a token: that token
                   (:after 4)       ; after the end of ] at 4: fn
                   (:before 5)      ; before fn, past whitespace: ]
                   (:before 4)      ; at the end of a token: that token
                   (:starting 10)   ; # of #[b]
                   (:ending 20)     ; u8
                   (:after 20)      ; )
                   (:starting 4)    ; whitespace: none
                   (:after 24)))    ; after the last token: none
        (list (list (token-keyword "fn") 5 7)
              (list (token-close-delim (delim-bracket)) 3 4)
              (list (token-keyword "fn") 5 7)
              (list (token-close-delim (delim-bracket)) 3 4)
              (list (token-close-delim (delim-bracket)) 3 4)
              (list (token-punct "#") 10 11)
              (list (token-ident "u8" nil "u8") 18 20)
              (list (token-close-delim (delim-paren)) 20 21)
              nil
              nil)))

; A comment between two tokens is left aside, as whitespace is.

(assert-event
 (equal (queries "a /* b */ + c"
                 '((:after 1)
                   (:before 10)))
        (list (list (token-punct "+") 10 11)
              (list (token-ident "a" nil "a") 0 1))))
