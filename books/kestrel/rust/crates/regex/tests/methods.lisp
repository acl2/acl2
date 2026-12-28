; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the methods of the crate regex that search a &str.
; Each example has, in a comment, the pattern as it is written.
; The results are those that the crate returned
; for that pattern and that text, at its version 1.13.2:
; the offsets are in the bytes of the text.
; Some examples are those of the documentation of the methods.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../methods")

(include-book "translation") ; for the abbreviations of patterns

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The results of the functions in a short form:
; a match is (start end), and no match is nil.
; A text is a list of scalar values, or a string as in the book translation.

(defun span (match?)
  (and match?
       (list (regex-match->start match?)
             (regex-match->end match?))))

(defun spans (matches)
  (if (endp matches)
      nil
    (cons (span (car matches))
          (spans (cdr matches)))))

(defun scalars (text)
  (if (stringp text) (text-code-points text) text))

(defun is-match (pattern text)
  (regex-is-match pattern (scalars text) (regex-unicode-version)))

(defun find-first (pattern text)
  (span (regex-find pattern (scalars text) (regex-unicode-version))))

(defun find-all (pattern text)
  (spans (regex-find-iter pattern (scalars text) (regex-unicode-version))))

(defun groups (pattern text)
  (spans (regex-captures pattern (scalars text) (regex-unicode-version))))

(defmacro capture (sub)
  `(regex-pattern-capture ,sub))

(defmacro name (name sub)
  `(regex-pattern-named-capture ,name ,sub))

(defconst *word-boundary*
  (regex-pattern-assertion (regex-assertion-word-boundary)))

(defconst *not-word-boundary*
  (regex-pattern-assertion (regex-assertion-not-word-boundary)))

(defconst *empty* (regex-pattern-empty))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The version of Unicode of the tables of the crate.

(assert! (equal (regex-unicode-version) (unicode::version-v16.0.0)))

; The offsets of the positions of a text:
; U+00E9 takes two bytes, U+212A three, and U+1F4A9 four.

(assert! (equal (regex-offset 0 '(#xE9 #x212A #x61 #x1F4A9)) 0))

(assert! (equal (regex-offset 1 '(#xE9 #x212A #x61 #x1F4A9)) 2))

(assert! (equal (regex-offset 2 '(#xE9 #x212A #x61 #x1F4A9)) 5))

(assert! (equal (regex-offset 3 '(#xE9 #x212A #x61 #x1F4A9)) 6))

(assert! (equal (regex-offset 4 '(#xE9 #x212A #x61 #x1F4A9)) 10))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The examples of the documentation of the methods.

; \p{Greek}+ in the text of the documentation of the type Match:
; Greek, a colon, a space, and four Greek letters.

(defconst *greek-text*
  (append (text-code-points "Greek: ") '(#x3B1 #x3B2 #x3B3 #x3B4)))

(assert! (equal (find-first (rep (named "Greek") *plus*) *greek-text*)
                '(7 15)))

(assert! (is-match (rep (named "Greek") *plus*) *greek-text*))

; The empty pattern in the text of U+1F4A9:
; no match inside the bytes of the scalar value.

(assert! (equal (find-all *empty* '(#x1F4A9))
                '((0 0) (4 4))))

; \b\w{13}\b

(defconst *thirteen*
  (cat *word-boundary*
       (rep (regex-pattern-perl-class *word* nil)
            (regex-repetition-operator-exactly 13))
       *word-boundary*))

(assert! (equal (find-first *thirteen*
                            "I categorically deny having triskaidekaphobia.")
                '(2 15)))

(assert! (is-match *thirteen*
                   "I categorically deny having triskaidekaphobia."))

; (?<a>.(?<b>.))(.)(?:.)(?<c>.)

(defconst *names*
  (cat (name "a" (cat *dot* (name "b" *dot*)))
       (capture *dot*)
       (group () () *dot*)
       (name "c" *dot*)))

(assert! (equal (regex-capture-names *names*)
                '(nil "a" "b" nil "c")))

(assert! (equal (regex-captures-len *names*) 5))

(assert! (equal (groups *names* "abcde")
                '((0 5) (0 2) (1 2) (2 3) (4 5))))

; foo, (foo) and [a&&b]

(assert! (equal (regex-captures-len (cat (lit #\f) (lit #\o) (lit #\o)))
                1))

(assert! (equal (regex-captures-len
                 (capture (cat (lit #\f) (lit #\o) (lit #\o))))
                2))

(assert! (equal (regex-captures-len
                 (brackets (regex-class-set-intersection (set-lit #\a)
                                                         (set-lit #\b))))
                1))

(assert! (equal (regex-capture-names
                 (brackets (regex-class-set-intersection (set-lit #\a)
                                                         (set-lit #\b))))
                '(nil)))

; '([^']+)'\s+\((\d{4})\)

(defconst *movie*
  (cat (lit #\')
       (capture (rep (brackets (set-lit #\') :negated t) *plus*))
       (lit #\')
       (rep (regex-pattern-perl-class (regex-perl-class-space) nil) *plus*)
       (lit #\()
       (capture (rep (regex-pattern-perl-class *digit* nil)
                     (regex-repetition-operator-exactly 4)))
       (lit #\))))

(assert! (equal (groups *movie*
                        "Not my favorite movie: 'Citizen Kane' (1941).")
                '((23 44) (24 36) (39 43))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Offsets in bytes.

; (?i)k in the text of U+00E9, K and k, and in the text of U+212A.

(assert! (equal (find-all (cat (set-flags (*i*)) (lit #\k))
                          '(#xE9 #x4B #x6B))
                '((2 3) (3 4))))

(assert! (equal (find-all (cat (set-flags (*i*)) (lit #\k))
                          '(#x212A))
                '((0 3))))

; (?-u:\B) in the text of U+00E9: no match inside its two bytes.

(assert! (equal (find-all (group () (*u*) *not-word-boundary*)
                          '(#xE9))
                '((0 0) (2 2))))

; (a)|b in the text of U+00E9 and b.

(assert! (equal (groups (alt (capture (lit #\a)) (lit #\b))
                        '(#xE9 #x62))
                '((2 3) nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The matches one after the other.

; a|(?:) in a: no empty match where the match before it ends.

(assert! (equal (find-all (alt (lit #\a) (group () () *empty*)) "a")
                '((0 1))))

; a*

(assert! (equal (find-all (rep (lit #\a) *star*) "baaac")
                '((0 0) (1 4) (5 5))))

(assert! (equal (find-first (rep (lit #\a) *star*) "baaac")
                '(0 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The capture groups inside a repetition of zero times.

(defconst *zero* (regex-repetition-operator-exactly 0))

; (?<a>x){0}(?<b>y)

(defconst *first-not-counted*
  (cat (rep (name "a" (lit #\x)) *zero*)
       (name "b" (lit #\y))))

(assert! (equal (regex-capture-names *first-not-counted*)
                '(nil nil "b")))

(assert! (equal (regex-captures-len *first-not-counted*) 3))

(assert! (equal (groups *first-not-counted* '(#xE9 #x78 #x79))
                '((3 4) nil (3 4))))

; (?<a>x)(?<b>y){0}

(defconst *last-not-counted*
  (cat (name "a" (lit #\x))
       (rep (name "b" (lit #\y)) *zero*)))

(assert! (equal (regex-capture-names *last-not-counted*)
                '(nil "a")))

(assert! (equal (regex-captures-len *last-not-counted*) 2))

(assert! (equal (groups *last-not-counted* "xyab")
                '((0 1) (0 1))))

; ((?<a>x)){0}(y)

(defconst *two-not-counted*
  (cat (rep (capture (name "a" (lit #\x))) *zero*)
       (capture (lit #\y))))

(assert! (equal (regex-capture-names *two-not-counted*)
                '(nil nil nil nil)))

(assert! (equal (groups *two-not-counted* "xyab")
                '((1 2) nil nil (1 2))))

; (?<a>x){0}

(assert! (equal (regex-capture-names (rep (name "a" (lit #\x)) *zero*))
                '(nil)))

(assert! (equal (find-all (rep (name "a" (lit #\x)) *zero*) "xyab")
                '((0 0) (1 1) (2 2) (3 3) (4 4))))

; (x)|(?<n>q){0}

(defconst *alternative-not-counted*
  (alt (capture (lit #\x))
       (rep (name "n" (lit #\q)) *zero*)))

(assert! (equal (regex-capture-names *alternative-not-counted*)
                '(nil nil)))

(assert! (equal (find-all *alternative-not-counted* "xyab")
                '((0 1) (2 2) (3 3) (4 4))))

(assert! (equal (groups *alternative-not-counted* "xyab")
                '((0 1) (0 1))))

; (?<a>x){0,1}(y) has no repetition of zero times.

(assert! (equal (regex-capture-names
                 (cat (rep (name "a" (lit #\x))
                           (regex-repetition-operator-between 0 1))
                      (capture (lit #\y))))
                '(nil "a" nil)))

; (?<a>x){0,0}(y)(?<c>a){0}(b)

(assert! (equal (regex-capture-names
                 (cat (rep (name "a" (lit #\x))
                           (regex-repetition-operator-between 0 0))
                      (capture (lit #\y))
                      (rep (name "c" (lit #\a)) *zero*)
                      (capture (lit #\b))))
                '(nil nil nil nil nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A pattern that the crate rejects, a(?i)*: nothing matches.

(defconst *rejected*
  (cat (lit #\a) (rep (set-flags (*i*)) *star*)))

(assert! (not (is-match *rejected* "a")))

(assert! (not (find-first *rejected* "a")))

(assert! (not (find-all *rejected* "a")))

(assert! (not (groups *rejected* "a")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The patterns in which no repetition repeats a part
; that can match the empty string: a* is one, and (?:a*)* is not;
; a pattern that the crate rejects is not one either.

(assert! (regex-pattern-repeated-parts-nonempty-p
          (rep (lit #\a) *star*)
          (regex-unicode-version)))

(assert! (not (regex-pattern-repeated-parts-nonempty-p
               (rep (group () () (rep (lit #\a) *star*)) *star*)
               (regex-unicode-version))))

(assert! (not (regex-pattern-repeated-parts-nonempty-p
               *rejected*
               (regex-unicode-version))))
