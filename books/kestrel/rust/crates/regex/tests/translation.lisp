; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the translation of patterns of the crate regex
; to regular expressions of the Unicode library.
; Each example has, in a comment, the pattern as it is written.
; Where an example gives matches or captures,
; they are those that the crate returned for that pattern and that text,
; at its version 1.13.2, with the methods find_iter and captures,
; the offsets in bytes turned into numbers of scalar values;
; where it says that there is no translation and that the crate rejects
; the pattern, the crate did so.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../translation-theorems")

(include-book "kestrel/unicode/regular-expression-match-iterations" :dir :system)
(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Abbreviations for writing patterns.

(defmacro lit (char)
  `(regex-pattern-literal (char-code ,char) nil))

(defmacro cat (&rest items)
  `(regex-pattern-concatenation (list ,@items)))

(defmacro alt (&rest items)
  `(regex-pattern-alternation (list ,@items)))

(defmacro rep (sub operator &key lazy)
  `(regex-pattern-repetition ,sub ,operator ,lazy))

(defmacro brackets (set &key negated)
  `(regex-pattern-bracketed-class ,negated ,set))

(defmacro set-lit (char)
  `(regex-class-set-literal (char-code ,char)))

(defmacro set-range (low high)
  `(regex-class-set-range (char-code ,low) (char-code ,high)))

(defmacro set-union (&rest items)
  `(regex-class-set-union (list ,@items)))

(defconst *dot* (regex-pattern-dot))

(defconst *star* (regex-repetition-operator-zero-or-more))

(defconst *plus* (regex-repetition-operator-one-or-more))

(defconst *m* (regex-flag-multi-line))

(defconst *s* (regex-flag-dot-matches-new-line))

(defconst *r* (regex-flag-crlf))

(defconst *swap* (regex-flag-swap-greed))

(defconst *i* (regex-flag-case-insensitive))

(defconst *u* (regex-flag-unicode))

; (?flags) and (?flags:exp), with the flags that are set
; and those that are cleared.

(defmacro set-flags (set &optional clear)
  `(regex-pattern-set-flags (regex-flag-change (list ,@set) (list ,@clear))))

(defmacro group (set clear sub)
  `(regex-pattern-group (regex-flag-change (list ,@set) (list ,@clear))
                        ,sub))

(defconst *start* (regex-pattern-assertion (regex-assertion-start)))

(defconst *end* (regex-pattern-assertion (regex-assertion-end)))

(defconst *digit* (regex-perl-class-digit))

(defconst *word* (regex-perl-class-word))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text is a string in which the character | stands for U+000A
; and the character ! for U+000D.

(defun text-code-points-of-chars (chars)
  (if (endp chars)
      nil
    (cons (cond ((eql (car chars) #\|) #x0A)
                ((eql (car chars) #\!) #x0D)
                (t (char-code (car chars))))
          (text-code-points-of-chars (cdr chars)))))

(defun text-code-points (text)
  (text-code-points-of-chars (coerce text 'list)))

(defun stretches (matches)
  (if (endp matches)
      nil
    (cons (list (unicode::match-stretch->start (car matches))
                (unicode::match-stretch->end (car matches)))
          (stretches (cdr matches)))))

; The matches of a pattern in a text, each as its start and its end,
; or :none if the pattern has no translation.
; The text is a list of scalar values, or a string as above.
; The start and the end count scalar values.
; The matches are those of the regular expression of the translation
; in the :passing order with the :skipping iteration
; (see the book harness/driver);
; the version of Unicode is that of the tables of the crate.

(defun matches (pattern text)
  (b* (((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          (unicode::version-v16.0.0)))
       ((when erp) :none))
    (stretches
     (unicode::regular-expression-all-matches
      (unicode::match-iteration-skipping)
      (unicode::match-order-passing)
      regex
      (if (stringp text) (text-code-points text) text)
      (unicode::version-v16.0.0)))))

; The captures of the first match of a pattern in a text,
; for the groups from 1 to N.

(defun captures-from (index n captures)
  (declare (xargs :measure (nfix (- (+ 1 (nfix n)) (nfix index)))))
  (if (or (not (natp index)) (not (natp n)) (> index n))
      nil
    (b* ((capture? (unicode::group-capture-with-index index captures)))
      (cons (and capture?
                 (list (unicode::group-capture->start capture?)
                       (unicode::group-capture->end capture?)))
            (captures-from (+ 1 index) n captures)))))

(defun captures (pattern text)
  (b* (((mv erp regex)
        (regex-pattern-regular-expression pattern
                                          (regex-flags-at-start)
                                          (unicode::version-v16.0.0)))
       ((when erp) :none)
       ((mv found & & captures)
        (unicode::regular-expression-ordered-search-captures
         (unicode::match-order-passing)
         regex
         (text-code-points text)
         (unicode::version-v16.0.0))))
    (and found
         (captures-from 1 (regex-pattern-capture-count pattern) captures))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The flags.

(assert! (equal (regex-flags-after-change
                 (regex-flag-change (list *m* *s*)
                                    (list (regex-flag-unicode)))
                 (regex-flags-at-start))
                (make-regex-flags :case-insensitive nil
                                  :multi-line t
                                  :dot-matches-new-line t
                                  :crlf nil
                                  :swap-greed nil
                                  :unicode nil
                                  :ignore-whitespace nil)))

; A change of flags holds up to the end of its group,
; also in the alternatives after it.

; x(?s)|.
(assert! (equal (matches (alt (cat (lit #\x) (set-flags (*s*))) *dot*)
                         "|")
                '((0 1))))

; x|.
(assert! (equal (matches (alt (lit #\x) *dot*)
                         "|")
                nil))

; (?:(?s).).
(assert! (equal (matches (cat (group () () (cat (set-flags (*s*)) *dot*))
                              *dot*)
                         "||")
                nil))
(assert! (equal (matches (cat (group () () (cat (set-flags (*s*)) *dot*))
                              *dot*)
                         "|a")
                '((0 2))))

; (?s:.).
(assert! (equal (matches (cat (group (*s*) () *dot*) *dot*)
                         "||")
                nil))
(assert! (equal (matches (cat (group (*s*) () *dot*) *dot*)
                         "|a")
                '((0 2))))

; (?s)(?-s).
(assert! (equal (matches (cat (set-flags (*s*)) (set-flags () (*s*)) *dot*)
                         "|")
                nil))

; (?-s)(?s).
(assert! (equal (matches (cat (set-flags () (*s*)) (set-flags (*s*)) *dot*)
                         "|")
                '((0 1))))

; The lines.

; (?m)^
(assert! (equal (matches (cat (set-flags (*m*)) *start*)
                         "a|b!|c!d")
                '((0 0) (2 2) (5 5))))

; (?mR)^
(assert! (equal (matches (cat (set-flags (*m* *r*)) *start*)
                         "a|b!|c!d")
                '((0 0) (2 2) (5 5) (7 7))))

; (?R)^
(assert! (equal (matches (cat (set-flags (*r*)) *start*)
                         "a|b!|c!d")
                '((0 0))))

; (?mR)$
(assert! (equal (matches (cat (set-flags (*m* *r*)) *end*)
                         "a|b!|c!d")
                '((1 1) (3 3) (6 6) (8 8))))

; (?R)$
(assert! (equal (matches (cat (set-flags (*r*)) *end*)
                         "a|b!|c!d")
                '((8 8))))

; $
(assert! (equal (matches *end* "a|")
                '((2 2))))

; (?m)$
(assert! (equal (matches (cat (set-flags (*m*)) *end*)
                         "a|b")
                '((1 1) (3 3))))

; The dot.

; .
(assert! (equal (matches *dot* "a!|")
                '((0 1) (1 2))))

; (?R).
(assert! (equal (matches (cat (set-flags (*r*)) *dot*) "a!|")
                '((0 1))))

; (?s).
(assert! (equal (matches (cat (set-flags (*s*)) *dot*) "a!|")
                '((0 1) (1 2) (2 3))))

; (?sR).
(assert! (equal (matches (cat (set-flags (*s* *r*)) *dot*) "a!|")
                '((0 1) (1 2) (2 3))))

; The repetitions, and the flag U.

; a*
(assert! (equal (matches (rep (lit #\a) *star*) "aaa")
                '((0 3))))

; (?U)a*
(assert! (equal (matches (cat (set-flags (*swap*)) (rep (lit #\a) *star*))
                         "aaa")
                '((0 0) (1 1) (2 2) (3 3))))

; (?U)a*?
(assert! (equal (matches (cat (set-flags (*swap*))
                              (rep (lit #\a) *star* :lazy t))
                         "aaa")
                '((0 3))))

; (?U)a+
(assert! (equal (matches (cat (set-flags (*swap*)) (rep (lit #\a) *plus*))
                         "aaa")
                '((0 1) (1 2) (2 3))))

; (?U)a{1,2}?
(assert! (equal (matches (cat (set-flags (*swap*))
                              (rep (lit #\a)
                                   (regex-repetition-operator-between 1 2)
                                   :lazy t))
                         "aaa")
                '((0 2) (2 3))))

; (?U:a*)a*
(assert! (equal (matches (cat (group (*swap*) () (rep (lit #\a) *star*))
                              (rep (lit #\a) *star*))
                         "aaa")
                '((0 3))))

; a{0}
(assert! (equal (matches (rep (lit #\a)
                              (regex-repetition-operator-exactly 0))
                         "aa")
                '((0 0) (1 1) (2 2))))

; a{0,}
(assert! (equal (matches (rep (lit #\a)
                              (regex-repetition-operator-at-least 0))
                         "aa")
                '((0 2))))

; a**
(assert! (equal (matches (rep (rep (lit #\a) *star*) *star*) "aa")
                '((0 2))))

; ^*a
(assert! (equal (matches (cat (rep *start* *star*) (lit #\a)) "a")
                '((0 1))))

; a|
(assert! (equal (matches (alt (lit #\a) (regex-pattern-empty)) "ba")
                '((0 0) (1 2))))

; The bracketed classes.  The set operations are read from left to right.

; [a-c&&b-d--b]
(assert! (equal (matches (brackets (regex-class-set-difference
                                    (regex-class-set-intersection
                                     (set-range #\a #\c)
                                     (set-range #\b #\d))
                                    (set-lit #\b)))
                         "abcd")
                '((2 3))))

; [a-c~~b-d]
(assert! (equal (matches (brackets (regex-class-set-symmetric-difference
                                    (set-range #\a #\c)
                                    (set-range #\b #\d)))
                         "abcd")
                '((0 1) (3 4))))

; [ab&&bc~~cd--d]
(assert! (equal (matches (brackets (regex-class-set-difference
                                    (regex-class-set-symmetric-difference
                                     (regex-class-set-intersection
                                      (set-union (set-lit #\a) (set-lit #\b))
                                      (set-union (set-lit #\b) (set-lit #\c)))
                                     (set-union (set-lit #\c) (set-lit #\d)))
                                    (set-lit #\d)))
                         "abcd")
                '((1 2) (2 3))))

; [a[^b]]
(assert! (equal (matches (brackets (set-union
                                    (set-lit #\a)
                                    (regex-class-set-bracketed t
                                                               (set-lit #\b))))
                         "ab")
                '((0 1))))

; [\d&&[^1]]
(assert! (equal (matches (brackets (regex-class-set-intersection
                                    (regex-class-set-perl *digit* nil)
                                    (regex-class-set-bracketed t
                                                               (set-lit #\1))))
                         "12")
                '((1 2))))

; [[:alpha:]&&[^a]]
(assert! (equal (matches (brackets (regex-class-set-intersection
                                    (regex-class-set-ascii
                                     (regex-ascii-class-alpha) nil)
                                    (regex-class-set-bracketed t
                                                               (set-lit #\a))))
                         "ab1")
                '((1 2))))

; [[:^alpha:]]
(assert! (equal (matches (brackets (regex-class-set-ascii
                                    (regex-ascii-class-alpha) t))
                         "ab1")
                '((2 3))))

; [a&&]
(assert! (equal (matches (brackets (regex-class-set-intersection
                                    (set-lit #\a)
                                    (set-union)))
                         "a")
                nil))

; [^a&&]
(assert! (equal (matches (brackets (regex-class-set-intersection
                                    (set-lit #\a)
                                    (set-union))
                                   :negated t)
                         "a")
                '((0 1))))

; [\W\d]
(assert! (equal (matches (brackets (set-union
                                    (regex-class-set-perl *word* t)
                                    (regex-class-set-perl *digit* nil)))
                         "a1 ")
                '((1 2) (2 3))))

; [^\W\d]
(assert! (equal (matches (brackets (set-union
                                    (regex-class-set-perl *word* t)
                                    (regex-class-set-perl *digit* nil))
                                   :negated t)
                         "a1 ")
                '((0 1))))

; [[:word:]--\d]
(assert! (equal (matches (brackets (regex-class-set-difference
                                    (regex-class-set-ascii
                                     (regex-ascii-class-word) nil)
                                    (regex-class-set-perl *digit* nil)))
                         "a1 ")
                '((0 1))))

; The Perl classes and the word boundaries.

; \w+
(assert! (equal (matches (rep (regex-pattern-perl-class *word* nil) *plus*)
                         "ab cd")
                '((0 2) (3 5))))

; \W
(assert! (equal (matches (regex-pattern-perl-class *word* t) "ab cd")
                '((2 3))))

; \s
(assert! (equal (matches (regex-pattern-perl-class (regex-perl-class-space)
                                                   nil)
                         "ab cd")
                '((2 3))))

; \d+
(assert! (equal (matches (rep (regex-pattern-perl-class *digit* nil) *plus*)
                         "a12 3")
                '((1 3) (4 5))))

; \D+
(assert! (equal (matches (rep (regex-pattern-perl-class *digit* t) *plus*)
                         "a12 3")
                '((0 1) (3 4))))

; \b
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-word-boundary))
                         "ab cd")
                '((0 0) (2 2) (3 3) (5 5))))

; \B
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-not-word-boundary))
                         "ab cd")
                '((1 1) (4 4))))

; \b{start}
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-word-start))
                         "ab cd")
                '((0 0) (3 3))))

; \b{end}
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-word-end))
                         "ab cd")
                '((2 2) (5 5))))

; \b{start-half}
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-word-start-half))
                         "ab cd")
                '((0 0) (3 3))))

; \b{end-half}
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-word-end-half))
                         "ab cd")
                '((2 2) (5 5))))

; \A.
(assert! (equal (matches (cat (regex-pattern-assertion
                               (regex-assertion-start-of-haystack))
                              *dot*)
                         "ab")
                '((0 1))))

; .\z
(assert! (equal (matches (cat *dot*
                              (regex-pattern-assertion
                               (regex-assertion-end-of-haystack)))
                         "ab")
                '((1 2))))

; The capture groups.

; (a)(?:b)(?P<x>c)(?<y>d)
(defconst *four*
  (cat (regex-pattern-capture (lit #\a))
       (group () () (lit #\b))
       (regex-pattern-named-capture "x" (lit #\c))
       (regex-pattern-named-capture "y" (lit #\d))))

(assert! (equal (regex-pattern-capture-count *four*) 3))

(assert! (b* (((mv erp regex)
               (regex-pattern-regular-expression
                *four*
                (regex-flags-at-start)
                (unicode::version-v16.0.0))))
           (and (not erp)
                (equal (unicode::regular-expression-group-indices regex)
                       '(1 2 3)))))

(assert! (equal (captures *four* "abcd")
                '((0 1) (2 3) (3 4))))

; (a)|(b)
(assert! (equal (captures (alt (regex-pattern-capture (lit #\a))
                               (regex-pattern-capture (lit #\b)))
                          "b")
                '(nil (0 1))))

; (a){0}(b)
(assert! (equal (captures (cat (rep (regex-pattern-capture (lit #\a))
                                    (regex-repetition-operator-exactly 0))
                               (regex-pattern-capture (lit #\b)))
                          "b")
                '(nil (0 1))))

; ((?s).)|.
(assert! (equal (captures (alt (regex-pattern-capture
                                (cat (set-flags (*s*)) *dot*))
                               *dot*)
                          "|")
                '((0 1))))

; The patterns with no translation that the crate rejects.

; [b-a]
(assert! (equal (matches (brackets (set-range #\b #\a)) "a")
                :none))

; a{2,1}
(assert! (equal (matches (rep (lit #\a)
                              (regex-repetition-operator-between 2 1))
                         "a")
                :none))

; a{4294967296}, a{4294967296,}, a{0,4294967296}:
; a number that does not fit in 32 bits.
(assert! (equal (matches (rep (lit #\a)
                              (regex-repetition-operator-exactly 4294967296))
                         "a")
                :none))

(assert! (equal (matches (rep (lit #\a)
                              (regex-repetition-operator-at-least 4294967296))
                         "a")
                :none))

(assert! (equal (matches (rep (lit #\a)
                              (regex-repetition-operator-between 0 4294967296))
                         "a")
                :none))

; a{4294967295} has a translation.
; The crate does not accept it: it finds the compiled pattern too big,
; which the translation does not look at.
(assert! (b* (((mv erp &)
               (regex-pattern-regular-expression
                (rep (lit #\a) (regex-repetition-operator-exactly 4294967295))
                (regex-flags-at-start)
                (unicode::version-v16.0.0))))
           (not erp)))

; a(?i)*: a repetition of an item that changes flags.
(assert! (equal (matches (cat (lit #\a) (rep (set-flags (*i*)) *star*)) "a")
                :none))

; a|*: a repetition of nothing.
(assert! (equal (matches (alt (lit #\a) (rep (regex-pattern-empty) *star*))
                         "a")
                :none))

; (?:)* and (?:(?i))* are repetitions of a group.
(assert! (equal (matches (rep (group () () (regex-pattern-empty)) *star*)
                         "ab")
                '((0 0) (1 1) (2 2))))

(assert! (equal (matches (rep (group () () (set-flags (*i*))) *star*) "ab")
                '((0 0) (1 1) (2 2))))

; (?ii), (?i-i), (?i-i:a): a flag twice in a change of flags.
(assert! (equal (matches (cat (set-flags (*i* *i*)) (lit #\a)) "a")
                :none))

(assert! (equal (matches (cat (set-flags (*i*) (*i*)) (lit #\a)) "a")
                :none))

(assert! (equal (matches (group (*i*) (*i*) (lit #\a)) "a")
                :none))

; (?)a: an item that changes no flag.
(assert! (equal (matches (cat (set-flags ()) (lit #\a)) "a")
                :none))

; (?<n>a)(?<n>b): two capture groups with the same name.
(assert! (equal (matches (cat (regex-pattern-named-capture "n" (lit #\a))
                              (regex-pattern-named-capture "n" (lit #\b)))
                         "ab")
                :none))

; (?<n>a)(?<N>b): two names.
(assert! (equal (matches (cat (regex-pattern-named-capture "n" (lit #\a))
                              (regex-pattern-named-capture "N" (lit #\b)))
                         "ab")
                '((0 2))))

; The nesting of a pattern.  Each number is the smallest value
; of the option nest_limit of RegexBuilder with which the crate
; accepts the pattern that the comment has.

(defmacro nesting (depth pattern)
  `(assert! (equal (regex-pattern-nesting ,pattern) ,depth)))

(nesting 0 (lit #\a)) ; a
(nesting 1 (cat (lit #\a) (lit #\b))) ; ab
(nesting 1 (alt (lit #\a) (regex-pattern-empty))) ; a|
(nesting 1 (regex-pattern-capture (lit #\a))) ; (a)
(nesting 1 (group (*i*) () (lit #\a))) ; (?i:a)
(nesting 1 (cat (set-flags (*i*)) (lit #\a))) ; (?i)a
(nesting 1 (rep (lit #\a) *star*)) ; a*
(nesting 2 (rep (group () () (regex-pattern-empty)) *star*)) ; (?:)*
(nesting 3 (rep (regex-pattern-capture (cat (lit #\a) (lit #\b)))
                *star*)) ; (ab)*
(nesting 3 (cat (regex-pattern-capture (alt (lit #\a) (lit #\b)))
                (lit #\c))) ; (a|b)c
(nesting 1 (brackets (set-lit #\a))) ; [a]
(nesting 1 (brackets (set-range #\a #\b))) ; [a-b]
(nesting 2 (brackets (set-union (set-lit #\a) (set-lit #\b)))) ; [ab]
(nesting 2 (brackets (regex-class-set-bracketed nil (set-lit #\a)))) ; [[a]]
(nesting 2 (brackets (regex-class-set-intersection (set-lit #\a)
                                                   (set-lit #\b)))) ; [a&&b]
(nesting 3 (brackets (set-union (set-lit #\a)
                                (regex-class-set-bracketed
                                 nil (set-lit #\b))))) ; [a[b]]
(nesting 3 (brackets (regex-class-set-intersection
                      (set-union (set-lit #\a) (set-lit #\b))
                      (regex-class-set-bracketed
                       nil (set-lit #\b))))) ; [ab&&[b]]
(nesting 3 (brackets (regex-class-set-difference
                      (regex-class-set-intersection (set-lit #\a)
                                                    (set-lit #\b))
                      (set-lit #\c)))) ; [a&&b--c]

; The crate accepts a inside 250 capture groups, and not inside 251;
; and ab inside 249 capture groups, and not inside 250.

(defun inside-capture-groups (n pattern)
  (if (zp n)
      pattern
    (inside-capture-groups (- n 1) (regex-pattern-capture pattern))))

(assert! (equal (matches (inside-capture-groups 250 (lit #\a)) "a")
                '((0 1))))

(assert! (equal (matches (inside-capture-groups 251 (lit #\a)) "a")
                :none))

(assert! (equal (matches (inside-capture-groups 249 (cat (lit #\a) (lit #\b)))
                         "ab")
                '((0 2))))

(assert! (equal (matches (inside-capture-groups 250 (cat (lit #\a) (lit #\b)))
                         "ab")
                :none))

; The flag i, where the Unicode mode is on:
; the simple case foldings of Unicode.

; (?i)k
(assert! (equal (matches (cat (set-flags (*i*)) (lit #\k))
                         '(#x6B #x4B #x212A))
                '((0 1) (1 2) (2 3))))

; (?i)\x{E9}
(assert! (equal (matches (cat (set-flags (*i*))
                              (regex-pattern-literal #xE9 nil))
                         '(#xE9 #xC9))
                '((0 1) (1 2))))

; (?i)\x{DF}
(assert! (equal (matches (cat (set-flags (*i*))
                              (regex-pattern-literal #xDF nil))
                         '(#xDF #x1E9E #x53 #x53))
                '((0 1) (1 2))))

; (?i)a(?-i)a
(assert! (equal (matches (cat (set-flags (*i*))
                              (lit #\a)
                              (set-flags () (*i*))
                              (lit #\a))
                         "AaAA")
                '((0 2))))

; (?i:a)a
(assert! (equal (matches (cat (group (*i*) () (lit #\a)) (lit #\a))
                         "AaAA")
                '((0 2))))

; The flag is applied to the characters and the ranges of a class,
; before any negation and any set operation.

; (?i)[^k]
(assert! (equal (matches (cat (set-flags (*i*))
                              (brackets (set-lit #\k) :negated t))
                         '(#x6B #x4B #x212A #x61))
                '((3 4))))

; (?i)[k&&[^K]]
(assert! (equal (matches (cat (set-flags (*i*))
                              (brackets
                               (regex-class-set-intersection
                                (set-lit #\k)
                                (regex-class-set-bracketed
                                 t (set-lit #\K)))))
                         '(#x6B #x4B #x212A))
                nil))

; (?i)[[:^lower:]]+
(assert! (equal (matches (cat (set-flags (*i*))
                              (rep (brackets
                                    (regex-class-set-ascii
                                     (regex-ascii-class-lower) t))
                                   *plus*))
                         '(#x61 #x5A #x212A #x17F #x31))
                '((4 5))))

; (?i)[a-c--B]+
(assert! (equal (matches (cat (set-flags (*i*))
                              (rep (brackets
                                    (regex-class-set-difference
                                     (set-range #\a #\c)
                                     (set-lit #\B)))
                                   *plus*))
                         "aAbBcC")
                '((0 2) (4 6))))

; The Unicode mode off: the ASCII classes and the ASCII word boundaries.

; (?-u)\w+
(assert! (equal (matches (cat (set-flags () (*u*))
                              (rep (regex-pattern-perl-class *word* nil)
                                   *plus*))
                         '(#x61 #x5F #x31 #xE9 #x301))
                '((0 3))))

; \b
(assert! (equal (matches (regex-pattern-assertion
                          (regex-assertion-word-boundary))
                         '(#xE9 #x20 #x61 #x20 #xE9 #x31))
                '((0 0) (1 1) (2 2) (3 3) (4 4) (6 6))))

; (?-u)\b
(assert! (equal (matches (cat (set-flags () (*u*))
                              (regex-pattern-assertion
                               (regex-assertion-word-boundary)))
                         '(#xE9 #x20 #x61 #x20 #xE9 #x31))
                '((2 2) (3 3) (5 5) (6 6))))

; (?-u)\B
(assert! (equal (matches (cat (set-flags () (*u*))
                              (regex-pattern-assertion
                               (regex-assertion-not-word-boundary)))
                         '(#xE9 #x20 #x61 #x20 #xE9 #x31))
                '((0 0) (1 1) (4 4))))

; (?-u)[\w--\d]+
(assert! (equal (matches (cat (set-flags () (*u*))
                              (rep (brackets
                                    (regex-class-set-difference
                                     (regex-class-set-perl *word* nil)
                                     (regex-class-set-perl *digit* nil)))
                                   *plus*))
                         "a1_")
                '((0 1) (2 3))))

; (?-u:(?u:.))
(assert! (equal (matches (group () (*u*) (group (*u*) () *dot*))
                         '(#xE9))
                '((0 1))))

; A character that is not ASCII, outside a class, stands for itself
; where the Unicode mode is off, unless it is written as \x
; with two hexadecimal digits: then the crate rejects the pattern.

; (?-u)\x{E9}
(assert! (equal (matches (cat (set-flags () (*u*))
                              (regex-pattern-literal #xE9 nil))
                         '(#xE9))
                '((0 1))))

; (?-u)\xE9
(assert! (equal (matches (cat (set-flags () (*u*))
                              (regex-pattern-literal #xE9 t))
                         '(#xE9))
                :none))

; \xE9
(assert! (equal (matches (regex-pattern-literal #xE9 t) '(#xE9))
                '((0 1))))

; The flag i where the Unicode mode is off: the ASCII letters only.

; (?i-u)k
(assert! (equal (matches (cat (set-flags (*i*) (*u*)) (lit #\k))
                         '(#x6B #x4B #x212A))
                '((0 1) (1 2))))

; (?i-u)\x{E9}
(assert! (equal (matches (cat (set-flags (*i*) (*u*))
                              (regex-pattern-literal #xE9 nil))
                         '(#xE9 #xC9))
                '((0 1))))

; (?i-u)[Z-a]+
(assert! (equal (matches (cat (set-flags (*i*) (*u*))
                              (rep (brackets (set-range #\Z #\a)) *plus*))
                         "zA_")
                '((0 3))))

; (?i-u)[[:upper:]--a]+
(assert! (equal (matches (cat (set-flags (*i*) (*u*))
                              (rep (brackets
                                    (regex-class-set-difference
                                     (regex-class-set-ascii
                                      (regex-ascii-class-upper) nil)
                                     (set-lit #\a)))
                                   *plus*))
                         "aAbB")
                '((2 4))))

; The patterns that the crate rejects where the Unicode mode is off,
; which have no translation.

; (?-u).
(assert! (equal (matches (cat (set-flags () (*u*)) *dot*) "a")
                :none))

; (?-u)\D
(assert! (equal (matches (cat (set-flags () (*u*))
                              (regex-pattern-perl-class *digit* t))
                         "a")
                :none))

; (?-u)[^a]
(assert! (equal (matches (cat (set-flags () (*u*))
                              (brackets (set-lit #\a) :negated t))
                         "b")
                :none))

; (?-u)[a&&[^b]]
(assert! (equal (matches (cat (set-flags () (*u*))
                              (brackets
                               (regex-class-set-intersection
                                (set-lit #\a)
                                (regex-class-set-bracketed
                                 t (set-lit #\b)))))
                         "a")
                :none))

; (?-u)[[:^alpha:]&&[:ascii:]]
(assert! (equal (matches (cat (set-flags () (*u*))
                              (brackets
                               (regex-class-set-intersection
                                (regex-class-set-ascii
                                 (regex-ascii-class-alpha) t)
                                (regex-class-set-ascii
                                 (regex-ascii-class-ascii) nil))))
                         "1")
                :none))

; (?-u)[\x{E9}]
(assert! (equal (matches (cat (set-flags () (*u*))
                              (brackets (regex-class-set-literal #xE9)))
                         '(#xE9))
                :none))

; The Unicode classes.  The text of most examples is
; a, U+03B1 GREEK SMALL LETTER ALPHA, A, 1, a space and U+00E9.

(defmacro named (name &key negated)
  `(regex-pattern-unicode-class (regex-unicode-class-property ,name)
                                ,negated))

(defmacro valued (name value &key not-equal negated)
  `(regex-pattern-unicode-class
    (regex-unicode-class-property-value ,name ,value ,not-equal)
    ,negated))

(defconst *text* '(#x61 #x3B1 #x41 #x31 #x20 #xE9))

; \p{Greek}+
(assert! (equal (matches (rep (named "Greek") *plus*) *text*)
                '((1 2))))

; \p{L}+
(assert! (equal (matches (rep (named "L") *plus*) *text*)
                '((0 3) (5 6))))

; \PL+
(assert! (equal (matches (rep (named "L" :negated t) *plus*) *text*)
                '((3 5))))

; \p{sc!=Greek}+
(assert! (equal (matches (rep (valued "sc" "Greek" :not-equal t) *plus*)
                         *text*)
                '((0 1) (2 6))))

; \P{sc!=Greek}+
(assert! (equal (matches (rep (valued "sc" "Greek" :not-equal t :negated t)
                              *plus*)
                         *text*)
                '((1 2))))

; \p{WB=ALetter}+
(assert! (equal (matches (rep (valued "WB" "ALetter") *plus*) *text*)
                '((0 3) (5 6))))

; \p{SB=Sp}+
(assert! (equal (matches (rep (valued "SB" "Sp") *plus*) *text*)
                '((4 5))))

; \p{alpha}+
(assert! (equal (matches (rep (named "alpha") *plus*) *text*)
                '((0 3) (5 6))))

; \p{Bidi_Mirrored}+, a binary property
; that the file UNICODE.md of the crate does not list
(assert! (equal (matches (rep (named "Bidi_Mirrored") *plus*) *text*)
                nil))

; The key of a name.

; \p{g_r-e e k}+
(assert! (equal (matches (rep (named "g_r-e e k") *plus*) *text*)
                '((1 2))))

; \p{isGreek}+
(assert! (equal (matches (rep (named "isGreek") *plus*) *text*)
                '((1 2))))

; \p{ isGreek}
(assert! (equal (matches (named " isGreek") *text*)
                :none))

; \p{isisGreek}
(assert! (equal (matches (named "isisGreek") *text*)
                :none))

; \p{isSc=isGreek}+
(assert! (equal (matches (rep (valued "isSc" "isGreek") *plus*) *text*)
                '((1 2))))

; \p{Gre ek} with a tab in place of the space
(assert! (equal (matches (named (coerce (list #\G #\r #\e #\Tab #\e #\k)
                                        'string))
                         *text*)
                :none))

; \p{Gre ek} with U+00E9 in place of the space:
; the two bytes of its UTF-8 encoding are 195 and 169
(assert! (equal (matches (rep (named (coerce (list #\G #\r #\e
                                                   (code-char 195)
                                                   (code-char 169)
                                                   #\e #\k)
                                             'string))
                              *plus*)
                         *text*)
                '((1 2))))

; \p{isc}, \p{is_c} and \p{i sc} are not the group C
(assert! (equal (matches (named "isc") *text*) :none))
(assert! (equal (matches (named "is_c") *text*) :none))
(assert! (equal (matches (named "i sc") *text*) :none))

; \p{C}+ and \p{iscc}+ are accepted, and match nothing in the text
(assert! (equal (matches (rep (named "C") *plus*) *text*) nil))
(assert! (equal (matches (rep (named "iscc") *plus*) *text*) nil))

; The three names that are a property and a general category.

; \p{cf}+
(assert! (equal (matches (rep (named "cf") *plus*) *text*) nil))

; \p{lc}+
(assert! (equal (matches (rep (named "lc") *plus*) *text*)
                '((0 3) (5 6))))

; \p{scf}, \p{gc} and \p{L&}
(assert! (equal (matches (named "scf") *text*) :none))
(assert! (equal (matches (named "gc") *text*) :none))
(assert! (equal (matches (named "L&") *text*) :none))

; Any, ASCII and Assigned.

; \p{Any}+
(assert! (equal (matches (rep (named "Any") *plus*) *text*)
                '((0 6))))

; \p{ASCII}+
(assert! (equal (matches (rep (named "ASCII") *plus*) *text*)
                '((0 1) (2 5))))

; \p{gc=Any}+
(assert! (equal (matches (rep (valued "gc" "Any") *plus*) *text*)
                '((0 6))))

; \p{Any=Y} and \p{sc=any}
(assert! (equal (matches (valued "Any" "Y") *text*) :none))
(assert! (equal (matches (valued "sc" "any") *text*) :none))

; The age.

; \p{age=3.2}+
(assert! (equal (matches (rep (valued "age" "3.2") *plus*) *text*)
                '((0 6))))

; \p{age=v32}+
(assert! (equal (matches (rep (valued "age" "v32") *plus*) *text*)
                '((0 6))))

; \p{age=3_2}, \p{age=17.0} and \p{age=NA}
(assert! (equal (matches (valued "age" "3_2") *text*) :none))
(assert! (equal (matches (valued "age" "17.0") *text*) :none))
(assert! (equal (matches (valued "age" "NA") *text*) :none))

; The properties and the values that the crate does not have.

; \p{Alphabetic=Yes}
(assert! (equal (matches (valued "Alphabetic" "Yes") *text*) :none))

; \p{blk=Greek}
(assert! (equal (matches (valued "blk" "Greek") *text*) :none))

; \p{Composition_Exclusion}
(assert! (equal (matches (named "Composition_Exclusion") *text*) :none))

; \p{gc=Cs}, \p{Zzzz}, \p{scx=Hrkt}, \p{GCB=XX} and \p{WB=EB}
(assert! (equal (matches (valued "gc" "Cs") *text*) :none))
(assert! (equal (matches (named "Zzzz") *text*) :none))
(assert! (equal (matches (valued "scx" "Hrkt") *text*) :none))
(assert! (equal (matches (valued "GCB" "XX") *text*) :none))
(assert! (equal (matches (valued "WB" "EB") *text*) :none))

; With the flag i, in a bracketed class, and where the Unicode mode is off.

; (?i)\p{Lu}+
(assert! (equal (matches (cat (set-flags (*i*))
                              (rep (named "Lu") *plus*))
                         *text*)
                '((0 3) (5 6))))

; (?i)\P{Lu}+
(assert! (equal (matches (cat (set-flags (*i*))
                              (rep (named "Lu" :negated t) *plus*))
                         *text*)
                '((3 5))))

; (?i)\p{gc!=Lu}+
(assert! (equal (matches (cat (set-flags (*i*))
                              (rep (valued "gc" "Lu" :not-equal t) *plus*))
                         "aA1")
                '((2 3))))

; [\p{L}&&\p{Greek}]+
(assert! (equal (matches (rep (brackets
                               (regex-class-set-intersection
                                (regex-class-set-unicode
                                 (regex-unicode-class-property "L") nil)
                                (regex-class-set-unicode
                                 (regex-unicode-class-property "Greek")
                                 nil)))
                              *plus*)
                         *text*)
                '((1 2))))

; [^\p{L}]+
(assert! (equal (matches (rep (brackets
                               (regex-class-set-unicode
                                (regex-unicode-class-property "L") nil)
                               :negated t)
                              *plus*)
                         *text*)
                '((3 5))))

; (?-u)\p{ASCII}
(assert! (equal (matches (cat (set-flags () (*u*)) (named "ASCII")) *text*)
                :none))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Facts that the translation relies on,
; in each supported version of Unicode.

(defmacro assert-in-all-versions (form)
  `(progn (assert! (let ((ver (unicode::version-v16.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v17.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v18.0.0))) ,form))))

(defconst *unicode-mode* (regex-flags-at-start))

(defconst *ascii-mode* (change-regex-flags *unicode-mode* :unicode nil))

; The Perl classes of the Unicode mode are closed
; under the simple case foldings, so the flag i does not change them.

(defun perl-class-closed-p (kind ver)
  (b* (((mv & class) (regex-perl-class-translation kind nil *unicode-mode*)))
    (equal (unicode::character-class-ranges
            (unicode::character-class-case-closure class)
            ver)
           (unicode::character-class-ranges class ver))))

(assert-in-all-versions
 (and (perl-class-closed-p (regex-perl-class-digit) ver)
      (perl-class-closed-p (regex-perl-class-space) ver)
      (perl-class-closed-p (regex-perl-class-word) ver)))

; For ASCII characters, the letters of the other case
; where the Unicode mode is off are the ASCII characters
; of the closure under the simple case foldings.

(defun ascii-closure-agrees-p (ranges ver)
  (equal (unicode::character-class-ranges
          (unicode::character-class-range-list
           (regex-ascii-case-closure ranges))
          ver)
         (unicode::character-class-ranges
          (unicode::character-class-intersection
           (unicode::character-class-case-closure
            (unicode::character-class-range-list ranges))
           (unicode::character-class-range-list
            (list (unicode::range #x00 #x7F))))
          ver)))

(defun ascii-closure-agrees-on-code-points-p (cp ver)
  (declare (xargs :measure (nfix (- #x80 (nfix cp)))))
  (or (not (natp cp))
      (> cp #x7F)
      (and (ascii-closure-agrees-p (list (unicode::range cp cp)) ver)
           (ascii-closure-agrees-on-code-points-p (+ 1 cp) ver))))

(assert-in-all-versions
 (and (ascii-closure-agrees-on-code-points-p 0 ver)
      (ascii-closure-agrees-p (list (unicode::range #x00 #x7F)) ver)
      (ascii-closure-agrees-p (list (unicode::range #x5A #x61)) ver)
      (ascii-closure-agrees-p (regex-ascii-class-ranges
                               (regex-ascii-class-lower))
                              ver)
      (ascii-closure-agrees-p (regex-ascii-class-ranges
                               (regex-ascii-class-xdigit))
                              ver)
      (ascii-closure-agrees-p (regex-ascii-class-ranges
                               (regex-ascii-class-punct))
                              ver)))

; A key is both an alias of a property and an alias of a value
; of General_Category only if it is cf, lc or sc;
; no key is both an alias of a property and of a value of Script,
; or of a value of General_Category and of a value of Script;
; and the keys of Any, ASCII and Assigned are aliases of none of them.

(defun keys-of-line (line)
  (if (endp line)
      nil
    (cons (unicode::symbolic-value-key (car line))
          (keys-of-line (cdr line)))))

(defun keys-of-lines (lines)
  (if (endp lines)
      nil
    (append (keys-of-line (car lines))
            (keys-of-lines (cdr lines)))))

(defun keys-with-is (keys)
  (cond ((endp keys) nil)
        ((and (>= (length (car keys)) 2)
              (equal (subseq (car keys) 0 2) "is"))
         (cons (car keys) (keys-with-is (cdr keys))))
        (t (keys-with-is (cdr keys)))))

(local (comp t)) ; GCL needs compiled recursion for the lists of aliases.

(assert-in-all-versions
 (b* ((properties (keys-of-lines (unicode::property-alias-lines ver)))
      (categories (keys-of-lines (unicode::property-values "gc" ver)))
      (scripts (keys-of-lines (unicode::property-values "sc" ver))))
   (and (equal (intersection-equal properties categories)
               '("cf" "lc" "sc"))
        (not (intersection-equal properties scripts))
        (not (intersection-equal categories scripts))
        (not (intersection-equal '("any" "ascii" "assigned")
                                 (append properties categories scripts))))))

; The keys that start with is: of the aliases of the properties,
; only those of ISO_Comment; of the aliases of the values
; of the seven properties that the crate has with values, none.

(assert-in-all-versions
 (and (equal (keys-with-is
              (keys-of-lines (unicode::property-alias-lines ver)))
             '("isc" "isocomment"))
      (not (keys-with-is
            (append (keys-of-lines (unicode::property-values "gc" ver))
                    (keys-of-lines (unicode::property-values "sc" ver))
                    (keys-of-lines (unicode::property-values "age" ver))
                    (keys-of-lines (unicode::property-values "GCB" ver))
                    (keys-of-lines (unicode::property-values "WB" ver))
                    (keys-of-lines (unicode::property-values "SB" ver)))))))
