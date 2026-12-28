; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the grammar of the patterns of the crate regex:
; texts that have a tree under the grammar, and texts that have none,
; by the tool of the book harness/grammar-recognizer.
; The tool applies the side conditions [SC1], [SC2] and [SC3]
; of the grammar, on the flag x, in the mode that the text has
; (:off for a text without the letter x, :on for one that starts
; with (?x) and has no other letter x), and the side conditions [SC11],
; [SC12] and [SC14], on how a class is read.
; Some texts have a tree and break another side condition:
; the comments say which, and with which kind of error
; the parser of regex-syntax 0.8.12 rejects them.
; Those texts, and many of the others, are in the file
; harness/syntax-cases.toml, which the differential tests give
; to the crate, to compare what its parser says with this tool
; (see the xdoc topic regex-differential-testing).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "harness/grammar-recognizer")

(include-book "kestrel/unicode/white-space" :dir :system)
(include-book "std/testing/assert-bang" :dir :system)

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text is written as strings of ASCII characters
; and scalar values, one after the other.

(defun scalars (parts)
  (cond ((endp parts) nil)
        ((stringp (car parts))
         (append (regex-harness-grammar-codes (car parts))
                 (scalars (cdr parts))))
        (t (cons (car parts) (scalars (cdr parts))))))

(defun has-tree-fn (nats)
  (regex-harness-grammar-accepts nats (regex-harness-grammar-mode nats)))

(defmacro has-tree (&rest parts)
  `(has-tree-fn (scalars (list ,@parts))))

(defmacro mode (&rest parts)
  `(regex-harness-grammar-mode (scalars (list ,@parts))))

(defconst *lf* 10)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The grammar: every rule has trees, and the rule white-space
; has the characters of the White_Space property
; in each supported version of Unicode.

(assert! (equal (len *regex-harness-grammar-heights*)
                (len *regex-grammar*)))

(defun scalars-from-to (min max)
  (if (or (not (natp min)) (not (natp max)) (< max min))
      nil
    (cons min (scalars-from-to (+ 1 min) max))))

; The scalar values of a rule whose alternatives are
; a scalar value or a range of scalar values each.

(defun scalars-of-alternation (alternation)
  (b* (((when (endp alternation)) nil)
       (num-val (abnf::element-num-val->get
                 (abnf::repetition->element (car (car alternation)))))
       (rest (scalars-of-alternation (cdr alternation))))
    (abnf::num-val-case
     num-val
     :direct (append num-val.get rest)
     :range (append (scalars-from-to num-val.min num-val.max) rest))))

(defun scalars-of-ranges (ranges)
  (if (endp ranges)
      nil
    (append (scalars-from-to (unicode::range->min (car ranges))
                             (unicode::range->max (car ranges)))
            (scalars-of-ranges (cdr ranges)))))

(defmacro assert-in-all-versions (form)
  `(progn (assert! (let ((ver (unicode::version-v16.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v17.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v18.0.0))) ,form))))

(assert-in-all-versions
 (equal (scalars-of-alternation
         (cddr (hons-get "white-space" (cdr *regex-harness-grammar-table*))))
        (scalars-of-ranges (unicode::white-space-ranges ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The modes.

(assert! (equal (mode "a|b") :off))
(assert! (equal (mode "(?x)a|b") :on))
(assert! (equal (mode "(?x)a(?-x)b") :any))
(assert! (equal (mode "a(?x)b") :any))
(assert! (equal (mode "\\x41") :any))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns, alternations, concatenations and repetitions.

(assert! (has-tree ""))
(assert! (has-tree "a|b|cd"))
(assert! (has-tree "a||b|"))
(assert! (has-tree "a?b*c+d{2}e{2,}f{2,3}"))
(assert! (has-tree "a??b*?c+?d{2}?e{2,}?f{2,3}?"))

; An operator after another one, and an assertion that is repeated.

(assert! (has-tree "a**"))
(assert! (has-tree "a{2}{3}"))
(assert! (has-tree "^*a"))

; Nothing to repeat.

(assert! (not (has-tree "*a")))
(assert! (not (has-tree "(*)")))
(assert! (not (has-tree "|*")))
(assert! (not (has-tree "(?i)*")))

; The characters that stand for themselves.

(assert! (has-tree "]}"))
(assert! (has-tree "a b#c"))
(assert! (has-tree 9 #xE9 #x1F600))
(assert! (not (has-tree "a{")))
(assert! (not (has-tree "a|{")))
(assert! (not (has-tree "a)")))

; The numbers of a repetition: white space around them
; with the flag x off, but not between two digits,
; and not after the comma when no number follows.

(assert! (has-tree "a{ 2 , 3 }"))
(assert! (has-tree "a{2 ,}"))
(assert! (has-tree "a{" #x3000 "2" #xA0 "}"))
(assert! (not (has-tree "a{1 2}")))
(assert! (not (has-tree "a{2, }")))
(assert! (not (has-tree "a{,3}")))
(assert! (not (has-tree "a{}")))

; A tree that breaks [SC5]: the errors of the crate are
; RepetitionCountInvalid and DecimalInvalid.

(assert! (has-tree "a{3,2}"))
(assert! (has-tree "a{4294967296}"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Groups and flags.

(assert! (has-tree "(a)(?:b)(?P<n>c)(?<m>d)(?i:e)(?i-s:f)(?-s:g)"))
(assert! (has-tree "a(?i)b(?s-i)c(?-m)d"))
(assert! (has-tree "()(|)(?:)"))
(assert! (has-tree "(?P<n_1.x[0]>a)(?<_>b)"))
(assert! (has-tree "(?<" #xE9 ">a)"))
(assert! (not (has-tree "(a")))
(assert! (not (has-tree "(?)")))
(assert! (not (has-tree "(?-)")))
(assert! (not (has-tree "(?i-)a")))
(assert! (not (has-tree "(?i-:a)")))
(assert! (not (has-tree "(?i--s)a")))
(assert! (not (has-tree "(?z)a")))
(assert! (not (has-tree "(?<>a)")))
(assert! (not (has-tree "(?P<1a>b)")))
(assert! (not (has-tree "(?=a)")))
(assert! (not (has-tree "(?<=a)")))

; Trees that break [SC6], [SC7] and [SC8]: the errors of the crate are
; FlagDuplicate, GroupNameInvalid and GroupNameDuplicate.

(assert! (has-tree "(?ii)a"))
(assert! (has-tree "(?<a" #x300 ">b)"))
(assert! (has-tree "(?P<n>a)(?<n>b)"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Assertions, classes with a letter, and escapes.

(assert! (has-tree "\\A^\\b\\b{start}\\<\\b{start-half}a"))
(assert! (has-tree "a\\b{end-half}\\>\\b{end}\\B$\\z"))
(assert! (has-tree "\\d\\D\\s\\S\\w\\W"))
(assert! (has-tree "\\pL\\PL\\p{Greek}\\P{sc=Greek}\\p{gc!=Lu}"))
(assert! (has-tree "\\\\\\.\\+\\*\\?\\(\\)\\|\\[\\]\\{\\}\\^\\$\\#\\&\\-\\~"))
(assert! (has-tree "\\%\\@\\!\\,\\/\\:\\;\\=\\\"\\_\\ \\`"))
(assert! (has-tree "\\a\\f\\t\\n\\r\\v"))
(assert! (has-tree "\\u0062\\U00000063\\u{65}\\U{66}\\u{1F600}\\u{0000E9}"))
(assert! (has-tree "\\" 9))
(assert! (not (has-tree "\\")))
(assert! (not (has-tree "\\q")))
(assert! (not (has-tree "\\8")))
(assert! (not (has-tree "\\141")))
(assert! (not (has-tree "\\" #xE9)))
(assert! (not (has-tree "\\u004")))
(assert! (not (has-tree "\\u{}")))
(assert! (not (has-tree "\\u{ 4 1 }")))

; The brace after \b starts a name if a letter or a hyphen comes next,
; and otherwise a repetition.  The second text breaks [SC9]:
; the error of the crate is SpecialWordBoundaryUnrecognized.

(assert! (has-tree "\\b{2}a"))
(assert! (has-tree "\\b{foo}"))
(assert! (not (has-tree "\\b{")))
(assert! (not (has-tree "\\b{start")))
(assert! (not (has-tree "\\B{start}")))

; The name of a Unicode class: any character but a backslash
; and an opening brace, or anything between braces.

(assert! (has-tree "\\p%"))
(assert! (has-tree "\\p{}"))
(assert! (has-tree "\\p{a{b c" *lf* "}"))
(assert! (not (has-tree "\\p")))
(assert! (not (has-tree "\\p\\")))
(assert! (not (has-tree "\\p{")))

; A tree that breaks [SC10]: the error of the crate is EscapeHexInvalid.

(assert! (has-tree "\\u{D800}"))
(assert! (has-tree "\\U00110000"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Bracketed classes.

(assert! (has-tree "[a][^a][a-c0-9][x[^y]][a\\]][a-]"))
(assert! (has-tree "[a-z&&[^aeiou]][a-f--c-d][a-c~~b-d][\\w&&\\d--5~~a]"))
(assert! (has-tree "[\\d\\pL[:alpha:]\\u0041-\\u{5A}\\n\\.][[:^digit:]]"))
(assert! (has-tree "[*+?{}()|^$.]"))
(assert! (not (has-tree "[a")))
(assert! (not (has-tree "[\\b]")))
(assert! (not (has-tree "[\\A]")))

; The start of a class [SC11].

(assert! (has-tree "[]a][^]a][-a][^-a][--a]"))
(assert! (has-tree "[]-a]"))
(assert! (has-tree "[-]]"))
(assert! (has-tree "[a^]"))
(assert! (not (has-tree "[]")))
(assert! (not (has-tree "[^]")))
(assert! (not (has-tree "[--[]")))

; The operators [SC12], whose sides can be empty.

(assert! (has-tree "[a&&]"))
(assert! (has-tree "[&&]"))
(assert! (has-tree "[&&a]"))
(assert! (has-tree "[a&]"))
(assert! (has-tree "[a---]"))
(assert! (not (has-tree "[^-[]--[]]--]*")))

; What looks like an ASCII class and is not one is a class inside
; the class, and an ASCII class is not the start of a range.

(assert! (has-tree "[[:foo:]]"))
(assert! (has-tree "[[:alpha:]-z]"))
(assert! (not (has-tree "[[:alpha:]")))

; The ranges [SC14]: the end can be an opening bracket,
; which then does not open a class.

(assert! (has-tree "[a-b-c]"))
(assert! (has-tree "[!-[]"))
(assert! (has-tree "[!-[a]"))

; Trees that break [SC15]: the errors of the crate are
; ClassRangeInvalid for the first two and ClassRangeLiteral for the others.

(assert! (has-tree "[z-a]"))
(assert! (has-tree "[a-[b]]"))
(assert! (has-tree "[\\d-z]"))
(assert! (has-tree "[a-\\d]"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The flag x.

(assert! (has-tree "(?x) a b+ [ c d \\  ] \\  \\# \\p{ Greek } (?P<n> f ) "))
(assert! (has-tree "(?x)a # b" *lf* " c"))
(assert! (has-tree "(?x)a#b"))
(assert! (has-tree "(?x)a{1 2}"))
(assert! (has-tree "(?x)a{2, }"))
(assert! (has-tree "(?x)a{ 2 # c" *lf* " }"))
(assert! (has-tree "(?x)a* ?"))
(assert! (has-tree "(?x)a{1,2} ?"))
(assert! (has-tree "(?x)( ?:a)"))
(assert! (has-tree "(?x)\\ a"))
(assert! (has-tree "(?x)\\u 0 0 4 1\\U{ 4 2 }"))
(assert! (has-tree "(?x)\\p { L }"))
(assert! (has-tree "(?x)\\b{ st art }a"))
(assert! (has-tree "(?x)[ ^ ] a - c ]"))
(assert! (has-tree "(?x)[a& &b]"))
(assert! (has-tree "(?x)[[ :alpha:]]"))
(assert! (has-tree "(?x)[a - - b]"))
(assert! (has-tree "(?x)[a #c" *lf* " - z]"))

; Where white space is not skipped.

(assert! (not (has-tree "(?x)(? :a)")))
(assert! (not (has-tree "(?x)(?P <n>a)")))
(assert! (not (has-tree "(?x)(?P< n>a)")))
(assert! (not (has-tree "(?x)\\b {start}a")))
(assert! (not (has-tree "(?x)[a")))

; A comment goes to the end of its line [SC3]:
; the closing parenthesis is in the comment.

(assert! (not (has-tree "(?x)(a # b)")))
(assert! (has-tree "(?x)(a # b" *lf* ")"))

; A comment after the hyphen of a range.  These have a tree;
; the crate accepts the first three and rejects the last two,
; as ClassRangeInvalid and ClassUnclosed
; (see the xdoc topic regex-grammar).

(assert! (has-tree "(?x)[a-#c" *lf* "z]"))
(assert! (has-tree "(?x)[a-#]" *lf* "z]"))
(assert! (has-tree "(?x)[a-#" *lf* "]"))
(assert! (has-tree "(?x)[a-#c" *lf* "]"))
(assert! (has-tree "(?x)[!-#c" *lf* "]"))
(assert! (regex-harness-grammar-hyphen-comment-p
          (scalars (list "(?x)[a- #c" *lf* "]"))
          nil))
(assert! (not (regex-harness-grammar-hyphen-comment-p
               (scalars (list "(?x)[a #c" *lf* " - z]"))
               nil)))
