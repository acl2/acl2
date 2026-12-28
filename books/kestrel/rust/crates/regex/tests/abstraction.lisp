; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the patterns of texts
; (the function regex-text-to-pattern of the book abstraction):
; the pattern of each form of the syntax,
; and texts at the edges of the eight side conditions
; that say which trees of the grammar have no pattern.
; The texts of the second kind are also in the file
; harness/syntax-cases.toml, which the differential tests give
; to the crate (see the xdoc topic regex-differential-testing).
; Every example is checked in each supported version of Unicode,
; as the version of the Rust standard library:
; only the last examples depend on it.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../abstraction")

(include-book "std/testing/assert-bang" :dir :system)

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text is written as strings of ASCII characters
; and scalar values, one after the other.

(defun scalars (parts)
  (cond ((endp parts) nil)
        ((stringp (car parts))
         (append (acl2::string=>nats (car parts))
                 (scalars (cdr parts))))
        (t (cons (car parts) (scalars (cdr parts))))))

; The pattern of a text, and the reason for which a text has none,
; where VER is the version of Unicode of the standard library.

(defmacro pattern (&rest parts)
  `(regex-text-to-pattern (scalars (list ,@parts)) ver))

(defun reason-fn (result)
  (and (fty::reserrp result)
       (fty::reserr->info result)))

(defmacro reason (&rest parts)
  `(reason-fn (pattern ,@parts)))

(defmacro assert-in-all-versions (form)
  `(progn (assert! (let ((ver (unicode::version-v16.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v17.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v18.0.0))) ,form))))

; Short names for the patterns of the examples.

(defun lit (string)
  (regex-pattern-literal (char-code (char string 0)) nil))

(defun set-lit (string)
  (regex-class-set-literal (char-code (char string 0))))

(defun lits (string index)
  (if (>= index (length string))
      nil
    (cons (regex-pattern-literal (char-code (char string index)) nil)
          (lits string (+ 1 index)))))

(defun cat (string)
  (regex-pattern-concatenation (lits string 0)))

(defun rep (sub operator lazy)
  (regex-pattern-repetition sub operator lazy))

(defun flags (set clear)
  (regex-flag-change set clear))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Nothing, one item and several; alternatives, also empty ones.

(assert-in-all-versions
 (and (equal (pattern "") (regex-pattern-empty))
      (equal (pattern "a") (lit "a"))
      (equal (pattern "ab") (cat "ab"))
      (equal (pattern "a|bc")
             (regex-pattern-alternation (list (lit "a") (cat "bc"))))
      (equal (pattern "a||b")
             (regex-pattern-alternation
              (list (lit "a") (regex-pattern-empty) (lit "b"))))
      (equal (pattern "|")
             (regex-pattern-alternation
              (list (regex-pattern-empty) (regex-pattern-empty))))))

; The groups.  The two ways of writing a name are one pattern,
; and a name is the string of the bytes of its UTF-8 encoding.

(assert-in-all-versions
 (and (equal (pattern "()") (regex-pattern-capture (regex-pattern-empty)))
      (equal (pattern "(|a)")
             (regex-pattern-capture
              (regex-pattern-alternation
               (list (regex-pattern-empty) (lit "a")))))
      (equal (pattern "(?<n_1.x[0]>a)")
             (regex-pattern-named-capture "n_1.x[0]" (lit "a")))
      (equal (pattern "(?P<n>a)") (pattern "(?<n>a)"))
      (equal (pattern "(?<" #xE9 ">a)")
             (regex-pattern-named-capture (acl2::nats=>string '(195 169))
                                          (lit "a")))
      (equal (pattern "(?:a)")
             (regex-pattern-group (flags nil nil) (lit "a")))
      (equal (pattern "(?is-mx:a)")
             (regex-pattern-group
              (flags (list (regex-flag-case-insensitive)
                            (regex-flag-dot-matches-new-line))
                      (list (regex-flag-multi-line)
                            (regex-flag-ignore-whitespace)))
              (lit "a")))))

; The items that change flags.

(assert-in-all-versions
 (and (equal (pattern "(?RUu)")
             (regex-pattern-set-flags
              (flags (list (regex-flag-crlf)
                            (regex-flag-swap-greed)
                            (regex-flag-unicode))
                      nil)))
      (equal (pattern "(?-i)a")
             (regex-pattern-concatenation
              (list (regex-pattern-set-flags
                     (flags nil (list (regex-flag-case-insensitive))))
                    (lit "a"))))))

; The repetitions.  Each operator repeats what is before it,
; and a question mark after an operator makes it lazy.

(assert-in-all-versions
 (and (equal (pattern "a?")
             (rep (lit "a") (regex-repetition-operator-zero-or-one) nil))
      (equal (pattern "a*?")
             (rep (lit "a") (regex-repetition-operator-zero-or-more) t))
      (equal (pattern "a+")
             (rep (lit "a") (regex-repetition-operator-one-or-more) nil))
      (equal (pattern "a{2}")
             (rep (lit "a") (regex-repetition-operator-exactly 2) nil))
      (equal (pattern "a{2,}?")
             (rep (lit "a") (regex-repetition-operator-at-least 2) t))
      (equal (pattern "a{2,3}")
             (rep (lit "a") (regex-repetition-operator-between 2 3) nil))
      (equal (pattern "a{ 002 }") (pattern "a{2}"))
      (equal (pattern "a??")
             (rep (lit "a") (regex-repetition-operator-zero-or-one) t))
      (equal (pattern "a**")
             (rep (rep (lit "a") (regex-repetition-operator-zero-or-more) nil)
                  (regex-repetition-operator-zero-or-more)
                  nil))
      (equal (pattern "a{2}{3,}?")
             (rep (rep (lit "a") (regex-repetition-operator-exactly 2) nil)
                  (regex-repetition-operator-at-least 3)
                  t))
      (equal (pattern "ab*")
             (regex-pattern-concatenation
              (list (lit "a")
                    (rep (lit "b")
                         (regex-repetition-operator-zero-or-more)
                         nil))))))

; The ways of writing a character.  Only a literal that is written
; as \x with two hexadecimal digits keeps how it is written.

(assert-in-all-versions
 (and (equal (pattern "\\x41") (regex-pattern-literal #x41 t))
      (equal (pattern "\\x{41}") (lit "A"))
      (equal (pattern "\\u0041") (lit "A"))
      (equal (pattern "\\U00000041") (lit "A"))
      (equal (pattern "\\u{1F600}") (regex-pattern-literal #x1F600 nil))
      (equal (pattern #x1F600) (regex-pattern-literal #x1F600 nil))
      (equal (pattern "\\a\\f\\t\\n\\r\\v")
             (regex-pattern-concatenation
              (list (regex-pattern-literal 7 nil)
                    (regex-pattern-literal 12 nil)
                    (regex-pattern-literal 9 nil)
                    (regex-pattern-literal 10 nil)
                    (regex-pattern-literal 13 nil)
                    (regex-pattern-literal 11 nil))))
      (equal (pattern "\\.\\\\\\ ") (cat ".\\ "))))

; The dot, the assertions and the classes outside brackets.
; The two ways of writing the start of a word are one pattern.

(assert-in-all-versions
 (and (equal (pattern ".") (regex-pattern-dot))
      (equal (pattern "^") (regex-pattern-assertion (regex-assertion-start)))
      (equal (pattern "$") (regex-pattern-assertion (regex-assertion-end)))
      (equal (pattern "\\A")
             (regex-pattern-assertion (regex-assertion-start-of-haystack)))
      (equal (pattern "\\z")
             (regex-pattern-assertion (regex-assertion-end-of-haystack)))
      (equal (pattern "\\b")
             (regex-pattern-assertion (regex-assertion-word-boundary)))
      (equal (pattern "\\B")
             (regex-pattern-assertion (regex-assertion-not-word-boundary)))
      (equal (pattern "\\b{start}")
             (regex-pattern-assertion (regex-assertion-word-start)))
      (equal (pattern "\\<") (pattern "\\b{start}"))
      (equal (pattern "\\b{end}")
             (regex-pattern-assertion (regex-assertion-word-end)))
      (equal (pattern "\\>") (pattern "\\b{end}"))
      (equal (pattern "\\b{start-half}")
             (regex-pattern-assertion (regex-assertion-word-start-half)))
      (equal (pattern "\\b{end-half}")
             (regex-pattern-assertion (regex-assertion-word-end-half)))
      (equal (pattern "\\d")
             (regex-pattern-perl-class (regex-perl-class-digit) nil))
      (equal (pattern "\\S")
             (regex-pattern-perl-class (regex-perl-class-space) t))
      (equal (pattern "\\w")
             (regex-pattern-perl-class (regex-perl-class-word) nil))))

; The Unicode classes.  A name between braces is cut at the first !=,
; or else at the first colon, or else at the first equals sign.

(assert-in-all-versions
 (and (equal (pattern "\\pL")
             (regex-pattern-unicode-class
              (regex-unicode-class-property "L") nil))
      (equal (pattern "\\p{L}") (pattern "\\pL"))
      (equal (pattern "\\P{Greek}")
             (regex-pattern-unicode-class
              (regex-unicode-class-property "Greek") t))
      (equal (pattern "\\p{sc=Greek}")
             (regex-pattern-unicode-class
              (regex-unicode-class-property-value "sc" "Greek" nil) nil))
      (equal (pattern "\\p{sc:Greek}") (pattern "\\p{sc=Greek}"))
      (equal (pattern "\\p{sc!=Greek}")
             (regex-pattern-unicode-class
              (regex-unicode-class-property-value "sc" "Greek" t) nil))
      (equal (pattern "\\p{a:b=c}")
             (regex-pattern-unicode-class
              (regex-unicode-class-property-value "a" "b=c" nil) nil))
      (equal (pattern "\\p{a=b!=c:d}")
             (regex-pattern-unicode-class
              (regex-unicode-class-property-value "a=b" "c:d" t) nil))
      (equal (pattern "\\p{}")
             (regex-pattern-unicode-class
              (regex-unicode-class-property "") nil))
      (equal (pattern "\\p{ L u }")
             (regex-pattern-unicode-class
              (regex-unicode-class-property " L u ") nil))))

; The bracketed classes.  One item between two operators or brackets
; is that item, and no item or several are a union.
; The hyphens and the bracket that a class starts with are characters.
; The operators take what is before them as their left side.

(assert-in-all-versions
 (and (equal (pattern "[a]")
             (regex-pattern-bracketed-class nil (set-lit "a")))
      (equal (pattern "[^ab]")
             (regex-pattern-bracketed-class
              t (regex-class-set-union (list (set-lit "a") (set-lit "b")))))
      (equal (pattern "[a-c]")
             (regex-pattern-bracketed-class
              nil (regex-class-set-range 97 99)))
      (equal (pattern "[]a]")
             (regex-pattern-bracketed-class
              nil (regex-class-set-union (list (set-lit "]") (set-lit "a")))))
      (equal (pattern "[--a]")
             (regex-pattern-bracketed-class
              nil
              (regex-class-set-union
               (list (set-lit "-") (set-lit "-") (set-lit "a")))))
      (equal (pattern "[a-]")
             (regex-pattern-bracketed-class
              nil (regex-class-set-union (list (set-lit "a") (set-lit "-")))))
      (equal (pattern "[\\x41\\n\\pL\\D[:alpha:][:^digit:]]")
             (regex-pattern-bracketed-class
              nil
              (regex-class-set-union
               (list (set-lit "A")
                     (regex-class-set-literal 10)
                     (regex-class-set-unicode
                      (regex-unicode-class-property "L") nil)
                     (regex-class-set-perl (regex-perl-class-digit) t)
                     (regex-class-set-ascii (regex-ascii-class-alpha) nil)
                     (regex-class-set-ascii (regex-ascii-class-digit) t)))))
      (equal (pattern "[[a]b[^c]]")
             (regex-pattern-bracketed-class
              nil
              (regex-class-set-union
               (list (regex-class-set-bracketed nil (set-lit "a"))
                     (set-lit "b")
                     (regex-class-set-bracketed t (set-lit "c"))))))
      (equal (pattern "[a&&b--c~~d]")
             (regex-pattern-bracketed-class
              nil
              (regex-class-set-symmetric-difference
               (regex-class-set-difference
                (regex-class-set-intersection (set-lit "a") (set-lit "b"))
                (set-lit "c"))
               (set-lit "d"))))
      (equal (pattern "[ab&&]")
             (regex-pattern-bracketed-class
              nil
              (regex-class-set-intersection
               (regex-class-set-union (list (set-lit "a") (set-lit "b")))
               (regex-class-set-union nil))))))

; Where the flag x is on, the white space and the comments
; are not in the pattern, also inside a name, a class and an operator.

(assert-in-all-versions
 (and (equal (pattern "(?x) a b # c" 10 " d")
             (regex-pattern-concatenation
              (list (regex-pattern-set-flags
                     (flags (list (regex-flag-ignore-whitespace)) nil))
                    (lit "a")
                    (lit "b")
                    (lit "d"))))
      (equal (pattern "(?x:\\p{ L u } [ a - c ] a { 1 , 2 } ?)")
             (regex-pattern-group
              (flags (list (regex-flag-ignore-whitespace)) nil)
              (regex-pattern-concatenation
               (list (regex-pattern-unicode-class
                      (regex-unicode-class-property "Lu") nil)
                     (regex-pattern-bracketed-class
                      nil (regex-class-set-range 97 99))
                     (rep (lit "a")
                          (regex-repetition-operator-between 1 2)
                          t)))))
      (equal (pattern "(?x:\\x 4 1 \\u{ 4 1 })")
             (regex-pattern-group
              (flags (list (regex-flag-ignore-whitespace)) nil)
              (regex-pattern-concatenation
               (list (regex-pattern-literal #x41 t) (lit "A")))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text with no tree.  The grammar has no ASCII character
; in the name of a group but those that the name can have.

(assert-in-all-versions
 (and (equal (reason "(a") :no-tree)
      (equal (reason "(?<1a>b)") :no-tree)
      (equal (reason "(?<a-b>c)") :no-tree)
      (equal (reason "\\b{}") :no-tree)))

; The numbers of a repetition are below 4,294,967,296 and in order.

(assert-in-all-versions
 (and (equal (pattern "a{4294967295}")
             (rep (lit "a")
                  (regex-repetition-operator-exactly 4294967295)
                  nil))
      (equal (pattern "a{00000000000000000002}") (pattern "a{2}"))
      (equal (pattern "a{2,2}")
             (rep (lit "a") (regex-repetition-operator-between 2 2) nil))
      (equal (reason "a{4294967296}") :decimal-invalid)
      (equal (reason "a{0,4294967296}") :decimal-invalid)
      (equal (reason "a{99999999999999999999}") :decimal-invalid)
      (equal (reason "a{4294967296,1}") :decimal-invalid)
      (equal (reason "a{3,2}") :repetition-count-invalid)))

; No flag is twice in a list.

(assert-in-all-versions
 (and (equal (reason "(?ii)a") :flag-duplicate)
      (equal (reason "(?im-i)a") :flag-duplicate)
      (equal (reason "(?i-ss:a)") :flag-duplicate)
      (equal (reason "(?x-x)") :flag-duplicate)))

; No two groups have the same name.

(assert-in-all-versions
 (and (equal (pattern "(?<n>a)(?<N>b)")
             (regex-pattern-concatenation
              (list (regex-pattern-named-capture "n" (lit "a"))
                    (regex-pattern-named-capture "N" (lit "b")))))
      (equal (reason "(?P<n>a)(?<n>b)") :group-name-duplicate)
      (equal (reason "(?<n>(?<n>a))") :group-name-duplicate)
      (equal (reason "(?P<n>a)|(?<n>b)") :group-name-duplicate)))

; The name between the braces of an assertion is one of four.

(assert-in-all-versions
 (and (equal (reason "\\b{foo}") :special-word-boundary-unrecognized)
      (equal (reason "\\b{Start}") :special-word-boundary-unrecognized)
      (equal (reason "\\b{start-}") :special-word-boundary-unrecognized)
      (equal (pattern "(?x)\\b{ s t a r t }") (pattern "(?x)\\b{start}"))))

; The hexadecimal digits of a character are a scalar value.

(assert-in-all-versions
 (and (equal (pattern "\\x{D7FF}") (regex-pattern-literal #xD7FF nil))
      (equal (pattern "\\x{E000}") (regex-pattern-literal #xE000 nil))
      (equal (pattern "\\U0010FFFF") (regex-pattern-literal #x10FFFF nil))
      (equal (pattern "\\x{0000000000000041}") (lit "A"))
      (equal (reason "\\x{D800}") :escape-hex-invalid)
      (equal (reason "\\uDFFF") :escape-hex-invalid)
      (equal (reason "\\U00110000") :escape-hex-invalid)
      (equal (reason "\\x{110000}") :escape-hex-invalid)
      (equal (reason "\\x{100000000}") :escape-hex-invalid)
      (equal (reason "[\\x{D800}]") :escape-hex-invalid)))

; The two ends of a range are single characters, in order.

(assert-in-all-versions
 (and (equal (pattern "[a-a]")
             (regex-pattern-bracketed-class
              nil (regex-class-set-range 97 97)))
      (equal (pattern "[\\x61-\\u{63}]") (pattern "[a-c]"))
      (equal (reason "[z-a]") :class-range-invalid)
      (equal (reason "[a-\\d]") :class-range-literal)
      (equal (reason "[\\d-z]") :class-range-literal)
      (equal (reason "[a-\\pL]") :class-range-literal)))

; The parts of a pattern are nested at most 250 deep.

(defun deep (count open inside close)
  (append (make-list count :initial-element (char-code (char open 0)))
          (acl2::string=>nats inside)
          (make-list count :initial-element (char-code (char close 0)))))

(assert-in-all-versions
 (and (not (reason-fn (regex-text-to-pattern (deep 250 "(" "a" ")") ver)))
      (equal (reason-fn (regex-text-to-pattern (deep 251 "(" "a" ")") ver))
             :nest-limit-exceeded)
      (not (reason-fn (regex-text-to-pattern (deep 250 "[" "a" "]") ver)))
      (equal (reason-fn (regex-text-to-pattern (deep 251 "[" "a" "]") ver))
             :nest-limit-exceeded)
      (equal (reason-fn (regex-text-to-pattern (deep 250 "(" "ab" ")") ver))
             :nest-limit-exceeded)))

; A text that breaks two side conditions.  The parser of the crate
; says that the name is twice, which it meets first;
; the function looks for a name that is twice after the rest.

(assert-in-all-versions
 (equal (reason "(?<n>a)(?<n>\\x{D800})") :escape-hex-invalid))

; A tree that is not of the grammar has an error
; that is not the keyword of a side condition.

(assert-in-all-versions
 (b* ((result (regex-abstract-pattern (abnf::tree-leafterm nil) ver)))
   (and (fty::reserrp result)
        (not (keywordp (fty::reserr->info result))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters of the name of a group.  The first one is a low line
; or has the property Alphabetic: a letter, a letter number,
; or a mark that has the property (U+0345).
; The others can also be full stops, square brackets and numbers
; of the three general categories.

(assert-in-all-versions
 (and (not (reason "(?<" #x2160 ">a)"))
      (not (reason "(?<" #x345 ">a)"))
      (not (reason "(?<_" #xB2 #x661 #x2160 #x345 ".[]>a)"))
      (equal (reason "(?<" #xB2 ">a)") :group-name-invalid)
      (equal (reason "(?<" #x661 ">a)") :group-name-invalid)
      (equal (reason "(?<a" #x300 ">b)") :group-name-invalid)
      (equal (reason "(?<a" #x1F600 ">b)") :group-name-invalid)
      (equal (reason "(?<a" #x378 ">b)") :group-name-invalid)
      (equal (reason "(?<a" #x2003 ">b)") :group-name-invalid)))

; The property is that of the version of Unicode
; of the Rust standard library.  U+10940 is a letter
; that Unicode has from its version 17.0.0.

(assert! (equal (let ((ver (unicode::version-v16.0.0)))
                  (reason "(?<" #x10940 ">a)"))
                :group-name-invalid))

(assert! (not (let ((ver (unicode::version-v17.0.0)))
                (reason "(?<" #x10940 ">a)"))))

(assert! (not (let ((ver (unicode::version-v18.0.0)))
                (reason "(?<" #x10940 ">a)"))))
