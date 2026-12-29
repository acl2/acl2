; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the side conditions of the book side-conditions:
; texts with several trees of the grammar,
; of which the tree that the parser returns is the only one
; that meets the side conditions;
; which condition each of the other trees breaks;
; texts that are not patterns, of which no tree meets them;
; and the functions that ask the grammar which characters
; are white space, operators of classes and ASCII classes.
;
; The trees of a text are made by a tool of the book
; harness/side-conditions-comparison (the function regex-harness-trees),
; which tries every alternative of every rule of the grammar.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "harness/side-conditions-comparison")

(include-book "std/testing/assert-bang" :dir :system)

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The characters of an ASCII string.

(defmacro codes (string)
  `(acl2::string=>nats ,string))

(defconst *lf* (coerce (list #\Newline) 'string))

; The conditions that each tree of a list breaks,
; but for the tree that the parser returns.
; The names are those of the constant *regex-harness-condition-names*,
; in the order of that constant.

(defun ordered-names (names all)
  (cond ((endp all) nil)
        ((member-eq (car all) names)
         (cons (car all) (ordered-names names (cdr all))))
        (t (ordered-names names (cdr all)))))

(defun broken-by-others (trees parsed)
  (cond ((endp trees) nil)
        ((equal (car trees) parsed) (broken-by-others (cdr trees) parsed))
        (t (b* (((mv names &) (regex-harness-broken (car trees) nil nil)))
             (cons (ordered-names names *regex-harness-condition-names*)
                   (broken-by-others (cdr trees) parsed))))))

; What the trees of a text are: how many trees of the grammar it has;
; how many of them meet the side conditions;
; whether those are the tree that the parser returns, if it returns one,
; and none if it returns none;
; and the conditions that each other tree breaks.

(defun trees-of (string)
  (b* ((nats (codes string))
       (trees (regex-harness-trees nats))
       (read (regex-harness-trees-read trees))
       (parsed (regex-parse nats)))
    (list (len trees)
          (len read)
          (if (fty::reserrp parsed)
              (null read)
            (equal read (list parsed)))
          (broken-by-others trees parsed))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC1] and [SC2]: white space.
; Where the flag x is off, a space is a character of the pattern;
; the other tree has it in a tree of the rule ws.

(assert! (equal (trees-of "a b") '(2 1 t ((:ws)))))

; Where the flag is on, it is the other way round.

(assert! (equal (trees-of "(?x)a b") '(2 1 t ((:ws :bare)))))

; Between the braces of a counted operator, the space before the number
; is of the rule ws and the space after it of the rule sp.

(assert! (equal (trees-of "(?x)a{ 1}") '(2 1 t ((:ws)))))

(assert! (equal (trees-of "(?x)a{1 }") '(2 1 t ((:sp)))))

; The flag is on up to the end of the group that sets it.

(assert! (equal (trees-of "(a(?x) b)c d")
                '(4 1 t ((:ws :bare) (:ws :bare) (:ws)))))

(assert! (equal (trees-of "(?x:a b)c d")
                '(4 1 t ((:ws :bare) (:ws :bare) (:ws)))))

(assert! (equal (trees-of "(?x)(?-x: )") '(2 1 t ((:ws)))))

; It is on in the alternatives that follow.

(assert! (equal (trees-of "a(?x) b|c d")
                '(4 1 t ((:ws :bare) (:ws :bare) (:ws :bare)))))

; White space in the name of a Unicode class.

(assert! (equal (trees-of "\\p{ L}") '(2 1 t ((:ws)))))

(assert! (equal (trees-of "(?x)\\p L") '(2 1 t ((:ws :bare)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC3]: a comment takes its line.
; One other tree has the comment end before the letter b;
; another has the # as a character of the pattern.

(assert! (equal (trees-of "(?x)a#b") '(3 1 t ((:ws :bare) (:comment)))))

; With a line feed after the comment, the comment ends there.
; Of the six other trees, four have a comment that ends before that,
; and four have the # or the line feed as a character of the pattern.

(assert! (equal (trees-of (concatenate 'string "(?x)a#b" *lf* "c"))
                '(7 1 t ((:ws :bare) (:ws :bare) (:ws :bare :comment)
                         (:comment) (:ws :bare :comment) (:comment)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC4]: a question mark makes lazy.

(assert! (equal (trees-of "a*?") '(2 1 t ((:lazy)))))

(assert! (equal (trees-of "a??") '(2 1 t ((:lazy)))))

(assert! (equal (trees-of "a???") '(3 1 t ((:lazy) (:lazy)))))

(assert! (equal (trees-of "a{1}?") '(2 1 t ((:lazy)))))

; Where the flag x is on, a question mark after white space
; is the one of a counted operator, and not the one of another operator.

(assert! (equal (trees-of "(?x)a{1} ?") '(3 1 t ((:ws :bare) (:lazy)))))

(assert! (equal (trees-of "(?x)a* ?") '(2 1 t ((:ws :bare)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC11]: the start of a class.

(assert! (equal (trees-of "[^a]") '(2 1 t ((:class-start)))))

(assert! (equal (trees-of "[]a]") '(2 1 t ((:class-start)))))

(assert! (equal (trees-of "[-a]") '(2 1 t ((:class-start)))))

; A class with nothing in it is not a pattern, negated or not.

(assert! (equal (trees-of "[]") '(1 0 t ((:class-start)))))

(assert! (equal (trees-of "[^]") '(2 0 t ((:class-start) (:class-start)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC12]: the operators of classes.

(assert! (equal (trees-of "[a&&b]") '(2 1 t ((:class-operator)))))

; One ampersand is a character of the class.

(assert! (equal (trees-of "[a&]") '(1 1 t nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC13]: the ASCII classes.

(assert! (equal (trees-of "[[:alpha:]]") '(2 1 t ((:ascii-class)))))

; Outside a class, the same text is a class of seven characters.

(assert! (equal (trees-of "[:alpha:]") '(1 1 t nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; [SC14]: the ranges of classes.

(assert! (equal (trees-of "[a-c]") '(2 1 t ((:item)))))

; A hyphen before the closing bracket is a character of the class.

(assert! (equal (trees-of "[a-]") '(1 1 t nil)))

; Two hyphens are an operator.  Of the three other trees,
; one has a range that ends at the second hyphen,
; and two have the hyphens as characters of the class.

(assert! (equal (trees-of "[a--b]")
                '(4 1 t ((:range) (:class-operator)
                         (:class-operator :item)))))

; Where the flag x is on, a comment after the hyphen
; takes the closing bracket, and the text is not a pattern.

(assert! (equal (trees-of "(?x)[a-#]")
                '(3 0 t ((:ws :bare :range) (:ws :bare) (:comment)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The character that comes next after the hyphen of a class,
; as the function peek_space of the parser of the crate gives it.

(assert! (equal (regex-next-after-hyphen (codes "b]") nil) (char-code #\b)))

(assert! (equal (regex-next-after-hyphen (codes " b]") nil) 32))

(assert! (equal (regex-next-after-hyphen (codes " b]") t) (char-code #\b)))

; One # is passed over, and not the comment that it starts.

(assert! (equal (regex-next-after-hyphen (codes " # b]") t) (char-code #\b)))

(assert! (equal (regex-next-after-hyphen (codes "##b]") t) (char-code #\#)))

; If nothing but white space and one # is there,
; the character is the first one of the text.

(assert! (equal (regex-next-after-hyphen (codes " #") t) 32))

(assert! (equal (regex-next-after-hyphen nil t) nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The state of the flag x after a list of flags.

(assert! (equal (regex-x-after-flags (codes "x") nil) t))

(assert! (equal (regex-x-after-flags (codes "i-x") t) nil))

(assert! (equal (regex-x-after-flags (codes "i-s") t) t))

(assert! (equal (regex-x-after-flags (codes "i-s") nil) nil))

(assert! (equal (regex-x-after-flags (codes "x-x") nil) t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What is asked of the grammar.
; The characters that are white space: U+0085 and U+3000 are,
; and U+180E and U+200B are not.

(assert! (regex-white-space-p 32))

(assert! (regex-white-space-p 9))

(assert! (regex-white-space-p #x85))

(assert! (regex-white-space-p #x3000))

(assert! (not (regex-white-space-p (char-code #\a))))

(assert! (not (regex-white-space-p #x180E)))

(assert! (not (regex-white-space-p #x200B)))

; The operators of classes.

(assert! (regex-class-operator-start-p (codes "&&a")))

(assert! (regex-class-operator-start-p (codes "--")))

(assert! (regex-class-operator-start-p (codes "~~]")))

(assert! (not (regex-class-operator-start-p (codes "&a&"))))

(assert! (not (regex-class-operator-start-p (codes "-"))))

(assert! (not (regex-class-operator-start-p (codes "||"))))

; The ASCII classes.  The names are in lower case.

(assert! (regex-ascii-class-text-p (codes "[:alpha:]")))

(assert! (regex-ascii-class-text-p (codes "[:^alpha:]")))

(assert! (regex-ascii-class-text-p (codes "[:word:]")))

(assert! (not (regex-ascii-class-text-p (codes "[:ALPHA:]"))))

(assert! (not (regex-ascii-class-text-p (codes "[:alph:]"))))

(assert! (not (regex-ascii-class-text-p (codes "[:^^alpha:]"))))

(assert! (not (regex-ascii-class-text-p (codes "[:alpha:]a"))))

(assert! (not (regex-ascii-class-text-p (codes "[::]"))))

(assert! (not (regex-ascii-class-text-p (codes "[:]"))))
