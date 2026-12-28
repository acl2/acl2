; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the parser of the patterns of the crate regex.
; A text is said to be parsed if the function regex-parse returns a tree
; for it, the tree is one of the rule pattern of the grammar,
; and the terminals of the tree are the text.
; The examples are for what the book of the examples of the grammar
; does not reach: the places where the flag x starts and stops
; being on, and which tree a text has where it has several.
; The texts in which the flag changes are in the file
; harness/syntax-cases.toml, which the differential tests give
; to the crate (see the xdoc topic regex-differential-testing).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../parser")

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

(defun parsed-fn (nats)
  (b* ((tree (regex-parse nats)))
    (and (not (fty::reserrp tree))
         (regex-cst-matchp tree "pattern")
         (equal (abnf::tree->string tree) nats))))

(defmacro parsed (&rest parts)
  `(parsed-fn (scalars (list ,@parts))))

(defmacro rejected (&rest parts)
  `(fty::reserrp (regex-parse (scalars (list ,@parts)))))

(defconst *lf* 10)

; How many trees of the rule NAME a tree has in it.

(mutual-recursion

 (defun rule-count (name tree)
   (abnf::tree-case
    tree
    :leafterm 0
    :leafrule 0
    :nonleaf (+ (if (equal tree.rulename? (abnf::rulename name)) 1 0)
                (rule-count-list-list name tree.branches))))

 (defun rule-count-list (name trees)
   (if (endp trees)
       0
     (+ (rule-count name (car trees))
        (rule-count-list name (cdr trees)))))

 (defun rule-count-list-list (name treess)
   (if (endp treess)
       0
     (+ (rule-count-list name (car treess))
        (rule-count-list-list name (cdr treess))))))

(defmacro rules (name &rest parts)
  `(rule-count ,name (regex-parse (scalars (list ,@parts)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Texts of every part of the syntax.

(assert! (parsed ""))
(assert! (parsed "a|b||(c|(?:d)|(?P<n>e)|(?<m>f)|(?i-s:g))"))
(assert! (parsed "a?b*c+d{2}e{2,}f{2,3}g??h*?i+?j{2}?k{ 2 , 3 }?"))
(assert! (parsed "\\A^\\b\\b{start}\\<\\b{start-half}a\\b{end-half}\\>\\B$\\z"))
(assert! (parsed "\\d\\D\\s\\S\\w\\W\\pL\\PL\\p{Greek}\\P{sc=Greek}\\p{}"))
(assert! (parsed "\\\\\\.\\ \\#\\a\\f\\t\\n\\r\\v\\u0062\\U00000063\\u{65}"))
(assert! (parsed "[a][^a][a-c0-9][b[^y]][a\\]][a-][]a][^]-a][--a]"))
(assert! (parsed "[a-z&&[^aeiou]][a-f--c-d][a-c~~b-d][&&][[:alpha:]-z]"))
(assert! (parsed "(?i)a(?s-i)b(?-m)c" #xE9 #x1F600 "]}"))

(assert! (rejected "*a"))
(assert! (rejected "a{"))
(assert! (rejected "a)"))
(assert! (rejected "(a"))
(assert! (rejected "[a"))
(assert! (rejected "[]"))
(assert! (rejected "(?)"))
(assert! (rejected "(?i-)a"))
(assert! (rejected "(?<=a)"))
(assert! (rejected "\\q"))
(assert! (rejected "\\u{}"))
(assert! (rejected "[\\b]"))
(assert! (rejected "a" #xD800))

; The function regex-parse-pattern stops where a pattern ends.

(assert! (b* (((mv tree rest) (regex-parse-pattern (scalars (list "a|b)c")))))
           (and (not (fty::reserrp tree))
                (equal rest (scalars (list ")c"))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where the flag x is on.  The operator {1 2} is one only with the flag on,
; where the space between its digits is passed over.

(assert! (rejected "a{1 2}"))
(assert! (parsed "(?x)a{1 2}"))
(assert! (parsed "(?ix)a{1 2}"))
(assert! (parsed "(?x-i)a{1 2}"))
(assert! (rejected "(?i-x)a{1 2}"))

; An item that sets the flag sets it to the end of its group,
; also in the alternatives that follow.

(assert! (parsed "b(?x)c|a{1 2}"))
(assert! (parsed "((?x)b|a{1 2})"))
(assert! (rejected "((?x)b)a{1 2}"))
(assert! (parsed "(?x)(b)a{1 2}"))
(assert! (parsed "(?x)(b(a{1 2}))"))

; An item that clears it.

(assert! (rejected "(?x)(?-x)a{1 2}"))
(assert! (parsed "(?-x)(?x)a{1 2}"))
(assert! (parsed "(?x)((?-x)b)a{1 2}"))
(assert! (rejected "(?x)((?-x)b|a{1 2})"))

; A group with flags sets it inside the group.

(assert! (parsed "(?x:a{1 2})"))
(assert! (rejected "(?x:b)a{1 2}"))
(assert! (rejected "(?x)(?-x:a{1 2})"))
(assert! (parsed "(?x)(?-x:b)a{1 2}"))
(assert! (parsed "(?x)(?i:a{1 2})"))

; The flag is on right after the item that sets it, and not before:
; with the flag off, a space after a parenthesis starts a group
; of the first kind, in which the question mark is an operator.

(assert! (parsed "b (?x) a{1 2}"))
(assert! (rejected "a{1 2}(?x)"))
(assert! (equal (rules "set-flags" "( ?x)a") 0))
(assert! (equal (rules "set-flags" "(?x)( ?i)a") 2))

; With the flag on, white space and comments are not characters
; of the pattern: the first text has one literal, the second has three.

(assert! (equal (rules "literal" "(?x) a # b" *lf* " ") 1))
(assert! (equal (rules "literal" "(?x:)a # b") 5))
(assert! (equal (rules "comment" "(?x) a # b" *lf* " # c") 2))
(assert! (equal (rules "literal" "(?x)\\ \\#") 0))
(assert! (equal (rules "escape" "(?x)\\ \\#") 2))

; A comment goes to the end of its line [SC3].

(assert! (rejected "(?x)(a # b)"))
(assert! (parsed "(?x)(a # b)" *lf* ")"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Which tree a text has.

; A question mark after an operator makes it lazy [SC4],
; but not after white space, unless the operator has braces.

(assert! (equal (rules "repetition-operator" "a??") 1))
(assert! (equal (rules "repetition-operator" "a???") 2))
(assert! (equal (rules "repetition-operator" "a{2}?") 1))
(assert! (equal (rules "repetition-operator" "(?x)a* ?") 2))
(assert! (equal (rules "repetition-operator" "(?x)a{2} ?") 1))

; The start of a class [SC11].

(assert! (equal (rules "class-literal" "[^^]") 1))
(assert! (equal (rules "class-range" "[--z]") 0))
(assert! (equal (rules "class-literal" "[]]") 0))
(assert! (equal (rules "literal" "[-]]") 1))

; The operators of a class [SC12].

(assert! (equal (rules "class-operator" "[a&&b]") 1))
(assert! (equal (rules "class-operator" "[a&b]") 0))
(assert! (equal (rules "class-operator" "[a&&&b]") 1))
(assert! (equal (rules "class-operator" "[a---]") 1))
(assert! (equal (rules "class-operator" "(?x)[a& &b]") 0))
(assert! (rejected "[^-[]--[]]--]*"))

; The ASCII classes [SC13].

(assert! (equal (rules "ascii-class" "[[:alpha:]]") 1))
(assert! (equal (rules "class" "[[:alpha:]]") 1))
(assert! (equal (rules "ascii-class" "[[:foo:]]") 0))
(assert! (equal (rules "class" "[[:foo:]]") 2))
(assert! (equal (rules "ascii-class" "(?x)[[ :alpha:]]") 0))
(assert! (equal (rules "ascii-class" "[:alpha:]") 0))

; The ranges [SC14].

(assert! (equal (rules "class-range" "[a-c]") 1))
(assert! (equal (rules "class-range" "[a-]") 0))
(assert! (equal (rules "class-range" "[a-b-c]") 1))
(assert! (equal (rules "class-range" "[a-c-e-g]") 2))
(assert! (equal (rules "class-range" "[!-[]") 1))
(assert! (equal (rules "class" "[!-[a]") 1))
(assert! (equal (rules "class-range" "[[:alpha:]-z]") 0))
(assert! (equal (rules "class-range" "(?x)[a - c]") 1))
(assert! (equal (rules "class-range" "(?x)[a #b" *lf* " - c]") 1))
(assert! (equal (rules "class-range" "(?x)[a - - c]") 1))

; With the flag off, the range is from a space to a space.

(assert! (equal (rules "class-range" "[a - c]") 1))
(assert! (equal (rules "class-literal" "[a - c]") 3))

; A comment after the hyphen: the first character of its text
; that is not white space says whether there is a range
; (see the xdoc topic regex-grammar).

(assert! (equal (rules "class-range" "(?x)[a-#c" *lf* "z]") 1))
(assert! (equal (rules "class-range" "(?x)[a-# c" *lf* "z]") 1))
(assert! (equal (rules "class-range" "(?x)[a-#]" *lf* "z]") 0))
(assert! (equal (rules "class-range" "(?x)[a-#-" *lf* "z]") 0))
(assert! (equal (rules "class-range" "(?x)[a-#" *lf* "z]") 1))
(assert! (equal (rules "class-range" "(?x)[a-#" *lf* "]") 0))
(assert! (equal (rules "class-range" "(?x)[!-#c" *lf* "]]") 1))
(assert! (rejected "(?x)[!-#c" *lf* "]"))
