; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "abstract-syntax")
(include-book "parser")

(include-book "kestrel/unicode/alphabetic" :dir :system)
(include-book "kestrel/unicode/general-category" :dir :system)
(include-book "projects/abnf/tree-operations/tree-utilities" :dir :system)
(include-book "std/lists/prefixp" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-abstraction
  :parents (regex-crate)
  :short "The pattern of a tree of the grammar of the patterns
          of the crate @('regex'), and the pattern of a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The function @(tsee regex-abstract-pattern) takes a tree
     of the rule @('pattern') of the grammar (see @(see regex-grammar))
     and returns the pattern of the abstract syntax
     that the tree stands for (see @(see regex-abstract-syntax)),
     or an error if the tree has no pattern.
     The function @(tsee regex-text-to-pattern) takes a text,
     as the list of its Unicode scalar values,
     and returns the pattern of the tree
     that the parser makes of the text (see @(see regex-parser)).
     So it goes from a text that is given to @('Regex::new')
     to the pattern on which the translation is defined
     (see @(see regex-translation);
     @(see regex-construction) puts the two together).")
   (xdoc::h3 "Where the definitions come from")
   (xdoc::p
    "The pattern of each form is the constructor of the abstract syntax
     that is written from the same form of the documentation of the crate.
     What the documentation does not say is taken from the parser
     of the crate, the file @('src/ast/parse.rs') of @('regex-syntax') 0.8.12:
     how the items of a concatenation, the alternatives
     and the items of a class are put together,
     and the side conditions.
     The result has been compared with the crate itself:
     for each text of the comparison that the parser of the crate accepts,
     the pattern of the text is the pattern of the syntax tree
     that the parser of the crate makes of it
     (see @(tsee regex-ast-ast-to-pattern)),
     and the parser of the crate rejects the other texts
     (see @(see regex-differential-testing)).")
   (xdoc::h3 "How a tree is read")
   (xdoc::p
    "The rules that nest have a function each, with the name of the rule:
     the alternations, the concatenations, the items, the repetitions,
     the atoms and the groups (see @(see regex-abstract-patterns)),
     and the bracketed classes with their sets, their unions
     and their units (see @(see regex-abstract-classes)).
     These functions take a tree apart with the functions
     of the ABNF library that check the rule of a tree
     and the number of its parts,
     such as @('abnf::check-tree-nonleaf-2').")
   (xdoc::p
    "The rules below those do not nest:
     an escape, a class outside brackets, an assertion,
     an operator of repetition, a list of flags, a name.
     Their functions read the text of the tree
     (see @(tsee regex-tree-text)): its terminals,
     without those of the trees of the rules @('ws') and @('sp'),
     which are the white space and the comments
     that the grammar lets be between the parts of a pattern.
     So the pattern of a tree does not depend
     on that white space and on those comments,
     which the abstract syntax does not keep.")
   (xdoc::h3 "What the parser of the crate decides")
   (xdoc::ul
    (xdoc::li
     "A concatenation of no item is the empty pattern,
      and a concatenation of one item is that item.
      An alternation has two alternatives or more:
      what has no vertical bar is its concatenation.")
    (xdoc::li
     "Each operator of repetition repeats what is before it,
      with the operators before it:
      @('a**') is a repetition of a repetition.")
    (xdoc::li
     "In a bracketed class, the items between two operators,
      between a bracket and an operator, or between the two brackets
      are that item if there is one,
      and otherwise a union, of no item or of several.
      The hyphens or the bracket that a class starts with
      are items of the first of these.
      An operator takes all that is before it as its left side:
      @('[a&&b--c]') is the difference of an intersection and @('c').")
    (xdoc::li
     "The name of a Unicode class between braces is cut
      at the first @('!='), or else at the first colon,
      or else at the first equals sign
      (see @(tsee regex-unicode-class-of-name)).")
    (xdoc::li
     "Of how a character is written, a literal outside a class keeps
      only whether it is @('\\x') with two hexadecimal digits
      (see @(tsee regex-pattern)).")
    (xdoc::li
     "The two ways of writing the start of a word are one assertion,
      and so are those of the end of a word."))
   (xdoc::h3 "The side conditions")
   (xdoc::p
    "Eight of the side conditions of the grammar say
     which texts are not patterns though they have a tree.
     The functions here apply them;
     the parser applies the eight others, which say how a text is read.
     For a tree that breaks one of the eight,
     the result is an error (see @(tsee fty::reserr))
     whose information is a keyword.
     The keywords are the names of the kinds of errors
     that the parser of the crate has for such texts
     (the type @('ErrorKind') of the file @('src/ast/mod.rs')
     of @('regex-syntax') 0.8.12), in lower case with hyphens:")
   (xdoc::ul
    (xdoc::li
     "@(':decimal-invalid'): a number of a repetition
      is 4,294,967,296 or more (@('[SC5]')).
      The parser of the crate reads the number as 32 bits;
      zeros before the number do not count.")
    (xdoc::li
     "@(':repetition-count-invalid'): the first number of @('{n,m}')
      is above the second (@('[SC5]')).")
    (xdoc::li
     "@(':flag-duplicate'): a flag is twice in a list of flags,
      among those before the hyphen and those after it (@('[SC6]')).")
    (xdoc::li
     "@(':group-name-invalid'): the name of a group has a character
      that it cannot have (@('[SC7]')), which is said below.")
    (xdoc::li
     "@(':group-name-duplicate'): two groups have the same name
      (@('[SC8]')).")
    (xdoc::li
     "@(':special-word-boundary-unrecognized'): the name
      between the braces of @('\\b{...}') is not one of the four
      (@('[SC9]')).")
    (xdoc::li
     "@(':escape-hex-invalid'): the hexadecimal digits of a character
      are not a scalar value, but a surrogate
      or a number above 0x10FFFF (@('[SC10]')).")
    (xdoc::li
     "@(':class-range-literal'): an end of a range of a class
      is a class and not a single character (@('[SC15]')).")
    (xdoc::li
     "@(':class-range-invalid'): the first character of a range
      is after the last one (@('[SC15]')).")
    (xdoc::li
     "@(':nest-limit-exceeded'): the pattern is nested deeper
      than the limit (@('[SC16]');
      see @(tsee regex-pattern-nesting) and @(tsee regex-nest-limit))."))
   (xdoc::p
    "Where a tree breaks several conditions,
     the keyword is that of the first one in the order of the text,
     but for two of them:
     the names that are twice are looked for after the rest,
     and the nesting last.
     The parser of the crate reports the first error that it meets,
     and it meets a name that is twice where the second name ends.
     So for @('(?<n>a)(?<n>\\x{D800})') the error of the crate
     is for the name, and the keyword is @(':escape-hex-invalid').")
   (xdoc::p
    "For a text that has no tree,
     the information of the error of @(tsee regex-text-to-pattern)
     is @(':no-tree').
     The functions do not check that a tree is one of the grammar:
     for a tree that is not, the result says nothing.
     Where they find that a tree does not have the form that they read,
     they return an error with other information:
     @(':tree'), or what the functions of the ABNF library return.")
   (xdoc::h3 "The names of the groups")
   (xdoc::p
    "The grammar lets the name of a group have every character
     that is not ASCII.
     The documentation of the crate says that a name starts
     with a low line or an alphabetic character
     and goes on with those, full stops, square brackets
     and numeric characters,
     where alphabetic is the property @('Alphabetic') of Unicode
     and numeric is the general categories @('Decimal_Number'),
     @('Letter_Number') and @('Other_Number');
     it does not say of which version of Unicode.
     The parser of the crate takes them from the Rust standard library
     (the function @('is_capture_char') of @('src/ast/parse.rs')),
     as the methods @('is_alphabetic') and @('is_alphanumeric')
     of the type @('char'),
     of which the documentation of that library says the same
     ["
    (xdoc::ahref "https://doc.rust-lang.org/std/primitive.char.html"
                 "The Rust Standard Library, char")
    "].")
   (xdoc::p
    "So which names a pattern can have depends
     on the version of Unicode of the standard library
     that the crate is built with (its constant @('char::UNICODE_VERSION')),
     and not on the version of the tables of the crate.
     The functions here take that version as an argument, @('std-ver').
     For example, the crate 1.13.2, whose tables are of Unicode 16.0.0,
     built with a standard library of Unicode 17.0.0 (Rust 1.97.0),
     accepts a group whose name is U+10940,
     a letter that Unicode has from its version 17.0.0,
     and its class @('\\p{Alphabetic}') does not match that letter
     (both are among the tests of the file
     @('tests/harness/syntax-cases.toml')).")
   (xdoc::h3 "What is not proved")
   (xdoc::p
    "No theorem says that the tree that the parser returns
     is a tree of the grammar,
     or that a tree of the grammar has a pattern
     or one of the ten keywords;
     the comparison with the crate checks both for the texts that it has.
     The predicates on trees for the side conditions
     that the parser applies are still to add
     (see @(see regex-crate))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defresult regex-flag-change-result
   :ok regex-flag-change
   :pred regex-flag-change-resultp)
 (fty::defresult regex-class-set-result
   :ok regex-class-set
   :pred regex-class-set-resultp)
 (fty::defresult regex-class-set-list-result
   :ok regex-class-set-list
   :pred regex-class-set-list-resultp)
 (fty::defresult regex-pattern-result
   :ok regex-pattern
   :pred regex-pattern-resultp)
 (fty::defresult regex-pattern-list-result
   :ok regex-pattern-list
   :pred regex-pattern-list-resultp))

(defxdoc regex-abstraction-results
  :short "Fixtypes of the results of the functions
          that give the pattern of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "A value of each of these types is a value of a type
     of the abstract syntax or an error (see @(tsee fty::reserr)).
     The types are introduced with @(tsee fty::defresult),
     whose documentation topics are turned off as those
     of the types of the abstract syntax are
     (see @(see regex-abstract-syntax)).
     The function that takes a list of flags apart
     returns a @(tsee regex-flag-change-result).
     The functions for what a bracketed class is made of
     return a @(tsee regex-class-set-result)
     or a @(tsee regex-class-set-list-result),
     and so do the functions for a character
     and for a class outside brackets,
     which a bracketed class can also have.
     The others return a @(tsee regex-pattern-result)
     or a @(tsee regex-pattern-list-result).")))

(defxdoc regex-flag-change-result
  :parents (regex-abstraction-results)
  :short "Fixtype of changes of flags and errors.")

(defxdoc regex-flag-change-resultp
  :parents (regex-flag-change-result)
  :short "Recognizer of the values
          of the type @(tsee regex-flag-change-result).")

(defxdoc regex-class-set-result
  :parents (regex-abstraction-results)
  :short "Fixtype of sets of bracketed classes and errors.")

(defxdoc regex-class-set-resultp
  :parents (regex-class-set-result)
  :short "Recognizer of the values
          of the type @(tsee regex-class-set-result).")

(defxdoc regex-class-set-list-result
  :parents (regex-abstraction-results)
  :short "Fixtype of lists of sets of bracketed classes and errors.")

(defxdoc regex-class-set-list-resultp
  :parents (regex-class-set-list-result)
  :short "Recognizer of the values
          of the type @(tsee regex-class-set-list-result).")

(defxdoc regex-pattern-result
  :parents (regex-abstraction-results)
  :short "Fixtype of patterns and errors.")

(defxdoc regex-pattern-resultp
  :parents (regex-pattern-result)
  :short "Recognizer of the values
          of the type @(tsee regex-pattern-result).")

(defxdoc regex-pattern-list-result
  :parents (regex-abstraction-results)
  :short "Fixtype of lists of patterns and errors.")

(defxdoc regex-pattern-list-resultp
  :parents (regex-pattern-list-result)
  :short "Recognizer of the values
          of the type @(tsee regex-pattern-list-result).")

(local (in-theory (enable abnf::treep-when-result-not-error
                          abnf::tree-listp-when-result-not-error
                          abnf::tree-list-listp-when-result-not-error
                          abnf::tree-list-tuple2p-when-result-not-error
                          abnf::tree-list-tuple3p-when-result-not-error
                          abnf::tree-list-tuple5p-when-result-not-error
                          abnf::tree-list-tuple6p-when-result-not-error
                          abnf::tree-list-tuple7p-when-result-not-error
                          abnf::tree-list-tuple9p-when-result-not-error
                          regex-flag-changep-when-result-not-error
                          regex-class-setp-when-result-not-error
                          regex-class-set-listp-when-result-not-error
                          regex-patternp-when-result-not-error
                          regex-pattern-listp-when-result-not-error
                          unicode::nat-listp-when-code-point-listp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The codes of the characters of an ASCII string, as a constant.

(defmacro regex-codes (string)
  (declare (xargs :guard (stringp string)))
  `',(acl2::string=>nats string))

;;;;;;;;;;;;;;;;;;;;

(defines regex-tree-text
  :short "The text of a tree without the white space and the comments
          that the grammar lets be between its parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of a tree is its terminals in order,
     without those of the trees of the rules @('ws') and @('sp').
     The rule @('ws') is the white space and the comments
     that are passed over where the flag @('x') is on,
     and the rule @('sp') is the white space around a number
     of a repetition, which is passed over
     whether the flag is on or not.
     In a tree of the grammar, the trees of these two rules
     have all the characters that are passed over,
     so the text is the form as it is written without them:
     where the flag @('x') is on,
     the text of the tree of @('\\x{ 4 1 }') is @('\\x{41}').")
   (xdoc::p
    "The functions for the rules that do not nest
     read this text and not the tree
     (see @(see regex-abstraction))."))

  (define regex-tree-text ((tree abnf::treep))
    :returns (text nat-listp)
    (abnf::tree-case
     tree
     :leafterm tree.get
     :leafrule nil
     :nonleaf (if (or (equal tree.rulename? (abnf::rulename "ws"))
                      (equal tree.rulename? (abnf::rulename "sp")))
                  nil
                (regex-tree-list-list-text tree.branches)))
    :measure (abnf::tree-count tree))

  (define regex-tree-list-text ((trees abnf::tree-listp))
    :returns (text nat-listp)
    :parents (regex-tree-text)
    :short "The texts of the trees of a list, one after the other."
    (if (endp trees)
        nil
      (append (regex-tree-text (car trees))
              (regex-tree-list-text (cdr trees))))
    :measure (abnf::tree-list-count trees))

  (define regex-tree-list-list-text ((treess abnf::tree-list-listp))
    :returns (text nat-listp)
    :parents (regex-tree-text)
    :short "The texts of the trees of the lists of a list,
            one after the other."
    (if (endp treess)
        nil
      (append (regex-tree-list-text (car treess))
              (regex-tree-list-list-text (cdr treess))))
    :measure (abnf::tree-list-list-count treess))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil

  ///

  (verify-guards regex-tree-text)

  (fty::deffixequiv-mutual regex-tree-text))

;;;;;;;;;;;;;;;;;;;;

(define regex-text-has ((mark nat-listp) (text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a mark is somewhere in a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "A mark is a text of one or more characters, such as @('!=')."))
  (cond ((acl2::prefixp (nat-list-fix mark) (nat-list-fix text)) t)
        ((endp text) nil)
        (t (regex-text-has mark (cdr text))))
  :measure (len text)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-text-before ((mark nat-listp) (text nat-listp))
  :returns (before nat-listp)
  :short "The part of a text before the first place where a mark is."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the whole text if the mark is nowhere in it."))
  (cond ((acl2::prefixp (nat-list-fix mark) (nat-list-fix text)) nil)
        ((endp text) nil)
        (t (cons (lnfix (car text))
                 (regex-text-before mark (cdr text)))))
  :measure (len text)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix)
  ///
  (defret scalar-value-listp-of-regex-text-before
    (implies (unicode::scalar-value-listp text)
             (unicode::scalar-value-listp before))
    :hints (("Goal" :induct t :in-theory (enable nfix)))))

;;;;;;;;;;;;;;;;;;;;

(define regex-text-after ((mark nat-listp) (text nat-listp))
  :returns (after nat-listp)
  :short "The part of a text after the first place where a mark is."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the empty text if the mark is nowhere in the text."))
  (cond ((acl2::prefixp (nat-list-fix mark) (nat-list-fix text))
         (nthcdr (len mark) (nat-list-fix text)))
        ((endp text) nil)
        (t (regex-text-after mark (cdr text))))
  :measure (len text)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix)
  ///
  (defret scalar-value-listp-of-regex-text-after
    (implies (unicode::scalar-value-listp text)
             (unicode::scalar-value-listp after))
    :hints (("Goal" :induct t))))

;;;;;;;;;;;;;;;;;;;;

(define regex-digit-value ((digit natp))
  :returns (value natp :rule-classes (:rewrite :type-prescription))
  :short "The value of a hexadecimal digit."
  :long
  (xdoc::topstring
   (xdoc::p
    "The digits are @('0') to @('9'), @('A') to @('F')
     and @('a') to @('f').
     The value of every other character is 0:
     the function is for the digits of a tree of the grammar."))
  (b* ((digit (lnfix digit)))
    (cond ((and (<= (char-code #\0) digit) (<= digit (char-code #\9)))
           (- digit (char-code #\0)))
          ((and (<= (char-code #\A) digit) (<= digit (char-code #\F)))
           (+ 10 (- digit (char-code #\A))))
          ((and (<= (char-code #\a) digit) (<= digit (char-code #\f)))
           (+ 10 (- digit (char-code #\a))))
          (t 0)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-digits-value ((digits nat-listp) (base natp) (value natp))
  :returns (new-value natp :rule-classes (:rewrite :type-prescription))
  :short "The number that a text of digits is in a base,
          after the digits whose value is given."
  :long
  (xdoc::topstring
   (xdoc::p
    "The base is 10 for a number of a repetition
     and 16 for a character.
     The grammar puts no bound on how many digits a number
     of a repetition or a character between braces has:
     the side conditions are on the value."))
  (if (endp digits)
      (lnfix value)
    (regex-digits-value (cdr digits)
                        base
                        (+ (* (lnfix base) (lnfix value))
                           (regex-digit-value (car digits)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-character ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The literal of a tree whose text is one character."
  (b* ((text (regex-tree-text tree))
       ((unless (and (consp text)
                     (endp (cdr text))
                     (unicode::scalar-value-p (car text))))
        (fty::reserr :tree)))
    (regex-class-set-literal (car text)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-escape ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The literal of an @('escape')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree is a backslash and one of three things:
     a character that is not a letter or a digit,
     which is the character of the literal;
     one of the six letters @('a'), @('f'), @('t'), @('n'), @('r')
     and @('v'), each for a control character;
     or one of the letters @('x'), @('u') and @('U')
     with hexadecimal digits, between braces or not.
     The grammar has how many digits each of the three letters
     takes without braces, so the digits are read here
     without regard for the letter.")
   (xdoc::p
    "The value of the digits is a scalar value (@('[SC10]')):
     for a surrogate, and for a number above 0x10FFFF,
     the result is the error @(':escape-hex-invalid').
     The result is a set of a class, of the kind @(':literal'),
     since a bracketed class has escapes too;
     @(tsee regex-class-set-to-pattern) makes the pattern of it."))
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "escape"))
       (text (regex-tree-text tree))
       ((unless (and (consp text) (consp (cdr text)))) (fty::reserr :tree))
       (letter (cadr text))
       (rest (cddr text))
       ((when (consp rest))
        (b* (((unless (or (equal letter (char-code #\x))
                          (equal letter (char-code #\u))
                          (equal letter (char-code #\U))))
              (fty::reserr :tree))
             (digits (if (equal (car rest) (char-code #\{))
                         (regex-text-before (regex-codes "}") (cdr rest))
                       rest))
             (value (regex-digits-value digits 16 0))
             ((unless (unicode::scalar-value-p value))
              (fty::reserr :escape-hex-invalid)))
          (regex-class-set-literal value)))
       (char (cond ((equal letter (char-code #\a)) 7)
                   ((equal letter (char-code #\f)) 12)
                   ((equal letter (char-code #\t)) 9)
                   ((equal letter (char-code #\n)) 10)
                   ((equal letter (char-code #\r)) 13)
                   ((equal letter (char-code #\v)) 11)
                   (t letter)))
       ((unless (unicode::scalar-value-p char)) (fty::reserr :tree)))
    (regex-class-set-literal char))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-escape-fixed-hex-p ((tree abnf::treep))
  :returns (yes/no booleanp)
  :short "Check if an @('escape') is @('\\x') with two hexadecimal digits."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of such an escape has four characters;
     with braces, the text has five or more."))
  (b* ((text (regex-tree-text tree)))
    (and (equal (len text) 4)
         (equal (cadr text) (char-code #\x))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-perl-class ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The class of a @('perl-class')."
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "perl-class"))
       (text (regex-tree-text tree))
       (letter (and (consp text) (consp (cdr text)) (cadr text))))
    (cond ((equal letter (char-code #\d))
           (regex-class-set-perl (regex-perl-class-digit) nil))
          ((equal letter (char-code #\D))
           (regex-class-set-perl (regex-perl-class-digit) t))
          ((equal letter (char-code #\s))
           (regex-class-set-perl (regex-perl-class-space) nil))
          ((equal letter (char-code #\S))
           (regex-class-set-perl (regex-perl-class-space) t))
          ((equal letter (char-code #\w))
           (regex-class-set-perl (regex-perl-class-word) nil))
          ((equal letter (char-code #\W))
           (regex-class-set-perl (regex-perl-class-word) t))
          (t (fty::reserr :tree))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-unicode-class-of-name ((name unicode::scalar-value-listp))
  :returns (class regex-unicode-classp)
  :short "The Unicode class that a name between braces stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is cut as the parser of the crate cuts it
     (the function @('parse_unicode_class')
     of the file @('src/ast/parse.rs') of @('regex-syntax') 0.8.12):
     at the first @('!=') if there is one;
     or else at the first colon; or else at the first equals sign.
     What is before is the name of a property,
     and what is after is the name of a value.
     If there is none of the three, the whole is one name.
     So @('a:b=c') is the property @('a') with the value @('b=c').
     A name can be empty.
     Whether the crate has a class of the names
     is not looked at here (see @(see regex-unicode-classes))."))
  (b* ((name (unicode::scalar-value-list-fix name))
       (mark (cond ((regex-text-has (regex-codes "!=") name)
                    (regex-codes "!="))
                   ((regex-text-has (regex-codes ":") name)
                    (regex-codes ":"))
                   ((regex-text-has (regex-codes "=") name)
                    (regex-codes "="))
                   (t nil)))
       ((unless mark)
        (regex-unicode-class-property (regex-name-from-scalar-values name))))
    (regex-unicode-class-property-value
     (regex-name-from-scalar-values (regex-text-before mark name))
     (regex-name-from-scalar-values (regex-text-after mark name))
     (equal mark (regex-codes "!="))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-unicode-class ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The class of a @('unicode-class')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree is a backslash, @('p') or @('P'),
     and one character or a name between braces.
     The class is negated if the letter is @('P').
     The white space and the comments that are passed over
     where the flag @('x') is on are not in the name;
     where the flag is off, a space between the braces
     is a character of the name."))
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "unicode-class"))
       (text (regex-tree-text tree))
       ((unless (and (unicode::scalar-value-listp text)
                     (consp text)
                     (consp (cdr text))
                     (consp (cddr text))))
        (fty::reserr :tree))
       (negated (equal (cadr text) (char-code #\P)))
       (rest (cddr text))
       ((unless (equal (car rest) (char-code #\{)))
        (regex-class-set-unicode
         (regex-unicode-class-property
          (regex-name-from-scalar-values (list (car rest))))
         negated)))
    (regex-class-set-unicode
     (regex-unicode-class-of-name
      (regex-text-before (regex-codes "}") (cdr rest)))
     negated))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-assertion ((tree abnf::treep))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern of an @('assertion')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree is @('^'), @('$'),
     a backslash and one of @('A'), @('z'), @('b'), @('B'),
     @('<') and @('>'),
     or @('\\b') and a name between braces.
     The name is @('start'), @('end'), @('start-half')
     or @('end-half') (@('[SC9]')):
     for another name, which the grammar allows,
     the result is the error @(':special-word-boundary-unrecognized')."))
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "assertion"))
       (text (regex-tree-text tree))
       ((when (equal text (regex-codes "^")))
        (regex-pattern-assertion (regex-assertion-start)))
       ((when (equal text (regex-codes "$")))
        (regex-pattern-assertion (regex-assertion-end)))
       ((unless (and (consp text) (consp (cdr text)))) (fty::reserr :tree))
       (letter (cadr text))
       (rest (cddr text))
       ((when (consp rest))
        (b* ((name (regex-text-before (regex-codes "}") (cdr rest))))
          (cond ((equal name (regex-codes "start"))
                 (regex-pattern-assertion (regex-assertion-word-start)))
                ((equal name (regex-codes "end"))
                 (regex-pattern-assertion (regex-assertion-word-end)))
                ((equal name (regex-codes "start-half"))
                 (regex-pattern-assertion (regex-assertion-word-start-half)))
                ((equal name (regex-codes "end-half"))
                 (regex-pattern-assertion (regex-assertion-word-end-half)))
                (t (fty::reserr :special-word-boundary-unrecognized))))))
    (cond ((equal letter (char-code #\A))
           (regex-pattern-assertion (regex-assertion-start-of-haystack)))
          ((equal letter (char-code #\z))
           (regex-pattern-assertion (regex-assertion-end-of-haystack)))
          ((equal letter (char-code #\b))
           (regex-pattern-assertion (regex-assertion-word-boundary)))
          ((equal letter (char-code #\B))
           (regex-pattern-assertion (regex-assertion-not-word-boundary)))
          ((equal letter (char-code #\<))
           (regex-pattern-assertion (regex-assertion-word-start)))
          ((equal letter (char-code #\>))
           (regex-pattern-assertion (regex-assertion-word-end)))
          (t (fty::reserr :tree))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-letter-flags ((letters nat-listp))
  :returns (flags regex-flag-listp)
  :short "The flags of a text of letters of flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flags are in the order of the letters,
     and a letter that is twice gives its flag twice.
     A character that is not the letter of a flag gives none."))
  (b* (((when (endp letters)) nil)
       (letter (lnfix (car letters)))
       (flags (regex-letter-flags (cdr letters))))
    (cond ((equal letter (char-code #\i))
           (cons (regex-flag-case-insensitive) flags))
          ((equal letter (char-code #\m))
           (cons (regex-flag-multi-line) flags))
          ((equal letter (char-code #\s))
           (cons (regex-flag-dot-matches-new-line) flags))
          ((equal letter (char-code #\R))
           (cons (regex-flag-crlf) flags))
          ((equal letter (char-code #\U))
           (cons (regex-flag-swap-greed) flags))
          ((equal letter (char-code #\u))
           (cons (regex-flag-unicode) flags))
          ((equal letter (char-code #\x))
           (cons (regex-flag-ignore-whitespace) flags))
          (t flags)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-flag-text ((text nat-listp))
  :returns (change regex-flag-change-resultp)
  :short "The change of flags of a text of letters of flags,
          with a hyphen or without."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flags before the hyphen are set
     and those after it are cleared.
     No flag is twice among them all (@('[SC6]');
     see @(tsee regex-flag-change-distinct-p)):
     if one is, the result is the error @(':flag-duplicate')."))
  (b* ((hyphen (regex-codes "-"))
       (set (regex-letter-flags (regex-text-before hyphen text)))
       (clear (regex-letter-flags (regex-text-after hyphen text)))
       ((unless (equal (+ (len set)
                          (len clear)
                          (if (regex-text-has hyphen text) 1 0))
                       (len text)))
        (fty::reserr :tree))
       (change (regex-flag-change set clear))
       ((unless (regex-flag-change-distinct-p change))
        (fty::reserr :flag-duplicate)))
    change)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-set-flags ((tree abnf::treep))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern of a @('set-flags')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree is @('(?'), the letters of the flags
     with a hyphen or without, and @(')')."))
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "set-flags"))
       (text (regex-tree-text tree))
       ((fty::ok change)
        (regex-abstract-flag-text
         (regex-text-before (regex-codes ")") (cddr text)))))
    (regex-pattern-set-flags change))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-group-name-character-p ((char unicode::scalar-value-p)
                                      (first booleanp)
                                      (std-ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check if a character can be in the name of a group."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first character of a name is a low line
     or has the property @('Alphabetic').
     Each of the others is one of those, a full stop,
     a square bracket, or a character of one of the general categories
     @('Nd'), @('Nl') and @('No').
     The property and the categories are those of the version
     of Unicode of the Rust standard library
     that the crate is built with
     (@('[SC7]'); see @(see regex-abstraction))."))
  (b* ((char (unicode::scalar-value-fix char)))
    (or (equal char (char-code #\_))
        (unicode::alphabetic-p char std-ver)
        (and (not first)
             (or (equal char (char-code #\.))
                 (equal char (char-code #\[))
                 (equal char (char-code #\]))
                 (unicode::general-category-number-p
                  (unicode::code-point-general-category char std-ver))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-group-name-rest-p ((chars unicode::scalar-value-listp)
                                 (std-ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check if characters can be in the name of a group
          after its first character."
  (or (endp chars)
      (and (regex-group-name-character-p (car chars) nil std-ver)
           (regex-group-name-rest-p (cdr chars) std-ver)))
  :hooks nil

  ///

  (fty::deffixequiv regex-group-name-rest-p
    :hints (("Goal"
             :induct (regex-group-name-rest-p chars std-ver)
             :expand ((regex-group-name-rest-p
                       (unicode::scalar-value-list-fix chars)
                       std-ver))))))

;;;;;;;;;;;;;;;;;;;;

(define regex-group-name-p ((name unicode::scalar-value-listp)
                            (std-ver unicode::versionp))
  :returns (yes/no booleanp)
  :short "Check if a text can be the name of a group."
  (and (consp name)
       (regex-group-name-character-p (car name) t std-ver)
       (regex-group-name-rest-p (cdr name) std-ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-repetition-operator ((tree abnf::treep)
                                            (sub regex-patternp))
  :returns (pattern regex-pattern-resultp)
  :short "The repetition that a @('repetition-operator') makes
          of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree is @('?'), @('*'), @('+'),
     or one number or two between braces:
     @('{n}'), @('{n,}') or @('{n,m}').
     A question mark after any of these makes the repetition lazy;
     the parser has applied the side condition
     that reads a question mark so (@('[SC4]')).")
   (xdoc::p
    "A number is below 4,294,967,296,
     and the first of two numbers is not above the second
     (@('[SC5]')): if not, the result is the error
     @(':decimal-invalid') or @(':repetition-count-invalid')."))
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "repetition-operator"))
       (text (regex-tree-text tree))
       ((unless (consp text)) (fty::reserr :tree))
       (first (car text))
       ((when (equal first (char-code #\?)))
        (regex-pattern-repetition sub
                                  (regex-repetition-operator-zero-or-one)
                                  (consp (cdr text))))
       ((when (equal first (char-code #\*)))
        (regex-pattern-repetition sub
                                  (regex-repetition-operator-zero-or-more)
                                  (consp (cdr text))))
       ((when (equal first (char-code #\+)))
        (regex-pattern-repetition sub
                                  (regex-repetition-operator-one-or-more)
                                  (consp (cdr text))))
       ((unless (equal first (char-code #\{))) (fty::reserr :tree))
       (counts (regex-text-before (regex-codes "}") (cdr text)))
       (lazy (consp (regex-text-after (regex-codes "}") text)))
       (min (regex-digits-value (regex-text-before (regex-codes ",") counts)
                                10
                                0))
       ((unless (< min (expt 2 32))) (fty::reserr :decimal-invalid))
       ((unless (regex-text-has (regex-codes ",") counts))
        (regex-pattern-repetition sub
                                  (regex-repetition-operator-exactly min)
                                  lazy))
       (digits (regex-text-after (regex-codes ",") counts))
       ((unless (consp digits))
        (regex-pattern-repetition sub
                                  (regex-repetition-operator-at-least min)
                                  lazy))
       (max (regex-digits-value digits 10 0))
       ((unless (< max (expt 2 32))) (fty::reserr :decimal-invalid))
       ((unless (<= min max)) (fty::reserr :repetition-count-invalid)))
    (regex-pattern-repetition sub
                              (regex-repetition-operator-between min max)
                              lazy))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-repetition-operators ((trees abnf::tree-listp)
                                             (sub regex-patternp))
  :returns (pattern regex-pattern-resultp)
  :short "The repetition that the operators after an atom make
          of the pattern of the atom."
  :long
  (xdoc::topstring
   (xdoc::p
    "The trees are those of the rule @('repetition'),
     each of white space and an operator.
     The first operator repeats the pattern,
     and each of the others repeats the repetition before it."))
  (b* (((when (endp trees)) (regex-pattern-fix sub))
       ((fty::ok (abnf::tree-list-tuple2 parts))
        (abnf::check-tree-nonleaf-2 (car trees) nil))
       ((fty::ok operator) (abnf::check-tree-list-1 parts.2nd))
       ((fty::ok pattern) (regex-abstract-repetition-operator operator sub)))
    (regex-abstract-repetition-operators (cdr trees) pattern))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-class-escape ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The set of a @('class-escape')."
  (b* (((fty::ok sub) (abnf::check-tree-nonleaf-1-1 tree "class-escape"))
       ((fty::ok name) (abnf::check-tree-nonleaf? sub)))
    (cond ((equal name "perl-class") (regex-abstract-perl-class sub))
          ((equal name "unicode-class") (regex-abstract-unicode-class sub))
          ((equal name "escape") (regex-abstract-escape sub))
          (t (fty::reserr :tree))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-class-primitive ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The set of a @('class-escape'), a @('class-literal')
          or a @('range-end-literal')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two rules of literals are of one character each:
     they differ in which characters the grammar allows."))
  (b* (((fty::ok name) (abnf::check-tree-nonleaf? tree)))
    (if (equal name "class-escape")
        (regex-abstract-class-escape tree)
      (regex-abstract-character tree)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-class-item ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The set of a @('class-item')."
  (b* (((fty::ok sub) (abnf::check-tree-nonleaf-1-1 tree "class-item")))
    (regex-abstract-class-primitive sub))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-range-end ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The set of a @('range-end')."
  (b* (((fty::ok sub) (abnf::check-tree-nonleaf-1-1 tree "range-end")))
    (regex-abstract-class-primitive sub))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-class-range ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The set of a @('class-range')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each end of the range is a single character,
     and not a class as @('\\d') or @('\\pL') is,
     and the first is not after the last (@('[SC15]')):
     if not, the result is the error
     @(':class-range-literal') or @(':class-range-invalid').
     The errors of the two ends, as those of their hexadecimal digits,
     come before these."))
  (b* (((fty::ok (abnf::tree-list-tuple5 parts))
        (abnf::check-tree-nonleaf-5 tree "class-range"))
       ((fty::ok item) (abnf::check-tree-list-1 parts.1st))
       ((fty::ok end) (abnf::check-tree-list-1 parts.5th))
       ((fty::ok low) (regex-abstract-class-item item))
       ((fty::ok high) (regex-abstract-range-end end))
       ((unless (and (regex-class-set-case low :literal)
                     (regex-class-set-case high :literal)))
        (fty::reserr :class-range-literal))
       (low (regex-class-set-literal->char low))
       (high (regex-class-set-literal->char high))
       ((unless (<= low high)) (fty::reserr :class-range-invalid)))
    (regex-class-set-range low high))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-ascii-class ((tree abnf::treep))
  :returns (set regex-class-set-resultp)
  :short "The set of an @('ascii-class')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree is @('[:'), a @('^') or none,
     one of the fourteen names, and @(':]')."))
  (b* (((fty::ok &) (abnf::check-tree-nonleaf tree "ascii-class"))
       (rest (cddr (regex-tree-text tree)))
       (negated (and (consp rest)
                     (equal (car rest) (char-code #\^))))
       (name (regex-text-before (regex-codes ":")
                                (if negated (cdr rest) rest)))
       (kind (cond ((equal name (regex-codes "alnum"))
                    (regex-ascii-class-alnum))
                   ((equal name (regex-codes "alpha"))
                    (regex-ascii-class-alpha))
                   ((equal name (regex-codes "ascii"))
                    (regex-ascii-class-ascii))
                   ((equal name (regex-codes "blank"))
                    (regex-ascii-class-blank))
                   ((equal name (regex-codes "cntrl"))
                    (regex-ascii-class-cntrl))
                   ((equal name (regex-codes "digit"))
                    (regex-ascii-class-digit))
                   ((equal name (regex-codes "graph"))
                    (regex-ascii-class-graph))
                   ((equal name (regex-codes "lower"))
                    (regex-ascii-class-lower))
                   ((equal name (regex-codes "print"))
                    (regex-ascii-class-print))
                   ((equal name (regex-codes "punct"))
                    (regex-ascii-class-punct))
                   ((equal name (regex-codes "space"))
                    (regex-ascii-class-space))
                   ((equal name (regex-codes "upper"))
                    (regex-ascii-class-upper))
                   ((equal name (regex-codes "word"))
                    (regex-ascii-class-word))
                   ((equal name (regex-codes "xdigit"))
                    (regex-ascii-class-xdigit))
                   (t nil)))
       ((unless kind) (fty::reserr :tree)))
    (regex-class-set-ascii kind negated))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-literal-class-sets ((chars unicode::scalar-value-listp))
  :returns (sets regex-class-set-listp)
  :short "The literals of the characters of a text."
  (if (endp chars)
      nil
    (cons (regex-class-set-literal (car chars))
          (regex-literal-class-sets (cdr chars))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-class-set-of-items ((items regex-class-set-listp))
  :returns (set regex-class-setp)
  :short "The set of the items between two operators of a class,
          or between a bracket and an operator, or between the brackets."
  :long
  (xdoc::topstring
   (xdoc::p
    "One item is that item.
     No item and several items are a union,
     as in the syntax tree of the crate
     (the method @('into_item') of the type @('ClassSetUnion')
     of the file @('src/ast/mod.rs') of @('regex-syntax') 0.8.12)."))
  (if (and (consp items)
           (endp (cdr items)))
      (regex-class-set-fix (car items))
    (regex-class-set-union items))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel regex-class-set-listp-of-append
  (implies (and (regex-class-set-listp x)
                (regex-class-set-listp y))
           (regex-class-set-listp (append x y)))
  :induct t
  :enable append)

(defines regex-abstract-classes
  :short "The sets of the rules of bracketed classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A @('class') is a set of the kind @(':bracketed').
     The hyphens or the bracket of its @('class-start')
     are literals, which come before the items
     of the first @('class-union') of its @('class-set').
     The operators of a @('class-set') are taken from the left:
     each makes a set of the set before it
     and of the items of the @('class-union') after it
     (see @(tsee regex-class-set-of-items)).
     A @('class-unit') is an ASCII class, a class, a range or an item;
     the parser has applied the side conditions
     that choose among them (@('[SC11]') to @('[SC14]'))."))

  (define regex-abstract-class ((tree abnf::treep))
    :returns (set regex-class-set-resultp)
    :short "The set of a @('class')."
    (b* (((fty::ok (abnf::tree-list-tuple6 parts))
          (abnf::check-tree-nonleaf-6 tree "class"))
         (negated (consp (regex-tree-list-text parts.3rd)))
         (start (regex-tree-list-text parts.4th))
         ((unless (unicode::scalar-value-listp start)) (fty::reserr :tree))
         ((fty::ok set-tree) (abnf::check-tree-list-1 parts.5th))
         ((fty::ok set) (regex-abstract-class-set
                         set-tree
                         (regex-literal-class-sets start))))
      (regex-class-set-bracketed negated set))
    :measure (abnf::tree-count tree))

  (define regex-abstract-class-set ((tree abnf::treep)
                                    (start regex-class-set-listp))
    :returns (set regex-class-set-resultp)
    :short "The set of a @('class-set'),
            after the items that the class starts with."
    (b* (((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 tree "class-set"))
         ((fty::ok union) (abnf::check-tree-list-1 parts.1st))
         ((fty::ok items) (regex-abstract-class-union union)))
      (regex-abstract-class-set-rest
       parts.2nd
       (regex-class-set-of-items (append start items))))
    :measure (abnf::tree-count tree))

  (define regex-abstract-class-set-rest ((trees abnf::tree-listp)
                                         (left regex-class-setp))
    :returns (set regex-class-set-resultp)
    :short "The set that the operators of a @('class-set')
            and the items after each make of the set before them."
    (b* (((when (endp trees)) (regex-class-set-fix left))
         ((fty::ok (abnf::tree-list-tuple3 parts))
          (abnf::check-tree-nonleaf-3 (car trees) nil))
         (operator (regex-tree-list-text parts.1st))
         ((fty::ok union) (abnf::check-tree-list-1 parts.3rd))
         ((fty::ok items) (regex-abstract-class-union union))
         (right (regex-class-set-of-items items))
         ((fty::ok set)
          (cond ((equal operator (regex-codes "&&"))
                 (regex-class-set-intersection left right))
                ((equal operator (regex-codes "--"))
                 (regex-class-set-difference left right))
                ((equal operator (regex-codes "~~"))
                 (regex-class-set-symmetric-difference left right))
                (t (fty::reserr :tree)))))
      (regex-abstract-class-set-rest (cdr trees) set))
    :measure (abnf::tree-list-count trees))

  (define regex-abstract-class-union ((tree abnf::treep))
    :returns (items regex-class-set-list-resultp)
    :short "The sets of the units of a @('class-union')."
    (b* (((fty::ok trees) (abnf::check-tree-nonleaf-1 tree "class-union")))
      (regex-abstract-class-units trees))
    :measure (abnf::tree-count tree))

  (define regex-abstract-class-units ((trees abnf::tree-listp))
    :returns (items regex-class-set-list-resultp)
    :short "The sets of the units of a list,
            each followed by white space."
    (b* (((when (endp trees)) nil)
         ((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 (car trees) nil))
         ((fty::ok unit) (abnf::check-tree-list-1 parts.1st))
         ((fty::ok item) (regex-abstract-class-unit unit))
         ((fty::ok items) (regex-abstract-class-units (cdr trees))))
      (cons item items))
    :measure (abnf::tree-list-count trees))

  (define regex-abstract-class-unit ((tree abnf::treep))
    :returns (set regex-class-set-resultp)
    :short "The set of a @('class-unit')."
    (b* (((fty::ok sub) (abnf::check-tree-nonleaf-1-1 tree "class-unit"))
         ((fty::ok name) (abnf::check-tree-nonleaf? sub)))
      (cond ((equal name "ascii-class") (regex-abstract-ascii-class sub))
            ((equal name "class") (regex-abstract-class sub))
            ((equal name "class-range") (regex-abstract-class-range sub))
            ((equal name "class-item") (regex-abstract-class-item sub))
            (t (fty::reserr :tree))))
    :measure (abnf::tree-count tree))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil

  ///

  (verify-guards regex-abstract-class)

  (fty::deffixequiv-mutual regex-abstract-classes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-class-set-to-pattern ((set regex-class-setp)
                                    (fixed-hex booleanp))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern of a literal or of a class outside brackets."
  :long
  (xdoc::topstring
   (xdoc::p
    "The functions for a character and for a class return a set,
     which is what a bracketed class has of them.
     Outside brackets, a set of the kinds @(':literal'), @(':perl'),
     @(':unicode') and @(':bracketed') is the pattern
     of the same fields.
     The argument @('fixed-hex') says whether a literal is written
     as @('\\x') with two hexadecimal digits,
     which a pattern keeps (see @(tsee regex-pattern))."))
  (regex-class-set-case
   set
   :literal (regex-pattern-literal set.char (and fixed-hex t))
   :perl (regex-pattern-perl-class set.kind set.negated)
   :unicode (regex-pattern-unicode-class set.class set.negated)
   :bracketed (regex-pattern-bracketed-class set.negated set.set)
   :otherwise (fty::reserr :tree))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-simple-atom ((tree abnf::treep))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern of what an @('atom') is, when it is not a group."
  (b* (((fty::ok name) (abnf::check-tree-nonleaf? tree)))
    (cond ((equal name "class")
           (b* (((fty::ok set) (regex-abstract-class tree)))
             (regex-class-set-to-pattern set nil)))
          ((equal name "dot") (regex-pattern-dot))
          ((equal name "assertion") (regex-abstract-assertion tree))
          ((equal name "perl-class")
           (b* (((fty::ok set) (regex-abstract-perl-class tree)))
             (regex-class-set-to-pattern set nil)))
          ((equal name "unicode-class")
           (b* (((fty::ok set) (regex-abstract-unicode-class tree)))
             (regex-class-set-to-pattern set nil)))
          ((equal name "escape")
           (b* (((fty::ok set) (regex-abstract-escape tree)))
             (regex-class-set-to-pattern set
                                         (regex-escape-fixed-hex-p tree))))
          ((equal name "literal")
           (b* (((fty::ok set) (regex-abstract-character tree)))
             (regex-class-set-to-pattern set nil)))
          (t (fty::reserr :tree))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defines regex-abstract-patterns
  :short "The patterns of the rules that nest."
  :long
  (xdoc::topstring
   (xdoc::p
    "An @('alternation') with no vertical bar
     is the pattern of its @('concatenation').
     A @('concatenation') of no item is the empty pattern,
     and one of one item is the pattern of the item.
     A @('repetition') is the pattern of its @('atom')
     with the operators after it
     (see @(tsee regex-abstract-repetition-operators)).
     A @('group') is of one of three forms,
     which have three, nine and seven parts:
     a capture group, one with a name,
     and a group with a list of flags, which can be empty.
     The name of a group has the characters that it can have
     (@('[SC7]'); see @(tsee regex-group-name-p)):
     if not, the result is the error @(':group-name-invalid').")
   (xdoc::p
    "The argument @('std-ver') is the version of Unicode
     of the Rust standard library, for the names of the groups
     (see @(see regex-abstraction))."))

  (define regex-abstract-alternation ((tree abnf::treep)
                                      (std-ver unicode::versionp))
    :returns (pattern regex-pattern-resultp)
    :short "The pattern of an @('alternation')."
    (b* (((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 tree "alternation"))
         ((fty::ok concatenation) (abnf::check-tree-list-1 parts.1st))
         ((fty::ok first)
          (regex-abstract-concatenation concatenation std-ver))
         ((fty::ok rest) (regex-abstract-alternation-rest parts.2nd std-ver)))
      (if (consp rest)
          (regex-pattern-alternation (cons first rest))
        first))
    :measure (abnf::tree-count tree))

  (define regex-abstract-alternation-rest ((trees abnf::tree-listp)
                                           (std-ver unicode::versionp))
    :returns (patterns regex-pattern-list-resultp)
    :short "The patterns of the concatenations of a list,
            each after a vertical bar."
    (b* (((when (endp trees)) nil)
         ((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 (car trees) nil))
         ((fty::ok concatenation) (abnf::check-tree-list-1 parts.2nd))
         ((fty::ok pattern)
          (regex-abstract-concatenation concatenation std-ver))
         ((fty::ok patterns)
          (regex-abstract-alternation-rest (cdr trees) std-ver)))
      (cons pattern patterns))
    :measure (abnf::tree-list-count trees))

  (define regex-abstract-concatenation ((tree abnf::treep)
                                        (std-ver unicode::versionp))
    :returns (pattern regex-pattern-resultp)
    :short "The pattern of a @('concatenation')."
    (b* (((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 tree "concatenation"))
         ((fty::ok items) (regex-abstract-items parts.1st std-ver)))
      (cond ((not (consp items)) (regex-pattern-empty))
            ((not (consp (cdr items))) (car items))
            (t (regex-pattern-concatenation items))))
    :measure (abnf::tree-count tree))

  (define regex-abstract-items ((trees abnf::tree-listp)
                                (std-ver unicode::versionp))
    :returns (patterns regex-pattern-list-resultp)
    :short "The patterns of the items of a list,
            each after white space."
    (b* (((when (endp trees)) nil)
         ((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 (car trees) nil))
         ((fty::ok item) (abnf::check-tree-list-1 parts.2nd))
         ((fty::ok pattern) (regex-abstract-item item std-ver))
         ((fty::ok patterns) (regex-abstract-items (cdr trees) std-ver)))
      (cons pattern patterns))
    :measure (abnf::tree-list-count trees))

  (define regex-abstract-item ((tree abnf::treep)
                               (std-ver unicode::versionp))
    :returns (pattern regex-pattern-resultp)
    :short "The pattern of an @('item')."
    (b* (((fty::ok sub) (abnf::check-tree-nonleaf-1-1 tree "item"))
         ((fty::ok name) (abnf::check-tree-nonleaf? sub)))
      (cond ((equal name "set-flags") (regex-abstract-set-flags sub))
            ((equal name "repetition")
             (regex-abstract-repetition sub std-ver))
            (t (fty::reserr :tree))))
    :measure (abnf::tree-count tree))

  (define regex-abstract-repetition ((tree abnf::treep)
                                     (std-ver unicode::versionp))
    :returns (pattern regex-pattern-resultp)
    :short "The pattern of a @('repetition')."
    (b* (((fty::ok (abnf::tree-list-tuple2 parts))
          (abnf::check-tree-nonleaf-2 tree "repetition"))
         ((fty::ok atom) (abnf::check-tree-list-1 parts.1st))
         ((fty::ok pattern) (regex-abstract-atom atom std-ver)))
      (regex-abstract-repetition-operators parts.2nd pattern))
    :measure (abnf::tree-count tree))

  (define regex-abstract-atom ((tree abnf::treep)
                               (std-ver unicode::versionp))
    :returns (pattern regex-pattern-resultp)
    :short "The pattern of an @('atom')."
    (b* (((fty::ok sub) (abnf::check-tree-nonleaf-1-1 tree "atom"))
         ((fty::ok name) (abnf::check-tree-nonleaf? sub)))
      (if (equal name "group")
          (regex-abstract-group sub std-ver)
        (regex-abstract-simple-atom sub)))
    :measure (abnf::tree-count tree))

  (define regex-abstract-group ((tree abnf::treep)
                                (std-ver unicode::versionp))
    :returns (pattern regex-pattern-resultp)
    :short "The pattern of a @('group')."
    (b* (((fty::ok branches) (abnf::check-tree-nonleaf tree "group")))
      (case (len branches)
        (3 (b* (((fty::ok (abnf::tree-list-tuple3 parts))
                 (abnf::check-tree-list-list-3 branches))
                ((fty::ok alternation) (abnf::check-tree-list-1 parts.2nd))
                ((fty::ok sub)
                 (regex-abstract-alternation alternation std-ver)))
             (regex-pattern-capture sub)))
        (9 (b* (((fty::ok (abnf::tree-list-tuple9 parts))
                 (abnf::check-tree-list-list-9 branches))
                (name (regex-tree-list-text parts.6th))
                ((unless (unicode::scalar-value-listp name))
                 (fty::reserr :tree))
                ((unless (regex-group-name-p name std-ver))
                 (fty::reserr :group-name-invalid))
                ((fty::ok alternation) (abnf::check-tree-list-1 parts.8th))
                ((fty::ok sub)
                 (regex-abstract-alternation alternation std-ver)))
             (regex-pattern-named-capture
              (regex-name-from-scalar-values name)
              sub)))
        (7 (b* (((fty::ok (abnf::tree-list-tuple7 parts))
                 (abnf::check-tree-list-list-7 branches))
                ((fty::ok change)
                 (regex-abstract-flag-text
                  (regex-tree-list-text parts.4th)))
                ((fty::ok alternation) (abnf::check-tree-list-1 parts.6th))
                ((fty::ok sub)
                 (regex-abstract-alternation alternation std-ver)))
             (regex-pattern-group change sub)))
        (t (fty::reserr :tree))))
    :measure (abnf::tree-count tree))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil

  ///

  (verify-guards regex-abstract-alternation)

  (fty::deffixequiv-mutual regex-abstract-patterns))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-abstract-pattern ((tree abnf::treep)
                                (std-ver unicode::versionp))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern of a tree of the rule @('pattern')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the pattern of the @('alternation') of the tree,
     with the two side conditions that are on a whole pattern.
     No two groups have the same name (@('[SC8]');
     see @(tsee regex-pattern-capture-names)):
     if two have, the result is the error @(':group-name-duplicate').
     And the pattern is not nested deeper than the limit
     (@('[SC16]'); see @(tsee regex-pattern-nesting)
     and @(tsee regex-nest-limit)):
     if it is, the result is the error @(':nest-limit-exceeded').")
   (xdoc::p
    "The argument @('std-ver') is the version of Unicode
     of the Rust standard library that the crate is built with
     (see @(see regex-abstraction))."))
  (b* (((fty::ok alternation) (abnf::check-tree-nonleaf-1-1 tree "pattern"))
       ((fty::ok pattern) (regex-abstract-alternation alternation std-ver))
       ((unless (no-duplicatesp-equal (regex-pattern-capture-names pattern)))
        (fty::reserr :group-name-duplicate))
       ((when (> (regex-pattern-nesting pattern) (regex-nest-limit)))
        (fty::reserr :nest-limit-exceeded)))
    pattern)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-text-to-pattern ((text nat-listp)
                               (std-ver unicode::versionp))
  :returns (pattern regex-pattern-resultp)
  :short "The pattern of a text."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is given as its Unicode scalar values.
     The result is the pattern of the tree
     that @(tsee regex-parse) returns for the text
     (see @(tsee regex-abstract-pattern)).
     If the text has no tree,
     the result is an error with the information @(':no-tree').")
   (xdoc::p
    "This is the pattern that the parser of the crate
     reads in the text, and the text has no pattern
     where that parser rejects it,
     for every text of the comparison with the crate
     (see @(see regex-differential-testing))."))
  (b* ((tree (regex-parse (mbe :logic (nat-list-fix text) :exec text)))
       ((when (fty::reserrp tree)) (fty::reserr :no-tree)))
    (regex-abstract-pattern tree std-ver))
  :hooks (:fix))
