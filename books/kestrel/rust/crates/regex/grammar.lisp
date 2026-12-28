; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "projects/abnf/grammar-definer/defgrammar" :dir :system)
(include-book "projects/abnf/tree-operations/deftreeops" :dir :system)
(include-book "projects/abnf/grammar-operations/in-terminal-set" :dir :system)
(include-book "kestrel/utilities/integers-from-to-as-set" :dir :system)

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

; (depends-on "grammar.abnf")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-grammar
  :parents (regex-crate)
  :short "An ABNF grammar of the patterns of the crate @('regex')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('grammar.abnf') of this directory is a grammar
     of the texts that @('Regex::new') reads as patterns,
     in the version 1.13.2 of the crate,
     whose parser is that of @('regex-syntax') 0.8.12.
     The "
    (xdoc::seetopic "abnf::grammar-parser" "ABNF grammar parser")
    " reads it into the constant @(tsee *regex-grammar*).
     This topic says where the rules come from,
     what the grammar leaves to side conditions,
     and what the documentation of the crate does not say.")
   (xdoc::h3 "Where the rules come from")
   (xdoc::p
    "The grammar is written from the section on the syntax
     of the documentation of the crate,
     whose tables list the forms of a pattern.
     Where the documentation is silent,
     the rules follow the parser of the crate,
     the file @('src/ast/parse.rs') of @('regex-syntax'),
     as a comparison with the crate shows it
     (see @(see regex-differential-testing))
     and as that file has it.
     The comments of the grammar say,
     for each group of rules, what the documentation says,
     and what is not in the documentation.")
   (xdoc::p
    "That parser has no tokens:
     it reads a pattern one character at a time,
     and it keeps the groups and the classes that are open.
     So there is one grammar and no lexical one,
     and its terminals are the Unicode scalar values of the pattern,
     which is a Rust string.
     The theorems of @(tsee *regex-grammar*) say
     that the grammar is "
    (xdoc::seetopic "abnf::well-formedness" "well-formed")
    ", that it is "
    (xdoc::seetopic "abnf::closure" "closed")
    ", and that it "
    (xdoc::seetopic "abnf::in-terminal-set" "generates terminals")
    " only among the scalar values.")
   (xdoc::h3 "The side conditions")
   (xdoc::p
    "The grammar allows more than the crate accepts,
     and some texts have more than one tree.
     Sixteen side conditions say which trees are patterns.
     The comments of the grammar state them,
     and label with @('[SC1]') to @('[SC16]') the rules that they are about.
     Eight of them say how a text is read:
     they are predicates on trees (see @(see regex-side-conditions)),
     and the parser applies them (see @(see regex-parser)).
     The functions that give the pattern of a tree
     (see @(see regex-abstraction)) apply the eight others.")
   (xdoc::ul
    (xdoc::li
     "Three are about the flag @('x').
      The rule @('ws'), of white space and comments,
      is in the rules where the parser of the crate
      skips white space and comments when the flag is on;
      it is empty where the flag is off,
      and where the flag is on it takes all the white space
      and all the comments that are there (@('[SC1]')).
      Where the flag is on, white space and @('#')
      are not characters of the pattern
      unless they are escaped (@('[SC2]')),
      and a comment goes to the end of its line (@('[SC3]')).")
    (xdoc::li
     "Five say which of the trees of a text is the one of the pattern.
      They are choices that the parser of the crate makes as it reads:
      a question mark after an operator makes the operator lazy
      (@('[SC4]'));
      a @('^'), hyphens, or a @(']') at the start of a class
      are the negation and characters of the class (@('[SC11]'));
      two characters that are an operator of a class
      are that operator (@('[SC12]'));
      @('[:alpha:]') in a class is an ASCII class
      and not a class inside the class (@('[SC13]'));
      and an item and a hyphen are the start of a range
      unless a @(']') or another hyphen comes next (@('[SC14]')).")
    (xdoc::li
     "Eight say which texts are not patterns though they have a tree:
      the numbers of a repetition are below @($2^{32}$) and in order
      (@('[SC5]'));
      a list of flags has no flag twice (@('[SC6]'));
      the name of a group has the characters
      that the documentation gives (@('[SC7]')),
      and no two groups have the same name (@('[SC8]'));
      the name of a word boundary in braces is one of four (@('[SC9]'));
      a hexadecimal escape is of a scalar value (@('[SC10]'));
      the two ends of a range are single characters in order
      (@('[SC15]'));
      and the nesting is not above the limit (@('[SC16]')).
      For a text that has a tree and breaks one of these,
      the parser of the crate has an error of one of ten kinds
      (see @(see regex-differential-testing)).")
    (xdoc::li
     "The crate rejects two more kinds of patterns,
      which are not of the syntax and not in these conditions:
      those with a Unicode class that it does not have,
      and those that could match what is not UTF-8
      (see @(see regex-translation))."))
   (xdoc::h3 "What the documentation does not say")
   (xdoc::p
    "Each of these is in the grammar or in a side condition.
     The source of each is the file @('src/ast/parse.rs');
     for those that change which texts the crate accepts,
     the texts are among the tests of the grammar
     (the book @('tests/grammar') and the file
     @('tests/harness/syntax-cases.toml')).")
   (xdoc::ul
    (xdoc::li
     "Outside a class, every character stands for itself
      except twelve: @('$'), @('('), @(')'), @('*'), @('+'), @('.'),
      @('?'), @('['), @('\\'), @('^'), @('{') and @('|').
      So @(']') and @('}') stand for themselves,
      and @('{') does not, even where no repetition could start.")
    (xdoc::li
     "An operator of repetition can follow another one,
      as in @('a{2}{3}'), and an assertion can be repeated.")
    (xdoc::li
     "In @('{n,m}'), white space is allowed around each number
      with the flag @('x') off too: @('a{ 2 , 3 }') is a pattern.
      It is not allowed between the comma and the closing brace
      when there is no second number, unless the flag is on.")
    (xdoc::li
     "@('\\b{') starts a word boundary with a name
      if a letter or a hyphen comes next,
      and otherwise the brace starts a repetition of @('\\b'),
      as in @('\\b{2}').")
    (xdoc::li
     "The name of one letter of a Unicode class,
      as in @('\\pL'), can be any character
      but a backslash and an opening brace,
      and the text between braces can be anything without a closing brace,
      or nothing; whether the crate has a class of that name
      is not a question of the syntax.")
    (xdoc::li
     "At the start of a class, after the @('^') if there is one,
      any number of hyphens are characters of the class,
      and if there is no hyphen, a @(']') is one:
      @('[]-a]') is a class of three characters,
      and @('[-]]') is a class of one, and a @(']') after it.")
    (xdoc::li
     "The side of an operator of a class can be empty,
      as in @('[a&&]') and @('[&&]').")
    (xdoc::li
     "The end of a range can be an opening bracket:
      @('[!-[]') is a class of one range.
      So in @('[a-[b]]') the crate reads a range from @('a') to @('['),
      which it rejects because it is out of order,
      and no class inside the class.")
    (xdoc::li
     "With the flag @('x') on, the documentation says
      that white space is ignored everywhere.
      The parser ignores white space and comments
      before each item, each operator of repetition,
      each bar and each closing parenthesis;
      between an opening parenthesis and the question mark after it;
      between the braces of a repetition, also between two digits,
      so that @('a{1 2}') is @('a{12}');
      between such a closing brace and the question mark
      that makes it lazy;
      after @('\\x'), @('\\u') and @('\\U'),
      between the hexadecimal digits and between their braces;
      after @('\\p') and @('\\P') and between their braces;
      between the braces of a word boundary with a name,
      also inside the name;
      and in a class, after the opening bracket, around the @('^'),
      before and after each item,
      and around the hyphen of a range.
      It does not ignore them right after a backslash,
      where a space is a character of the pattern;
      between @('*'), @('+') or @('?') and a question mark after it,
      so that @('a* ?') is @('(?:a*)?');
      after the question mark that follows an opening parenthesis,
      in the flags and in the name of a group;
      between @('\\b') and its brace;
      inside an operator of a class;
      or inside an ASCII class."))
   (xdoc::h3 "A comment after the hyphen of a range")
   (xdoc::p
    "With the flag @('x') on, when a comment follows
     a hyphen that is after an item of a class,
     the parser of the crate looks, to decide
     whether the hyphen makes a range,
     at the first character of the text of the comment
     that is not white space,
     and not at the character that comes after the comment
     (the function @('peek_space') of @('src/ast/parse.rs')).
     So, with a line feed written as @('\\n') here,
     @('(?x)[a-#c\\nz]') is the range from @('a') to @('z'),
     and @('(?x)[a-#]\\nz]') is the three characters
     @('a'), @('-') and @('z');
     @('(?x)[a-#\\n]') is a pattern
     and @('(?x)[a-#c\\n]') is not;
     and @('(?x)[!-#c\\n]]') is the range from @('!') to @(']').
     This is not in the documentation, by which a comment is ignored,
     and it is not what the parser does
     for the white space that it skips in the same place.
     The pull request 1218 of the repository @('rust-lang/regex'),
     which is open as of this writing, describes the same
     for the parser of the crate @('regex-lite').
     The specification is of the crate as it is:
     the side condition @('[SC14]') is stated as the parser does it,
     in the grammar and in the function @(tsee regex-next-after-hyphen),
     and the rule @('range-end-literal') has the two characters
     that can end a range only in this way."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(abnf::defgrammar *regex-grammar*
  :short "The parsed ABNF grammar of the patterns of the crate @('regex')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The grammar file is parsed into a value of the "
    (xdoc::seetopic "abnf::abstract-syntax" "abstract syntax of ABNF")
    ".  The grammar is proved to be well-formed and closed,
     and to generate terminals only among the Unicode scalar values,
     the natural numbers from 0 to @('#xD7FF')
     and from @('#xE000') to @('#x10FFFF')."))
  :file "grammar.abnf"
  :untranslate t
  :well-formed t
  :closed t

  ///

  (defruled unicode-only-*regex-grammar*
    (abnf::rulelist-in-termset-p
     *regex-grammar*
     (set::union (acl2::integers-from-to 0 #xD7FF)
                 (acl2::integers-from-to #xE000 #x10FFFF)))
    :enable (abnf::rule-in-termset-p
             abnf::repetition-in-termset-p
             abnf::element-in-termset-p
             abnf::num-val-in-termset-p
             abnf::char-val-in-termset-p
             abnf::char-insensitive-in-termset-p
             abnf::char-sensitive-in-termset-p
             set::list-in-of-union-2-left
             set::list-in-of-union-2-right)
    :disable ((:e acl2::integers-from-to)
              (:e set::union))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The operations on the trees of the grammar: for each rule,
; the recognizer of the trees that match it, and the functions
; that take such a tree apart.

(abnf::deftreeops *regex-grammar* :prefix regex-cst)
