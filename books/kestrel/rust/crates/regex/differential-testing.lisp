; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book only documents the differential tests.
; The program that runs the crate, and the ACL2 book that compares,
; are in tests/harness; its README.md has the commands.
; The numbers in the section on results are from 2026-12-27,
; and from 2026-12-28 for the file syntax-cases.toml,
; for the patterns of the texts, for Regex::new on the texts
; and for the side conditions:
; update them, with the versions, when the comparison is run again.

(defxdoc+ regex-differential-testing
  :parents (regex-crate)
  :short "How the translation of patterns, the methods,
          the patterns of syntax trees, the grammar of the patterns,
          their parser, the pattern of each text
          and the function for @('Regex::new')
          are tested against the crate @('regex'),
          and the parser against the side conditions of the grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "That the abstract syntax, the translation and the methods
     (see @(see regex-abstract-syntax), @(see regex-translation)
     and @(see regex-methods))
     describe what the crate does with a pattern
     is not something to prove:
     the crate is a program, and its documentation is prose.
     So that part is tested,
     by giving the same patterns and the same texts
     to the crate and to the functions here
     and comparing the results.")
   (xdoc::p
    "There are four comparisons with the same program and the same book:
     one of random patterns, on what they match in random texts;
     one of patterns that are given as texts,
     those of the tests of the crate itself among them,
     on what they match in the texts of those tests;
     one of the names of Unicode classes,
     on the scalar values that each class has;
     and one of the Perl classes and of the matching without regard
     to case, on every scalar value.
     In all four, the syntax tree that the parser of the crate makes
     of each pattern is compared too.
     Four more comparisons, with other books, are on texts.
     Three are with the parser of the crate:
     of the grammar of the patterns (see @(see regex-grammar))
     and of the parser of the patterns (see @(see regex-parser)),
     on which texts are patterns;
     and of the pattern of a text (see @(see regex-abstraction)),
     on which pattern each text is.
     The fourth is of the function for @('Regex::new')
     (see @(see regex-construction)) with @('Regex::new') itself,
     on which texts it accepts.
     A ninth test does not run the crate:
     it is of the parser of the patterns
     with the side conditions of the grammar that say how a text is read
     (see @(see regex-side-conditions)).")
   (xdoc::h3 "What is compared for the random patterns")
   (xdoc::p
    "A program that uses the crate makes random patterns,
     as values of the abstract syntax.
     It writes each one as a pattern, gives it to @('Regex::new'),
     and writes the same value in a notation that an ACL2 book reads.
     For a pattern that the crate accepts,
     it also writes what the methods of the crate return
     for the pattern and for eight random texts.
     The ACL2 side translates each pattern
     with the flags that hold where a pattern starts
     (see @(tsee regex-pattern-regular-expression)),
     and calls the functions of @(see regex-methods).
     The comparison is on the following.")
   (xdoc::ul
    (xdoc::li
     "Whether the crate accepts the pattern,
      and whether the pattern has a translation.
      Where the crate rejects a pattern,
      the program writes whether the error is a syntax error
      or that the compiled pattern is too big:
      a pattern that is too big has a translation,
      which does not look at the size (see @(see regex-translation)).")
    (xdoc::li
     "The capture groups:
      what the method @('capture_names') gives,
      whose length is the result of @('captures_len'),
      and @(tsee regex-capture-names).
      They are not always as many as the capture groups of the pattern:
      see below.")
    (xdoc::li
     "For each text, whether there is a match:
      the method @('is_match') and @(tsee regex-is-match).")
    (xdoc::li
     "The first match of each text:
      the method @('find') and @(tsee regex-find).")
    (xdoc::li
     "The matches of each text, one after the other:
      the method @('find_iter') and @(tsee regex-find-iter).")
    (xdoc::li
     "The first match of each text with the match of each group:
      the method @('captures') and @(tsee regex-captures)."))
   (xdoc::p
    "The offsets are in the bytes of the text, as the crate returns them.
     The texts have scalar values of one, two, three and four bytes.")
   (xdoc::h3 "The syntax trees of the crate")
   (xdoc::p
    "For each pattern, the program also gives the pattern as it is written
     to the parser of @('regex-syntax'), with the options
     that @('Regex::new') gives it, which are its default ones,
     and writes the syntax tree that the parser makes, with its comments,
     or that the parser rejects the pattern.
     The functions that write a tree take each struct apart
     by the names of all its fields and each enum by all its variants,
     so the Rust compiler checks them against the types of the crate.
     The ACL2 side reads the tree into a value of the fixtypes
     that mirror those types (see @(see regex-syntax-trees)),
     and takes the pattern that the tree stands for
     (see @(tsee regex-ast-ast-to-pattern)).
     It compares that pattern with the value of the abstract syntax
     from which the program wrote the pattern:
     so the comparison checks that the crate reads each form
     as the abstract syntax has it, and not only how the program writes it.
     It checks three more things of each tree:
     that no concatenation, alternation or union of items
     has fewer than two elements
     (see @(tsee regex-ast-ast-no-short-list-p));
     that the numbers that the tree records for the capture groups
     are those from 1, in the order of the opening parentheses
     (see @(tsee regex-ast-ast-capture-indexes));
     and that the tree is not nested deeper than the limit of the crate
     (see @(tsee regex-ast-ast-nesting)).")
   (xdoc::p
    "The program gives each pattern for which the parser makes a tree
     to the translator of @('regex-syntax') too,
     and checks that @('Regex::new') rejects a pattern with a syntax error
     exactly when the parser or the translator rejects it:
     so the tree that is compared is of the parser
     that @('Regex::new') uses, with the options that it has there.
     It counts the patterns that each of the two rejects,
     by the kind of the error.")
   (xdoc::h3 "The patterns that are given as texts")
   (xdoc::p
    "The second comparison is of patterns that the program does not make.
     A script of the directory of the tests reads files of tests in TOML,
     in the form of the tests of the crate, and writes the patterns
     and the texts of the tests; the program gives each pattern
     to the crate and writes what the comparison of the random patterns
     has: the syntax tree, whether the crate accepts the pattern,
     the capture groups, and the results of the four methods
     for each text of the pattern.
     What a test says that the result should be is not read.
     This comparison does not parse on the ACL2 side:
     the pattern that the ACL2 side translates and searches with
     is the pattern of the syntax tree of the crate.
     For a text that the parser of the crate rejects
     there is then nothing to compare here;
     the last two comparisons are of the patterns of the texts
     and of what @('Regex::new') does with them.")
   (xdoc::p
    "The files are of two kinds.
     One is the directory @('testdata') of the crate @('regex'),
     which the crate has as it is published: the tests of the crate itself.
     Where a test says that the Unicode mode is off
     or that the search is without regard to case,
     the pattern is put in a group that clears the flag @('u')
     or sets the flag @('i');
     the other options of the tests are for searches
     that @('Regex::new') does not make, and are not read,
     so those tests give patterns and texts and no more.
     The other is the file @('syntax-cases.toml')
     of the directory of the tests,
     whose patterns together have every form
     that the parser reads with the options of @('Regex::new'):
     every way of writing a character,
     white space and comments where the flag @('x') is on,
     names of capture groups that are not ASCII,
     and patterns that the parser or the translator rejects.
     It also has texts at the edges of the rules of the grammar,
     for what the documentation of the crate does not say
     (see @(see regex-grammar)),
     and at the edges of the side conditions
     that say which trees of the grammar have no pattern
     (see @(see regex-abstraction)).")
   (xdoc::h3 "The random patterns")
   (xdoc::p
    "The patterns have literals, the dot, the Perl classes,
     Unicode classes, bracketed classes with ranges, ASCII classes,
     Perl classes, Unicode classes,
     nested classes and the three set operations,
     the ten assertions, concatenations, alternations,
     greedy and lazy repetitions with numbers and without,
     capture groups with names and without, groups that change flags,
     and items that change flags,
     also as whole alternatives and inside groups.
     The changes of flags have the seven flags.
     The flag @('u') is changed less often than the others,
     since the crate rejects most patterns in which it is cleared.
     Some literals are written as @('\\x') with two hexadecimal digits.
     The Unicode classes have names from two short lists,
     some of which the crate does not accept,
     written with other letter cases, with underscores and hyphens,
     and with @('is') at the start.
     The texts and the literals are from twenty scalar values,
     among them U+000A and U+000D, two other line terminators,
     letters of both cases, and the two characters that are not ASCII
     and match @('k') and @('s') without regard to case,
     U+212A KELVIN SIGN and U+017F LATIN SMALL LETTER LONG S.")
   (xdoc::p
    "About one pattern in forty has a range of a bracketed class,
     or the two numbers of a repetition, in the wrong order,
     so that the patterns that the crate rejects are compared too.
     About one pattern in eight is chosen to get one
     of six other things, if it has a place for it:
     a repetition of an item that changes flags, or of nothing;
     a flag twice in a change of flags;
     an item that changes no flag;
     two capture groups with the same name
     or, one time in three, with names that differ
     in the case of a letter, which the crate accepts;
     a number of a repetition from 4,294,967,295 up,
     of which the first makes the compiled pattern too big
     and the others are syntax errors;
     and groups, bracketed classes, concatenations and alternations
     around the pattern up to a nesting from 246 to 254,
     where the limit is 250.")
   (xdoc::p
    "To bound the work of the comparison,
     a pattern is inside at most three repetitions,
     at most two of them with numbers,
     and a repetition of a part that can match the empty stretch
     is not inside another such repetition:
     the functions of the Unicode library
     that give the matches in order take long on those.")
   (xdoc::h3 "The names of Unicode classes")
   (xdoc::p
    "The third comparison is of every name that the files of Unicode
     give to a property or to a value.
     A function of the Unicode library writes the names
     of a version of Unicode:
     every alias of every property; every alias of every value
     of @('General_Category') and of @('Script'), alone;
     and, for every property with values in @('PropertyValueAliases.txt')
     and for @('Script_Extensions'),
     the short name of the property with every alias of every value,
     and its long name with the long name of every value.
     For 16.0.0 these are 5,151 names.
     The program adds 40 names that the files do not have,
     such as @('Any'), @('L&'), @('isc') and an empty name.
     It makes three Unicode classes for each:
     the names as they are, and two of ten variants,
     which are small letters, capital letters,
     separators inside and at the end,
     @('is') in four places, a tab, a negation,
     and the flag @('i').
     For each class it writes whether the crate accepts it,
     and the scalar values that the class matches,
     found as the matches of one or more repetitions of the class
     in the text of every scalar value in increasing order.
     The ACL2 side compares whether the class has a translation,
     and the scalar values of the class of the translation.")
   (xdoc::p
    "The same comparison is made of the names that the crate itself has.
     The source of @('regex-syntax') has two tables of names,
     in the files @('property_names.rs') and @('property_values.rs')
     of its directory @('src/unicode_tables'):
     the keys of the properties, and the keys of the values
     of the seven properties that the crate has with values.
     The program reads the two files and writes
     every key of a property, alone and with the value @('yes');
     every key of a value of @('General_Category')
     and of @('Script'), alone;
     and every key of a value with every key of its property
     and with one key of each of the six other properties.
     So this comparison does not depend on the names
     that the Unicode library has.")
   (xdoc::h3 "The Perl classes and the matching without regard to case")
   (xdoc::p
    "The fourth comparison is of the three Perl classes
     of the Unicode mode, @('\\d'), @('\\s') and @('\\w'),
     and of the flag @('i').
     The program writes the scalar values of each class.
     With the simple case folding of @('regex-syntax'),
     it finds every scalar value that has others
     to which it is equal without regard to case,
     and writes their list;
     and for each of them it writes the scalar values
     that its literal matches under the flag @('i') in the crate.
     The ACL2 side compares the classes with those of the translation,
     the list with the code points that the Unicode library has
     as having case variants
     (see @(tsee unicode::simple-case-variants)),
     and each set with the class of the translation of the literal.
     So the comparison is of every scalar value.")
   (xdoc::h3 "The grammar of the patterns")
   (xdoc::p
    "The fifth comparison is of which texts are patterns.
     A book of the directory of the tests has a tool that says
     whether a text has a tree under the grammar.
     The tool applies six side conditions of the grammar
     that say how a text is read where the grammar has two ways,
     since a tree that is not how the crate reads the text
     says nothing on what the crate does with it:
     the three on the flag @('x'), which it applies
     for a text without the letter @('x'), where the flag is off,
     and for a text that starts with @('(?x)')
     and has no other letter @('x'), where the flag is on;
     and those on the start of a class, on the operators of a class
     and on the ranges
     (@('[SC1]'), @('[SC2]'), @('[SC3]'), @('[SC11]'), @('[SC12]')
     and @('[SC14]')).
     The two others of that sort, on the question mark after an operator
     and on the ASCII classes (@('[SC4]') and @('[SC13]')),
     choose between two trees of the same characters,
     so they do not change which texts have a tree.
     The program gives each text to the parser of @('regex-syntax'),
     with the options of @('Regex::new'),
     and writes whether the parser accepts it,
     and if not the kind of its error.
     Two things are checked:")
   (xdoc::ul
    (xdoc::li
     "A text that the parser accepts has a tree.")
    (xdoc::li
     "A text that has a tree and that the parser rejects,
      if it is of one of those two kinds for the flag @('x'),
      is rejected with an error of one of ten kinds,
      which are those of the eight side conditions
      that say which texts are not patterns:
      @('DecimalInvalid') and @('RepetitionCountInvalid') (@('[SC5]')),
      @('FlagDuplicate') (@('[SC6]')),
      @('GroupNameInvalid') (@('[SC7]')),
      @('GroupNameDuplicate') (@('[SC8]')),
      @('SpecialWordBoundaryUnrecognized') (@('[SC9]')),
      @('EscapeHexInvalid') (@('[SC10]')),
      @('ClassRangeInvalid') and @('ClassRangeLiteral') (@('[SC15]')),
      and @('NestLimitExceeded') (@('[SC16]'))."))
   (xdoc::p
    "So the comparison is of the grammar with those six side conditions.
     It does not check that a text that breaks one of the eight others
     is rejected for that, or that a text that breaks none is accepted:
     the comparison of the patterns of the texts, below, does.")
   (xdoc::p
    "The texts are of four kinds.
     The program makes random texts from parts of patterns:
     single characters, the forms of the syntax,
     pieces that the parser rejects, white space and comments,
     with what closes the brackets and the parentheses
     that are open at the end of most of them;
     one text in four is such parts without the letter @('x'),
     one is such parts after @('(?x)'), with more white space,
     also inside the parts,
     one has parts with the letter @('x'),
     and one is a pattern as the random patterns above are written,
     with some of its characters deleted, doubled, exchanged or replaced.
     The tool makes random texts from the rules of the grammar,
     by choosing among the alternatives of each rule,
     half of them for the flag @('x') off and half for it on.
     The last two kinds are the patterns of the tests of the crate
     and those of the file @('syntax-cases.toml').")
   (xdoc::h3 "The parser of the patterns")
   (xdoc::p
    "The sixth comparison is of the function @(tsee regex-parse)
     with the parser of the crate, on the same texts
     as the comparison of the grammar,
     and for every one of them:
     the function follows the flag @('x') through the text,
     so no text is left undecided.
     Four things are checked:")
   (xdoc::ul
    (xdoc::li
     "The function returns a tree for a text
      that the parser of the crate accepts.")
    (xdoc::li
     "A text for which the function returns a tree
      and that the parser of the crate rejects
      is rejected with an error of one of the ten kinds above,
      those of the eight side conditions that the function does not apply.")
    (xdoc::li
     "A tree that the function returns is a tree
      of the rule @('pattern') of the grammar,
      and its terminals are the text.")
    (xdoc::li
     "The function and the tool of the comparison of the grammar agree:
      the function returns a tree only for a text that has one
      by the tool, and for every such text
      if the text is of one of the two kinds
      for which the tool applies the side conditions on the flag @('x')."))
   (xdoc::p
    "The last check is of two ways of finding a tree
     that are written apart: the tool tries every alternative
     of every rule and applies the side conditions as conditions,
     and the function makes the choices that they say as it reads.")
   (xdoc::h3 "The patterns of the texts")
   (xdoc::p
    "The seventh comparison is of the function
     @(tsee regex-text-to-pattern) with the parser of the crate,
     on the same texts.
     For it the program also writes, for each text
     that the parser of the crate accepts,
     the syntax tree that the parser makes of the text,
     as in the first four comparisons;
     and it writes the version of Unicode of the Rust standard library
     that it is built with, which the function is given
     for the names of the groups.
     Two things are checked:")
   (xdoc::ul
    (xdoc::li
     "For a text that the parser of the crate accepts,
      the function returns a pattern, which is the pattern
      of the syntax tree of the crate
      (see @(tsee regex-ast-ast-to-pattern)).")
    (xdoc::li
     "For a text that the parser of the crate rejects,
      the function returns an error: @(':no-tree'),
      or the keyword of one of the eight side conditions
      that the parser of the patterns does not apply."))
   (xdoc::p
    "So, on the texts of the comparison, the function returns a pattern
     for the texts that the parser of the crate accepts and for no other,
     and the pattern is what the parser of the crate reads,
     as far as the abstract syntax tells two readings apart.
     The comparison also counts the texts that have a tree
     and that the two reject, by whether the keyword of the function
     is the kind of the error of the crate;
     the two can differ where a text breaks two side conditions
     (see @(see regex-abstraction)).")
   (xdoc::h3 "Regex::new on the texts")
   (xdoc::p
    "The eighth comparison is of the function @(tsee regex-new)
     with @('Regex::new'), on the same texts.
     For it the program also writes what @('Regex::new') does
     with each text that the parser of the crate accepts:
     it accepts the text, or rejects it with a syntax error,
     which is then an error of the translator of the crate,
     or rejects it as too big.
     The program checks that @('Regex::new') rejects
     with a syntax error every text that the parser rejects.
     The function is given the version of Unicode
     of the tables of the crate and that of the standard library.
     Three things are checked:")
   (xdoc::ul
    (xdoc::li
     "For a text that @('Regex::new') accepts, or rejects as too big,
      the function returns a pattern.")
    (xdoc::li
     "For a text that the parser of the crate accepts
      and that @('Regex::new') rejects with a syntax error,
      the function returns the error @(':no-translation').")
    (xdoc::li
     "For a text that the parser of the crate rejects,
      the function returns another error."))
   (xdoc::p
    "The second is a comparison of the patterns with no translation
     with those that the translator of the crate rejects,
     as the first comparison has for the random patterns
     that the program makes;
     here the patterns are those of texts,
     which have the forms of the grammar that the program does not write,
     such as the names of Unicode classes with any character.")
   (xdoc::h3 "The side conditions and the parser")
   (xdoc::p
    "The ninth test is of the parser of the patterns
     with the grammar and the side conditions
     that say how a text is read (see @(see regex-side-conditions)):
     the tree that the parser returns for a text is to be
     the one tree of the grammar for the text
     of which the function @(tsee regex-pattern-tree-p) is true.
     The crate is not run.
     A tool of the book @('tests/harness/side-conditions-comparison')
     makes all the trees of a text under the grammar,
     with no side condition.
     Their number grows fast with the text, so the texts are short:
     random ones of at most ten parts,
     from a list of the characters and of the short texts
     with which a text has several trees,
     every other one after @('(?x)'), which sets the flag @('x').
     Three things are checked for each text:")
   (xdoc::ul
    (xdoc::li
     "Every tree that the tool makes is a tree
      of the rule @('pattern') of the grammar,
      and its characters are the text.")
    (xdoc::li
     "If the parser returns a tree,
      the function is true of that tree
      and of no other tree of the text.")
    (xdoc::li
     "If the parser returns no tree,
      the function is true of no tree of the text."))
   (xdoc::p
    "The book has two more checks.
     One is on the texts of the other comparisons, which are longer:
     the function is true of every tree that the parser returns for them;
     their other trees are not made.
     The other counts, for each of the ten functions
     that state a condition, the texts with a tree
     that breaks that condition and no other one:
     without the condition, such a text would have that tree too.")
   (xdoc::h3 "What is not compared")
   (xdoc::p
    "The first four comparisons
     take the tree of the crate's parser for each text,
     so they say nothing on a text that the parser rejects;
     the patterns that the parser rejects are compared
     where the program makes them from a value of the abstract syntax,
     which has the forms of the section on the random patterns
     and no white space or comment,
     and, as texts, in the four comparisons on texts.
     The names of the Unicode classes of the first four are ASCII.
     Which characters the name of a capture group can have
     is compared for one version of Unicode
     of the Rust standard library:
     the one that the program is built with.
     What the abstract syntax does not keep of a text is not compared:
     the white space and the comments,
     and how a character is written.
     The spans and the comments of the trees of the crate are read
     and compared with nothing.
     When a pattern is too big for the crate is not compared:
     every pattern of the comparisons that is too big
     has a translation.")
   (xdoc::h3 "Results")
   (xdoc::p
    "With the version 1.13.2 of the crate,
     which has the tables of Unicode 16.0.0,
     the 5,151 names give 15,573 classes with the 40 others.
     The crate accepts 4,617 of them and rejects 10,956.
     The classes that the crate rejects
     are the classes with no translation,
     and each of the 4,617 others has the same scalar values
     as the class of its translation.
     The tables of names of @('regex-syntax') 0.8.12
     have 271 keys of properties and 908 keys of values,
     which give 5,512 lines and, with the 40 others, 16,656 classes.
     The crate accepts 5,386 of them and rejects 11,270,
     with the same two results.
     The parser of the crate makes a tree of every one of these classes,
     and the pattern of each tree is the class that the program wrote.")
   (xdoc::p
    "The classes @('\\d'), @('\\s') and @('\\w') have the scalar values
     of their translations.
     The scalar values that have others under simple case folding
     are 2,938, in the crate and in the Unicode library,
     and the literal of each matches, under the flag @('i'),
     the scalar values of the class of its translation.
     The pattern of the tree of each of the 2,941 patterns
     is the pattern that the program wrote.")
   (xdoc::p
    "With the same version and 10,000 random patterns (the seed 1):")
   (xdoc::ul
    (xdoc::li
     "The crate rejects 2,969 patterns with a syntax error.
      They are the patterns with no translation.
      The parser rejects 939 of them and the translator 2,030,
      and no other pattern.
      It rejects 21 more as too big, each of which has a translation.
      The flag @('u') is cleared somewhere in 1,705 patterns,
      of which the crate rejects 1,131;
      the flag @('i') is set somewhere in 3,463 patterns;
      and 4,204 patterns have a Unicode class,
      of which the crate rejects 2,387.")
    (xdoc::li
     "Of the six other things for which the crate rejects a pattern:
      144 patterns have a repetition of an item that changes flags
      or of nothing, 121 a flag twice, 102 an item that changes no flag,
      and 162 a number near 4,294,967,296, and the crate rejects them all;
      193 have two groups whose names are the same
      or differ in the case of a letter, of which the crate rejects 152;
      and 231 are nested about as deep as the limit,
      of which the crate rejects 133.")
    (xdoc::li
     "The parser makes a tree of 9,061 patterns.
      The pattern of each tree is the value
      from which the program wrote the pattern.
      No tree has a list of fewer than two elements,
      the numbers of the capture groups of each are those from 1,
      and none is nested deeper than the limit.")
    (xdoc::li
     "For every pattern that the crate accepts,
      the names that it reports for the capture groups
      are those of @(tsee regex-capture-names).
      For 12 patterns they are fewer than the capture groups
      of the pattern.")
    (xdoc::li
     "In 5,193 of the patterns that the crate accepts,
      no repetition repeats a part that can match the empty string
      (see @(tsee regex-pattern-repeated-parts-nonempty-p)).
      On each of their 41,544 texts,
      the results of the four methods that search are the same.")
    (xdoc::li
     "On the 14,536 texts of the other 1,817 patterns,
      the match of @('find') or the matches of @('find_iter')
      differ on six texts, and the result of @('captures') on one other.
      The seven are texts of three patterns,
      each of which has a greedy repetition of a lazy one
      (@('X*?*'), @('(?:X*?)*'), @('X*?{2,}')):
      where the @(':passing') order finds one match,
      the crate finds two or more matches inside it.
      This is the difference in the order of the matches
      of a repetition whose repeated part can match the empty string
      (see @(see regex-crate)).")
    (xdoc::li
     "On all the 56,080 texts, of the two kinds of patterns,
      the result of @('is_match') and the start of the match
      of @('find') are the same."))
   (xdoc::p
    "With the same version and the patterns that are given as texts:")
   (xdoc::ul
    (xdoc::li
     "The directory @('testdata') of the crate has 1,207 tests,
      with 710 patterns and 1,090 texts;
      21 more texts are not UTF-8 and are left out.
      The parser rejects 5 patterns.
      The translator rejects 28, which are those with no translation.
      Of the other 677 patterns,
      92 have a repetition of a part that can match the empty string.
      On each of the 1,058 texts of the 677 patterns,
      the results of the four methods are the same,
      and so are the names of the capture groups of each pattern.")
    (xdoc::li
     "The file @('syntax-cases.toml') has 176 tests,
      with 175 patterns and 176 texts.
      The parser rejects 65 patterns, for 24 kinds of errors.
      The translator rejects 6, which are those with no translation.
      One more is too big, and has a translation.
      On each of the 104 texts of the other 103 patterns,
      the results of the four methods are the same,
      and so are the names of the capture groups of each pattern.
      The trees of these patterns have 94 of the 96 variants
      of the enums of the syntax tree.
      The two others are the octal escape, which the parser reads
      only with an option that @('Regex::new') does not set,
      and the escape of a space
      (see @(tsee regex-ast-special-literal-kind)).")
    (xdoc::li
     "No tree of the two has a list of fewer than two elements,
      the numbers of the capture groups of each are those from 1,
      and none is nested deeper than the limit."))
   (xdoc::p
    "In all these comparisons, @('Regex::new') rejected a pattern
     with a syntax error exactly when the parser or the translator
     of @('regex-syntax') rejected it.")
   (xdoc::p
    "For the grammar, with the parser of @('regex-syntax') 0.8.12:")
   (xdoc::ul
    (xdoc::li
     "Of 200,000 random texts of the program (the seed 1),
      the parser accepts 89,281, and each of them has a tree.
      It rejects 110,719, for 32 of the 34 kinds of errors that it has;
      the two others are one that it turns into another one
      and one for more groups than a number of 32 bits can count.
      Of the texts that it rejects, 97,190 have no tree;
      6,008 have a tree, are of one of the two kinds for the flag @('x'),
      and are rejected for one of the ten kinds above,
      every one of which is the kind of some text;
      and 7,521 have a tree and are not of those two kinds.
      With the seed 2, the numbers are 89,455 and 110,545,
      and then 96,990, 6,070 and 7,485.")
    (xdoc::li
     "Of 200,000 random texts from the rules of the grammar (the seed 1),
      the parser accepts 171,595, and each of them has a tree.
      Of the 28,405 that it rejects, 2,130 have no tree,
      since the random choices do not look at the side conditions;
      14,831 are rejected for one of the ten kinds,
      more than half of them for a flag that is twice in a list;
      and 11,444 are not of the two kinds for the flag @('x').
      With the seed 2, the numbers are 171,544 and 28,456,
      and then 2,102, 14,821 and 11,533.")
    (xdoc::li
     "The parser accepts 705 of the 710 patterns
      of the tests of the crate, and each of them has a tree;
      the 5 others have none.
      It accepts 110 of the 175 patterns of @('syntax-cases.toml'),
      and each of them has a tree;
      of the 65 others, 26 have no tree,
      28 are rejected for one of the ten kinds,
      and 11 are not of the two kinds for the flag @('x').")
    (xdoc::li
     "So no text of the 800,885 is accepted by the parser without a tree,
      and none of the two kinds for the flag @('x') has a tree
      and is rejected for another kind of error than the ten.
      Before the tool applied the side conditions
      on the start of a class, on the operators and on the ranges,
      there were such texts:
      @('[^]'), which the parser rejects,
      has a tree in which @('^') is a character of the class;
      @('[--[]'), which it rejects, has one with a range
      from a hyphen to a bracket;
      and @('[^-[]--[]]--]*'), which it rejects,
      has one in which two hyphens that follow one another
      are the first character and the hyphen of a range,
      and not an operator.
      And while the side condition on the ranges was stated
      as the documentation has it, with comments passed over,
      there were texts with a comment after a hyphen
      that the parser rejects and that had a tree,
      such as @('(?x)[!-#c') and, after a line feed, @(']')
      (see @(see regex-grammar))."))
   (xdoc::p
    "For the function @(tsee regex-parse), on the same 800,885 texts:")
   (xdoc::ul
    (xdoc::li
     "The function returns a tree for each of the 522,690 texts
      that the parser of the crate accepts.")
    (xdoc::li
     "Of the 278,195 texts that the parser of the crate rejects,
      the function returns no tree for 206,282.
      It returns one for 71,913, each of which is rejected
      for one of the ten kinds of errors:
      9,896 and 9,897 of the random texts of the program,
      25,988 and 26,100 of those from the rules of the grammar,
      and 32 of the patterns of @('syntax-cases.toml').")
    (xdoc::li
     "Each of the 594,603 trees is a tree of the grammar for its text.")
    (xdoc::li
     "The function and the tool agree on every text;
      184,518 of the texts are not of the two kinds
      for which the tool applies the side conditions
      on the flag @('x')."))
   (xdoc::p
    "For the function @(tsee regex-text-to-pattern),
     on the same 800,885 texts,
     with a standard library of Unicode 17.0.0 (Rust 1.97.0):")
   (xdoc::ul
    (xdoc::li
     "For each of the 522,690 texts that the parser of the crate accepts,
      the function returns the pattern of the syntax tree of the crate.")
    (xdoc::li
     "For each of the 278,195 texts that the parser of the crate rejects,
      the function returns an error:
      @(':no-tree') for 206,282,
      and the keyword of a side condition for the 71,913 others.
      Every one of the ten keywords is that of some text.")
    (xdoc::li
     "For 71,904 of the 71,913, the keyword is the kind
      of the error of the crate.
      The 9 others have a name of a group twice,
      for which the crate rejects them,
      and break another side condition after the second name,
      for which the function does.
      One of the 9 is a pattern of @('syntax-cases.toml')
      that is written to be so.")
    (xdoc::li
     "A pattern of @('syntax-cases.toml') has a group
      whose name is U+10940, a letter that Unicode has
      from its version 17.0.0.
      The parser of the crate accepts it,
      though the tables of the crate are of Unicode 16.0.0,
      and so does the function with the version 17.0.0;
      with the version 16.0.0 the function rejects it
      (the book @('tests/abstraction')).
      Another pattern of that file is the class @('\\p{Alphabetic}'),
      with a text that has that letter:
      the class of the crate does not match the letter,
      as the class of the translation with the tables of 16.0.0."))
   (xdoc::p
    "For the function @(tsee regex-new), on the same 800,885 texts,
     with the tables of Unicode 16.0.0
     and a standard library of Unicode 17.0.0:")
   (xdoc::ul
    (xdoc::li
     "@('Regex::new') accepts 481,708 texts,
      and the function returns a pattern for each.")
    (xdoc::li
     "@('Regex::new') rejects 1,053 texts as too big,
      and the function returns a pattern for each.")
    (xdoc::li
     "@('Regex::new') rejects with a syntax error 39,929 texts
      that the parser of the crate accepts,
      and the function returns the error @(':no-translation') for each:
      9,671 and 9,736 of the random texts of the program,
      10,198 and 10,290 of those from the rules of the grammar,
      28 of the patterns of the tests of the crate
      and 6 of those of @('syntax-cases.toml').")
    (xdoc::li
     "For each of the 278,195 texts that the parser of the crate rejects,
      the function returns another error."))
   (xdoc::p
    "For the side conditions that say how a text is read
     and the parser of the patterns:")
   (xdoc::ul
    (xdoc::li
     "Of 500,000 random short texts
      (200,000 of at most 6 parts with the seed 1,
      200,000 of at most 8 parts with the seed 2
      and 100,000 of at most 10 parts with the seed 3),
      89,951 have two or more trees of the grammar,
      and one has 6,912.
      The parser returns a tree for 202,685 of the texts,
      and @(tsee regex-pattern-tree-p) is true of that tree
      and of no other tree of the text.
      It returns none for the 297,315 others,
      and the function is true of no tree of those.")
    (xdoc::li
     "The function is true of each of the 594,603 trees
      that the parser returns for the 800,885 texts
      of the comparisons before this one.")
    (xdoc::li
     "Of the first 100,000 of the texts of at most 8 parts,
      those with a tree that breaks one condition alone are
      9,813 for the condition of the rule @('ws'),
      1,430 for that of the rule @('sp'),
      3,098 for that of the comments,
      339 for that of the lazy operators,
      220 for that of the start of a class,
      86 for that of the operators of classes,
      2,632 for that of the ASCII classes,
      58 for that of the items before a hyphen
      and 18 for that of the ranges.
      None has a tree that breaks alone the condition @('[SC2]'),
      of the characters that are not white space
      where the flag @('x') is on
      (see @(see regex-side-conditions))."))
   (xdoc::h3 "What the file of the crate on Unicode does not say")
   (xdoc::p
    "The comparison of the names shows two things
     that the file @('UNICODE.md') of the crate does not say
     (see @(see regex-unicode-classes)).
     Its list of the properties that the crate has is not complete:
     the crate accepts 16 binary properties that are not in it,
     such as @('Bidi_Mirrored') and @('Other_Alphabetic').
     And the names are not matched as it says,
     without regard for case, white space or underscores:
     the crate also disregards the hyphens, an @('is') at the start,
     and every character that is not ASCII,
     and of the white space it disregards the space only.")
   (xdoc::h3 "The capture groups that the crate does not count")
   (xdoc::p
    "The method @('captures_len') does not count a capture group
     that is inside a repetition whose largest number
     of repetitions is 0, such as @('(a){0}'):
     it returns one more than the largest number of a group
     that is not inside such a repetition,
     which is 2 for @('(b)(a){0}') and 3 for @('(a){0}(b)').
     The method @('capture_names') does not give the name
     of a group inside such a repetition.
     In the source, the translator of @('regex-syntax') makes
     such a repetition the empty expression
     (the function @('Hir::repetition') of the file @('src/hir/mod.rs')
     of its version 0.8.12), and no other form loses a group;
     and @('regex-automata') 0.4.19 records the groups that it compiles,
     with a group of no name for each number that it has not seen
     below the number of one that it compiles
     (the function @('add_capture_start')
     of its file @('src/nfa/thompson/builder.rs')).
     This is issue 1445 of the repository @('rust-lang/regex'),
     which is open as of this writing.
     The numbers of the other groups do not change,
     and a group inside such a repetition has no capture in any match,
     so the captures of the translation, which keeps every group,
     are those of the crate for the groups that the crate reports.
     The functions @(tsee regex-captures-len)
     and @(tsee regex-capture-names) say this
     (see @(tsee regex-reported-groups)),
     and their results were those of the crate for every pattern."))
  :order-subtopics t
  :default-parent t)
