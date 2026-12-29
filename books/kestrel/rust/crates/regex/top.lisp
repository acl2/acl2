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
(include-book "unicode-classes")
(include-book "translation")
(include-book "translation-theorems")
(include-book "methods")
(include-book "syntax-trees")
(include-book "syntax-tree-patterns")
(include-book "grammar")
(include-book "side-conditions")
(include-book "parser")
(include-book "library-extensions")
(include-book "parser-input-decomposition")
(include-book "parser-grammar-soundness")
(include-book "parser-postconditions")
(include-book "parser-side-conditions")
(include-book "abstraction")
(include-book "construction")
(include-book "differential-testing")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The separation of concerns.
;
; The Unicode library (kestrel/unicode) does not depend on a model
; of a programming language, and has no specification of one implementation.
; It has what can be stated without naming an implementation
; and is of use beyond one implementation, actual or future:
; for regular expressions, their meaning, and a name for each behavior
; that the Unicode specifications leave to an implementation.
; This directory is for what can only be stated for the crate regex:
; its syntax of patterns, its methods, and how it finds a match.
; Its books include books of the Unicode library; none of those includes
; a book of this library.
;
; In the same way, what is about another library alone is kept apart
; from what is about the crate: the theorems about the ABNF library
; that the proofs about the parser use are in the book library-extensions,
; which includes no other book of this directory,
; so that they can move to that library.

(defxdoc+ regex-crate
  :parents (rust)
  :short "The Rust crate @('regex'):
          a specification of it, in progress."
  :long
  (xdoc::topstring
   (xdoc::p
    "The directory @('crates/regex') of this library
     is for a specification of the crate @('regex'),
     against which the crate could be verified.
     It has an abstract syntax of the patterns
     (see @(see regex-abstract-syntax)),
     the translation of a pattern
     to a regular expression of the Unicode library
     (see @(see regex-translation)),
     and the methods that search a string
     (see @(see regex-methods)).
     It also has fixtypes that mirror the syntax trees
     of the parser of the crate (see @(see regex-syntax-trees)),
     the pattern that each tree stands for
     (see @(see regex-syntax-tree-patterns)),
     a grammar of the texts that are patterns
     (see @(see regex-grammar)),
     the side conditions that say which tree of the grammar
     is the tree of a text (see @(see regex-side-conditions)),
     a parser from a text to a tree of the grammar
     (see @(see regex-parser)),
     and the pattern of each tree of the grammar
     (see @(see regex-abstraction));
     with the translation, these give the pattern
     that @('Regex::new') makes of a text, or its error
     (see @(see regex-construction)).
     All are tested against the crate
     (see @(see regex-differential-testing)).
     This topic says why the specification is here,
     what it builds on, which parts of the crate it follows,
     and what it still has to add.")
   (xdoc::h3 "Why here")
   (xdoc::p
    "The crate matches regular expressions in Unicode text.
     What a regular expression means
     (the stretches of a text that it matches,
     the characters of a class, the boundaries)
     is the subject of [UTS #18],
     which the Unicode library of the community books,
     @('kestrel/unicode'), formalizes.
     That library does not depend on a model of a programming language,
     and it has no specification of one implementation:
     it has what can be stated without naming an implementation
     and is of use beyond one, actual or future.
     Where the Unicode specifications leave a behavior
     to the implementation, it gives each behavior
     that implementations are known to have a name,
     so that a model of an implementation can say which one it has.")
   (xdoc::p
    "What can only be stated for the crate is here:
     its syntax of patterns, its methods,
     and the way it finds a match.
     The books of this directory include books of the Unicode library,
     as other books of this library do
     (see @(see rust$::extra-grammatical-restrictions));
     no book of the Unicode library includes a book of this library.")
   (xdoc::h3 "What the Unicode library has for the crate")
   (xdoc::p
    "The crate does not follow [UTS #18] in everything,
     and [UTS #18] does not address everything that the crate does.
     The Unicode library has the following, without the name of the crate
     in its documentation topics;
     a comment in each book names the implementations
     that are known to have each behavior.")
   (xdoc::ul
    (xdoc::li
     "A behavior that does not conform to [UTS #18, Section 1.6]:
      lines that end with U+000A only (the flag @('m') of the crate),
      or with U+000D U+000A, U+000D or U+000A
      (the flags @('m') and @('R')).
      This is the book @('regular-expression-line-variants').")
    (xdoc::li
     "A behavior that [UTS #18] does not specify:
      the order of the matches, and so the match that a search finds,
      for greedy and lazy repetitions and for repetitions with numbers,
      and the captures of the groups.
      The book @('regular-expression-match-orders') has three orders;
      the one named @(':passing') is the nearest to the crate.")
    (xdoc::li
     "Another behavior that [UTS #18] does not specify:
      the list of the matches of a text, one after the other.
      The book @('regular-expression-match-iterations')
      has three iterations;
      the one named @(':skipping') is that of the method @('find_iter'):
      after a match, an empty match at the end of that match is not given,
      and the search goes on one scalar value later.")
    (xdoc::li
     "The offsets of the positions of a text in the bytes of UTF-8,
      which the methods of the crate return,
      where the Unicode library counts code points
      (the book @('code-unit-offsets')).")
    (xdoc::li
     "From the specifications themselves:
      the code points of each name of a property
      that the crate accepts in a class
      (the book @('property-classes')).
      The crate accepts fewer names than that book,
      and it does not match the names as that book does:
      see @(see regex-unicode-classes)."))
   (xdoc::p
    "These were compared with the version 1.13.2 of the crate,
     which is built on @('regex-syntax') 0.8.12
     and @('regex-automata') 0.4.19
     and has the tables of Unicode 16.0.0.
     The comparisons are in the directory @('validation')
     of the Unicode library, and its file @('README.md') has the results.
     They run the crate as it is, to check the definitions of that library;
     they are not a model of the crate.
     The first match and the captures of the @(':passing') order
     are those of the crate on every text of the comparisons
     when no repetition repeats a part that can match the empty stretch;
     so is the list of the @(':skipping') iteration.")
   (xdoc::h3 "The parts of the crate")
   (xdoc::p
    "The crate @('regex') is built on two others.
     The books here are of its version 1.13.2
     with @('regex-syntax') 0.8.12 and @('regex-automata') 0.4.19,
     built with the default features, and of @('Regex::new'),
     which gives every option of @('RegexBuilder') its default value.")
   (xdoc::ul
    (xdoc::li
     "@('regex-syntax') has the parser of patterns
      (its file @('src/ast/parse.rs')),
      which makes a syntax tree and rejects some patterns;
      the translator of that tree to an intermediate form
      (@('src/hir/translate.rs')), which applies the flags
      and rejects some more;
      the lookup of the names of Unicode classes (@('src/unicode.rs'));
      and the tables of Unicode (@('src/unicode_tables')).
      The abstract syntax and the translation here follow these:
      see @(see regex-translation) for the patterns that are rejected,
      and @(see regex-unicode-classes) for the names.
      The types of the syntax tree (@('src/ast/mod.rs'))
      are mirrored: see @(see regex-syntax-trees).")
    (xdoc::li
     "@('regex-automata') builds an automaton
      from the intermediate form and searches with it.
      It decides which match is found,
      and it rejects a pattern whose automaton is too big.
      How it finds a match is not followed here.
      The methods here (see @(see regex-methods))
      agree with three parts of its source:
      how the matches of a text are listed one after the other
      (the type @('Searcher') of its file @('src/util/iter.rs'));
      that an empty match is not reported
      inside the bytes of a scalar value (@('src/util/empty.rs'));
      and which capture groups it records
      (the function @('add_capture_start')
      of @('src/nfa/thompson/builder.rs')).
      For the word boundaries of the Unicode mode
      it uses the table of the word characters of @('regex-syntax'),
      which is that of the class @('\\w')
      (its file @('src/util/look.rs'));
      it has a copy of the table for when it is built
      without the other, which is the same in the two versions above.")
    (xdoc::li
     "@('regex') itself has the options (its file @('src/builders.rs'))
      and the methods (@('src/regex/string.rs')),
      each of which is a call of @('regex-automata'):
      it asks for the leftmost-first match,
      and for no match that starts or ends
      inside the encoding of a scalar value."))
   (xdoc::p
    "The intermediate form is made with functions
     that change some expressions
     (the file @('src/hir/mod.rs') of @('regex-syntax')):
     a repetition whose two numbers are 0 becomes the empty expression,
     and one whose two numbers are 1 becomes the repeated part;
     a repetition of a part that can match only the empty string
     is repeated at most once;
     an alternation of single characters or of classes becomes one class;
     and a common start of the alternatives of an alternation
     is taken out of it.
     The first of these is why some capture groups are not counted
     (see @(see regex-differential-testing)).
     The translation here makes none of these changes:
     the regular expression that it gives has every part of the pattern.")
   (xdoc::h3 "What the specification still has to add")
   (xdoc::ol
    (xdoc::li
     "The rest of the syntax of patterns.
      The abstract syntax follows the syntax
      that the documentation of the crate gives,
      with the flags as they are written,
      and the translation says which definition of the Unicode library
      each form is under the flags that hold where it is:
      @('m') and @('R') choose the lines,
      @('s') what the dot matches,
      @('U') which repetitions are greedy,
      @('u') the classes and the word boundary of Unicode or of ASCII,
      and @('i') the matching without regard to case;
      and it says which names of properties the crate accepts
      (see @(see regex-unicode-classes)).
      The trees of the crate's own parser,
      the type @('Ast') of @('regex-syntax'), are mirrored
      for a version of it (see @(see regex-syntax-trees)),
      as the trees of rustc are
      (see @(see rust$::rustc-abstract-syntax-trees)),
      and each has its pattern (see @(see regex-syntax-tree-patterns)).
      The concrete syntax has a grammar (see @(see regex-grammar)),
      written from the documentation of the crate;
      the side conditions that say how a text is read,
      as predicates on the trees of the grammar
      (see @(see regex-side-conditions)),
      so that the tree of a text is specified without a parser,
      as it is for Rust (see @(see rust$::syntax-for-tools));
      a parser that returns a tree of the grammar
      (see @(see regex-parser));
      and the pattern of a tree of the grammar
      (see @(see regex-abstraction)),
      with the side conditions that say which trees have none,
      among them the characters that the name of a capture group can have,
      which follow the version of Unicode of the Rust standard library.
      The three are compared with the parser of the crate:
      on which texts are patterns, and on the pattern of each,
      which is that of the tree that the crate makes of the same text.
      The parser is tested against those predicates:
      its tree is the only tree of a text that meets them.
      Three of the theorems that tie these parts are proved:
      the tree that the parser returns for a text
      has the characters of the text
      (see @(see regex-parser-input-decomposition)),
      it is a tree of the grammar
      (see @(see regex-parser-grammar-soundness)),
      and, for a text of Unicode scalar values,
      it meets the side conditions
      (see @(see regex-parser-side-conditions),
      and @(see regex-parser-postconditions) for where the parser stops).
      Still to add are the others:
      that the parser returns a tree if the text has such a tree,
      and that there is at most one;
      and that the pattern of a text is not one
      that the translation rejects for an error of the parser.
      Also still to add are fixtypes that mirror
      the intermediate form of the crate, the type @('Hir'),
      which has the classes as ranges and the flags applied,
      for a comparison with the regular expressions of the translation.")
    (xdoc::li
     "The other methods of the type @('Regex').
      Six are here (see @(see regex-methods)),
      and @('Regex::new') (see @(see regex-construction)).
      Still to add are those that start a search at an offset
      (@('find_at') and the like), @('captures_iter'),
      @('shortest_match'), @('static_captures_len'),
      and the replacement of the matches and the splitting of a text
      at them, which are built on the iteration.")
    (xdoc::li
     "The order of the matches of a repetition
      whose repeated part can match the empty stretch.
      No order of the Unicode library is that of the crate for all of these:
      for @('(?:a*b??)+') in @('ab'), the crate finds
      the match from 0 to 1 and the @(':passing') order the one from 0 to 2.
      On the 320,000 texts of a comparison,
      the crate differs from the @(':passing') order on 78.
      The results of the crate are those of a matcher
      that does not enter a part of the regular expression
      twice at the same position of the text,
      which is how the search of an automaton behaves.
      A definition needs the automaton that the crate builds,
      or a statement of the order that the crate documents;
      and it has to say which version of the crate it is of,
      since issue 779 of the crate counts a difference of this kind
      as a bug.")
    (xdoc::li
     "The search in bytes that need not be UTF-8 (@('regex::bytes'))."))
   (xdoc::h3 "Rules for the books of this directory")
   (xdoc::ul
    (xdoc::li
     "Each definition says which version of the crate it describes;
      whether the behavior conforms to [UTS #18],
      does not conform, or is not specified there;
      which definition of the Unicode library it builds on;
      and where the evidence is:
      the documentation of the crate, a comparison with the crate,
      or its source, by the name of the file and the version.")
    (xdoc::li
     "A statement about what the crate does
      is taken from its documentation first and checked by a comparison,
      and then checked against the source of the crate.
      A statement that only the source supports says so.")
    (xdoc::li
     "Where a definition agrees with one of the Unicode library,
      a theorem says when.")
    (xdoc::li
     "A definition that turns out to be of use beyond the crate,
      and that can be stated without it,
      moves to the Unicode library, with a name.")
    (xdoc::li
     "A theorem that is about another library alone,
      such as the ABNF library,
      is in the book of the library extensions
      (see @(see regex-library-extensions)),
      apart from the theorems about the crate,
      so that it can move to that library."))))
