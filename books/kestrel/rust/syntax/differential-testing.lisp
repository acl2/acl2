; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book only documents the differential tests.
; The scripts, and the ACL2 book that runs the front end on
; the test inputs, are in tests/harness; its README.md has the commands.
; The numbers in the section on results are from 2026-11-23,
; those of the tokenizer against its specification from 2026-11-25,
; those of the kinds of tokens and of the keywords from 2026-12-01,
; those of the parser from 2026-12-08,
; and those of the printer from 2026-12-09:
; update them, with the versions, when the comparison is run again.

(defxdoc+ differential-testing
  :parents (syntax-for-tools)
  :short "How the input format, the lexer, the tokenizer,
          the token-tree builder, and the parser are tested
          against rustc and against the Rust Reference's interpreter."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems about the lexer and the tokenizer
     (see @(see lexer) and @(see tokenizer-correctness))
     relate them to our grammar and its side conditions
     (see @(see grammar) and @(see extra-grammatical-restrictions)).
     That the grammar and the side conditions describe
     the inputs that rustc lexes is not something to prove:
     rustc is the definition of what lexes,
     and it is a program, not a specification.
     So that part is tested,
     by running our lexer, tokenizer, and token-tree builder,
     and rustc, on the same inputs
     and comparing the results.
     A test that finds a disagreement leads to a correction of ours,
     or, where the Reference had led us to the wrong behavior,
     also to an entry in @(see reference-vs-rustc).")
   (xdoc::h3 "What is compared")
   (xdoc::p
    "The comparison is with the lexing stage of rustc alone.
     rustc rejects some inputs while lexing them,
     and others only later, in its parser or after it.
     An input of the first kind, like @('0b12') or @('1e'),
     must fail in our lexer.
     An input of the second kind must lex:
     for example a string literal with a suffix, like @('\"a\"b'),
     or an integer literal too large for every integer type.")
   (xdoc::p
    "To observe that stage,
     we give rustc the input as the arguments of
     a macro that only counts its arguments.
     Then the tokens of the input never reach rustc's parser:
     rustc reports an error exactly when its lexer finds one,
     and otherwise the count says how many tokens the input has.
     The two sides agree on an input if both reject it,
     or if both accept it and count the same number of tokens.
     This comparison does not look at the kinds of the tokens,
     or at where each token starts and ends,
     though a wrong boundary usually changes the count;
     on the inputs that both sides accept,
     the comparison with rustc's lexer, below, does.
     The parser is compared with rustc's parser,
     as described in its own section below.")
   (xdoc::p
    "For the two sides to count the same things,
     the following is done.")
   (xdoc::ul
    (xdoc::li
     "Delimiters.
      rustc's lexer also groups the tokens by their delimiters,
      into token trees:
      it rejects an input whose delimiters do not match,
      and the macro counts a delimited group as one argument.
      On our side this is the token-tree builder
      (see @(see token-tree-builder)), which runs after the tokenizer.
      Since the input is between the parentheses of the macro invocation,
      the builder is given the tokens of the input
      between an opening and a closing parenthesis, as rustc has them.
      If it rejects them, rustc must reject the input,
      and the first error that rustc reports about delimiters
      must be of the kind that the builder reports
      (a closing delimiter of the wrong kind,
      a delimiter that is not closed,
      or a closing delimiter that closes nothing).
      Otherwise, what is counted is the token trees
      that the builder puts between the two parentheses.
      An input like @(') (') closes the parenthesis of the invocation
      and opens another:
      then rustc builds token trees without error
      and rejects the input in a later phase,
      and the builder must accept the tokens too.")
    (xdoc::li
     "Doc comments.
      rustc turns each doc comment into an attribute
      before the macro receives it.
      So on our side an outer doc comment counts as the two tokens
      of @('#[doc = \"...\"]') (the @('#') and the bracketed group),
      and an inner one as the three of @('#![doc = \"...\"]').")
    (xdoc::li
     "What precedes lexing.
      rustc removes a byte order mark from the start of a file,
      skips a shebang there,
      and turns each carriage return followed by a line feed
      into a line feed
      (see @(see input-format)).
      The inputs are placed in the middle of a file,
      where only the last of these applies;
      on our side, the function for that step,
      @(tsee normalize-crlf), is applied to each input before lexing.
      A line feed is added at the end of each input, on both sides,
      so that a line comment at the end of an input
      does not take in the text after it.
      The start of a file is tested with whole files, as said below.")
    (xdoc::li
     "Editions.
      Each input is run in the editions 2021 and 2024, on both sides.
      rustc's two editions differ on the inputs that have
      a reserved guard [SC15]
      (@('##'), or @('#') right before a string literal),
      which only edition 2024 rejects."))
   (xdoc::h3 "Whole files, for the input format")
   (xdoc::p
    "The steps that precede lexing (see @(see input-format))
     apply to a file as a whole,
     so they are tested on whole files, given as bytes,
     which rustc compiles as they are.
     Then rustc's parser and the phases after it see the tokens,
     and most of these files are not valid programs;
     but rustc reports the errors of its lexer before the others.
     So we compare the class of each file:
     its bytes are not valid UTF-8;
     or the lexer rejects it;
     or the delimiters do not match, with the kind of error;
     or none of these,
     which is the case when no error that rustc reports
     is one of its lexer's.")
   (xdoc::p
    "The class of a file shows whether the file starts with a shebang
     only when its first line has an error of the lexer.
     To see it otherwise, some of the files are probes:
     after @('#!') and a text under test,
     they continue in a way that makes rustc show
     whether it removed the first line.
     One kind continues with an inner attribute
     and the definition of a function, on the first line,
     and a call of the function on the next line:
     if the file compiles, the first line is there, as an attribute;
     if rustc does not find the function, the line was removed.
     The other kind continues with an attribute
     and the opening quote of a string that is never closed:
     if the file compiles, the line was removed;
     if rustc reports the string, and the first line holds it,
     the line was not removed.
     Any other outcome says nothing about the shebang.
     On our side, the answer is whether
     @(tsee shebang-length) is 0 for the text of the file.")
   (xdoc::p
    "Some facts about the input format involve more than one file,
     or a difference between two versions of rustc:
     which of the steps rustc does for the file of a module,
     and for a file that @('include!') or @('include_str!') names.
     For these there are cases written by hand,
     each with the result expected of rustc,
     which a script checks.")
   (xdoc::h3 "Kinds of tokens")
   (xdoc::p
    "For the kinds of the tokens, and their boundaries,
     we run rustc's lexer itself, outside the compiler.
     Its first layer is the crate @('rustc_lexer'),
     which gives the kind and the length of each token,
     whitespace and comments included.
     rust-analyzer uses it as the published crate @('ra-ap-rustc_lexer'),
     whose version 0.105.0 has the source files of @('rustc_lexer')
     in rustc 1.87.0.
     A small program runs the inputs through it,
     and then does to its tokens what the layer above it does
     before rustc's parser gets them,
     where that changes the tokens of an input that rustc accepts:
     it joins punctuation characters that no whitespace or comment separates,
     as @('<') and @('=') into @('<='),
     and in edition 2021 it takes alone
     the @('#') of a reserved guard [SC15],
     then lexes again after it.")
   (xdoc::p
    "On each input that rustc and our lexer and tokenizer accept,
     we compare our lexemes with these tokens:
     where each one starts and ends;
     its kind (whitespace; a comment, or a doc comment,
     of each form and style;
     an identifier or a lifetime, raw or not;
     a literal of each kind, with the radix of an integer;
     punctuation; or a delimiter);
     where the suffix of a literal starts;
     and the number of @('#') of a raw string literal.
     A keyword is compared as an identifier,
     since @('rustc_lexer') does not tell them apart.
     The steps of the layer above @('rustc_lexer')
     are written again in the program, not taken from rustc,
     so they are checked:
     on each input that rustc accepts,
     the program must find no error on the tokens,
     and count as many tokens as rustc.")
   (xdoc::h3 "Keywords")
   (xdoc::p
    "rustc tells a keyword from an identifier with its table of symbols,
     whose first entries are the keywords, in groups,
     and with predicates on the positions of the entries,
     which take the edition.
     For each word of the table of rustc 1.87.0
     that has the form of an identifier
     (the keywords, and about 2,100 other symbols),
     and in each edition,
     we compare the token that our tokenizer makes of the word,
     and of the word after @('r#'),
     and the class of the word in our tables (see @(see keywords)),
     with the class that the table and its predicates give the word,
     and with what rustc does:
     rustc accepts the word as the name of a function
     exactly when it is not a keyword,
     and after @('r#') exactly when it can be a raw identifier [SC5].
     The script that reads the table first checks
     that the predicates are those of rustc 1.87.0.")
   (xdoc::h3 "The parser")
   (xdoc::p
    "The parser is compared with rustc's parser,
     on whether each input is accepted as a construct of a given kind.
     rustc's parser can be observed alone with the released compiler:
     an item with the attribute @('#[cfg(any())]') is parsed
     and then removed, before macro expansion, name resolution,
     and the check of the abstract syntax tree that follows the parser.
     So the only errors are those of the parser,
     and those of the check of unstable features
     that rustc makes on all the code that it parsed:
     @('dyn* Tr') and @('impl const Tr') are rejected there,
     while @('impl') without bounds, @('safe fn()'),
     and the pattern @('box x'), which later checks reject,
     are accepted.")
   (xdoc::p
    "Each input goes in a place where rustc reads one kind of construct:
     as the type of a type alias (@('type T = ...;')),
     after @('*const') in a type alias,
     where a type cannot have bounds (@('type T = *const ...;')),
     as the generic parameters of a function (@('fn f ... () {}')),
     as the where clause of a function (@('fn f() ... {}')),
     as the pattern of a match arm,
     where a pattern can have alternatives at the top
     (@('fn f() { match x { ... => {} } }')),
     as the pattern of a let statement, where it cannot
     (@('fn f() { let ...; }')),
     as the expression of a constant item (@('const C: () = ...;')),
     as the statements of the body of a function (@('fn f() { ... }')),
     and as the items of a module, of a trait, of an implementation,
     and of an extern block
     (@('mod m { ... }'), @('trait T { ... }'), @('impl T { ... }'),
     and @('extern \"C\" { ... }')).
     The places are chosen so that the text after the input
     cannot continue the construct,
     and the inputs so that nothing else in the item
     can take what the input has after the construct:
     but for the statements and the items, which are in braces,
     they have no @(';') outside delimiters,
     the inputs of types have no @('where'),
     which a type alias may have after its type,
     the inputs of the match arm have no @('=>') or @('if')
     outside delimiters, and do not start with @('#'),
     which would start an attribute of the arm,
     and those of the let statement have no @('='), @(':'), or @('else')
     outside delimiters.
     Our parser parses the input as the construct of its place,
     from the token trees of the input alone,
     and accepts it when it uses all the trees;
     it parses the statements as a block, and the items as a crate.")
   (xdoc::p
    "rustc's parser also reports each lifetime and each label
     whose name is a keyword of the edition.
     Our parser does not depend on the edition:
     the entry points of the parser look for such lifetimes and labels
     in the tree that the parser returns
     (see @(see reserved-lifetimes)).
     The tests do the same on each tree,
     and take the input as rejected when the tree has one.")
   (xdoc::p
    "Our parser does not depend on the version of Rust either:
     it reads what rustc 1.87.0 or rustc 1.100.0 accepts,
     and the entry points of the parser reject the constructs
     that the version, in the edition, does not allow
     (see @(see version-restrictions)).
     The tests run the inputs through each version of rustc,
     in each edition, and through our parser,
     with the same check of the version on each tree.")
   (xdoc::p
    "On each tree that our parser returns,
     the tests also run the checks of the specification of parsing
     that the test book of the parser runs:
     the tokens of the tree glue to the input,
     and the token trees that the tree holds,
     such as the argument of a macro invocation,
     are those of the input
     (see @(see token-gluing));
     the tree is grammatical (see @(see grammaticality)),
     followed by what follows the input in its place;
     the parser returns the same tree, modulo node information,
     from the tree's own token trees;
     and the derivation of the tree matches the grammar
     (see @(see abstract-syntax-derivations)).")
   (xdoc::p
    "The same inputs test the printers,
     which are not compared with rustc:
     what a print is has a definition that can be run
     (see @(see token-tree-printer) and @(see printer)).
     The tokens of each input are printed,
     which checks that the text has them as its tokens;
     the tokens of each tree that the parser returns are printed,
     and the parser must return the same tree,
     modulo node information, from the text;
     and each crate is printed, which checks that the text
     is a print of the crate and parses to it.
     Each source file that parses must be printed as its own bytes,
     and its text must be a print of its crate.")
   (xdoc::h3 "Oracles")
   (xdoc::p
    "The authority is rustc, at the versions that the library follows:
     1.87.0 for the lexer and the tokenizer (see @(see grammar)),
     and 1.87.0 and 1.100.0 for the parser (see @(see rust::versions)).
     We use the released compiler, as described above,
     and, for the kinds of the tokens, the first layer of its lexer.
     Other projects call the whole of rustc's lexer
     inside their own process,
     through rustc's internal interfaces,
     which need a nightly compiler;
     we have not done that.")
   (xdoc::p
    "A second oracle is the interpreter of the Rust Reference's grammar,
     which exists for the Reference's version for Rust 1.100.0
     (see @(see related-lexer-descriptions)).
     It gives, for each token, where it starts and ends
     and the rule that it matches;
     so against it we also compare the boundaries of the tokens.
     Its grammar has no editions, and corresponds to edition 2024.
     Since it describes a later version of Rust than our lexer's,
     we also run rustc 1.100.0 on the inputs,
     to see where the two versions of rustc differ.")
   (xdoc::p
    "The crate @('rustc_lexer') is not an oracle of which inputs lex:
     it accepts inputs that rustc's lexing stage as a whole rejects,
     since it marks many errors on its tokens
     and leaves the rejection to the layer above it.
     So its tokens are compared only on inputs that rustc accepts.
     And the crate @('proc-macro2') is not an oracle at all:
     it has a lexer of its own,
     which accepts some suffixes and exponents that rustc rejects.")
   (xdoc::h3 "Inputs")
   (xdoc::ul
    (xdoc::li
     "Short inputs, generated in categories.
      Most categories are all the strings, up to some length,
      over a small alphabet chosen for one area of the lexical grammar:
      for instance, for number literals,
      all the strings of up to five characters over
      @('1'), @('0'), @('.'), @('e'), @('+'), @('_'),
      @('a'), @('b'), and @('x').
      Other categories combine chosen pieces
      (a literal of each kind, a suffix, and something right after it),
      or list single cases.
      For the token-tree builder,
      one category is all the strings of up to five characters
      over the six delimiters and @('a').
      One more category is the 1,479 strings, written by hand,
      on which lexeywan compares its implementation of rustc's lexer
      with rustc (see @(see related-lexer-descriptions)).
      There are about 226,000 such inputs.")
    (xdoc::li
     "Short inputs for the parser, generated in categories,
      each for one of the places above.
      Most categories are all the sequences, up to some length,
      over a small alphabet of tokens, or of pieces of a few tokens,
      chosen for one area of the syntactic grammar:
      for instance, for reference types,
      all the sequences of up to five of
      @('&'), @('&&'), @(''a'), @('mut'), @('a'), and @('+').
      Sequences whose delimiters do not match are left out.
      Other categories are the types made from a few atoms and bounds
      with the type constructors, to two levels;
      lists of chosen generic parameters and items of where clauses;
      macro invocations with paths of each kind,
      in a type and in two places of expressions in a type
      (the length of an array type, and a block in generic arguments),
      and in a pattern;
      the fields of struct patterns, alone and in pairs;
      numbers with suffixes, in the places of literals in patterns;
      lists of chosen expressions, statements, and items of every kind;
      lifetimes and labels of 26 names, among them keywords,
      in each place where the grammar has a lifetime or a label,
      and in the token trees of macro invocations and attributes;
      lifetimes, labels, and identifiers written in forms
      that are not in Unicode Normalization Form C,
      alone and with another spelling of the same name;
      and the cases of the test book of the parser.
      The categories of types whose pieces can make a type with bounds
      are given in both places of types,
      and the categories of patterns in both places of patterns.
      There are about 770,000 such inputs.")
    (xdoc::li
     "Whole files, generated, for the input format: about 31,000.
      The probes for the shebang have, as the text under test,
      every sequence of up to two pieces out of 39
      (whitespace characters, comments of each kind,
      and other characters),
      and every sequence of three pieces out of 12 of them;
      some also have something before the @('#!'),
      such as a byte order mark or a space.
      Other files are @('#!') followed by each string
      of up to four characters over a small alphabet.
      For UTF-8, the files have, in a comment,
      each sequence of up to three bytes out of 25,
      chosen at the ends of the ranges
      that matter in the encoding,
      and some sequences of four bytes.")
    (xdoc::li
     "Source files of published crates,
      taken from a local cargo registry.
      For the parser, each is given as the items of a module,
      which is what a source file is.")
    (xdoc::li
     "Cases transcribed from the tests of rustc 1.87.0.
      These are in the certified test books of this library,
      in the directory @('tests'),
      with the result that rustc gives for each."))
   (xdoc::h3 "The lexer and the tokenizer against their specifications")
   (xdoc::p
    "The same inputs serve a second purpose,
     which does not involve rustc.
     The results of the lexer are proved to satisfy
     the specification @(tsee lexing-okp)
     (see @(tsee lexing-okp-of-lexemize-rust)).
     The tests check the same on each input that lexes,
     by running the specification:
     every conjunct of it that can be executed,
     which is all of them but maximal munch,
     must hold of the CSTs that the lexer returns.")
   (xdoc::p
    "The tokenizer is checked in the same way,
     against what is proved of it (see @(see tokenizer-correctness)).
     The lexer accepts two kinds of input that the tokenizer rejects:
     one with a raw identifier or a raw lifetime
     that has an excluded name [SC5],
     and, in edition 2024, one with a reserved guard [SC15].
     So on each input that lexes,
     the tokenizer, applied to the CSTs that the lexer returns,
     must fail exactly when those CSTs do not satisfy
     @(tsee tokenization-conditions-okp).
     And the token that it makes of each lexeme
     must be a keyword token exactly when
     the lexeme is a keyword of the edition [SC6]
     (see @(tsee keyword-lexeme-cst-p)).")
   (xdoc::h3 "The lexemes against the text")
   (xdoc::p
    "A third use of the inputs is for the tokenizer,
     and does not involve rustc either.
     A source unit must give back its text from its lexemes
     (see @(see source-units)):
     each lexeme, from its own components,
     has the code points that are at its span.
     This is proved of every source unit that is made
     (see @(tsee lexeme-text-of-abs-lexeme)
     and @(tsee source-unit-from-source-text)).
     The tests also check it, by running the predicate
     (see @(tsee lexeme+span-list-tiles-p)),
     on each input that lexes and tokenizes,
     and on the source units made of the whole files.
     The token boundaries that are compared
     with the Reference's interpreter are the spans of the tokens.")
   (xdoc::h3 "How to run the tests")
   (xdoc::p
    "The scripts are in the directory @('tests/harness') of this library,
     with a @('README.md') that gives the commands.
     The ACL2 side is the book @('tests/harness/driver'),
     which reads a file of inputs,
     runs the input layer (for whole files),
     the lexer, the tokenizer, the token-tree builder,
     and, for the inputs of the parser, the parser on each,
     and writes a file of results.
     The inputs and the results are not in the repository:
     the scripts generate them,
     and keep the results of rustc from one run to the next,
     so that after a change to the lexer
     only the ACL2 side runs again, which takes seconds.")
   (xdoc::h3 "Results")
   (xdoc::p
    "At this time of writing, on the 225,746 short inputs:")
   (xdoc::ul
    (xdoc::li
     "Our lexer, tokenizer, and token-tree builder
      agree with rustc 1.87.0 in its version of Rust,
      and with rustc 1.100.0 in its version,
      in each of the two editions,
      on all the inputs.
      Of these, 12,554 are about the non-ASCII characters of identifiers:
      5,610 code points, each alone and after a letter,
      and chosen characters in every place
      that has the form of an identifier, and after number literals.
      On the 23,386 inputs where the builder reports an error,
      rustc 1.87.0's first error about delimiters is of the same kind;
      rustc 1.100.0's is on all but 5,922 of them (see below).")
    (xdoc::li
     "On the 145,501 inputs that rustc and our lexer and tokenizer accept
      in edition 2021, and the 143,701 in edition 2024,
      our lexemes are the tokens of rustc's lexer,
      with the same boundaries, kinds, suffixes, and numbers of @('#'):
      492,384 lexemes in edition 2021 and 482,709 in edition 2024.
      On each input that rustc accepts,
      the program around @('rustc_lexer') finds no error
      and counts as rustc does.")
    (xdoc::li
     "The CSTs of the 169,058 inputs that lex
      in the version of Unicode of rustc 1.87.0,
      and of the 169,365 that lex in that of rustc 1.100.0,
      satisfy the executable conjuncts of the specification,
      in that version of Unicode.")
    (xdoc::li
     "Of those inputs, the tokenizer rejects
      61 in edition 2021 and 1,861 in edition 2024,
      in each version of Rust.
      They are exactly the inputs whose CSTs do not satisfy
      the conditions that tokenization checks:
      61 with a raw identifier or a raw lifetime
      that has an excluded name, in both editions,
      and 1,800 more with a reserved guard, in edition 2024.
      The keyword tokens that the tokenizer makes
      are exactly the lexemes that are keywords of the edition.")
    (xdoc::li
     "The lexemes of the inputs that lex and tokenize,
      168,997 in edition 2021 and 167,197 in edition 2024
      in rustc 1.87.0,
      and 169,304 and 167,504 in rustc 1.100.0,
      give back the text of the input, each lexeme at its span.")
    (xdoc::li
     "rustc 1.100.0 accepts the same inputs as rustc 1.87.0,
      with the same counts,
      but for the 307 that have, in an identifier,
      a character that Unicode 17 added
      to the characters of identifiers;
      rustc 1.87.0 uses Unicode 16.
      Our lexer, in the two versions of Rust,
      differs on exactly those 307 inputs.
      The two differ in the errors that they report about delimiters,
      on 7,036 inputs:
      where closing delimiters of the wrong kind
      are followed, further on, by a closing delimiter that closes nothing,
      rustc 1.87.0 reports all these errors, in that order,
      and rustc 1.100.0 leaves out some of the first ones.
      On 5,922 of those inputs it reports only the last one.
      Our builder reports the first error, as rustc 1.87.0 does.")
    (xdoc::li
     "The Reference's interpreter agrees with rustc 1.100.0
      on all the inputs but 419.
      One is @('/*!/*/') (see @(see reference-vs-rustc)).
      The other 418 have, in an identifier,
      a character that Unicode 18 added to the characters of identifiers:
      the interpreter takes those characters
      from the crate @('unicode-ident'),
      whose version in our build of the interpreter, 1.0.27,
      has more of them than rustc 1.100.0.")
    (xdoc::li
     "Our lexer, in rustc 1.100.0,
      puts the boundaries of the tokens
      where the Reference's interpreter does,
      on all the inputs but 419:
      @('/*!/*/'), which our lexer rejects, as rustc does,
      and the 418 inputs above
      that have, in an identifier,
      a character that Unicode 18 added.
      We have checked, with the Unicode library,
      that the characters of those inputs are the ones
      that have the properties @('XID_Start') or @('XID_Continue')
      in Unicode 18 and not in Unicode 17."))
   (xdoc::p
    "On 495 source files, of 300 to 12,000 bytes each,
     36 of them with block doc comments,
     our tokenizer and rustc 1.87.0, in edition 2021,
     count the same number of tokens in every file,
     and our builder accepts the tokens of every file:
     about 285,000 tokens, in about 40,700 delimited groups.
     The lexemes of every file give back its text,
     and they are the tokens of rustc's lexer,
     with the same boundaries and kinds:
     410,223 lexemes, among them 7,305 doc comments.")
   (xdoc::p
    "For the 65 keywords of the table of rustc 1.87.0
     that have the form of an identifier,
     and the 2,118 other symbols of the table that do,
     in each of the two editions,
     our tokenizer and our tables agree with the table of rustc
     and with rustc itself.
     The table has eight weak keywords that our tables do not have:
     @('auto'), @('builtin'), @('catch'), @('contract_ensures'),
     @('contract_requires'), @('default'), @('reuse'), and @('yeet').
     They serve unstable features or rustc itself,
     the Reference does not list them,
     and rustc's lexer, like ours, takes them as identifiers.")
   (xdoc::p
    "On the 31,120 generated whole files, for the input format:")
   (xdoc::ul
    (xdoc::li
     "Our front end and rustc 1.87.0, in each of the two editions,
      put every file in the same class:
      16,170 files are not valid UTF-8,
      3,523 have an error of the lexer,
      1,497 have a delimiter that is not closed,
      and 9,930 have none of these.
      The 11,427 files of the last two classes are made into source units,
      each of which is well-formed.")
    (xdoc::li
     "Of the 7,194 probes for the shebang,
      3,343 have an outcome in rustc 1.87.0 that tells
      whether rustc took the first line as a shebang:
      it did in 2,002 and it did not in 1,341.
      On each of them @(tsee shebang-length) says the same.")
    (xdoc::li
     "rustc 1.100.0 reports the same errors as rustc 1.87.0
      on every one of these files."))
   (xdoc::p
    "On the 1,479 files made of the inputs of lexeywan,
     some of which start with a byte order mark, a shebang,
     or a frontmatter,
     our front end and rustc 1.87.0, in each of the two editions,
     put every file in the same class,
     except 11 files with an identifier that has an emoji,
     on which rustc does not tell:
     it reports such an identifier only once the file is parsed,
     and these files do not parse.
     rustc 1.100.0 puts 42 of the files in another class
     than our front end:
     they start with dashes, which rustc 1.100.0 reads as a frontmatter,
     and our front end, as rustc 1.87.0, as tokens
     (see @(see input-format));
     both versions reject these files.")
   (xdoc::p
    "The 168 cases written by hand come out as expected
     in rustc 1.87.0 and in rustc 1.100.0.
     Ten of them have a different result in the two versions,
     for two reasons (see @(see input-format)):
     a shebang in a file that @('include!') reads
     as an expression or as statements,
     which only rustc 1.87.0 skips;
     and three dashes at the start of a file,
     which rustc 1.87.0 lexes as three tokens
     and rustc 1.100.0 as the start of a frontmatter,
     a feature that it then rejects as unstable.
     In the second case both versions reject the file,
     with different errors.")
   (xdoc::p
    "On the 771,593 inputs of the parser,
     490 of which are source files of published crates,
     in each of the two editions:")
   (xdoc::ul
    (xdoc::li
     "Our parser and rustc 1.87.0 agree on all the inputs but 343,
      which rustc accepts and our parser rejects.
      All of them have the syntax of unstable features,
      which rustc's parser accepts, some with a warning,
      and a later check rejects:
      288 are patterns with @('box'), as in @('box x'),
      or with @('mut ref') before the name of a field of a struct pattern,
      as in @('S { mut ref x }');
      29 have @('default') before an item, as in @('default fn f() {}'),
      one of them a source file;
      12 have a type in an extern block;
      6 an auto trait; 4 a trait alias; 2 a @('macro') definition;
      and one each a @('static') closure and a @('try') block.")
    (xdoc::li
     "Our parser and rustc 1.100.0 agree on all the inputs but 54,
      which rustc accepts and our parser rejects:
      those of the 343 that rustc 1.100.0 accepts too,
      which are all but the patterns and the @('static') closure.")
    (xdoc::li
     "The check of the version rejects 120 inputs in rustc 1.87.0,
      in each edition, which have let chains or a @('let') in a guard;
      and 795 inputs in rustc 1.100.0 in the edition 2021,
      and 778 in the edition 2024,
      which have constructs of rustc 1.87.0
      that rustc 1.100.0 does not allow,
      such as @('where T = U') and @('S { 0 }'),
      and, in the edition 2021, let chains.")
    (xdoc::li
     "In rustc 1.87.0, both accept 47,650 of the inputs
      in the edition 2021:
      8,965 types where bounds are allowed,
      6,803 types where they are not,
      1,402 lists of generic parameters,
      2,082 where clauses,
      1,792 patterns of match arms,
      1,641 patterns of let statements,
      10,382 expressions,
      11,315 lists of statements,
      2,723 lists of items of a module,
      among them 489 of the 490 source files,
      216 lists of items of a trait, as many of an implementation,
      and 113 of an extern block.
      In rustc 1.100.0, both accept 46,975 of them,
      among them the same 489 source files.
      On each of them, the checks of the specification hold.")
    (xdoc::li
     "Of the 5,382 inputs with lifetimes and labels of chosen names,
      rustc and our parser accept 2,474 in the edition 2021
      and 2,136 in the edition 2024;
      the check of reserved names rejects 2,516 and 2,854,
      and the parser the other 392, in both editions.")
    (xdoc::li
     "Of the 1,080 inputs with lifetimes, labels, and identifiers
      written in forms that are not in Normalization Form C,
      or with two spellings of the same name,
      rustc and our parser accept the same 1,054,
      in each edition and each version.
      Whether an input is accepted does not show the names,
      but rustc's tree does:
      on each of these inputs, our tree, mapped to the shape of the tree
      of each version, is rustc's,
      in which the names of lifetimes and labels are as written
      in rustc 1.87.0 and in NFC in rustc 1.100.0,
      and the names of identifiers are in NFC in both versions.")
    (xdoc::li
     "In the edition 2024, both accept 47,306 of the inputs
      in rustc 1.87.0, and 46,648 in rustc 1.100.0.
      The inputs that both accept in the edition 2021 only,
      344 in each version,
      have @('gen') as an identifier,
      as two of the source files do,
      or @(''gen') as a lifetime or a label:
      @('gen') is a keyword in the edition 2024.
      The inputs that both accept in the edition 2024 only,
      17 in rustc 1.100.0, have let chains.")
    (xdoc::li
     "The tokens of every input are printed,
      in each edition and each version:
      their plain print has them as its tokens.
      The tokens of every tree that the parser returns are printed,
      and the parser returns the same tree from the text;
      every crate without a reserved lifetime or label,
      and without a construct that the version does not allow,
      is printed.")
    (xdoc::li
     "Each source file that parses,
      489 in the edition 2021 and 487 in the edition 2024,
      in each version,
      is printed as its own bytes:
      the files have 58,355 lines in all,
      and 16 of them have carriage returns before their line feeds.
      The text of each is a print of its crate,
      and its crate alone is printed as a text that parses to it."))
   (xdoc::h3 "Limits")
   (xdoc::p
    "These tests are evidence, not proof:
     they say nothing about inputs unlike the ones tried.
     When both sides reject an input,
     they may do so for different reasons,
     and the comparison does not see that.
     The kinds and the boundaries of the tokens are compared
     with the first layer of rustc's lexer,
     with the steps above it written again,
     and those steps are checked only through the number of tokens.
     The values of literals and the names of identifiers
     are not compared there,
     but in the trees of the parser's inputs (see below).
     On the generated whole files, for the input format,
     the comparison sees less:
     the class of the file,
     and the shebang where a probe's outcome tells.
     And the tests do not take the place of
     the proof that the lexer satisfies its specification
     (see @(see lexer-maximal-munch)),
     since the specification includes maximal munch,
     which they do not check.
     For the parser, the comparison is on whether an input is accepted.
     Whether our tree groups the tokens as rustc's tree does
     is compared with rustc's own trees:
     on the inputs that both parsers accept, and on whole source files,
     our trees, mapped to the shape of the tree of each version
     (see @(see rustc-abstract-syntax-mapping)
     and @(see rustc100-abstract-syntax-mapping)),
     are compared with the trees that rustc writes,
     modulo node information.")))
