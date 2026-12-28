# Differential tests of the books for the crate regex

These files compare the translation of patterns, the methods
and the patterns of syntax trees
(the books `abstract-syntax`, `unicode-classes`, `translation`,
`methods`, `syntax-trees` and `syntax-tree-patterns`
in `kestrel/rust/crates/regex`) with the crate `regex` itself:
on random patterns and random texts,
on patterns and texts from files of tests,
on the names of Unicode classes,
and on the Perl classes and the matching without regard to case.
They also compare the grammar of the patterns (the book `grammar`),
the parser of the patterns (the book `parser`)
and the pattern of each text (the book `abstraction`)
with the parser of the crate,
and the function for `Regex::new` (the book `construction`)
with `Regex::new`.
One book does not run the crate: it compares the parser of the patterns
with the side conditions of the grammar that say how a text is read
(the book `side-conditions`).
The xdoc topic `rust::regex-differential-testing` says what is compared
and what was found; this file says how to run the comparison.

## The files

- `regex-driver`: the program that runs the crate.
  Its file `src/main.rs` makes the patterns and asks the crate;
  its file `src/tree.rs` writes the syntax tree
  that the parser of the crate `regex-syntax` makes of a pattern;
  its file `src/texts.rs` makes random texts
  and asks that parser whether each is a pattern,
  and which syntax tree it makes of it,
  and `Regex::new` what it does with it.
- `driver.lisp`: the ACL2 book that compares.
- `tree-reader.lisp`: the ACL2 book that reads a syntax tree
  that the program wrote into a value of the fixtypes
  of the book `syntax-trees`; `driver.lisp` includes it.
- `grammar-recognizer.lisp`: the ACL2 book that says
  whether a text has a tree under the grammar of the patterns,
  writes random texts made from the rules of the grammar,
  and compares with what the parser of the crate says.
- `parser-comparison.lisp`: the ACL2 book that compares
  the parser of the patterns with the parser of the crate,
  and with the book before it.
- `abstraction-comparison.lisp`: the ACL2 book that compares
  the pattern of each text with the pattern of the syntax tree
  that the parser of the crate makes of the text.
- `construction-comparison.lisp`: the ACL2 book that compares
  the function for `Regex::new` with `Regex::new`,
  on which texts it accepts.
- `side-conditions-comparison.lisp`: the ACL2 book that makes
  all the trees of a short text under the grammar of the patterns,
  and checks that the tree that the parser of the patterns returns
  is the only one of them that meets the side conditions.
- `toml-cases.py`: the script that turns files of tests in TOML
  into a file of patterns and texts for the program.
- `syntax-cases.toml`: tests whose patterns have every form
  that the parser of the crate reads, and texts at the edges
  of the rules of the grammar and of its side conditions.

## Requirements

- cargo, with access to crates.io when building.
  `regex-driver/Cargo.toml` asks for the version 1.13.2 of the crate
  and for the version 0.8.12 of `regex-syntax`, on which it is built,
  and `regex-driver/Cargo.lock` pins the other crates that it uses.
- ACL2, with the books `driver`, `grammar-recognizer`,
  `parser-comparison`, `abstraction-comparison`,
  `construction-comparison` and `side-conditions-comparison`
  of `kestrel/rust/crates/regex/tests/harness` certified.
- For the patterns from files of tests, Python 3.11 or later
  (the script uses the module `tomllib`).

## The data directory

The cases are not in the repository: the driver generates them.
Choose a directory for them outside the books.
The shell commands below call it `$DATA`,
and the ACL2 command writes its full path as `/data`
(ACL2 does not expand shell variables).

    export DATA=/path/to/the/data/directory

## Random patterns: running the crate

    cd regex-driver
    cargo run --release -- 16.0.0 1 10000 > $DATA/regex-cases.lsp

The arguments are the version of Unicode of the tables of the crate
(the program stops if the crate has other tables),
a seed for the pseudorandom choices, and the number of patterns.
The file has, for each pattern, a comment line with the pattern
as it was given to the crate, and one ACL2 object
with the pattern in a notation of its abstract syntax,
the syntax tree that the parser of `regex-syntax` makes of the pattern,
what the method `capture_names` of the crate gives,
and what its methods `is_match`, `find`, `find_iter` and `captures`
returned for eight texts, with the offsets in bytes:
the comment at the start of `regex-driver/src/main.rs` has the details,
and the one at the start of `regex-driver/src/tree.rs`
has the notation of the trees.
The program prints, on the standard error,
how many of the patterns the crate rejected,
how many clear the flag `u` and how many of those the crate rejected,
how many set the flag `i`,
how many have a Unicode class and how many of those the crate rejected,
and, for each of six things for which the crate rejects a pattern
(the type `Fault` of `regex-driver/src/main.rs`),
how many patterns were given it and how many of those the crate rejected.
For a pattern that the crate rejects, the file says
whether the error is a syntax error
or that the compiled pattern is too big.
The program also prints how many patterns the parser of `regex-syntax`
rejected and how many its translator rejected,
by the kind of the error;
how many patterns `Regex::new` rejected with a syntax error
without the parser or the translator rejecting them,
or the other way round, which should be none;
and which variants of the enums of the syntax tree
were in no tree that it wrote.
`cargo run` leaves a directory `regex-driver/target`,
which git ignores.

## Random patterns: comparing

In ACL2, in this directory:

    (include-book "driver")
    (in-package "RUST")
    (regex-harness-compare (unicode::version-v16.0.0)
                           "/data/regex-cases.lsp"
                           state)

The version is that of the tables of the crate.
The function prints the first twenty differences, and then the numbers.
The first lines are about the syntax trees of the crate:
how many patterns have one;
for how many of them the pattern of the tree
(the function `regex-ast-ast-to-pattern`)
is the pattern that the program wrote, and for how many it is not;
how many trees have a concatenation, an alternation
or a union of items of fewer than two elements;
how many have capture groups whose numbers are not those from 1;
how many are nested deeper than the limit of the crate;
and how many patterns were given as a text
that the parser of the crate rejects, which are not compared.
The other lines are, in this order:
the patterns that the crate rejects with a syntax error,
with and without a translation;
those that it rejects as too big, with and without a translation
(the translation does not look at the size, so they should have one);
the patterns that the crate accepts and that have no translation;
those for which the crate reports names of capture groups
that are not those of the function `regex-capture-names`,
and those for which they are those names
and fewer than the capture groups of the pattern;
then, apart for the patterns in which no repetition repeats a part
that can match the empty string and for the others,
the patterns, the texts, the texts on which the match of `find`
or the matches of `find_iter` differ,
and those on which only the result of `captures` differs;
and, for all these texts together, those on which
the result of `is_match` differs and those on which
the start of the match of `find` differs.
The comparison of 10,000 patterns takes some three minutes.

## Patterns and texts from files of tests

The program can be given patterns as texts.
The script `toml-cases.py` makes the file of them
from files of tests in TOML: tables `[[test]]`
with a pattern (`regex`) and a text (`haystack`).
That is the form of the tests of the crate `regex` itself,
which cargo keeps under its registry once the program is built
(`~/.cargo/registry/src/*/regex-1.13.2/testdata`),
and of the file `syntax-cases.toml` of this directory.
The script takes the patterns and the texts only,
not what a test says that the result should be;
the comment at its start says which options of a test it reads.
With `$TESTDATA` for the directory of the tests of the crate:

    python3 toml-cases.py $TESTDATA > $DATA/regex-crate-cases.txt
    python3 toml-cases.py syntax-cases.toml > $DATA/regex-syntax-cases.txt
    cd regex-driver
    cargo run --release -- 16.0.0 cases $DATA/regex-crate-cases.txt \
      > $DATA/regex-crate-cases.lsp
    cargo run --release -- 16.0.0 cases $DATA/regex-syntax-cases.txt \
      > $DATA/regex-syntax-cases.lsp

and then `regex-harness-compare` on each of the two files as above.
The script prints how many tests, patterns and texts it read,
and how many texts it left out because they are not UTF-8.
For these patterns the program has no pattern of its own:
the comparison is of the pattern of the syntax tree of the crate,
and a pattern that the parser of the crate rejects is counted
and not compared.
The steps take a few seconds.

## The names of Unicode classes

The names are those of the files of aliases of Unicode,
which a book of the Unicode library writes.  In ACL2:

    (include-book "kestrel/unicode/validation/compare-regex-properties" :dir :system)
    (unicode::write-regex-property-names (unicode::version-v16.0.0)
                                         "/data/regex-names.txt"
                                         state)

Each line of the file has a name, or the name of a property,
a tab and the name of a value.  Then, with the crate:

    cd regex-driver
    cargo run --release -- 16.0.0 names \
      < $DATA/regex-names.txt > $DATA/regex-sets.lsp

The program makes three Unicode classes for each line
and for each of 40 more names,
and writes whether the crate accepts each class
and the scalar values that the class matches;
on the standard error it prints how many classes the crate accepted.
The comparison is the same function, in ACL2, in this directory:

    (include-book "driver")
    (in-package "RUST")
    (regex-harness-compare (unicode::version-v16.0.0)
                           "/data/regex-sets.lsp"
                           state)

The line before the last that it prints has the classes
with the same scalar values as the class of the translation,
and the others.  The two steps take about a minute.

## The names that the crate has

The same comparison can be made of the names of the crate's own tables.
The source of the crate `regex-syntax`, which cargo keeps
under its registry once the program is built,
has them in two files of its directory `src/unicode_tables`.
With `$TABLES` for that directory
(`~/.cargo/registry/src/*/regex-syntax-0.8.12/src/unicode_tables`):

    cd regex-driver
    cargo run --release -- 16.0.0 keys \
      $TABLES/property_names.rs $TABLES/property_values.rs \
      > $DATA/regex-keys.txt
    cargo run --release -- 16.0.0 names \
      < $DATA/regex-keys.txt > $DATA/regex-key-sets.lsp

and then `regex-harness-compare` on `/data/regex-key-sets.lsp` as above.
The file of names has every key of a property, alone and with a value;
every key of a value of `General_Category` and of `Script`, alone;
and every key of a value with every key of its property,
and with one key of each other property that has values.

## The Perl classes and the matching without regard to case

    cd regex-driver
    cargo run --release -- 16.0.0 tables > $DATA/regex-tables.lsp

The file has the scalar values of the classes `\d`, `\s` and `\w`;
the list of the scalar values that have others
to which they are equal under the simple case folding
of `regex-syntax`; and, for each of those,
the scalar values that its literal matches under the flag `i`.
Then `regex-harness-compare` on `/data/regex-tables.lsp` as above.
The last line that it prints says whether the list
is that of the code points that the Unicode library has
as having case variants; the line before it has the classes.
These two steps take a few seconds.

## The grammar, the parser, the patterns of the texts and Regex::new

The book `grammar-recognizer.lisp` says whether a text has a tree
under the grammar, with the side conditions that the comment
at its start lists.  The program says, for each text of a file
or for random texts, whether the parser of the crate accepts it,
and if not the kind of the error.
The texts come from four places.

Random texts that the program makes from parts of patterns
(the comment at the start of `regex-driver/src/texts.rs`
says which), with a seed and a count:

    cd regex-driver
    cargo run --release -- 16.0.0 texts 1 200000 \
      > $DATA/regex-texts-seed1.lsp

Random texts that the book makes from the rules of the grammar.
In ACL2, in this directory, with a seed and a count:

    (include-book "grammar-recognizer")
    (in-package "RUST")
    (regex-harness-grammar-sentences
     1 200000 "/data/regex-sentences-seed1.txt" state)

and then the program on that file:

    cargo run --release -- 16.0.0 verdicts $DATA/regex-sentences-seed1.txt \
      > $DATA/regex-sentences-seed1.lsp

The patterns of the tests of the crate and those of `syntax-cases.toml`,
from the two files that `toml-cases.py` wrote (see above),
of which the program takes the patterns and leaves the texts:

    cargo run --release -- 16.0.0 verdicts $DATA/regex-crate-cases.txt \
      > $DATA/regex-crate-verdicts.lsp
    cargo run --release -- 16.0.0 verdicts $DATA/regex-syntax-cases.txt \
      > $DATA/regex-syntax-verdicts.lsp

Then, in ACL2 as above, for each of the files that the program wrote:

    (regex-harness-grammar-compare "/data/regex-texts-seed1.lsp" state)

It prints a line for each text that is an error of the grammar:
one that the parser of the crate accepts and that has no tree,
or one that has a tree and that the parser rejects
with an error that is not of a side condition.
Then it prints how many texts it found of each kind.
Writing 200,000 texts takes a few seconds,
and comparing them less than a minute.

The book `parser-comparison.lisp` reads the same files.
In ACL2, in this directory:

    (include-book "parser-comparison")
    (in-package "RUST")
    (regex-harness-parser-compare "/data/regex-texts-seed1.lsp" state)

It prints a line for each text that is an error of the parser:
one that the parser of the crate accepts and that is not parsed,
one that is parsed and that the parser of the crate rejects
with an error that is not of a side condition,
one whose tree is not a tree of the grammar for the text,
or one on which the parser and the book `grammar-recognizer.lisp`
do not agree.  Then it prints the numbers.
Comparing 200,000 texts takes about a minute.

The book `abstraction-comparison.lisp` reads files with the same texts
and, for each text that the parser of the crate accepts,
the syntax tree that the parser makes of it
and what `Regex::new` does with it.
The program writes them with the word `trees` after the arguments above:

    cargo run --release -- 16.0.0 texts 1 200000 trees \
      > $DATA/regex-trees-seed1.lsp
    cargo run --release -- 16.0.0 verdicts \
      $DATA/regex-sentences-seed1.txt trees \
      > $DATA/regex-sentence-trees-seed1.lsp

and so for the two files of patterns of tests.
Such a file starts with the version of Unicode
of the Rust standard library that the program is built with,
which says which characters the name of a group can have.
In ACL2, in this directory, with that version:

    (include-book "abstraction-comparison")
    (in-package "RUST")
    (regex-harness-abstraction-compare
     (unicode::version-v17.0.0) "/data/regex-trees-seed1.lsp" state)

The function stops if the file starts with another version;
the Unicode library has the versions 16.0.0, 17.0.0 and 18.0.0.
It prints a line for each text that is an error:
one that the parser of the crate accepts
and whose pattern is not that of the syntax tree of the crate,
or one that the parser of the crate rejects and that has a pattern.
It also prints a line for each text that the two reject
for two different side conditions, which is not an error:
such a text breaks both.  Then it prints the numbers.
The files with the trees of 200,000 texts have 50 to 85 MB.
Writing one takes less than a minute, and comparing it too.

The book `construction-comparison.lisp` reads the same files.
In ACL2, in this directory, with the version of Unicode
of the standard library and that of the tables of the crate:

    (include-book "construction-comparison")
    (in-package "RUST")
    (regex-harness-construction-compare
     (unicode::version-v17.0.0) (unicode::version-v16.0.0)
     "/data/regex-trees-seed1.lsp" state)

It prints a line for each text that is an error:
one that `Regex::new` accepts, or rejects as too big,
and for which the function returns no pattern;
one that the parser of the crate accepts
and `Regex::new` rejects with a syntax error,
and for which the function does not return the error `:no-translation`;
or one that the parser of the crate rejects
and for which the function returns a pattern or that error.
Then it prints the numbers.
Comparing 200,000 texts takes up to three minutes.

## The side conditions and the parser

The book `side-conditions-comparison.lisp` does not need the program
or a file for its first two checks: it makes its own short texts.
In ACL2, in this directory:

    (include-book "side-conditions-comparison")
    (in-package "RUST")
    (regex-harness-side-conditions-compare 1 200000 6)

The arguments are a seed, the number of texts,
and the largest number of parts of a text;
every other text starts with `(?x)`.
For each text the function makes all its trees under the grammar,
and checks that the tree that the parser returns
is the only one that meets the side conditions,
or that none does if the parser returns no tree.
It prints a line for each text that is an error, and the numbers.
The number of the trees of a text grows fast with its parts:
with at most 10 parts a text can have thousands.
200,000 texts of at most 6 parts take two minutes,
and 100,000 of at most 10 parts a little over three.

    (regex-harness-side-conditions-needed 2 100000 8)

With the same three arguments, this prints for each condition
the number of the texts with a tree that breaks that condition
and no other one: without the condition,
the text would have that tree too.
It also counts the trees for which it and the function
`regex-pattern-tree-p` do not agree, which are errors.
100,000 texts of at most 8 parts take a minute and a half.

The third check reads a file that the program wrote,
one of those with the trees of the crate or one without them:

    (regex-harness-side-conditions-file "/data/regex-trees-seed1.lsp" state)

For each text of the file for which the parser returns a tree,
it checks that the tree meets the side conditions;
the other trees of these longer texts are not made.
It prints a line for each tree that does not, and the two numbers.
A file of 200,000 random texts of the program takes up to ten minutes,
and one of 200,000 texts from the rules of the grammar ten seconds.
