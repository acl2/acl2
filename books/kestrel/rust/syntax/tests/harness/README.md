# Differential tests of the input layer, lexer, tokenizer, token-tree builder, and parser

These scripts compare the ACL2 Rust input layer, lexer, tokenizer,
token-tree builder, and parser
(the books in `kestrel/rust/syntax`) with rustc,
and with the interpreter of the Rust Reference's lexical grammar,
on generated short inputs, on generated whole files,
and on real source files.
The xdoc topic `rust$::differential-testing` says what is compared and why;
this file says how to run the comparison.

For each input, the comparison with rustc is on whether both sides accept it
and, if so, on how many token trees it has;
when the delimiters do not match, it is also on the kind of error.
The comparison with the Reference's interpreter
is also on where each token starts and ends.
The comparison with rustc's lexer, on the inputs that both sides accept,
is on the kind of each lexeme and where it starts and ends;
and the keywords of the tokenizer are compared
with rustc's table of symbols and with rustc.
For the input layer, the inputs are the bytes of whole files,
and the comparison is on the kind of error, if any,
and on whether the file starts with a shebang.
For the parser, the comparison is on whether both sides accept
each input as a construct of its kind,
and the ACL2 side also checks the parser against its specification.

## Requirements

- rustc 1.87.0 as a rustup toolchain (`rustup toolchain install 1.87.0`).
  The version is `TOOLCHAIN` in `run_rustc.py`;
  the environment variable `RUSTC` overrides the compiler path.
  `run_rustc_parse.py` and `rustc_ast.py` take another toolchain
  with `--toolchain`, such as `--toolchain 1.100.0`;
  the driver of `rustc_ast.py` must be built with the same toolchain.
- Python 3.
- ACL2, with the book `kestrel/rust/syntax/tests/harness/driver` certified.
- For the Reference's interpreter, cargo with the toolchain 1.100.0
  (`rustup toolchain install 1.100.0`), and access to GitHub when building.
- For rustc's lexer, cargo with the toolchain 1.87.0,
  and access to crates.io when building.
- For rustc's syntax tree, cargo with the toolchains 1.87.0 and 1.100.0
  and the libraries of their compilers
  (`rustup component add rustc-dev --toolchain 1.87.0`,
  and the same with 1.100.0).
- For lexeywan, a clone of it (`https://github.com/mattheww/lexeywan`),
  cargo with the toolchain 1.100.0 and the libraries of its compiler,
  and access to crates.io when building.

## The data directory

The inputs and the results are not in the repository:
the scripts generate them, and keep the results of rustc from one run
to the next.
Choose a directory for them outside the books.
The shell commands below call it `$DATA`,
and the ACL2 commands write its full path as `/data`
(ACL2 does not expand shell variables).

    export DATA=/path/to/the/data/directory

Run the shell commands from this directory.

## Short inputs

1. Generate the inputs (only after adding a category to `gen_tests.py`):

       python3 gen_tests.py $DATA/tests /path/to/lexeywan

   The second argument is a clone of lexeywan
   (`https://github.com/mattheww/lexeywan`, at the commit `f118ae1`),
   a description of rustc's lexer with an implementation of it.
   The category `lexeywan` is the inputs on which
   lexeywan compares its implementation with rustc
   (1,479 strings, written by hand,
   from its file `src/framework/testcases.rs`).
   They are read from the clone, not copied into this repository.
   Without the argument there is no such category.

2. Run them through rustc.
   Categories that already have a result file are skipped,
   so normally this only runs new categories;
   all of them take about 10 minutes per edition.

       python3 run_rustc.py $DATA/tests $DATA/rustc-1.87.0-2021 --edition 2021
       python3 run_rustc.py $DATA/tests $DATA/rustc-1.87.0-2024 --edition 2024

   And for rustc 1.100.0:

       RUSTC=$(rustup which --toolchain 1.100.0 rustc) python3 run_rustc.py $DATA/tests $DATA/rustc-1.100.0-2021 --edition 2021
       RUSTC=$(rustup which --toolchain 1.100.0 rustc) python3 run_rustc.py $DATA/tests $DATA/rustc-1.100.0-2024 --edition 2024

3. Convert the inputs for ACL2:

       python3 to_acl2.py $DATA/tests.lsp $DATA/tests

4. Run them through the ACL2 lexer, tokenizer, and token-tree builder,
   in each edition and each version of Rust
   (a few seconds each):

       (include-book "kestrel/rust/syntax/tests/harness/driver" :dir :system)
       (rust$::rv-go "/data/tests.lsp" "/data/acl2-1.87.0-2021.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
       (rust$::rv-go "/data/tests.lsp" "/data/acl2-1.87.0-2024.lsp" (rust::edition-2024) (rust::version-1.87.0) state)
       (rust$::rv-go "/data/tests.lsp" "/data/acl2-1.100.0-2021.lsp" (rust::edition-2021) (rust::version-1.100.0) state)
       (rust$::rv-go "/data/tests.lsp" "/data/acl2-1.100.0-2024.lsp" (rust::edition-2024) (rust::version-1.100.0) state)

5. Compare:

       python3 compare.py $DATA/tests $DATA/rustc-1.87.0-2021 $DATA/acl2-1.87.0-2021.lsp
       python3 compare.py $DATA/tests $DATA/rustc-1.87.0-2024 $DATA/acl2-1.87.0-2024.lsp
       python3 compare.py $DATA/tests $DATA/rustc-1.100.0-2021 $DATA/acl2-1.100.0-2021.lsp
       python3 compare.py $DATA/tests $DATA/rustc-1.100.0-2024 $DATA/acl2-1.100.0-2024.lsp

   The output gives the totals, then the disagreements in groups,
   with a few examples each.
   Category names after the three arguments restrict the comparison;
   `--out FILE` writes all the disagreements as JSON.

After a change to the lexer, recertify and repeat steps 4 and 5;
the rustc results stay valid.

## Parsing

The inputs of the parser are short too,
each in a place where rustc reads one kind of construct:
a type, where bounds are allowed and where they are not,
generic parameters, a where clause,
a pattern, where alternatives are allowed at the top and where they are not,
an expression, the statements of a block,
the items of a module, of a trait, of an implementation,
and of an extern block
(see "How the comparison works" below).
The categories of expressions, statements, and items
also take the strings of the unit tests of `tests/parser.lisp`
in those places;
`gen_parse_tests.py` reads that file from `../parser.lisp`,
or from the file that the environment variable `UNIT_TESTS` names.
With a second argument, the file of whole files that `gen_files.py` writes
(see "Whole files" below),
`gen_parse_tests.py` adds the category `files`:
each whole file as the items of a module,
which is what a source file is.
The steps are those of the short inputs of the lexer,
with other scripts and other names in `$DATA`.

1. Generate the inputs (only after adding a category to `gen_parse_tests.py`,
   or after a change to the unit tests, whose categories then need
   their results from rustc again: move the old ones away):

       python3 gen_parse_tests.py $DATA/parse-tests $DATA/files.json

2. Run them through rustc, in each version and each edition.
   Categories that already have a result file are skipped;
   all of them take about an hour per version and edition, with 4 jobs;
   several runs can go at the same time.

       python3 run_rustc_parse.py $DATA/parse-tests $DATA/parse-rustc-1.87.0-2021 --edition 2021
       python3 run_rustc_parse.py $DATA/parse-tests $DATA/parse-rustc-1.87.0-2024 --edition 2024
       python3 run_rustc_parse.py $DATA/parse-tests $DATA/parse-rustc-1.100.0-2021 --toolchain 1.100.0 --edition 2021
       python3 run_rustc_parse.py $DATA/parse-tests $DATA/parse-rustc-1.100.0-2024 --toolchain 1.100.0 --edition 2024

3. Convert the inputs for ACL2:

       python3 to_acl2.py $DATA/parse-tests.lsp $DATA/parse-tests

4. Run them through the ACL2 lexer, tokenizer, token-tree builder, parser,
   printers, and the checks of reserved lifetimes and of the version
   (a little over half a minute each):

       (rust$::rv-go-parse "/data/parse-tests.lsp" "/data/parse-acl2-1.87.0-2021.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
       (rust$::rv-go-parse "/data/parse-tests.lsp" "/data/parse-acl2-1.87.0-2024.lsp" (rust::edition-2024) (rust::version-1.87.0) state)
       (rust$::rv-go-parse "/data/parse-tests.lsp" "/data/parse-acl2-1.100.0-2021.lsp" (rust::edition-2021) (rust::version-1.100.0) state)
       (rust$::rv-go-parse "/data/parse-tests.lsp" "/data/parse-acl2-1.100.0-2024.lsp" (rust::edition-2024) (rust::version-1.100.0) state)

5. Compare:

       python3 compare_parse.py $DATA/parse-tests $DATA/parse-rustc-1.87.0-2021 $DATA/parse-acl2-1.87.0-2021.lsp
       python3 compare_parse.py $DATA/parse-tests $DATA/parse-rustc-1.87.0-2024 $DATA/parse-acl2-1.87.0-2024.lsp
       python3 compare_parse.py $DATA/parse-tests $DATA/parse-rustc-1.100.0-2021 $DATA/parse-acl2-1.100.0-2021.lsp
       python3 compare_parse.py $DATA/parse-tests $DATA/parse-rustc-1.100.0-2024 $DATA/parse-acl2-1.100.0-2024.lsp

   The output gives the totals, then the disagreements in groups,
   with a few examples each,
   as for the lexer, with the same options.

After a change to the parser, recertify and repeat steps 4 and 5.

## Whole files

    python3 gen_files.py $DATA/files.json 700
    python3 run_rustc.py $DATA/files.json $DATA/files-rustc.json --deep
    python3 to_acl2.py $DATA/files.lsp $DATA/files.json

    (rust$::rv-go-files "/data/files.lsp" "/data/files-acl2.lsp" (rust::version-1.87.0) state)

    python3 compare_files.py $DATA/files.json $DATA/files-rustc.json $DATA/files-acl2.lsp

`gen_files.py` takes the files from the crates in the local cargo
registry, or from a directory given as a third argument.
A fourth argument, a regular expression, selects only the files
that it matches; for example, files with float literals:

    python3 gen_files.py $DATA/files.json 700 ~/.cargo/registry/src '\d\.\d|\d[eE][+-]?\d|\d\.(?![.\w])'

For each file where the two sides disagree,
`compare_files.py` shows where the ACL2 lexer stopped.

## Printing whole files

    (rust$::rv-go-print-files "/data/files.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-print-files "/data/files.lsp" (rust::edition-2024) (rust::version-1.87.0) state)
    (rust$::rv-go-print-files "/data/files.lsp" (rust::edition-2021) (rust::version-1.100.0) state)
    (rust$::rv-go-print-files "/data/files.lsp" (rust::edition-2024) (rust::version-1.100.0) state)

This returns the number of files, the number of those that parse
in the edition and the version,
and, for each file that parses and on which a check fails,
its id with the name of the check.
There should be none.
The checks are that the text of the file is a print of its crate
and parses to it (`rust$::parsed-unit-text-is-print-p`);
that the parsed source unit is printed as the bytes of the file
(`rust$::print-parsed-unit-to-bytes`);
and that the crate alone is printed (`rust$::print-crate`),
which checks that its plain print is a print of it and parses to it.
It takes about seven seconds for each edition.

## rustc's syntax tree

The tree that rustc's parser makes of a source file,
before macro expansion and before `cfg` removes anything,
is taken from the compiler in two ways, which must agree.

- The released compiler prints it with
  `RUSTC_BOOTSTRAP=1 rustc -Zunpretty=ast-tree`
  (the variable lets it take the option),
  in Rust's pretty debug format, by the compiler's own debug code:
  code that the compiler generates from the definition of each type,
  but for about ten types, whose printing is written by hand.
- `rustc-ast-driver` writes it as an S-expression.
  It is a program linked with the libraries of the same compiler,
  the ones that its `rustc` loads, so the parser is the same;
  it takes the tree from the compiler in memory
  and writes it without the debug code.
  Each type of the tree is written by a declaration that names
  its fields, or its variants with their arguments,
  and the Rust compiler rejects a declaration
  that forgets one or names one that does not exist.

Neither output is trusted alone.
The debug output drops a few things (the span of an identifier)
and has to be read back from text;
the driver is a program of ours.

The types of the tree differ from one version of rustc to the next.
The driver declares them in a file for each version
(`rustc-ast-driver/src/ast_1_87_0.rs` and `ast_1_100_0.rs`),
and its build script picks the file of the version of the compiler
that builds it, whose libraries it is linked with.
So there is a driver for each version, built with that toolchain,
and run with the `rustc` of the same toolchain.

1. Build the drivers (once), each in a directory of its own:

       RUSTC_BOOTSTRAP=1 cargo +1.87.0 build --release --manifest-path rustc-ast-driver/Cargo.toml --target-dir $DATA/rustc-ast-driver-target
       RUSTC_BOOTSTRAP=1 cargo +1.100.0 build --release --manifest-path rustc-ast-driver/Cargo.toml --target-dir $DATA/rustc-ast-driver-1.100.0-target

2. Run both programs on the whole files (a few seconds for each edition;
   each directory of results takes about 330 MB):

       python3 rustc_ast.py trees $DATA/files.json $DATA/trees-2021 --driver $DATA/rustc-ast-driver-target/release/rustc-ast-driver --edition 2021 --jobs 8
       python3 rustc_ast.py trees $DATA/files.json $DATA/trees-2024 --driver $DATA/rustc-ast-driver-target/release/rustc-ast-driver --edition 2024 --jobs 8

   and, for rustc 1.100.0, with its driver and `--toolchain 1.100.0`:

       python3 rustc_ast.py trees $DATA/files.json $DATA/trees-1.100.0-2021 --driver $DATA/rustc-ast-driver-1.100.0-target/release/rustc-ast-driver --toolchain 1.100.0 --edition 2021 --jobs 8

   and the same for the edition 2024.

   For each source text, `rustc_ast.py` leaves a directory with
   the text (`lib.rs`), what rustc printed (`debug.txt`),
   what the driver wrote (`export.lsp`),
   and its own reading of `debug.txt` as an S-expression (`debug.lsp`);
   `index.lsp` says which texts have trees.
   It prints how many have a tree from both programs (`:both`)
   and how many rustc rejects (`:neither`):
   495 and 0 in the edition 2021, 493 and 2 in the edition 2024.

3. Check the two outputs in ACL2 (about ten seconds for each edition):

       (rust$::rv-go-rustc-trees "/data/trees-2021" state)
       (rust$::rv-go-rustc-trees "/data/trees-2024" state)

   This returns the number of source texts,
   the number of those with a tree from both programs,
   and, for each on which a check fails, its id with the check:
   `(495 495 NIL)` in the edition 2021, `(495 493 NIL)` in the edition 2024,
   for rustc 1.87.0 and for rustc 1.100.0
   (on the directories `trees-1.100.0-2021` and `trees-1.100.0-2024`).
   There are two checks, in the book `rustc-tree.lisp`,
   which depend on no version of rustc's tree.
   - `debug.lsp`, printed back in the format of the debug output,
     is `debug.txt`, byte for byte.
     So the reading of the debug output by `rustc_ast.py`
     is checked on each input, and trusted for nothing.
   - The tree of the debug output and the tree of the driver agree:
     the same structs, fields, variants, and lists, in the same order,
     and leaves that say the same thing.
     A span is byte offsets in the driver's tree
     and lines and columns in the debug output,
     which are computed from the offsets and the source text.
     The span of an identifier, which the debug output does not have,
     is checked against the source text, which has the name there,
     or a text whose NFC form is the name
     (rustc normalizes the names of identifiers,
     and rustc 1.100.0 those of lifetimes and labels).

   What remains trusted is that rustc's debug code and the driver
   do not misreport the tree in the same way,
   and the two ACL2 functions that state the checks.

The fixtypes that mirror rustc's tree,
in the book `../../rustc-abstract-syntax-trees.lisp` for rustc 1.87.0,
are generated from the definitions of rustc's types in its sources,
which the component `rustc-dev` installs with the toolchain:

    COMPILER=$(rustup run 1.87.0 rustc --print sysroot)/lib/rustlib/rustc-src/rust/compiler
    python3 gen_rustc_ast.py $COMPILER --rustc 1.87.0 > ../../rustc-abstract-syntax-trees.lisp
    python3 gen_rustc_ast.py $COMPILER --rustc 1.87.0 --check-driver rustc-ast-driver/src/ast_1_87_0.rs

The first command writes the book, which is then certified;
the book is not edited by hand.
The same script writes the book of the operations on these fixtypes,
a witness of each product and sum, and the erasure of spans,
modulo which our trees, mapped to rustc's shape, are compared with rustc's:

    python3 gen_rustc_ast.py $COMPILER --rustc 1.87.0 --operations > ../../rustc-abstract-syntax-operations.lisp

The second command above compares the fixtypes
with the declarations of the driver for the version,
which the Rust compiler checks against the definitions of rustc's types:
it prints
`136 structs and enums compared with the driver's declarations: 0 problems`.
The tables of what the fixtypes leave out of rustc's types
(the variants for unstable syntax, the fields that are the same in every tree)
are at the start of `gen_rustc_ast.py`, for each version,
with the reason for each entry;
the generated book records them
(`*rustc-omitted-variants*`, `*rustc-dropped-fields*`),
and its documentation says how rustc's types and names are rendered.

For rustc 1.100.0, the same commands with `--rustc 1.100.0`,
the sources of the toolchain 1.100.0,
and the declarations of `rustc-ast-driver/src/ast_1_100_0.rs`
write the books `../../rustc100-abstract-syntax-trees.lisp`
and `../../rustc100-abstract-syntax-operations.lisp`,
whose fixtypes have the prefix `rustc100-` in place of `rustc-`
(`rustc100-expr`), so that the books of both versions can be included
together; the check of the driver prints
`142 structs and enums compared with the driver's declarations: 0 problems`.

The tree that the driver writes is turned into a value of these fixtypes
by the book `rustc-tree-to-ast.lisp`, which the same script generates
(and which is not edited by hand either),
and by `rustc100-tree-to-ast.lisp` for rustc 1.100.0:

    python3 gen_rustc_ast.py $COMPILER --rustc 1.87.0 --conversion > rustc-tree-to-ast.lisp

The parts of the conversion that do not depend on the version
are in `rustc-tree.lisp`, which both books include.
Each book has a function for each fixtype, from a tree to a value of it.
Each checks that the tree has the shape of its type
(the struct with its fields in rustc's order,
or the variant with its arguments),
that each field that the fixtypes leave out
has the value that it always has,
and reports a variant that the fixtypes leave out.
Each value is then checked against the tree that it was made from,
by `rustc-make-self-agrees-on` in `rustc-tree.lisp`:
`fty::defmake-self` writes the value as the constructor forms
that build it, such as `(make-rustc-expr-kind-method-call :a0 ...)`,
and these have, name for name, the structs, fields, and variants
of the tree, through the tables of rustc's spelling of the names.
That check does not use the functions of the conversion,
which the same script generates.
In ACL2 (a few seconds for each edition):

    (rust$::rv-go-rustc-conversion "/data/trees-2021" (rust::version-1.87.0) state)
    (rust$::rv-go-rustc-conversion "/data/trees-2024" (rust::version-1.87.0) state)

This returns the number of source texts, the number of trees turned
into values that pass the check, and, for each tree that does not,
the id of its source text with the error: the places on the way
to what is wrong, from the outside in, then what it is
(after `:make-self` for a value that differs from its tree).
In both editions one tree is not:
`file:286`, a file of the crate smallvec with `default fn`,
the syntax of the unstable feature specialization,
which rustc's parser accepts (the feature is checked later)
and which we reject.
In the edition 2021 the result is

    (495 494 (("file:286" ("Crate.items" 1 "Item<ItemKind>.kind" "ItemKind::Impl.a0" "Impl.items" 0 "Item<AssocItemKind>.kind" "AssocItemKind::Fn.a0" "Fn.defaultness" :LEFT-OUT-VARIANT "Defaultness" "Default"))))

and in the edition 2024 the same with 492.
With rustc 1.100.0, on the trees of its driver,

    (rust$::rv-go-rustc-conversion "/data/trees-1.100.0-2021" (rust::version-1.100.0) state)

gives the same results, in both editions:
`file:286` is the only tree that is not converted, for the same reason.

Our trees are compared with rustc's on the short inputs of the parser
that both parsers accept (see "Parsing" above, whose results it reads).
`rustc_ast.py batches` puts the inputs of one place, each in the item
of its probe, 200 to a source text,
and `rustc_ast.py trees` runs rustc and the driver on those texts:

    python3 -B rustc_ast.py batches $DATA/parse-tests $DATA/probes-type-1.87.0-2021 --rustc-results $DATA/parse-rustc-1.87.0-2021 --acl2-results $DATA/parse-acl2-1.87.0-2021.lsp --place type
    python3 -B rustc_ast.py trees $DATA/probes-type-1.87.0-2021/files.json $DATA/probes-type-1.87.0-2021/trees --driver $DATA/rustc-ast-driver-target/release/rustc-ast-driver --edition 2021 --toolchain 1.87.0 --jobs 8

and the same for the other places (`type-no-bounds`, `generic-params`,
`where-clause`, `pattern`, `pattern-no-top-alt`, `expression`,
`statements`, `items`, `trait-items`, `impl-items`, `extern-items`),
for the edition 2024, and for rustc 1.100.0,
with its results, its driver, and `--toolchain 1.100.0`
(`$DATA/probes-type-1.100.0-2021`, and so on).
`batches` writes the source texts (`files.json`)
and, for ACL2, the inputs of each text in order (`probes.lsp`);
`-B` keeps Python from writing its cache in this directory.
The two outputs of rustc's tree of these texts are checked and converted
as those of the whole files are, by `rv-go-rustc-trees`
and `rv-go-rustc-conversion` on the directory `trees`.
The trees take about 1.2 GB for each version and edition,
and a minute to make, so they need not be kept.
Then, in ACL2 (about a second for each place, edition, and version):

    (rust$::rv-go-rustc-probes "/data/probes-type-1.87.0-2021" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-rustc-probes "/data/probes-type-1.100.0-2021" (rust::edition-2021) (rust::version-1.100.0) state)

For each input, this parses it, maps our tree to the shape of the version
(see `../../rustc-abstract-syntax-mapping.lisp` for 1.87.0
and `../../rustc100-abstract-syntax-mapping.lisp` for 1.100.0),
and compares the result, modulo node information,
with the tree of the input in rustc's tree of its item.
It returns the number of inputs,
the number on which the two trees are the same,
the errors of the mapping, each with the number of inputs that have it,
and the inputs on which something else is wrong, with what it is
(`:differ` if the two trees differ).
On every input, in both editions and both versions,
the two trees are the same:

| Place | 1.87.0, 2021 | 1.87.0, 2024 | 1.100.0, 2021 | 1.100.0, 2024 |
|---|---|---|---|---|
| `type` | 8,965 | 8,915 | 8,963 | 8,913 |
| `type-no-bounds` | 6,803 | 6,759 | 6,802 | 6,758 |
| `generic-params` | 1,402 | 1,349 | 1,402 | 1,349 |
| `where-clause` | 2,082 | 2,045 | 1,776 | 1,739 |
| `pattern` | 1,792 | 1,787 | 1,603 | 1,598 |
| `pattern-no-top-alt` | 1,641 | 1,636 | 1,452 | 1,447 |
| `expression` | 10,382 | 10,337 | 10,481 | 10,453 |
| `statements` | 11,315 | 11,297 | 11,316 | 11,298 |
| `items` | 2,723 | 2,655 | 2,635 | 2,567 |
| `trait-items` | 216 | 208 | 216 | 208 |
| `impl-items` | 216 | 208 | 216 | 208 |
| `extern-items` | 113 | 110 | 113 | 110 |
| all | 47,650 | 47,306 | 46,975 | 46,648 |

These are all the inputs that both parsers accept.

The whole files are compared in the same way, each as a crate,
on the directories of their trees (above):

    (rust$::rv-go-rustc-files "/data/trees-2021" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-rustc-files "/data/trees-1.100.0-2021" (rust::edition-2021) (rust::version-1.100.0) state)

and the same for the edition 2024.
This parses the text of each file that rustc parses,
as a source file of the version,
maps our crate to the shape of the version,
and compares it, modulo node information,
with the crate that the driver wrote, converted.
It returns the number of files, the number on which the two crates
are the same, and each other file with what is wrong:
`(495 494 (("file:286" :PARSE)))` in the edition 2021
and `(495 492 (("file:286" :PARSE)))` in the edition 2024,
in both versions, where rustc rejects two of the files;
`file:286` has `default fn`, which we reject.
`(rust$::rv-rustc-file-crates "/data/trees-2021/DIR" (rust::edition-2021) state)`
gives the two crates of the file in the directory `DIR` for 1.87.0,
and `rv100-rustc-file-crates` for 1.100.0.

The spans of the whole files are compared too,
on the same directories:

    (rust$::rv-go-rustc-spans "/data/trees-2021" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-rustc-spans "/data/trees-1.100.0-2021" (rust::edition-2021) (rust::version-1.100.0) state)

For each file whose two crates are the same modulo node information,
this maps our crate to the shape of the version with the spans
that rustc's parser gives it
(see `../../rustc-abstract-syntax-spans.lisp` for 1.87.0
and `../../rustc100-abstract-syntax-spans.lisp` for 1.100.0),
lists the spans of each crate in order
(see `../../rustc-abstract-syntax-operations.lisp`
and `../../rustc100-abstract-syntax-operations.lisp`),
turns rustc's offsets of bytes into offsets of code points,
and compares the spans one by one.
It returns the number of files, the number compared,
the number of rustc's spans that ours has the same,
the number that ours has otherwise,
the number where ours is `:none` (not computed),
and each file where a span differs, or that is not compared.
An empty span at the very start of a file is rustc's dummy span,
which rustc-ast-driver writes as no span;
the comparison takes ours there as no span too.
The results, in the edition 2021 and 2024:
with rustc 1.87.0, `(495 494 324328 0 0 (("file:286" :PARSE)))`
and `(495 492 322586 0 0 (("file:286" :PARSE)))`;
with rustc 1.100.0, `(495 494 324251 0 0 (("file:286" :PARSE)))`
and `(495 492 322507 0 0 (("file:286" :PARSE)))`.
Every span of rustc's trees is computed, and is rustc's, in both versions.

`(rust$::rv-rustc-probe-trees "/data/probes-type-1.87.0-2021" "ID" (rust::edition-2021) (rust::version-1.87.0) state)`
gives the two trees of the input with the id `ID`, to see how they differ.

`rustc_ast.py` also has a census:

    python3 rustc_ast.py census $DATA/files.json --edition 2021 --jobs 8

prints every struct of `rustc_ast` that occurs in the
trees of the files, with its fields, every variant with the number of
its arguments, and how often each occurs:
it says which types of rustc's tree, and which of their variants,
its parser makes of real code.
It takes a few seconds.

## The input layer

What comes before lexing
(UTF-8 decoding, the byte order mark, CR LF, the shebang)
applies to a file as a whole,
so these tests are whole files, given as bytes.
`input_format.py` generates them (31,120 files),
and also makes a file of each input of the files of short inputs
that come after the directory:
the category `lexeywan` (see "Short inputs") gives 1,479 files,
some of which start with a byte order mark, a shebang, or a frontmatter.
It runs them through rustc (about 2 minutes), and compares:

    python3 input_format.py gen $DATA/input-format $DATA/tests/lexeywan.json
    python3 input_format.py rustc $DATA/input-format --toolchain 1.87.0 --edition 2021

    (rust$::rv-go-input "/data/input-format/cases.lsp" "/data/input-format/acl2-2021.lsp" (rust::edition-2021) (rust::version-1.87.0) state)

    python3 input_format.py compare $DATA/input-format $DATA/input-format/rustc-1.87.0-2021.json $DATA/input-format/acl2-2021.lsp

The output gives the totals, then the disagreements.
It also lists rustc's first error for each file
in which rustc found no error of its lexer:
check that none of these messages is one of the lexer's
(the script tells them by how they begin or end:
see `LEX` in it, taken from the sources of rustc's lexer).
Two kinds of files are counted apart from the disagreements.
rustc reports an identifier with an emoji only once the file is parsed,
so on a file that does not parse, it does not tell.
And rustc 1.100.0 reads a frontmatter at the start of a file,
where the input layer, as rustc 1.87.0, takes the dashes as tokens
(see the xdoc topic `rust$::input-format`):
both versions reject such a file, but at different stages,
so with rustc 1.100.0 its class can differ
(the script tells the version by the name of the file of results).
There should be no disagreement.

The script also has hand-written cases,
each with the result expected of rustc:
that the file compiles, or the start of the first error.
They include the cases with more than one file
(a module, a file named in `include!`),
and those on which two versions of rustc differ.
This runs them and reports any that does not come out as expected:

    python3 input_format.py hand --toolchain 1.87.0 --toolchain 1.100.0

## Kinds of tokens

For the kind of each token, and where it starts and ends,
`rustc-lexer-driver` runs the inputs through rustc's lexer itself:
the crate `rustc_lexer`, as published for rust-analyzer
(`ra-ap-rustc_lexer` 0.105.0, whose source files are those of
`rustc_lexer` at the tag 1.87.0 of rust-lang/rust).
It then does to these tokens what rustc 1.87.0 does
before its parser gets them, where that changes them
(see "How the comparison works" below).
Build it with its output outside the books, and run it in each edition:

    cargo +1.87.0 build --release --manifest-path rustc-lexer-driver/Cargo.toml --target-dir $DATA/rustc-lexer-driver-target
    $DATA/rustc-lexer-driver-target/release/rustc-lexer-driver $DATA/tests $DATA/rustc-lexer-2021 --edition 2021
    $DATA/rustc-lexer-driver-target/release/rustc-lexer-driver $DATA/tests $DATA/rustc-lexer-2024 --edition 2024

    (rust$::rv-go-kinds "/data/tests.lsp" "/data/acl2-kinds-2021.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-kinds "/data/tests.lsp" "/data/acl2-kinds-2024.lsp" (rust::edition-2024) (rust::version-1.87.0) state)

    python3 compare_kinds.py $DATA/tests $DATA/rustc-1.87.0-2021 $DATA/rustc-lexer-2021 $DATA/acl2-kinds-2021.lsp
    python3 compare_kinds.py $DATA/tests $DATA/rustc-1.87.0-2024 $DATA/rustc-lexer-2024 $DATA/acl2-kinds-2024.lsp

On each input that rustc and the ACL2 lexer and tokenizer accept,
`compare_kinds.py` compares the lexemes, whitespace and comments included:
where each one starts and ends, its kind,
where the suffix of a literal starts,
and the number of `#` of a raw string literal.
A keyword is compared as an identifier:
rustc's lexer does not tell them apart (see the next section).
The script also checks the driver:
on each input that rustc accepts,
the driver must find no error and count as many token trees as rustc.
There should be no disagreement.

For the whole files (`--deep` because their results from rustc are):

    $DATA/rustc-lexer-driver-target/release/rustc-lexer-driver $DATA/files.json $DATA/files-rustc-lexer.json --edition 2021
    (rust$::rv-go-kinds "/data/files.lsp" "/data/files-acl2-kinds.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
    python3 compare_kinds.py $DATA/files.json $DATA/files-rustc.json $DATA/files-rustc-lexer.json $DATA/files-acl2-kinds.lsp --deep

## Keywords

rustc tells a keyword from an identifier with its table of symbols,
`compiler/rustc_span/src/symbol.rs`,
whose first entries are the keywords, in groups,
and with predicates on the positions of the entries,
which take the edition.
`keywords.py` reads the table of rustc 1.87.0,
after checking that the predicates are those of 1.87.0:

    curl -sfL -o $DATA/symbol-1.87.0.rs https://raw.githubusercontent.com/rust-lang/rust/1.87.0/compiler/rustc_span/src/symbol.rs
    python3 keywords.py words $DATA/symbol-1.87.0.rs $DATA/keyword-words.lsp
    python3 keywords.py rustc $DATA/symbol-1.87.0.rs $DATA/keywords-rustc-1.87.0.json

    (rust$::rv-go-keywords "/data/keyword-words.lsp" "/data/keywords-acl2.lsp" (rust::version-1.87.0) state)

    python3 keywords.py compare $DATA/symbol-1.87.0.rs $DATA/keywords-acl2.lsp $DATA/keywords-rustc-1.87.0.json

The words are those of the table that have the form of an identifier:
the keywords, and about 2,100 other symbols.
For each word and edition, the ACL2 side gives
the token that the tokenizer makes of the word,
and of the word after `r#`,
and the class of the word in the keyword tables
(strict, reserved, weak, or none).
`keywords.py compare` checks these against the class that the table gives,
and against rustc:
rustc accepts a word as the name of a function (`fn w() {}`)
exactly when it is not a keyword,
and as a raw identifier (`fn r#w() {}`) exactly when it can be raw.
There should be no problem.
The script also lists the weak keywords of the table
beside those of the ACL2 tables.
The table has eight that the ACL2 tables do not
(`auto`, `builtin`, `catch`, `contract_ensures`, `contract_requires`,
`default`, `reuse`, and `yeet`):
they serve unstable features or rustc itself,
and the lexer takes them as identifiers.

## The lexer against its specification

    (rust$::rv-go-spec "/data/tests.lsp" (rust::version-1.87.0) state)
    (rust$::rv-go-spec "/data/tests.lsp" (rust::version-1.100.0) state)

This returns the number of inputs that lex, and the ids of those whose
lexeme CSTs violate an executable conjunct of `rust$::lexing-okp`
(every conjunct except maximal munch); there should be none.
The lexer and its specification use the version of Unicode
of the version of Rust (`rust$::identifier-unicode-version`).
It also takes the converted whole files.

## The tokenizer against its specification

    (rust$::rv-go-tokenization "/data/tests.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-tokenization "/data/tests.lsp" (rust::edition-2024) (rust::version-1.87.0) state)
    (rust$::rv-go-tokenization "/data/tests.lsp" (rust::edition-2021) (rust::version-1.100.0) state)
    (rust$::rv-go-tokenization "/data/tests.lsp" (rust::edition-2024) (rust::version-1.100.0) state)

This returns the number of inputs that lex, the number of those that
also tokenize, and the ids of the inputs that lex on which the tokenizer
and the specification differ; there should be none.
The lexer accepts two kinds of input that the tokenizer rejects:
one with a raw identifier or a raw lifetime that has an excluded name,
and, in edition 2024, one with a reserved guard.
So the tokenizer, applied to the lexer's CSTs, should fail exactly when
`rust$::tokenization-conditions-okp` does not hold of them.
And the token that it makes of a lexeme should be a keyword token
exactly when `rust$::keyword-lexeme-cst-p` holds of the lexeme.

## The lexemes against the text

    (rust$::rv-go-reprint "/data/tests.lsp" (rust::edition-2021) (rust::version-1.87.0) state)
    (rust$::rv-go-reprint "/data/tests.lsp" (rust::edition-2024) (rust::version-1.87.0) state)
    (rust$::rv-go-reprint "/data/tests.lsp" (rust::edition-2021) (rust::version-1.100.0) state)
    (rust$::rv-go-reprint "/data/tests.lsp" (rust::edition-2024) (rust::version-1.100.0) state)

This returns the number of inputs that lex and tokenize,
and the ids of those whose lexemes, with their spans,
do not tile the input (`rust$::lexeme+span-list-tiles-p`):
some lexeme does not give back, from its components,
the code points at its span.
There should be none.
That the lexemes tile the input is proved
(`rust$::lexeme+span-list-tiles-p-of-lexeme-csts-to-lexemes`),
and with it that every source unit that is made is well-formed
(`rust$::source-unit-wfp`); here the predicate is run.
It also takes the converted whole files.

## Another version of rustc

`run_rustc.py` takes the compiler from the environment variable `RUSTC`,
so the same inputs run through any installed toolchain
(see step 2 of the short inputs, for rustc 1.100.0).
The results of each version go in directories named after it,
and compare with each other:

    python3 compare_results.py $DATA/tests $DATA/rustc-1.87.0-2021 $DATA/rustc-1.100.0-2021

`compare_results.py` compares any two directories of results,
on whether each input is accepted and on the counts.
It does not compare the errors.
`compare.py` does, for the errors about delimiters,
and they depend on the version of rustc:
where closing delimiters of the wrong kind are followed
by a closing delimiter that closes nothing,
rustc 1.87.0 reports all these errors,
and rustc 1.100.0 leaves out some of the first ones.
So `compare.py` with the results of rustc 1.100.0
shows `delimiter errors differ` on such inputs.

## The Reference's interpreter

Since its version for Rust 1.100.0, the Rust Reference comes with
an interpreter of its own lexical rules
(`tools/parser` in the repository `rust-lang/reference`).
`reference-driver` is a small program that runs our inputs through it.
Its `Cargo.toml` names the commit of the Reference to use:
`e24eecf` is the one that Rust 1.100.0 pins.
Build it with its output outside the books, and run it:

    cargo +1.100.0 build --release --manifest-path reference-driver/Cargo.toml --target-dir $DATA/reference-driver-target
    $DATA/reference-driver-target/release/reference-driver $DATA/tests $DATA/reference-1.100.0

    python3 compare_results.py $DATA/tests $DATA/reference-1.100.0 $DATA/rustc-1.100.0-2024

The Reference's rules have no editions and always apply the reserved
guards, so its results correspond to edition 2024.
Its results also hold where each token starts and ends.
To compare those with the spans of the ACL2 tokens, in Rust 1.100.0:

    (rust$::rv-go-bounds "/data/tests.lsp" "/data/acl2-bounds.lsp" (rust::version-1.100.0) state)

    python3 compare_bounds.py $DATA/tests $DATA/reference-1.100.0 $DATA/acl2-bounds.lsp

One disagreement outside the known gaps is expected there: `/*!/*/`,
which the Reference's rules accept, and which rustc and the ACL2 lexer
reject as an unterminated block comment.

## lexeywan

lexeywan (`mattheww/lexeywan`) describes rustc's lexer as a parsing
expression grammar, and its program compares an implementation of that
description with rustc's lexer, which it calls in the same process.
`lexeywan.patch` adds to the program, at lexeywan's commit `f118ae1`,
a command `dump`, which writes the results of the implementation on our
inputs in the format of `reference-driver`, token boundaries included,
and an option `--inputs-json`, which gives our inputs to its comparison
with rustc; the head of the patch lists all its changes.
Clone lexeywan outside the books, apply the patch,
and build the program with rustc 1.100.0
(lexeywan itself targets a nightly compiler of August 2026):

    git clone https://github.com/mattheww/lexeywan /path/to/lexeywan
    git -C /path/to/lexeywan checkout f118ae1
    git -C /path/to/lexeywan apply $PWD/lexeywan.patch
    SR=$(rustc +1.100.0 --print sysroot)
    RUSTC_BOOTSTRAP=1 RUSTFLAGS="-L native=$SR/lib -C link-args=-Wl,-rpath,$SR/lib" cargo +1.100.0 build --release --manifest-path /path/to/lexeywan/Cargo.toml --target-dir $DATA/lexeywan-target
    L=$DATA/lexeywan-target/release/lexeywan

The program links the libraries of the compiler:
`RUSTC_BOOTSTRAP=1` lets the stable compiler build it,
and `RUSTFLAGS` tells the linker, and the program when it runs,
where those libraries are.

lexeywan's own checks against rustc 1.100.0,
on its inputs and on every code point alone and after a letter:

    $L test
    $L identcheck

Its implementation on our short inputs, in each edition:

    for e in 2021 2024; do $L dump $DATA/tests $DATA/lexeywan-$e --edition=$e; done
    python3 compare_results.py $DATA/tests $DATA/lexeywan-2024 $DATA/rustc-1.100.0-2024
    python3 compare_bounds.py --fine $DATA/tests $DATA/lexeywan-2024 $DATA/acl2-bounds.lsp

`dump` also counts the model errors of lexeywan,
inputs on which its description gives no result; there should be none.
`compare_results.py` compares the acceptance and the counts
with those of rustc 1.100.0,
and `compare_bounds.py --fine` the boundaries of the tokens
with those of the ACL2 lexer in Rust 1.100.0
(`acl2-bounds.lsp`, as in the section above).
lexeywan's tokens are finer than ours:
each punctuation token is one character,
and keywords and `_` are identifiers.
So `--fine` splits each ACL2 token made only of punctuation characters
into its characters before comparing.

The whole files, the same way, from a directory that holds only `files.json`:

    mkdir -p $DATA/lexeywan-files-in && ln -sf ../files.json $DATA/lexeywan-files-in/files.json
    $L dump $DATA/lexeywan-files-in $DATA/lexeywan-files-2024 --edition=2024

    (rust$::rv-go-bounds "/data/files.lsp" "/data/files-acl2-bounds.lsp" (rust::version-1.100.0) state)

    python3 compare_bounds.py --fine $DATA/lexeywan-files-in $DATA/lexeywan-files-2024 $DATA/files-acl2-bounds.lsp

lexeywan's comparison with rustc in the same process,
on each file of our short inputs in each edition,
and on the whole files, from which it removes a shebang as rustc does;
each prints how many inputs passed and failed, and none should fail:

    for e in 2021 2024; do for f in $DATA/tests/*.json; do $L compare --inputs-json=$f --failures-only --details=never --edition=$e --cleaning=none | tail -1; done; done
    $L compare --inputs-json=$DATA/files.json --failures-only --details=never --edition=2024 --cleaning=shebang | tail -1

Every code point, alone and after the letter `a` (2,224,128 inputs),
in a directory of its own:

    python3 gen_tests.py --identcheck $DATA/identcheck/tests
    python3 to_acl2.py $DATA/identcheck/tests.lsp $DATA/identcheck/tests
    $L dump $DATA/identcheck/tests $DATA/identcheck/lexeywan-2024 --edition=2024

    (rust$::rv-go-bounds "/data/identcheck/tests.lsp" "/data/identcheck/acl2-bounds-1.100.0.lsp" (rust::version-1.100.0) state)

    python3 compare_bounds.py --fine $DATA/identcheck/tests $DATA/identcheck/lexeywan-2024 $DATA/identcheck/acl2-bounds-1.100.0.lsp

lexeywan's comparison with rustc takes each input as a whole file,
so for it each input starts with a semicolon and a line feed,
which keep the input from the start of the file, as in our probe of rustc:

    python3 gen_tests.py --identcheck $DATA/identcheck-prefixed $';\n'
    $L compare --inputs-json=$DATA/identcheck-prefixed/identcheck.json --failures-only --details=never --edition=2024 --cleaning=none | tail -1

For Rust 1.87.0, the same inputs go through rustc's lexer
(see the section on the kinds of tokens):

    $DATA/rustc-lexer-driver-target/release/rustc-lexer-driver $DATA/identcheck/tests $DATA/identcheck/rustc-lexer-2021 --edition 2021

    (rust$::rv-go-kinds "/data/identcheck/tests.lsp" "/data/identcheck/acl2-kinds-1.87.0-2021.lsp" (rust::edition-2021) (rust::version-1.87.0) state)

    python3 compare_kinds.py --lexer-verdicts $DATA/identcheck/tests $DATA/identcheck/rustc-lexer-2021 $DATA/identcheck/rustc-lexer-2021 $DATA/identcheck/acl2-kinds-1.87.0-2021.lsp

With `--lexer-verdicts`, `compare_kinds.py` takes the verdicts of rustc
from the results of `rustc-lexer-driver`:
an input is accepted when the driver finds no error in it.
Running rustc itself on these inputs, with `run_rustc.py` as for the
short inputs, takes about five hours per version and edition
with `--jobs 4`; `compare.py` and `compare_kinds.py` take its results
without the option.
On these inputs the ACL2 lexer in Rust 1.87.0 and in Rust 1.100.0
differ exactly on the characters that have the property `XID_Continue`
in Unicode 17.0.0 and not in Unicode 16.0.0.

## How the comparison works

**rustc.**
`run_rustc.py` puts each input in the arguments of a macro that only
counts its argument tokens.
The tokens never reach the parser or later phases,
so the only errors are those of rustc's lexer
(including its building of token trees),
which is the stage that the ACL2 lexer, tokenizer,
and token-tree builder model.
(The exception is an input that closes the parenthesis of the macro
invocation, like `) (`: see `:split` below.)
The count is the number of top-level token trees:
a delimited group counts as one.
With `--deep` it is the number of all tokens,
a group counting as one plus its contents.

**ACL2.**
The driver runs the lexer, the tokenizer, and the token-tree builder.
The probe puts the input between the parentheses of a macro invocation,
so the driver gives the builder the tokens of the input
between an opening and a closing parenthesis,
and counts the token trees that the builder puts between the two.
rustc turns a doc comment into the tokens of an attribute,
so an outer doc comment counts as 2 token trees (5 tokens deep)
and an inner one as 3 (6 deep).

For each short input the driver writes one of the following.

| Result | Meaning | Agrees with rustc when |
|---|---|---|
| a number | the top-level token trees of the input | rustc accepts, with the same count |
| `:err` | the lexer or the tokenizer rejects the input | rustc rejects |
| `:mismatched`, `:unclosed`, `:unexpected` | the builder rejects the probe's tokens, with that kind of error | rustc's first error about delimiters is of that kind |
| `:split` | the input closes the probe's parenthesis before its end, as `) (` does | rustc rejects, with no error about delimiters |

The three kinds of error are rustc's
`mismatched closing delimiter`,
`this file contains an unclosed delimiter`, and
`unexpected closing delimiter`.
For whole files and for token boundaries,
the driver gives the builder the tokens of the input alone,
and writes `:unbal` if it rejects them.

**Input adjustments.**
`to_acl2.py` appends a line feed to each input,
because the probe puts one after the input.
The driver then replaces each CR LF pair with LF,
with the function of the input layer (`rust$::normalize-crlf`),
because rustc does that when it reads a file.
`reference-driver` appends the line feed,
and puts each input after a `;` and a line feed,
because the interpreter treats the start of its input
as the start of a file.
The interpreter replaces the pairs itself, once, as rustc does,
and gives the ranges of the tokens in its input as it was before;
the driver gives the offsets in the input after the replacement,
as the ACL2 driver does.

**rustc's lexer.**
`rustc_lexer` is the first layer of rustc's lexer:
it gives the kind and the length of each token,
whitespace and comments included,
and it marks errors on the tokens instead of rejecting the input.
The layer above it, in rustc, rejects the input on those errors,
and changes some tokens before the parser gets them.
On an input that rustc accepts in edition 2021 or 2024,
two of its steps change tokens,
and the driver does them, with the rules of rustc 1.87.0.
It joins punctuation characters that no whitespace or comment separates,
as `Token::glue` does in rustc,
so that `>>=` is one token, as in the ACL2 lexer.
And in edition 2021 it takes the `#` of a reserved guard alone,
and lexes again after it
(edition 2024 rejects reserved guards).
It also takes `_`, which `rustc_lexer` lexes as an identifier,
as punctuation, as the ACL2 lexer does.
These steps are written again in the driver, not taken from rustc,
so `compare_kinds.py` checks them against the counts of rustc.
Whether an input is accepted is taken from rustc itself,
since the driver sees only some of the errors.
The offsets of the tokens are in the input
with a line feed appended and each CR LF pair replaced by LF,
as on the ACL2 side.

**The input layer.**
`input_format.py` gives rustc each file as it is, as a library crate,
so rustc's parser and later phases see the tokens,
and most files do not compile.
What is compared is the class of the file:
not valid UTF-8; an error of the lexer;
an error about delimiters, with its kind; or none of these.
rustc reports the errors of its lexer before those of its parser,
so a file is in the last class when none of rustc's errors
is one of the lexer's.
For each file the driver writes
`:utf8`, `:err`, `:mismatched`, `:unclosed`, `:unexpected`, or `:ok`,
and the length of the shebang (0 if there is none).
The driver makes a source unit of each file that lexes and tokenizes;
it writes `:reprint` if that fails, which should not happen
(the lexemes then do not give back the text).

Whether a file starts with a shebang shows in its class
only when the first line has an error;
so some files are probes, built to show it in another way.
After `#!` and the text under test, a `kept` probe has
an inner attribute and a function on the same line,
and a call of the function on the next line:
if it compiles, the first line was not removed (no shebang);
if rustc does not find the function, the line was removed (shebang).
A `removed` probe has, after the attribute,
the opening quote of a string that is never closed:
if it compiles, the line was removed (shebang);
if rustc reports the string, and no line feed comes before it,
the line was not removed (no shebang).
Any other outcome says nothing, and is not compared.
The texts under test are sequences of up to three pieces:
whitespace characters, comments of each kind, and other characters.

**The parser.**
`run_rustc_parse.py` puts each input in an item
that has the attribute `#[cfg(any())]`, at the place of the test:

| Place | Probe |
|---|---|
| `type` | `type T = ` input `;` |
| `type-no-bounds` | `type T = *const ` input `;` |
| `generic-params` | `fn f ` input `() {}` |
| `where-clause` | `fn f() ` input `{}` |
| `pattern` | `fn f() { match x { ` input ` => {} } }` |
| `pattern-no-top-alt` | `fn f() { let ` input `; }` |
| `expression` | `const C: () = ` input `;` |
| `statements` | `fn f() { ` input `}` |
| `items` | `mod m { ` input `}` |
| `trait-items` | `trait T { ` input `}` |
| `impl-items` | `impl T { ` input `}` |
| `extern-items` | `extern "C" { ` input `}` |

with a line feed after the input.
rustc parses the item and removes it
before the phases after its parser see it,
so the only errors are those of its parser,
and those of the check of unstable features
that rustc makes on all the code that it parsed
(`dyn* Tr` and `impl const Tr` are rejected there).
The places are chosen so that what comes after the input
cannot continue the construct, and nothing else in the item
can take what the input has after the construct;
for this, the inputs have no `;` outside delimiters
(but those of the statements of a block and of the items,
which are in braces),
the inputs of types have no `where`,
which a type alias may have after its type,
the inputs of the match arm have no `=>` or `if` outside delimiters
and do not start with `#`, which would start an attribute of the arm,
and those of the `let` statement have no `=`, `:`, or `else`
outside delimiters.
The driver parses the input as the construct of its place,
from the token trees of the input alone,
and accepts it when the parser uses all the trees;
it parses the statements of a block as a block,
in a group in braces around the token trees of the input;
the items of a module as a crate;
and the items of a trait, of an implementation, and of an extern block
as a crate with that item,
whose group in braces holds the token trees of the input.
On a tree that the parser returns, it also runs the checks
of the tests in `tests/parser.lisp`:
the tokens of the tree glue to the input,
and the token trees that the tree holds, such as the argument of a macro
invocation, are those of the input
(`rust$::marked-token-tree-list-glues-p`);
the tree is grammatical, followed by what follows the input in the probe;
the parser returns the same tree from the tree's own token trees;
and the derivation of the tree matches the grammar.
It also runs the printers.
The tokens of each input that tokenizes are printed
(`rust$::print-tokens`), which checks that the text has them as its tokens;
`:print-tokens` says that they are not, which should not happen.
The token trees of each tree that the parser returns are printed
(`rust$::print-token-trees`),
and the parser must return the same tree from the token trees of the text;
a crate is printed (`rust$::print-crate`),
which checks that the text is a print of the crate and parses to it,
unless it has a reserved lifetime or label.
The name of this check is `:print`.
It writes `:lex`, `:unbal`, or `:parse` when the lexer and the tokenizer,
the token-tree builder, or the parser rejects the input;
the name of a check that fails, which should not happen;
`:reserved` when the checks hold and the tree has a lifetime or a label
whose name is a keyword of the edition
(`rust$::reserved-lifetimes`), which rejects the input,
as the entry points of the parser do;
and `:ok` otherwise.
rustc's parser reports such lifetimes and labels,
also in an item that `#[cfg(any())]` removes;
the categories `lt-*` have them in each place of a lifetime or a label,
and in the token trees of macro invocations and attributes,
where they are not reported.
The categories `lt-nfc-*` have lifetimes and labels
whose spellings are not in Unicode Normalization Form C,
and two spellings of the same name in one input,
whose names rustc 1.100.0 normalizes and rustc 1.87.0 does not;
the categories `id-nfc-*` have identifiers written the same ways,
whose names both versions normalize.
Whether they are accepted does not show the names:
rustc's syntax trees do (see "rustc's syntax tree" above).

**Known gaps.**
`compare.py` and `compare_bounds.py` tag a disagreement as a known gap
when the input contains something on which the two sides are known
to differ.
The characters allowed in identifiers depend on the version of Unicode,
and the ACL2 lexer uses that of the version of Rust that it is given:
16.0.0 for rustc 1.87.0, and 17.0.0 for rustc 1.100.0
(the categories `unicode17` and `xid-sample` have characters
that Unicode 17.0.0 added).
So `compare.py` has no tag:
there should be no disagreement with rustc of the same version.
`compare_bounds.py` has one, `unicode-version`,
for an input with a non-ASCII character:
the Reference's interpreter takes the characters of identifiers
from a version of Unicode after 17.0.0.
The tags are heuristics on the input text, in `known_gaps`,
so read the examples of a tagged group before trusting it.
`compare_parse.py` has one tag,
`unstable`, for syntax of an unstable feature
that rustc's parser accepts, leaving it to a later check:
in a pattern, a `box` pattern, and `mut ref` before the name of a field
in a struct pattern, as in `S { mut ref x }`;
elsewhere, a `static` closure and `default` before an item;
a `try` block, an auto trait, a trait alias, and a `macro` definition,
which rustc 1.87.0 accepts with a warning;
and, in an extern block, a type.

## Files

| File | Purpose |
|---|---|
| `gen_tests.py` | Generates the short inputs, by category; with `--identcheck`, every code point alone and after a letter |
| `gen_files.py` | Selects real source files |
| `run_rustc.py` | Runs inputs through rustc |
| `to_acl2.py` | Converts inputs to code-point lists for ACL2 |
| `input_format.py` | Whole files for the input layer: generates them, runs them through rustc, and compares |
| `driver.lisp` | Runs inputs through the ACL2 input layer, lexer, tokenizer, token-tree builder, parser, and printers; checks rustc's syntax tree, and compares our trees, mapped to rustc's shape, with it |
| `compare.py` | Compares the results on short inputs |
| `gen_parse_tests.py` | Generates the inputs of the parser, by category |
| `run_rustc_parse.py` | Runs the inputs of the parser through rustc |
| `compare_parse.py` | Compares the results of the parser |
| `compare_files.py` | Compares the results on whole files |
| `compare_results.py` | Compares two directories of results (two versions of rustc, or the Reference's interpreter and rustc) |
| `compare_bounds.py` | Compares the token boundaries of the ACL2 lexer with those of the Reference's interpreter, or of lexeywan (`--fine`) |
| `reference-driver/` | Runs the short inputs through the Reference's interpreter |
| `lexeywan.patch` | Adds to lexeywan (`mattheww/lexeywan`, at `f118ae1`) a command `dump`, which runs our inputs through its implementation, and an option `--inputs-json`, which gives them to its comparison with rustc |
| `rustc-lexer-driver/` | Runs the short inputs and the whole files through rustc's lexer, giving the kind and the boundaries of each token |
| `compare_kinds.py` | Compares the kinds and the boundaries of the ACL2 lexemes with those of the tokens of rustc's lexer |
| `rustc-ast-driver/` | Writes the syntax tree of rustc's parser as an S-expression, without rustc's debug code; built with rustc 1.87.0 or 1.100.0, whose declarations of the types of the tree it picks |
| `rustc_ast.py` | Runs rustc and `rustc-ast-driver` on source texts, and reads the syntax tree that rustc prints; counts the kinds of its nodes over a set of files; puts the short inputs of the parser many to a source text, for the comparison of our trees with rustc's |
| `rustc-tree.lisp` | The two outputs of rustc's syntax tree in ACL2: the debug output printed back, and the agreement of the two; the check of the conversion with `fty::defmake-self`; and the parts of the conversion that do not depend on the version |
| `gen_rustc_ast.py` | Generates the fixtypes that mirror rustc's syntax tree from rustc's sources, the operations on them (witnesses, erasure of spans), and the conversion to them, for rustc 1.87.0 or 1.100.0; compares them with the declarations of `rustc-ast-driver` |
| `rustc-tree-to-ast.lisp` | Generated: the conversion of the tree that `rustc-ast-driver` writes into a value of the fixtypes that mirror rustc 1.87.0's syntax tree |
| `rustc100-tree-to-ast.lisp` | Generated: the same for the fixtypes that mirror rustc 1.100.0's syntax tree |
| `keywords.py` | Compares the keywords of the ACL2 tokenizer with rustc's table of symbols and with rustc |
