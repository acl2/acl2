# Differential tests of the books for the crate regex

These files compare the translation of patterns and the methods
(the books `abstract-syntax`, `unicode-classes`, `translation`
and `methods` in `kestrel/rust/crates/regex`) with the crate `regex` itself:
on random patterns and random texts,
on the names of Unicode classes,
and on the Perl classes and the matching without regard to case.
The xdoc topic `rust::regex-differential-testing` says what is compared
and what was found; this file says how to run the comparison.

## Requirements

- cargo, with access to crates.io when building.
  `regex-driver/Cargo.toml` asks for the version 1.13.2 of the crate
  and for the version 0.8.12 of `regex-syntax`, on which it is built,
  and `regex-driver/Cargo.lock` pins the other crates that it uses.
- ACL2, with the book `kestrel/rust/crates/regex/tests/harness/driver`
  certified.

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
what the method `capture_names` of the crate gives,
and what its methods `is_match`, `find`, `find_iter` and `captures`
returned for eight texts, with the offsets in bytes:
the comment at the start of `regex-driver/src/main.rs` has the details.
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
The function prints the first twenty differences, and then the numbers:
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
