# Differential tests of the translation of patterns of the crate regex

These files compare the translation of patterns
(the books `abstract-syntax`, `unicode-classes` and `translation`
in `kestrel/rust/crates/regex`) with the crate `regex` itself:
on random patterns and random texts,
and on the names of Unicode classes.
The xdoc topic `rust::regex-differential-testing` says what is compared
and what was found; this file says how to run the comparison.

## Requirements

- cargo, with access to crates.io when building.
  `regex-driver/Cargo.toml` asks for the version 1.13.2 of the crate,
  and `regex-driver/Cargo.lock` pins the crates that it uses.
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
with the pattern in a notation of its abstract syntax
and what the crate returned for eight texts:
the comment at the start of `regex-driver/src/main.rs` has the details.
The program prints, on the standard error,
how many of the patterns the crate rejected,
how many clear the flag `u` and how many of those the crate rejected,
how many set the flag `i`,
and how many have a Unicode class and how many of those the crate rejected.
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
the patterns that the crate rejects, with and without a translation;
the patterns that the crate accepts and that have no translation;
those for which the crate reports a number of capture groups
that is not the expected one, and those for which it is the expected one
and less than the number of capture groups of the pattern;
and, apart for the patterns in which no repetition repeats a part
that can match an empty stretch and for the others,
the patterns, the texts, the texts on which the list of the matches
differs, and those on which only the captures of the first match differ.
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

The last line that it prints has the classes
with the same scalar values as the class of the translation,
and the others.  The two steps take about a minute.
