; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "values")
(include-book "operations")
(include-book "temporaries")
(include-book "matching")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc dynamic-semantics
  :parents (rust)
  :short "The dynamic semantics of the subsets of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "The dynamic semantics says what a program does when it runs.
     It is for the crates of R0 (see @(see r0)),
     on the abstract syntax of @(see rust$::syntax-for-tools),
     after their names are resolved (see @(see name-resolution)),
     their types are inferred,
     and their implicit dereferences are written
     (see @(see type-system) and @(see adjustments)).
     So it needs no types.")
   (xdoc::p
    "This is work in progress.
     There are the values and the memory (see @(see evaluation-values)),
     the operators and the casts on values
     (see @(see evaluation-operations)),
     how long locals and temporaries live (see @(see temporaries)),
     and how patterns match (see @(see matching)).
     The evaluation of expressions, statements, and crates is to follow.")))
