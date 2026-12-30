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
(include-book "evaluation")
(include-book "interpreter")
(include-book "interpreter-correctness")
(include-book "value-typing")
(include-book "matching-soundness")
(include-book "type-soundness")
(include-book "program-runs")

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
     how patterns match (see @(see matching)),
     the relation between a crate and the outcome of its run
     (see @(see evaluation)),
     and an interpreter that computes the outcome
     (see @(see interpreter)).
     The relation gives an outcome for a crate
     if and only if the interpreter, with some fuel, gives it
     and it is one of Rust, not that the run is stuck or out of fuel
     (see @(see interpreter-correctness)).")
   (xdoc::p
    "A run of a well-typed crate does not get stuck
     (see @(see type-soundness)).
     The proof has these parts:
     the operations on values and on memory
     are not stuck on operands of the right types,
     and give values of the right types (see @(see value-typing));
     matching a pattern against a place of its type is not stuck,
     gives locals of the right types,
     and finds a way if the patterns are exhaustive
     (see @(see matching-soundness));
     the adjusted crate of a well-typed crate is well typed
     by a judgment without implicit dereferences
     (see @(see adjustments-correctness));
     and a run of a crate that is well typed by that judgment
     does not get stuck.")
   (xdoc::p
    "All the steps from the source text of a program to the end of its run
     are in one function, @(tsee run-program),
     with type soundness as a theorem about it
     (see @(see program-runs)).")))
