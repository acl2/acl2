; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "places")
(include-book "loans")
(include-book "typed-places")
(include-book "place-matching")
(include-book "checking-states")
(include-book "liveness")
(include-book "borrow-checking")
(include-book "borrow-checker")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ borrow-checking
  :parents (rust)
  :short "Borrow checking for the subsets of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "A program of R0 (see @(see r0)) that has a type does not get stuck
     when it runs (see @(see type-soundness)),
     but it can have undefined behavior:
     it can use a reference to a variable whose storage has ended,
     or to a field of a variant that an enumeration no longer has.
     rustc rejects such programs in its borrow checker.
     So do the judgment of borrow checking
     (see @(see borrow-checking-judgment))
     and the checker (see @(see borrow-checker)).")
   (xdoc::p
    "There are two sets of rules (see @(tsee borrow-rules)).
     Those of Polonius are to have the verdicts of rustc
     with the option @('-Zpolonius=legacy').
     These are also those of rustc without this option,
     but for a few programs that only Polonius accepts.
     The other rules accept more programs.
     They are what the absence of undefined behavior needs.")
   (xdoc::p
    "Borrow checking goes through each function of a crate.
     It knows which places there are and when they overlap
     (see @(see static-places)),
     with their types (see @(see typed-places)),
     and which of them a pattern tests and binds
     (see @(see place-matching)).
     At each point it keeps what the references of the function
     may come from (see @(see loans)),
     and it keeps the jumps and the errors
     that it has found (see @(see checking-states)).
     Where ways come together,
     it matters which variables are used later (see @(see liveness)).")
   (xdoc::p
    "This is work in progress.
     We have tests, but no proofs yet that the checker decides the judgment,
     and that a program that it accepts has no undefined behavior.
     The rules by which rustc without the option rejects
     a few more programs are not there either."))
  :order-subtopics (borrow-checking-judgment
                    borrow-checker
                    static-places
                    typed-places
                    place-matching
                    loans
                    checking-states
                    liveness))
