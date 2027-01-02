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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc borrow-checking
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
     We aim at a judgment that does the same,
     and at a proof that a program that it accepts
     has no undefined behavior.")
   (xdoc::p
    "This is work in progress.
     There are the places of a function
     and when they overlap (see @(see static-places)),
     and the loans of these places,
     with what is known about the references of a function
     at each point of it (see @(see loans)).
     There is no judgment on functions yet.")))
