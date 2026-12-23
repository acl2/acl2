; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "resolution")
(include-book "resolver")
(include-book "resolver-correctness")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc name-resolution
  :parents (rust)
  :short "Name resolution for the subsets of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "Name resolution finds what each name in a crate refers to:
     a local, an item of the crate, a primitive type, or a label.
     For a crate of R0 (see @(see r0)),
     it writes what it finds back into the crate, as Rust:
     each reference to an item becomes a path from @('crate'),
     such as @('crate::S'),
     and each identifier pattern that names a unit struct
     becomes the path pattern @('crate::S');
     locals keep their names.
     So the resolved crate is again a crate,
     in which each name says what it refers to.")
   (xdoc::p
    "The judgment of @(see resolution) relates a crate and its resolved crate,
     with a rule for each construct,
     after the Reference's rules of scopes and namespaces
     and rustc's checks of @('break') and @('continue').
     The @(see resolver) computes the resolved crate,
     and @(see resolver-correctness) proves it sound and complete
     for the judgment.")
   (xdoc::p
    "The rules are those of rustc 1.87.0 and 1.100.0
     in the editions 2021 and 2024,
     which resolve the names of the crates of R0 in the same way.")))
