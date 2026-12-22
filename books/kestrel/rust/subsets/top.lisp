; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "r0")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc subsets
  :parents (rust)
  :short "The subsets of Rust that this library gives a meaning to."
  :long
  (xdoc::topstring
   (xdoc::p
    "The meaning of Rust in this library grows by subsets of the language,
     starting from R0.
     A subset is a predicate on the abstract syntax
     of @(see rust$::syntax-for-tools):
     the static and dynamic semantics of a subset are defined
     on the crates that its predicate admits.")))
