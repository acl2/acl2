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
     each containing the ones before it.
     Their names, R0, R1, and so on, are this library's:
     they are not terms of Rust, of the Rust Reference, or of rustc.
     R0 (see @(see r0)) is the first:
     one source file of functions, structs, and enumerations,
     over the integer types, @('bool'), and @('char'),
     with references and arrays,
     and without generics, traits, macros, the heap,
     or the standard library.")
   (xdoc::p
    "A subset is defined on the abstract syntax
     of @(see rust$::syntax-for-tools):
     by a predicate on that syntax,
     and, for what the syntax does not tell,
     by what the judgments of name resolution and typing accept
     only with their rules for what is beyond the subset
     (see @(see r0)).
     The static and dynamic semantics of a subset are defined
     on the crates in it.")))
