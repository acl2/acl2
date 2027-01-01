; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "types")
(include-book "typing")
(include-book "type-checker")
(include-book "type-checker-correctness")
(include-book "elaboration")
(include-book "inference")
(include-book "inference-correctness")
(include-book "elaborator")
(include-book "adjustments")
(include-book "patterns")
(include-book "pattern-checker")
(include-book "pattern-checker-correctness")
(include-book "adjusted-typing")
(include-book "adjustments-correctness")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc type-system
  :parents (rust)
  :short "The type system of the subsets of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type system is the part of the static semantics
     of the subsets of Rust (see @(see subsets))
     that gives types to the expressions and the patterns of a crate.
     It is defined on the abstract syntax of
     @(see rust$::syntax-for-tools),
     for crates whose names are resolved:
     an item is written as a path from @('crate'),
     as in @('crate::S'),
     and a name without a path is a local or a primitive type.")
   (xdoc::p
    "Its types are values of their own fixtype (see @(see types)),
     and the signatures of the items of a crate are its environment.")
   (xdoc::p
    "Typing is defined on elaborated crates:
     resolved crates in which what rustc infers is written.
     The integer literals of an elaborated crate have suffixes,
     as in @('1u8'),
     its @('let') statements have types,
     its patterns bind as they are written,
     with @('&') patterns and @('ref') bindings
     where rustc's default binding modes would put them,
     and a mutable reference is moved only where rustc moves it,
     since its implicit reborrows are written, as in @('f(&mut *r)').
     The judgment of @(see typing) relates an elaborated crate
     to the typings of its items,
     with a rule for each construct.
     The @(see type-checker) computes the typings,
     and @(see type-checker-correctness) proves it sound and complete
     for the judgment.")
   (xdoc::p
    "What rustc infers is specified by the judgment of inference
     (see @(tsee crate-inference-p)),
     with a rule for each construct after rustc's checking.
     @(see inference) computes the typings with variables
     to which the judgment relates a crate,
     and @(see inference-correctness) proves it sound and complete
     for the judgment.")
   (xdoc::p
    "A crate elaborates to the crate in which its inferred types are written,
     if that crate is well typed (see @(tsee crate-elaborates-to-p)).
     The @(see elaborator) computes it
     with inference and the type checker,
     and is proved sound and complete for this judgment.")
   (xdoc::p
    "An elaborated crate adjusts to the crate
     in which the dereferences that its types imply are written
     (see @(see adjustments)),
     such as those of a field access through a reference.
     The dynamic semantics is defined on adjusted crates,
     and needs no types.")
   (xdoc::p
    "The patterns of a well-typed elaborated crate must also be
     irrefutable in the @('let')s and the parameters,
     and exhaustive in the arms of each @('match'),
     with range patterns that have values:
     the judgment of @(see exhaustiveness),
     which the @(see pattern-checker) decides
     with rustc's usefulness algorithm.
     @(see pattern-checker-correctness) proves the algorithm
     sound and complete for matrices of patterns.")
   (xdoc::p
    "A simpler judgment gives types to adjusted crates
     (see @(see typing-of-adjusted-crates)),
     without expected types and automatic dereferences.
     It is for proving type soundness.
     @(see adjustments-correctness) proves that
     the adjusted crate of a well-typed crate with valid patterns
     is well typed by this judgment.")))
