# Specifications of particular implementations

This directory is the place for definitions of what one named
implementation does, where the books of the Unicode library (the parent
directory) are not a sufficient model of it.  Nothing is specified here
yet: the directory fixes where such specifications go and by which
rules.

## Why it is apart

The library has definitions of three kinds (see "Definitions that are
not from the specifications" in `../README.md`):

- Definitions of the Unicode specifications.  They are the target of
  the verification of an implementation that follows the
  specifications.
- Definitions of nonconforming behaviors: what implementations do where
  that is not what a specification asks for.
- Definitions of unspecified behaviors: what implementations do where
  the specifications do not address the matter.

The second and the third kind are in the library when they can be
stated with the Unicode data and the other definitions of the library.
What is left goes here: a behavior that can only be stated for one
implementation, because it depends on how that implementation works
(the automaton that it builds, its syntax, its interface).

## Rules

- One subdirectory for each implementation, named for it:
  `rust-regex` for the Rust crate `regex`.
- The books of a subdirectory may name the implementation.  The books
  of the library do not, apart from the topic `unicode-coverage`.
- The books of a subdirectory include books of the library and build
  on their definitions.  The book `top` of the library does not include
  them, and no topic of the library depends on them.
- Each definition says which version of the implementation it
  describes; whether the behavior is nonconforming or unspecified, and
  what the specification says; which definition of the library it
  stands in for, if any; and where the evidence is: the documentation
  of the implementation, or a comparison in `../validation`.
- Where a definition agrees with one of the library, there is a
  theorem that says when.

## Contents

| Subdirectory | Implementation | State |
|--------------|----------------|-------|
| `rust-regex` | The Rust crate `regex` | Nothing specified yet; `rust-regex/README.md` lists what is known to be needed. |
