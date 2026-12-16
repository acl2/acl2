; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "spans")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ node-information
  :parents (syntax-for-tools)
  :short "The information that every node of the abstract syntax carries."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every node of the abstract syntax of Rust
     has a component of one fixtype, @(tsee node-info),
     which says where the node comes from.
     For now it holds the span of the node:
     where its text starts and ends in its source unit
     (see @(see spans) and @(see source-units)).")
   (xdoc::p
    "The information is one product, the same for every kind of node,
     so that it can grow without changing the constructors of the
     abstract syntax.
     The stages after the parser add to it what they need:
     an identifier for each node, given when names are resolved;
     which source unit the span refers to,
     once a program is made of several units
     and a macro expansion brings together text from more than one;
     and the expansion that produced the node,
     which says, for the code that a macro invocation expands to,
     which invocation it came from.")
   (xdoc::p
    "The information is in the nodes, not beside the tree.
     So two occurrences of the same code are different values,
     since their spans differ,
     and what is said about abstract syntax trees
     is said modulo this information:
     the abstract syntax comes with a function
     that replaces the information of every node by a fixed value.")
   (xdoc::p
    "What later stages compute for a node,
     such as what a name resolves to or the type of an expression,
     is not part of this information."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod node-info
  :short "Fixtype of the information of a node."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of a node goes from the start of its first token
     after its outer attributes to the end of its last token:
     it is the text that the outer attributes apply to,
     as in rustc's syntax tree.
     The outer attributes are nodes of their own, which the node holds,
     with their spans, before its span;
     so the text of a node with its outer attributes
     goes from the start of the first of them
     to the end of the span of the node.
     A node that a transformation makes, and that no text describes,
     has the span of @(tsee irr-node-info)."))
  ((span span))
  :pred node-infop)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-node-info
  :short "A node-information witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is also the information that the erasure of node information
     puts on every node.
     See @(see rust::irr-edition) for
     the purpose of these witnesses."))
  :type node-infop
  :body (make-node-info :span (irr-span)))
