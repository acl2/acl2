; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "centaur/fty/top" :dir :system)
(include-book "std/util/defirrelevant" :dir :system)
(include-book "std/util/defval" :dir :system)

(include-book "std/basic/controlled-configuration" :dir :system)
(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ versions
  :parents (rust)
  :short "Versions of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rust is released every six weeks:
     a version of the compiler, with its standard library
     and its documentation, among which the Reference.
     A release can make a feature of the language stable,
     such as new syntax,
     and its compiler can reject what an earlier one accepted by mistake.
     So the language that a program is written in
     is that of a version of the compiler,
     together with an edition (see @(see editions)).")
   (xdoc::p
    "We support the versions 1.87.0 and 1.100.0.
     The differences between them that affect this library include:
     let chains in the conditions of @('if') and @('while'),
     in the edition 2024, and @('let') in the guards of match arms,
     which 1.100.0 accepts and 1.87.0 does not;
     a few forms that 1.87.0 accepts and 1.100.0 does not,
     such as @('where T = U') and a suffix on a tuple index;
     the version of Unicode whose tables say
     which characters an identifier may have;
     and whether the names of lifetimes are normalized.
     The parser reads the syntax of both versions,
     and a check after it rejects what the version does not allow
     (see @(see rust$::version-restrictions))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum version
  :short "Fixtype of versions of Rust."
  :long
  (xdoc::topstring
   (xdoc::p
    "We model the versions 1.87.0 and 1.100.0."))
  (:1.87.0 ())
  (:1.100.0 ())
  :pred versionp)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-version
  :short "A version witness."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee irr-edition) for the convention."))
  :type versionp
  :body (version-1.100.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defval *default-version*
  :short "The default version (Rust 1.100.0)."
  (version-1.100.0))
