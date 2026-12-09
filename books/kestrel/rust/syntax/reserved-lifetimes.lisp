; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "abstract-syntax-trees")
(include-book "keywords")

(include-book "kestrel/fty/deffold-reduce" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ reserved-lifetimes
  :parents (syntax-for-tools)
  :short "Lifetimes and labels whose names are reserved in an edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "A lifetime token is a quote and a name,
     and the name can be a keyword, as in @(''fn'):
     such a token can be in the input of a macro.
     Where the syntax has a lifetime or a label, though,
     the name is not a keyword:
     the Reference's @('LIFETIME_OR_LABEL') leaves the keywords out,
     and rustc's parser reports each lifetime and each label
     whose name is a keyword of the edition,
     also in code that conditional compilation removes.
     So @('&'fn u8') and @(''fn: loop {}') are errors
     in both supported editions, 2021 and 2024,
     and @('&'gen u8') is an error in the edition 2024 only,
     where @('gen') is a keyword.
     A raw lifetime, as in @(''r#fn'), is never reserved.
     Neither is the lifetime @(''static'),
     though @('static') is a keyword,
     nor the lifetime @(''_').")
   (xdoc::p
    "The parser does not depend on the edition (see @(see parser)):
     the tokens that it takes were made in an edition,
     which decided which names are keywords and which are identifiers,
     but a lifetime token is the same in both editions.
     So this check is made on the abstract syntax tree
     that the parser returns,
     by the functions that parse a source unit,
     which know its edition (see @(see parser-entry-points)).
     The lifetimes in the token trees of a macro invocation
     and of an attribute are not checked,
     as they are not by rustc's parser.")
   (xdoc::p
    "What does not depend on the edition is in the parser,
     and in the specification of parsing (see @(see grammaticality)):
     a label is not @(''static') or @(''_'),
     which are lifetimes only.")
   (xdoc::p
    "We define the lifetimes with reserved names of a tree
     (see @(see abstract-syntax-reserved-lifetimes)).
     A tree passes the check when it has none."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lifetime-reserved-p ((lifetime lifetimep) (edition rust::editionp))
  :returns (yes/no booleanp)
  :short "Check if a lifetime, or a label, has a name
          that is reserved in an edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's check in @('expect_lifetime') and @('eat_label'):
     the lifetime is not raw and its name is a keyword of the edition,
     strict or reserved (see @(tsee keyword-p)),
     other than @('static').
     rustc's check of a label also has @(''static') and @(''_'),
     which the parser rejects as labels in both editions
     (see @(see reserved-lifetimes))."))
  (b* (((lifetime lifetime)))
    (and (not lifetime.raw)
         (keyword-p lifetime.name edition)
         (not (equal lifetime.name "static")))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel lifetime-listp-of-append
  (implies (and (lifetime-listp x)
                (lifetime-listp y))
           (lifetime-listp (append x y)))
  :induct t
  :enable binary-append)

(define lifetime-list-append ((x lifetime-listp) (y lifetime-listp))
  :returns (z lifetime-listp)
  :short "Put two lists of lifetimes together."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee append) on lists of lifetimes,
     with a result that is a list of lifetimes without hypotheses,
     as the fold below needs for the results that it combines."))
  (mbe :logic (append (lifetime-list-fix x) (lifetime-list-fix y))
       :exec (append x y)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce reserved-lifetimes
  :types (lifetime
          lifetime-option
          lifetime-list
          lifetime-bounds
          lifetime-bounds-option
          use-bound-generic-arg
          use-bound-generic-arg-list
          abstract-syntax-fixtypes
          crate)
  :extra-args ((edition rust::editionp))
  :result lifetime-listp
  :default nil
  :combine lifetime-list-append
  :override ((lifetime (and (lifetime-reserved-p lifetime edition)
                            (list (lifetime-fix lifetime)))))
  :name abstract-syntax-reserved-lifetimes
  :parents (reserved-lifetimes)
  :short "The lifetimes and labels of a tree
          whose names are reserved in an edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is a function @('<type>-reserved-lifetimes')
     for each fixtype of the abstract syntax
     whose values can contain lifetimes
     (see @(see abstract-syntax-trees)).
     It returns the lifetimes and the labels in the tree
     that are reserved in the edition (see @(tsee lifetime-reserved-p)),
     in the order of the components of each node.
     The node information of each says where it is.")
   (xdoc::p
    "The fixtypes that are not among the @(':types') hold no lifetimes:
     identifiers, literals, simple paths, visibilities, use trees,
     and the qualifiers of functions.
     The token trees in macro invocations and in attributes
     are not among them either,
     so the lifetime tokens in them are not looked at.")))
