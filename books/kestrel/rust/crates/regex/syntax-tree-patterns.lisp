; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "abstract-syntax")
(include-book "syntax-trees")

(include-book "kestrel/unicode/utf-8" :dir :system)
(include-book "kestrel/utilities/strings/strings-codes" :dir :system)

(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-syntax-tree-patterns
  :parents (regex-crate)
  :short "The pattern that a syntax tree of the parser of the crate
          stands for."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parser of the crate @('regex-syntax') makes a tree of a pattern
     (see @(see regex-syntax-trees)).
     The function @(tsee regex-ast-ast-to-pattern)
     gives the pattern of our abstract syntax
     (see @(see regex-abstract-syntax)) that a tree stands for.
     With it, what the specification says of a pattern
     can be compared with what the crate does
     with any text of a pattern that its parser accepts:
     the crate parses the text, and the specification takes the pattern
     of the tree (see @(see regex-differential-testing)).
     For a verification of the crate, it is the relation
     between a tree in the memory of the crate
     and the pattern of the specification.")
   (xdoc::p
    "The functions are of the version 0.8.12 of @('regex-syntax'),
     whose trees the fixtypes mirror.
     Each has the name of a fixtype of the tree, @('-to-')
     and what it gives.
     They are total: they give a pattern for every value of the fixtypes,
     also for those that the parser does not make.")
   (xdoc::h3 "What a tree has that a pattern does not have")
   (xdoc::p
    "The abstract syntax keeps less than the tree.
     What it does not keep makes no difference
     to whether the crate accepts a pattern or to what the pattern matches:
     the comparison with the crate checks that,
     on patterns that are written in each of the ways below
     (see @(see regex-differential-testing)).")
   (xdoc::ul
    (xdoc::li
     "The spans: where in the text of the pattern each part is.")
    (xdoc::li
     "The comments and the white space of a pattern,
      which the parser reads where the flag @('x') is on:
      the tree has no white space, and the comments are beside the tree
      (see @(tsee regex-ast-with-comments)).")
    (xdoc::li
     "How a character is written, but for one thing:
      whether it is @('\\x') with two hexadecimal digits
      (see @(tsee regex-ast-literal-fixed-hex-p)),
      and that only outside the bracketed classes,
      as in the abstract syntax.")
    (xdoc::li
     "Whether a Unicode class of one letter has braces,
      and whether the name and the value of a Unicode class
      are joined by @('=') or by a colon.")
    (xdoc::li
     "Whether a group with a name is written with @('(?P<') or @('(?<'),
      and whether @('\\b{start}') and @('\\b{end}')
      are written @('\\<') and @('\\>').")
    (xdoc::li
     "The number of each capture group, which the tree records:
      in a pattern it is the place of the group among the capture groups,
      in the order of their opening parentheses
      (see @(tsee regex-ast-ast-capture-indexes))."))
   (xdoc::h3 "The trees that the parser makes")
   (xdoc::p
    "In a tree that the parser makes,
     a concatenation, an alternation
     and a union of the items of a bracketed class
     have two or more elements:
     the parser turns a list of one element into that element,
     and one of no element into the empty pattern or the empty item
     (the methods @('into_ast') of @('Concat') and of @('Alternation')
     and the method @('into_item') of @('ClassSetUnion'),
     in the file @('src/ast/mod.rs')).
     The predicate @(tsee regex-ast-ast-no-short-list-p) says so of a tree.
     For such a tree, the nesting that the parser of the crate counts
     in the tree (see @(tsee regex-ast-ast-nesting))
     is the nesting of the pattern (see @(tsee regex-pattern-nesting)),
     on which the translation puts the limit of the crate:
     see @(see regex-syntax-tree-pattern-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel unsigned-byte-listp-8-of-uchar=>utf8-when-scalar-value-p
  (implies (unicode::scalar-value-p sv)
           (acl2::unsigned-byte-listp 8 (acl2::uchar=>utf8 sv)))
  :enable unicode::uchar?-is-scalar-value-p)

(defrulel unsigned-byte-listp-8-of-ustring=>utf8-when-scalar-value-listp
  (implies (unicode::scalar-value-listp svs)
           (acl2::unsigned-byte-listp 8 (acl2::ustring=>utf8 svs)))
  :induct (len svs)
  :enable len)

(define regex-ast-string-name ((string unicode::scalar-value-listp))
  :returns (name stringp)
  :short "The name of the abstract syntax for a string of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string of a tree is a list of scalar values.
     A name of the abstract syntax is an ACL2 string
     whose characters have the codes of the bytes
     of the UTF-8 encoding of the name (see @(see regex-abstract-syntax)).
     The encoder is that of @('[books]/unicode')
     (@('acl2::ustring=>utf8'))."))
  (acl2::nats=>string
   (acl2::ustring=>utf8 (unicode::scalar-value-list-fix string)))
  :guard-hints
  (("Goal" :in-theory (enable unicode::ustring?-is-scalar-value-listp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-ast-flag-to-flag ((flag regex-ast-flagp))
  :returns (new-flag regex-flagp)
  :short "The flag of the abstract syntax for a flag of a tree."
  (regex-ast-flag-case
   flag
   :case-insensitive (regex-flag-case-insensitive)
   :multi-line (regex-flag-multi-line)
   :dot-matches-new-line (regex-flag-dot-matches-new-line)
   :swap-greed (regex-flag-swap-greed)
   :unicode (regex-flag-unicode)
   :crlf (regex-flag-crlf)
   :ignore-whitespace (regex-flag-ignore-whitespace))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-flags-item-list-to-flag-list
  ((items regex-ast-flags-item-listp))
  :returns (flags regex-flag-listp)
  :short "The flags of a list of items of a tree, without the hyphens."
  (b* (((when (endp items)) nil)
       (rest (regex-ast-flags-item-list-to-flag-list (cdr items)))
       (kind (regex-ast-flags-item->kind (car items))))
    (regex-ast-flags-item-kind-case
     kind
     :negation rest
     :flag (cons (regex-ast-flag-to-flag kind.a0) rest)))
  :measure (len items)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-flags-items-before-negation
  ((items regex-ast-flags-item-listp))
  :returns (before regex-ast-flags-item-listp)
  :short "The items of a list of items of a tree before the first hyphen."
  (b* (((when (endp items)) nil)
       (item (regex-ast-flags-item-fix (car items)))
       (kind (regex-ast-flags-item->kind item)))
    (regex-ast-flags-item-kind-case
     kind
     :negation nil
     :flag (cons item
                 (regex-ast-flags-items-before-negation (cdr items)))))
  :measure (len items)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-flags-items-after-negation
  ((items regex-ast-flags-item-listp))
  :returns (after regex-ast-flags-item-listp)
  :short "The items of a list of items of a tree after the first hyphen."
  (b* (((when (endp items)) nil)
       (kind (regex-ast-flags-item->kind (car items))))
    (regex-ast-flags-item-kind-case
     kind
     :negation (regex-ast-flags-item-list-fix (cdr items))
     :flag (regex-ast-flags-items-after-negation (cdr items))))
  :measure (len items)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-flags-to-flag-change ((flags regex-ast-flagsp))
  :returns (change regex-flag-changep)
  :short "The change of flags of the abstract syntax
          for the flags of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flags before the first hyphen are set,
     and those after it are cleared.
     The parser makes no list with two hyphens,
     and none in which no flag follows the hyphen.
     For a list with more hyphens, every flag after the first one
     is cleared here; so it is for the translator of the crate
     (the function @('Flags::from_ast') of the file
     @('src/hir/translate.rs') of @('regex-syntax') 0.8.12)."))
  (b* ((items (regex-ast-flags->items flags)))
    (regex-flag-change
     (regex-ast-flags-item-list-to-flag-list
      (regex-ast-flags-items-before-negation items))
     (regex-ast-flags-item-list-to-flag-list
      (regex-ast-flags-items-after-negation items))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-ast-literal-fixed-hex-p ((literal regex-ast-literalp))
  :returns (yes/no booleanp)
  :short "Whether a literal of a tree is written
          as @('\\x') with two hexadecimal digits."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is when the method @('byte') of the type @('Literal')
     of the crate gives a byte (the file @('src/ast/mod.rs')
     of @('regex-syntax') 0.8.12):
     the kind is @('HexFixed') with the letter @('x'),
     and the character is below 0x100,
     which it is in every such literal that the parser makes.
     It is the boolean @('fixed-hex') of a literal of the abstract syntax
     (see @(tsee regex-pattern))."))
  (b* (((regex-ast-literal literal)))
    (and (regex-ast-literal-kind-case
          literal.kind
          :hex-fixed (regex-ast-hex-literal-kind-case literal.kind.a0
                                                      :x t
                                                      :otherwise nil)
          :otherwise nil)
         (< literal.c #x100)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-ast-class-perl-kind-to-perl-class
  ((kind regex-ast-class-perl-kindp))
  :returns (class regex-perl-classp)
  :short "The Perl class of the abstract syntax
          for the kind of a Perl class of a tree."
  (regex-ast-class-perl-kind-case
   kind
   :digit (regex-perl-class-digit)
   :space (regex-perl-class-space)
   :word (regex-perl-class-word))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-class-ascii-kind-to-ascii-class
  ((kind regex-ast-class-ascii-kindp))
  :returns (class regex-ascii-classp)
  :short "The ASCII class of the abstract syntax
          for the kind of an ASCII class of a tree."
  (regex-ast-class-ascii-kind-case
   kind
   :alnum (regex-ascii-class-alnum)
   :alpha (regex-ascii-class-alpha)
   :ascii (regex-ascii-class-ascii)
   :blank (regex-ascii-class-blank)
   :cntrl (regex-ascii-class-cntrl)
   :digit (regex-ascii-class-digit)
   :graph (regex-ascii-class-graph)
   :lower (regex-ascii-class-lower)
   :print (regex-ascii-class-print)
   :punct (regex-ascii-class-punct)
   :space (regex-ascii-class-space)
   :upper (regex-ascii-class-upper)
   :word (regex-ascii-class-word)
   :xdigit (regex-ascii-class-xdigit))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-class-unicode-kind-to-unicode-class
  ((kind regex-ast-class-unicode-kindp))
  :returns (class regex-unicode-classp)
  :short "The Unicode class of the abstract syntax
          for the kind of a Unicode class of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "A name of one letter without braces is the name of that letter.
     Of the three operators, only @('!=') is kept, as a boolean."))
  (regex-ast-class-unicode-kind-case
   kind
   :one-letter (regex-unicode-class-property
                (regex-ast-string-name (list kind.a0)))
   :named (regex-unicode-class-property (regex-ast-string-name kind.a0))
   :named-value (regex-unicode-class-property-value
                 (regex-ast-string-name kind.name)
                 (regex-ast-string-name kind.value)
                 (regex-ast-class-unicode-op-kind-case kind.op
                                                       :not-equal t
                                                       :otherwise nil)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-class-set-to-class-set
  :short "The set of the abstract syntax
          for what a bracketed class of a tree has between its brackets."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item that is nothing is the union of no item.
     A character is the same however it is written."))

  (define regex-ast-class-set-to-class-set ((set regex-ast-class-setp))
    :returns (new-set regex-class-setp)
    (regex-ast-class-set-case
     set
     :item (regex-ast-class-set-item-to-class-set set.a0)
     :binary-op
     (b* (((regex-ast-class-set-binary-op op) set.a0)
          (left (regex-ast-class-set-to-class-set op.lhs))
          (right (regex-ast-class-set-to-class-set op.rhs)))
       (regex-ast-class-set-binary-op-kind-case
        op.kind
        :intersection (regex-class-set-intersection left right)
        :difference (regex-class-set-difference left right)
        :symmetric-difference (regex-class-set-symmetric-difference
                               left right))))
    :measure (regex-ast-class-set-count set))

  (define regex-ast-class-set-item-to-class-set
    ((item regex-ast-class-set-itemp))
    :returns (new-set regex-class-setp)
    :parents (regex-ast-class-set-to-class-set)
    :short "The set of the abstract syntax
            for an item of a bracketed class of a tree."
    (regex-ast-class-set-item-case
     item
     :empty (regex-class-set-union nil)
     :literal (regex-class-set-literal (regex-ast-literal->c item.a0))
     :range (b* (((regex-ast-class-set-range range) item.a0))
              (regex-class-set-range (regex-ast-literal->c range.start)
                                     (regex-ast-literal->c range.end)))
     :ascii (b* (((regex-ast-class-ascii class) item.a0))
              (regex-class-set-ascii
               (regex-ast-class-ascii-kind-to-ascii-class class.kind)
               class.negated))
     :unicode (b* (((regex-ast-class-unicode class) item.a0))
                (regex-class-set-unicode
                 (regex-ast-class-unicode-kind-to-unicode-class class.kind)
                 class.negated))
     :perl (b* (((regex-ast-class-perl class) item.a0))
             (regex-class-set-perl
              (regex-ast-class-perl-kind-to-perl-class class.kind)
              class.negated))
     :bracketed (b* (((regex-ast-class-bracketed class) item.a0))
                  (regex-class-set-bracketed
                   class.negated
                   (regex-ast-class-set-to-class-set class.kind)))
     :union (regex-class-set-union
             (regex-ast-class-set-item-list-to-class-set-list
              (regex-ast-class-set-union->items item.a0))))
    :measure (regex-ast-class-set-item-count item))

  (define regex-ast-class-set-item-list-to-class-set-list
    ((items regex-ast-class-set-item-listp))
    :returns (new-sets regex-class-set-listp)
    :parents (regex-ast-class-set-to-class-set)
    :short "The sets of the abstract syntax
            for the items of a list of a tree."
    (if (endp items)
        nil
      (cons (regex-ast-class-set-item-to-class-set (car items))
            (regex-ast-class-set-item-list-to-class-set-list (cdr items))))
    :measure (regex-ast-class-set-item-list-count items))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-class-set-to-class-set)

  (fty::deffixequiv-mutual regex-ast-class-set-to-class-set))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-ast-assertion-kind-to-assertion
  ((kind regex-ast-assertion-kindp))
  :returns (assertion regex-assertionp)
  :short "The assertion of the abstract syntax
          for the kind of an assertion of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two ways of writing the start of a word are one assertion,
     and so are those of the end of a word."))
  (regex-ast-assertion-kind-case
   kind
   :start-line (regex-assertion-start)
   :end-line (regex-assertion-end)
   :start-text (regex-assertion-start-of-haystack)
   :end-text (regex-assertion-end-of-haystack)
   :word-boundary (regex-assertion-word-boundary)
   :not-word-boundary (regex-assertion-not-word-boundary)
   :word-boundary-start (regex-assertion-word-start)
   :word-boundary-end (regex-assertion-word-end)
   :word-boundary-start-angle (regex-assertion-word-start)
   :word-boundary-end-angle (regex-assertion-word-end)
   :word-boundary-start-half (regex-assertion-word-start-half)
   :word-boundary-end-half (regex-assertion-word-end-half))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ast-repetition-op-to-operator ((op regex-ast-repetition-opp))
  :returns (operator regex-repetition-operatorp)
  :short "The repetition operator of the abstract syntax
          for a repetition operator of a tree."
  (b* ((kind (regex-ast-repetition-op->kind op)))
    (regex-ast-repetition-kind-case
     kind
     :zero-or-one (regex-repetition-operator-zero-or-one)
     :zero-or-more (regex-repetition-operator-zero-or-more)
     :one-or-more (regex-repetition-operator-one-or-more)
     :range (regex-ast-repetition-range-case
             kind.a0
             :exactly (regex-repetition-operator-exactly kind.a0.a0)
             :at-least (regex-repetition-operator-at-least kind.a0.a0)
             :bounded (regex-repetition-operator-between kind.a0.a0
                                                         kind.a0.a1))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-ast-to-pattern
  :short "The pattern of the abstract syntax for a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each form of the tree is the form of the abstract syntax
     for the same form of a pattern.
     A repetition is lazy if the tree says that it is not greedy,
     which is whether a @('?') follows the operator
     and not whether the repetition takes as little as it can:
     that also depends on the flag @('U')."))

  (define regex-ast-ast-to-pattern ((ast regex-ast-astp))
    :returns (pattern regex-patternp)
    (regex-ast-ast-case
     ast
     :empty (regex-pattern-empty)
     :flags (regex-pattern-set-flags
             (regex-ast-flags-to-flag-change
              (regex-ast-set-flags->flags ast.a0)))
     :literal (regex-pattern-literal
               (regex-ast-literal->c ast.a0)
               (regex-ast-literal-fixed-hex-p ast.a0))
     :dot (regex-pattern-dot)
     :assertion (regex-pattern-assertion
                 (regex-ast-assertion-kind-to-assertion
                  (regex-ast-assertion->kind ast.a0)))
     :class-unicode (b* (((regex-ast-class-unicode class) ast.a0))
                      (regex-pattern-unicode-class
                       (regex-ast-class-unicode-kind-to-unicode-class
                        class.kind)
                       class.negated))
     :class-perl (b* (((regex-ast-class-perl class) ast.a0))
                   (regex-pattern-perl-class
                    (regex-ast-class-perl-kind-to-perl-class class.kind)
                    class.negated))
     :class-bracketed (b* (((regex-ast-class-bracketed class) ast.a0))
                        (regex-pattern-bracketed-class
                         class.negated
                         (regex-ast-class-set-to-class-set class.kind)))
     :repetition (b* (((regex-ast-repetition repetition) ast.a0))
                   (regex-pattern-repetition
                    (regex-ast-ast-to-pattern repetition.ast)
                    (regex-ast-repetition-op-to-operator repetition.op)
                    (not repetition.greedy)))
     :group (b* (((regex-ast-group group) ast.a0)
                 (sub (regex-ast-ast-to-pattern group.ast)))
              (regex-ast-group-kind-case
               group.kind
               :capture-index (regex-pattern-capture sub)
               :capture-name (regex-pattern-named-capture
                              (regex-ast-string-name
                               (regex-ast-capture-name->name group.kind.name))
                              sub)
               :non-capturing (regex-pattern-group
                               (regex-ast-flags-to-flag-change group.kind.a0)
                               sub)))
     :alternation (regex-pattern-alternation
                   (regex-ast-ast-list-to-pattern-list
                    (regex-ast-alternation->asts ast.a0)))
     :concat (regex-pattern-concatenation
              (regex-ast-ast-list-to-pattern-list
               (regex-ast-concat->asts ast.a0))))
    :measure (regex-ast-ast-count ast))

  (define regex-ast-ast-list-to-pattern-list ((asts regex-ast-ast-listp))
    :returns (patterns regex-pattern-listp)
    :parents (regex-ast-ast-to-pattern)
    :short "The patterns of the abstract syntax for the trees of a list."
    (if (endp asts)
        nil
      (cons (regex-ast-ast-to-pattern (car asts))
            (regex-ast-ast-list-to-pattern-list (cdr asts))))
    :measure (regex-ast-ast-list-count asts))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-ast-to-pattern)

  (fty::deffixequiv-mutual regex-ast-ast-to-pattern))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-class-set-nesting
  :short "How deep the parts of a set of a tree are nested,
          as the parser of the crate counts it."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regex-ast-ast-nesting).
     A bracketed class inside the set counts for one,
     and so do a union of items and a set operation,
     around what is inside them."))

  (define regex-ast-class-set-nesting ((set regex-ast-class-setp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    (regex-ast-class-set-case
     set
     :item (regex-ast-class-set-item-nesting set.a0)
     :binary-op
     (b* (((regex-ast-class-set-binary-op op) set.a0))
       (+ 1 (max (regex-ast-class-set-nesting op.lhs)
                 (regex-ast-class-set-nesting op.rhs)))))
    :measure (regex-ast-class-set-count set))

  (define regex-ast-class-set-item-nesting ((item regex-ast-class-set-itemp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    :parents (regex-ast-class-set-nesting)
    :short "How deep the parts of an item of a set of a tree are nested."
    (regex-ast-class-set-item-case
     item
     :bracketed (+ 1 (regex-ast-class-set-nesting
                      (regex-ast-class-bracketed->kind item.a0)))
     :union (+ 1 (regex-ast-class-set-item-list-nesting
                  (regex-ast-class-set-union->items item.a0)))
     :otherwise 0)
    :measure (regex-ast-class-set-item-count item))

  (define regex-ast-class-set-item-list-nesting
    ((items regex-ast-class-set-item-listp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    :parents (regex-ast-class-set-nesting)
    :short "The largest nesting of the items of a list of a tree."
    (if (endp items)
        0
      (max (regex-ast-class-set-item-nesting (car items))
           (regex-ast-class-set-item-list-nesting (cdr items))))
    :measure (regex-ast-class-set-item-list-count items))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-class-set-nesting)

  (fty::deffixequiv-mutual regex-ast-class-set-nesting))

;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-ast-nesting
  :short "How deep the parts of a tree are nested,
          as the parser of the crate counts it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parser of the crate rejects a pattern
     whose tree is nested deeper than a limit.
     It walks the tree that it has made and counts,
     for each part, the parts around it and the part itself
     that are a bracketed class, a repetition, a group,
     an alternation or a concatenation,
     and inside a bracketed class those that are a bracketed class,
     a union or a set operation
     (the type @('NestLimiter') of the file @('src/ast/parse.rs')
     of @('regex-syntax') 0.8.12);
     the pattern is rejected if the count of some part is above the limit.
     This function gives the largest count of the parts of a tree.
     For a tree in which no list is short, it is the nesting
     of the pattern of the tree (see @(tsee regex-pattern-nesting)),
     by the theorem
     @('regex-pattern-nesting-of-regex-ast-ast-to-pattern')."))

  (define regex-ast-ast-nesting ((ast regex-ast-astp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    (regex-ast-ast-case
     ast
     :class-bracketed (+ 1 (regex-ast-class-set-nesting
                            (regex-ast-class-bracketed->kind ast.a0)))
     :repetition (+ 1 (regex-ast-ast-nesting
                       (regex-ast-repetition->ast ast.a0)))
     :group (+ 1 (regex-ast-ast-nesting (regex-ast-group->ast ast.a0)))
     :alternation (+ 1 (regex-ast-ast-list-nesting
                        (regex-ast-alternation->asts ast.a0)))
     :concat (+ 1 (regex-ast-ast-list-nesting
                   (regex-ast-concat->asts ast.a0)))
     :otherwise 0)
    :measure (regex-ast-ast-count ast))

  (define regex-ast-ast-list-nesting ((asts regex-ast-ast-listp))
    :returns (depth natp :rule-classes (:rewrite :type-prescription))
    :parents (regex-ast-ast-nesting)
    :short "The largest nesting of the trees of a list."
    (if (endp asts)
        0
      (max (regex-ast-ast-nesting (car asts))
           (regex-ast-ast-list-nesting (cdr asts))))
    :measure (regex-ast-ast-list-count asts))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-ast-nesting)

  (fty::deffixequiv-mutual regex-ast-ast-nesting))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-class-set-no-short-list-p
  :short "Check that every union of items in a set of a tree
          has two or more items."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regex-ast-ast-no-short-list-p)."))

  (define regex-ast-class-set-no-short-list-p ((set regex-ast-class-setp))
    :returns (yes/no booleanp)
    (regex-ast-class-set-case
     set
     :item (regex-ast-class-set-item-no-short-list-p set.a0)
     :binary-op
     (b* (((regex-ast-class-set-binary-op op) set.a0))
       (and (regex-ast-class-set-no-short-list-p op.lhs)
            (regex-ast-class-set-no-short-list-p op.rhs))))
    :measure (regex-ast-class-set-count set))

  (define regex-ast-class-set-item-no-short-list-p
    ((item regex-ast-class-set-itemp))
    :returns (yes/no booleanp)
    :parents (regex-ast-class-set-no-short-list-p)
    :short "Check that every union of items in an item of a tree
            has two or more items."
    (regex-ast-class-set-item-case
     item
     :bracketed (regex-ast-class-set-no-short-list-p
                 (regex-ast-class-bracketed->kind item.a0))
     :union (b* ((items (regex-ast-class-set-union->items item.a0)))
              (and (consp items)
                   (consp (cdr items))
                   (regex-ast-class-set-item-list-no-short-list-p items)))
     :otherwise t)
    :measure (regex-ast-class-set-item-count item))

  (define regex-ast-class-set-item-list-no-short-list-p
    ((items regex-ast-class-set-item-listp))
    :returns (yes/no booleanp)
    :parents (regex-ast-class-set-no-short-list-p)
    :short "Check that every union of items in the items of a list
            has two or more items."
    (or (endp items)
        (and (regex-ast-class-set-item-no-short-list-p (car items))
             (regex-ast-class-set-item-list-no-short-list-p (cdr items))))
    :measure (regex-ast-class-set-item-list-count items))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-class-set-no-short-list-p)

  (fty::deffixequiv-mutual regex-ast-class-set-no-short-list-p))

;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-ast-no-short-list-p
  :short "Check that every concatenation, every alternation
          and every union of items of a tree has two or more elements."
  :long
  (xdoc::topstring
   (xdoc::p
    "The trees that the parser of the crate makes are so
     (see @(see regex-syntax-tree-patterns)).
     The differential tests check it of every tree
     that they read (see @(see regex-differential-testing))."))

  (define regex-ast-ast-no-short-list-p ((ast regex-ast-astp))
    :returns (yes/no booleanp)
    (regex-ast-ast-case
     ast
     :class-bracketed (regex-ast-class-set-no-short-list-p
                       (regex-ast-class-bracketed->kind ast.a0))
     :repetition (regex-ast-ast-no-short-list-p
                  (regex-ast-repetition->ast ast.a0))
     :group (regex-ast-ast-no-short-list-p (regex-ast-group->ast ast.a0))
     :alternation (b* ((asts (regex-ast-alternation->asts ast.a0)))
                    (and (consp asts)
                         (consp (cdr asts))
                         (regex-ast-ast-list-no-short-list-p asts)))
     :concat (b* ((asts (regex-ast-concat->asts ast.a0)))
               (and (consp asts)
                    (consp (cdr asts))
                    (regex-ast-ast-list-no-short-list-p asts)))
     :otherwise t)
    :measure (regex-ast-ast-count ast))

  (define regex-ast-ast-list-no-short-list-p ((asts regex-ast-ast-listp))
    :returns (yes/no booleanp)
    :parents (regex-ast-ast-no-short-list-p)
    :short "Check that every concatenation, every alternation
            and every union of items of the trees of a list
            has two or more elements."
    (or (endp asts)
        (and (regex-ast-ast-no-short-list-p (car asts))
             (regex-ast-ast-list-no-short-list-p (cdr asts))))
    :measure (regex-ast-ast-list-count asts))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-ast-no-short-list-p)

  (fty::deffixequiv-mutual regex-ast-ast-no-short-list-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regex-ast-ast-capture-indexes
  :short "The numbers that a tree records for its capture groups,
          in the order of their opening parentheses."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parser of the crate gives each capture group a number
     when it reads its opening parenthesis, from 1,
     and the tree has the number:
     in the kind of a group without a name,
     and in the name of a group with a name.
     The abstract syntax has no numbers:
     the number of a group is its place among the capture groups.
     For a tree that the parser makes, this list
     is then the numbers from 1 to the number of the capture groups,
     which the differential tests check of every tree that they read
     (see @(see regex-differential-testing)).
     The theorem @('len-of-regex-ast-ast-capture-indexes')
     says that the list has one number for each capture group
     of the pattern of the tree."))

  (define regex-ast-ast-capture-indexes ((ast regex-ast-astp))
    :returns (indexes nat-listp)
    (regex-ast-ast-case
     ast
     :repetition (regex-ast-ast-capture-indexes
                  (regex-ast-repetition->ast ast.a0))
     :group (b* (((regex-ast-group group) ast.a0)
                 (inside (regex-ast-ast-capture-indexes group.ast)))
              (regex-ast-group-kind-case
               group.kind
               :capture-index (cons group.kind.a0 inside)
               :capture-name (cons (regex-ast-capture-name->index
                                    group.kind.name)
                                   inside)
               :non-capturing inside))
     :alternation (regex-ast-ast-list-capture-indexes
                   (regex-ast-alternation->asts ast.a0))
     :concat (regex-ast-ast-list-capture-indexes
              (regex-ast-concat->asts ast.a0))
     :otherwise nil)
    :measure (regex-ast-ast-count ast))

  (define regex-ast-ast-list-capture-indexes ((asts regex-ast-ast-listp))
    :returns (indexes nat-listp)
    :parents (regex-ast-ast-capture-indexes)
    :short "The numbers that the trees of a list record
            for their capture groups."
    (if (endp asts)
        nil
      (append (regex-ast-ast-capture-indexes (car asts))
              (regex-ast-ast-list-capture-indexes (cdr asts))))
    :measure (regex-ast-ast-list-count asts))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :returns-hints (("Goal" :in-theory (enable nat-listp)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regex-ast-ast-capture-indexes)

  (fty::deffixequiv-mutual regex-ast-ast-capture-indexes))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection regex-syntax-tree-pattern-theorems
  :short "Theorems about the pattern of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first three say that, for a tree in which no list is short
     (see @(tsee regex-ast-ast-no-short-list-p)),
     the nesting that the parser of the crate counts in the tree
     is the nesting of the pattern of the tree,
     for the sets of bracketed classes and for the trees.
     So the limit that the translation puts on the nesting of a pattern
     (see @(tsee regex-pattern-regular-expression))
     is, for the pattern of such a tree,
     the limit that the parser of the crate puts on the tree.
     The hypothesis is needed:
     a concatenation of one element counts for one in the tree
     and does not count in the pattern.")
   (xdoc::p
    "The last one says that the numbers
     that a tree records for its capture groups
     (see @(tsee regex-ast-ast-capture-indexes))
     are as many as the capture groups of the pattern of the tree."))

  (defrulel consp-of-regex-ast-class-set-item-list-to-class-set-list
    (equal (consp (regex-ast-class-set-item-list-to-class-set-list items))
           (consp items))
    :expand (regex-ast-class-set-item-list-to-class-set-list items))

  (defrulel cdr-of-regex-ast-class-set-item-list-to-class-set-list
    (implies (consp items)
             (equal (cdr (regex-ast-class-set-item-list-to-class-set-list
                          items))
                    (regex-ast-class-set-item-list-to-class-set-list
                     (cdr items))))
    :expand (regex-ast-class-set-item-list-to-class-set-list items))

  (defrulel consp-of-regex-ast-ast-list-to-pattern-list
    (equal (consp (regex-ast-ast-list-to-pattern-list asts))
           (consp asts))
    :expand (regex-ast-ast-list-to-pattern-list asts))

  (defrulel cdr-of-regex-ast-ast-list-to-pattern-list
    (implies (consp asts)
             (equal (cdr (regex-ast-ast-list-to-pattern-list asts))
                    (regex-ast-ast-list-to-pattern-list (cdr asts))))
    :expand (regex-ast-ast-list-to-pattern-list asts))

  (defthm-regex-ast-class-set-to-class-set-flag
    (defthm regex-class-set-nesting-of-regex-ast-class-set-to-class-set
      (implies (regex-ast-class-set-no-short-list-p set)
               (equal (regex-class-set-nesting
                       (regex-ast-class-set-to-class-set set))
                      (regex-ast-class-set-nesting set)))
      :flag regex-ast-class-set-to-class-set)
    (defthm regex-class-set-nesting-of-regex-ast-class-set-item-to-class-set
      (implies (regex-ast-class-set-item-no-short-list-p item)
               (equal (regex-class-set-nesting
                       (regex-ast-class-set-item-to-class-set item))
                      (regex-ast-class-set-item-nesting item)))
      :flag regex-ast-class-set-item-to-class-set)
    (defthm regex-class-set-list-nesting-of-regex-ast-class-set-item-list
      (implies (regex-ast-class-set-item-list-no-short-list-p items)
               (equal (regex-class-set-list-nesting
                       (regex-ast-class-set-item-list-to-class-set-list
                        items))
                      (regex-ast-class-set-item-list-nesting items)))
      :flag regex-ast-class-set-item-list-to-class-set-list)
    :hints (("Goal"
             :in-theory (enable regex-ast-class-set-to-class-set
                                regex-ast-class-set-item-to-class-set
                                regex-ast-class-set-item-list-to-class-set-list
                                regex-ast-class-set-nesting
                                regex-ast-class-set-item-nesting
                                regex-ast-class-set-item-list-nesting
                                regex-ast-class-set-no-short-list-p
                                regex-ast-class-set-item-no-short-list-p
                                regex-ast-class-set-item-list-no-short-list-p
                                regex-class-set-nesting
                                regex-class-set-list-nesting
                                max))))

  (defthm-regex-ast-ast-to-pattern-flag
    (defthm regex-pattern-nesting-of-regex-ast-ast-to-pattern
      (implies (regex-ast-ast-no-short-list-p ast)
               (equal (regex-pattern-nesting (regex-ast-ast-to-pattern ast))
                      (regex-ast-ast-nesting ast)))
      :flag regex-ast-ast-to-pattern)
    (defthm regex-pattern-list-nesting-of-regex-ast-ast-list-to-pattern-list
      (implies (regex-ast-ast-list-no-short-list-p asts)
               (equal (regex-pattern-list-nesting
                       (regex-ast-ast-list-to-pattern-list asts))
                      (regex-ast-ast-list-nesting asts)))
      :flag regex-ast-ast-list-to-pattern-list)
    :hints (("Goal"
             :in-theory (enable regex-ast-ast-to-pattern
                                regex-ast-ast-list-to-pattern-list
                                regex-ast-ast-nesting
                                regex-ast-ast-list-nesting
                                regex-ast-ast-no-short-list-p
                                regex-ast-ast-list-no-short-list-p
                                regex-pattern-nesting
                                regex-pattern-list-nesting
                                max))))

  (defthm-regex-ast-ast-to-pattern-flag
    (defthm len-of-regex-ast-ast-capture-indexes
      (equal (len (regex-ast-ast-capture-indexes ast))
             (regex-pattern-capture-count (regex-ast-ast-to-pattern ast)))
      :flag regex-ast-ast-to-pattern)
    (defthm len-of-regex-ast-ast-list-capture-indexes
      (equal (len (regex-ast-ast-list-capture-indexes asts))
             (regex-pattern-list-capture-count
              (regex-ast-ast-list-to-pattern-list asts)))
      :flag regex-ast-ast-list-to-pattern-list)
    :hints (("Goal"
             :in-theory (enable regex-ast-ast-to-pattern
                                regex-ast-ast-list-to-pattern-list
                                regex-ast-ast-capture-indexes
                                regex-ast-ast-list-capture-indexes
                                regex-pattern-capture-count
                                regex-pattern-list-capture-count
                                len)))))
