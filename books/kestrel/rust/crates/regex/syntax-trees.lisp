; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "kestrel/unicode/code-points" :dir :system)

(include-book "centaur/fty/top" :dir :system)
(include-book "std/basic/controlled-configuration" :dir :system)
(include-book "std/basic/two-nats-measure" :dir :system)
(include-book "xdoc/alter" :dir :system) ; for XDOC::WITHOUT-XDOC
(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

(local (include-book "kestrel/arithmetic-light/fix" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/utilities/acl2-count" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-syntax-trees
  :parents (regex-crate)
  :short "The syntax trees of the parser of the crate @('regex-syntax')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The crate @('regex') reads a pattern with the parser
     of the crate @('regex-syntax'),
     which makes a tree of the type @('Ast') or rejects the pattern.
     The fixtypes here mirror the types of that tree,
     as the file @('src/ast/mod.rs') of @('regex-syntax') 0.8.12
     declares them;
     that is the version of @('regex-syntax')
     that @('regex') 1.13.2 is built on.
     A tree that the crate makes of a pattern
     can so be turned into an ACL2 value,
     and the pattern of our abstract syntax that the tree stands for
     can be computed in ACL2
     (see @(see regex-syntax-tree-patterns))
     and compared with what the specification says of that pattern
     (see @(see regex-differential-testing)).")
   (xdoc::p
    "These fixtypes are not the syntax of the specification.
     That is the @(see regex-abstract-syntax),
     which follows the documentation of @('regex').
     The documentation of @('regex') says of @('regex-syntax')
     that it is an implementation detail,
     so these fixtypes are of one version of it.
     For another version whose types differ,
     the fixtypes would be others, with names of their own.")
   (xdoc::h3 "Names")
   (xdoc::p
    "Each struct of the module @('ast') is a product,
     and each enum a tagged sum.
     Its name is @('regex-ast-') and the name that the crate gives it,
     written in lower case with hyphens:
     the struct @('ClassSetRange') is @(tsee regex-ast-class-set-range),
     the enum @('LiteralKind') is @(tsee regex-ast-literal-kind),
     and the enum @('Ast') itself is @(tsee regex-ast-ast).
     The fields of a struct keep the names of the crate,
     with hyphens for underscores, and its order;
     the variants of an enum keep its order,
     and the keyword of each is its name, written in the same way:
     the variant @('HexFixed') of @('LiteralKind') is @(':hex-fixed').
     A field of a variant keeps its name if it has one;
     the fields without names are @('a0') and @('a1'), by their position.
     The topic of each fixtype gives the name of the crate
     for the type and for each variant.")
   (xdoc::p
    "The constructor of a variant has the name of the fixtype,
     a hyphen and the name of the variant,
     as @('regex-ast-literal-kind-hex-fixed'), with two exceptions.
     The enum @('ClassSet') has the variants @('Item') and @('BinaryOp'),
     and the module also has the types
     @('ClassSetItem') and @('ClassSetBinaryOp'),
     so the constructors of those two variants
     are @('regex-ast-class-set-of-item')
     and @('regex-ast-class-set-of-binary-op').")
   (xdoc::h3 "The other types of the tree")
   (xdoc::ul
    (xdoc::li
     "A box (@('Box<T>')) is its content.")
    (xdoc::li
     "A vector (@('Vec<T>')) is a list,
      whose fixtype has the name of the fixtype of the elements
      with @('-list').")
    (xdoc::li
     "A @('char') is a @(tsee unicode::scalar-value),
      and a @('String') is the list of its scalar values,
      a @(tsee unicode::scalar-value-list).")
    (xdoc::li
     "A number (@('u32') or @('usize')) is a natural number;
      the fixtypes do not bound it.")
    (xdoc::li
     "A @('bool') is a boolean."))
   (xdoc::h3 "What is mirrored")
   (xdoc::p
    "The fixtypes are those of every type of the module
     that a tree with its comments has a part of:
     the type @('WithComments'), which the method
     @('parse_with_comments') of the parser returns,
     and all the types that it is made of.
     The other two types that the module declares,
     @('Error') and @('ErrorKind'), are for a pattern
     that the parser rejects, and are not mirrored.
     The methods of the types are not here either.")
   (xdoc::p
    "Not every value of these fixtypes is a tree that the parser makes.
     A concatenation, an alternation and a union of the items of a class
     have two or more elements in the trees of the parser
     (see @(tsee regex-ast-ast-no-short-list-p)).
     The kind @(':octal') of a literal
     is only in the trees of a parser with an option
     that @('Regex::new') does not set.
     And no tree of the parser of this version
     has the kind @(':space') of the escapes of single characters
     (see @(tsee regex-ast-special-literal-kind)).")
   (xdoc::h3 "How the fixtypes are checked against the crate")
   (xdoc::p
    "The program of the differential tests
     (the directory @('tests/harness'))
     writes a tree of the crate with functions
     that take each struct apart by the names of all its fields
     and each enum by all its variants,
     so the Rust compiler checks them against the types
     of the version of @('regex-syntax') that the program is built with.
     The ACL2 side of the tests reads what the program writes
     into a value of these fixtypes, with the constructors,
     and checks the value with the recognizer of its fixtype.")
   (xdoc::p
    "What the topics say beyond the declarations,
     such as the form of a pattern that a variant is for
     or what the positions count,
     is what the trees that the parser makes of examples have.")
   (xdoc::h3 "The functions of each fixtype")
   (xdoc::p
    "The types are introduced with @(tsee fty::deftagsum),
     @(tsee fty::defprod) and @(tsee fty::deflist),
     and have the functions and macros
     that @(see regex-abstract-syntax) describes for its types.
     As there, the recognizers end with @('p') and have a topic of one line,
     and the other functions and macros have no topics of their own."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp)))

(xdoc::without-xdoc
 (fty::defprod regex-ast-position
   ((offset nat)
    (line nat)
    (column nat))
   :pred regex-ast-positionp))

(local (in-theory (disable nfix natp)))

(defxdoc regex-ast-position
  :short "Fixtype that mirrors the struct @('Position'): a position in the
          text of a pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-position'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('offset'), a natural number: the number of bytes of the UTF-8
      encoding of the pattern before the position.")
    (xdoc::li
     "@('line'), a natural number: the number of the line, from 1.")
    (xdoc::li
     "@('column'), a natural number: the number of the column, from 1,
      counted in scalar values."))))

(defxdoc regex-ast-positionp
  :parents (regex-ast-position)
  :short "Recognizer of the values of the type @(tsee regex-ast-position).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-span
   ((start regex-ast-position)
    (end regex-ast-position))
   :pred regex-ast-spanp))

(defxdoc regex-ast-span
  :short "Fixtype that mirrors the struct @('Span'): the part of the text of
          a pattern that a node of the tree was read from."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-span'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('start'), a @(tsee regex-ast-position): where the part starts.")
    (xdoc::li
     "@('end'), a @(tsee regex-ast-position): where it ends, just after its
      last character."))))

(defxdoc regex-ast-spanp
  :parents (regex-ast-span)
  :short "Recognizer of the values of the type @(tsee regex-ast-span).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-flag
   (:case-insensitive ())
   (:multi-line ())
   (:dot-matches-new-line ())
   (:swap-greed ())
   (:unicode ())
   (:crlf ())
   (:ignore-whitespace ())
   :pred regex-ast-flagp))

(defxdoc regex-ast-flag
  :short "Fixtype that mirrors the enum @('Flag'): the seven flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':case-insensitive') (@('CaseInsensitive')): @('i').")
    (xdoc::li
     "@(':multi-line') (@('MultiLine')): @('m').")
    (xdoc::li
     "@(':dot-matches-new-line') (@('DotMatchesNewLine')): @('s').")
    (xdoc::li
     "@(':swap-greed') (@('SwapGreed')): @('U').")
    (xdoc::li
     "@(':unicode') (@('Unicode')): @('u').")
    (xdoc::li
     "@(':crlf') (@('CRLF')): @('R').")
    (xdoc::li
     "@(':ignore-whitespace') (@('IgnoreWhitespace')): @('x')."))))

(defxdoc regex-ast-flagp
  :parents (regex-ast-flag)
  :short "Recognizer of the values of the type @(tsee regex-ast-flag).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-flags-item-kind
   (:negation ())
   (:flag ((a0 regex-ast-flag)))
   :pred regex-ast-flags-item-kindp))

(defxdoc regex-ast-flags-item-kind
  :short "Fixtype that mirrors the enum @('FlagsItemKind'): the kinds of
          items of a list of flags."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':negation') (@('Negation')), without fields: the hyphen, after
      which the flags are cleared.")
    (xdoc::li
     "@(':flag') (@('Flag')), with the field @('a0'), a
      @(tsee regex-ast-flag): a flag."))))

(defxdoc regex-ast-flags-item-kindp
  :parents (regex-ast-flags-item-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-flags-item-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-flags-item
   ((span regex-ast-span)
    (kind regex-ast-flags-item-kind))
   :pred regex-ast-flags-itemp))

(defxdoc regex-ast-flags-item
  :short "Fixtype that mirrors the struct @('FlagsItem'): an item of a list
          of flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-flags-item'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-flags-item-kind): which item."))))

(defxdoc regex-ast-flags-itemp
  :parents (regex-ast-flags-item)
  :short "Recognizer of the values of the type @(tsee regex-ast-flags-item).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-ast-flags-item-list
   :elt-type regex-ast-flags-item
   :true-listp t
   :elementp-of-nil nil
   :pred regex-ast-flags-item-listp))

(defxdoc regex-ast-flags-item-list
  :short "Fixtype of lists of values of the type
          @(tsee regex-ast-flags-item).")

(defxdoc regex-ast-flags-item-listp
  :parents (regex-ast-flags-item-list)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-flags-item-list).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-flags
   ((span regex-ast-span)
    (items regex-ast-flags-item-list))
   :pred regex-ast-flagsp))

(defxdoc regex-ast-flags
  :short "Fixtype that mirrors the struct @('Flags'): a list of flags, as it
          is written."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-flags'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('items'), a @(tsee regex-ast-flags-item-list): the items."))))

(defxdoc regex-ast-flagsp
  :parents (regex-ast-flags)
  :short "Recognizer of the values of the type @(tsee regex-ast-flags).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-set-flags
   ((span regex-ast-span)
    (flags regex-ast-flags))
   :pred regex-ast-set-flagsp))

(defxdoc regex-ast-set-flags
  :short "Fixtype that mirrors the struct @('SetFlags'): an item that
          changes flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-set-flags'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('flags'), a @(tsee regex-ast-flags): the flags."))))

(defxdoc regex-ast-set-flagsp
  :parents (regex-ast-set-flags)
  :short "Recognizer of the values of the type @(tsee regex-ast-set-flags).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-hex-literal-kind
   (:x ())
   (:unicode-short ())
   (:unicode-long ())
   :pred regex-ast-hex-literal-kindp))

(defxdoc regex-ast-hex-literal-kind
  :short "Fixtype that mirrors the enum @('HexLiteralKind'): the three
          letters of the hexadecimal escapes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':x') (@('X')): @('\\x'), with two digits when the number is fixed.")
    (xdoc::li
     "@(':unicode-short') (@('UnicodeShort')): @('\\u'), with four digits
      when the number is fixed.")
    (xdoc::li
     "@(':unicode-long') (@('UnicodeLong')): @('\\U'), with eight digits
      when the number is fixed."))))

(defxdoc regex-ast-hex-literal-kindp
  :parents (regex-ast-hex-literal-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-hex-literal-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-special-literal-kind
   (:bell ())
   (:form-feed ())
   (:tab ())
   (:line-feed ())
   (:carriage-return ())
   (:vertical-tab ())
   (:space ())
   :pred regex-ast-special-literal-kindp))

(defxdoc regex-ast-special-literal-kind
  :short "Fixtype that mirrors the enum @('SpecialLiteralKind'): the
          characters that have an escape of their own."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':bell') (@('Bell')): @('\\a'), U+0007.")
    (xdoc::li
     "@(':form-feed') (@('FormFeed')): @('\\f'), U+000C.")
    (xdoc::li
     "@(':tab') (@('Tab')): @('\\t'), U+0009.")
    (xdoc::li
     "@(':line-feed') (@('LineFeed')): @('\\n'), U+000A.")
    (xdoc::li
     "@(':carriage-return') (@('CarriageReturn')): @('\\r'), U+000D.")
    (xdoc::li
     "@(':vertical-tab') (@('VerticalTab')): @('\\v'), U+000B.")
    (xdoc::li
     "@(':space') (@('Space')): a backslash and a space, U+0020. The parser
      of this version makes no literal of this kind: it reads a backslash
      and a space, with the flag @('x') or without it, as a character with a
      backslash that it does not need, of the kind @(':superfluous') of
      @(tsee regex-ast-literal-kind) (the function @('parse_escape') of its
      file @('src/ast/parse.rs'))."))))

(defxdoc regex-ast-special-literal-kindp
  :parents (regex-ast-special-literal-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-special-literal-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-literal-kind
   (:verbatim ())
   (:meta ())
   (:superfluous ())
   (:octal ())
   (:hex-fixed ((a0 regex-ast-hex-literal-kind)))
   (:hex-brace ((a0 regex-ast-hex-literal-kind)))
   (:special ((a0 regex-ast-special-literal-kind)))
   :pred regex-ast-literal-kindp))

(defxdoc regex-ast-literal-kind
  :short "Fixtype that mirrors the enum @('LiteralKind'): the ways of
          writing a single character."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':verbatim') (@('Verbatim')), without fields: as itself, as in
      @('a').")
    (xdoc::li
     "@(':meta') (@('Meta')), without fields: with a backslash, because the
      character alone has a meaning in a pattern, as in @('\\*').")
    (xdoc::li
     "@(':superfluous') (@('Superfluous')), without fields: with a backslash
      that it does not need, as in @('\\%'), or as a space after a
      backslash.")
    (xdoc::li
     "@(':octal') (@('Octal')), without fields: by its code in octal digits,
      as in @('\\141'), which the parser reads only with an option that
      @('Regex::new') does not set.")
    (xdoc::li
     "@(':hex-fixed') (@('HexFixed')), with the field @('a0'), a
      @(tsee regex-ast-hex-literal-kind): by its code in a fixed number of
      hexadecimal digits, as in @('\\x61').")
    (xdoc::li
     "@(':hex-brace') (@('HexBrace')), with the field @('a0'), a
      @(tsee regex-ast-hex-literal-kind): by its code in hexadecimal digits
      between braces, as in @('\\x{61}').")
    (xdoc::li
     "@(':special') (@('Special')), with the field @('a0'), a
      @(tsee regex-ast-special-literal-kind): by an escape of its own, as in
      @('\\n')."))))

(defxdoc regex-ast-literal-kindp
  :parents (regex-ast-literal-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-literal-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-literal
   ((span regex-ast-span)
    (kind regex-ast-literal-kind)
    (c unicode::scalar-value))
   :pred regex-ast-literalp))

(defxdoc regex-ast-literal
  :short "Fixtype that mirrors the struct @('Literal'): a single character."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-literal'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-literal-kind): how the character is
      written.")
    (xdoc::li
     "@('c'), a @(tsee unicode::scalar-value): the character."))))

(defxdoc regex-ast-literalp
  :parents (regex-ast-literal)
  :short "Recognizer of the values of the type @(tsee regex-ast-literal).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-assertion-kind
   (:start-line ())
   (:end-line ())
   (:start-text ())
   (:end-text ())
   (:word-boundary ())
   (:not-word-boundary ())
   (:word-boundary-start ())
   (:word-boundary-end ())
   (:word-boundary-start-angle ())
   (:word-boundary-end-angle ())
   (:word-boundary-start-half ())
   (:word-boundary-end-half ())
   :pred regex-ast-assertion-kindp))

(defxdoc regex-ast-assertion-kind
  :short "Fixtype that mirrors the enum @('AssertionKind'): the assertions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':start-line') (@('StartLine')): @('^').")
    (xdoc::li
     "@(':end-line') (@('EndLine')): @('$').")
    (xdoc::li
     "@(':start-text') (@('StartText')): @('\\A').")
    (xdoc::li
     "@(':end-text') (@('EndText')): @('\\z').")
    (xdoc::li
     "@(':word-boundary') (@('WordBoundary')): @('\\b').")
    (xdoc::li
     "@(':not-word-boundary') (@('NotWordBoundary')): @('\\B').")
    (xdoc::li
     "@(':word-boundary-start') (@('WordBoundaryStart')): @('\\b{start}').")
    (xdoc::li
     "@(':word-boundary-end') (@('WordBoundaryEnd')): @('\\b{end}').")
    (xdoc::li
     "@(':word-boundary-start-angle') (@('WordBoundaryStartAngle')):
      @('\\<').")
    (xdoc::li
     "@(':word-boundary-end-angle') (@('WordBoundaryEndAngle')): @('\\>').")
    (xdoc::li
     "@(':word-boundary-start-half') (@('WordBoundaryStartHalf')):
      @('\\b{start-half}').")
    (xdoc::li
     "@(':word-boundary-end-half') (@('WordBoundaryEndHalf')):
      @('\\b{end-half}')."))))

(defxdoc regex-ast-assertion-kindp
  :parents (regex-ast-assertion-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-assertion-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-assertion
   ((span regex-ast-span)
    (kind regex-ast-assertion-kind))
   :pred regex-ast-assertionp))

(defxdoc regex-ast-assertion
  :short "Fixtype that mirrors the struct @('Assertion'): an assertion."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-assertion'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-assertion-kind): which assertion."))))

(defxdoc regex-ast-assertionp
  :parents (regex-ast-assertion)
  :short "Recognizer of the values of the type @(tsee regex-ast-assertion).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-class-unicode-op-kind
   (:equal ())
   (:colon ())
   (:not-equal ())
   :pred regex-ast-class-unicode-op-kindp))

(defxdoc regex-ast-class-unicode-op-kind
  :short "Fixtype that mirrors the enum @('ClassUnicodeOpKind'): the
          operators between a name and a value in a Unicode class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':equal') (@('Equal')): @('=').")
    (xdoc::li
     "@(':colon') (@('Colon')): @(':').")
    (xdoc::li
     "@(':not-equal') (@('NotEqual')): @('!=')."))))

(defxdoc regex-ast-class-unicode-op-kindp
  :parents (regex-ast-class-unicode-op-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-unicode-op-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-class-unicode-kind
   (:one-letter ((a0 unicode::scalar-value)))
   (:named ((a0 unicode::scalar-value-list)))
   (:named-value ((op regex-ast-class-unicode-op-kind)
                  (name unicode::scalar-value-list)
                  (value unicode::scalar-value-list)))
   :pred regex-ast-class-unicode-kindp))

(defxdoc regex-ast-class-unicode-kind
  :short "Fixtype that mirrors the enum @('ClassUnicodeKind'): the ways of
          writing a Unicode class."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':one-letter') (@('OneLetter')), with the field @('a0'), a
      @(tsee unicode::scalar-value): a name of one letter without braces, as
      in @('\\pL').")
    (xdoc::li
     "@(':named') (@('Named')), with the field @('a0'), a
      @(tsee unicode::scalar-value-list): a name between braces, as in
      @('\\p{Greek}').")
    (xdoc::li
     "@(':named-value') (@('NamedValue')), with the fields @('op') and
      @('name') and @('value'): a name, an operator and a value between
      braces, as in @('\\p{Script=Greek}'). The field @('op'), a
      @(tsee regex-ast-class-unicode-op-kind), is the operator. The field
      @('name'), a @(tsee unicode::scalar-value-list), is the name before
      it. The field @('value'), a @(tsee unicode::scalar-value-list), is the
      value after it."))))

(defxdoc regex-ast-class-unicode-kindp
  :parents (regex-ast-class-unicode-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-unicode-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-class-unicode
   ((span regex-ast-span)
    (negated bool)
    (kind regex-ast-class-unicode-kind))
   :pred regex-ast-class-unicodep))

(defxdoc regex-ast-class-unicode
  :short "Fixtype that mirrors the struct @('ClassUnicode'): a Unicode
          class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-unicode'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('negated'), a boolean: whether the letter is a capital one, as in
      @('\\PL').")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-class-unicode-kind): what is written
      after the letter."))))

(defxdoc regex-ast-class-unicodep
  :parents (regex-ast-class-unicode)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-unicode).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-class-perl-kind
   (:digit ())
   (:space ())
   (:word ())
   :pred regex-ast-class-perl-kindp))

(defxdoc regex-ast-class-perl-kind
  :short "Fixtype that mirrors the enum @('ClassPerlKind'): the three Perl
          classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':digit') (@('Digit')): @('\\d').")
    (xdoc::li
     "@(':space') (@('Space')): @('\\s').")
    (xdoc::li
     "@(':word') (@('Word')): @('\\w')."))))

(defxdoc regex-ast-class-perl-kindp
  :parents (regex-ast-class-perl-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-perl-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-class-perl
   ((span regex-ast-span)
    (kind regex-ast-class-perl-kind)
    (negated bool))
   :pred regex-ast-class-perlp))

(defxdoc regex-ast-class-perl
  :short "Fixtype that mirrors the struct @('ClassPerl'): a Perl class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-perl'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-class-perl-kind): which class.")
    (xdoc::li
     "@('negated'), a boolean: whether the letter is a capital one, as in
      @('\\D')."))))

(defxdoc regex-ast-class-perlp
  :parents (regex-ast-class-perl)
  :short "Recognizer of the values of the type @(tsee regex-ast-class-perl).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-class-set-range
   ((span regex-ast-span)
    (start regex-ast-literal)
    (end regex-ast-literal))
   :pred regex-ast-class-set-rangep))

(defxdoc regex-ast-class-set-range
  :short "Fixtype that mirrors the struct @('ClassSetRange'): a range of
          characters in a bracketed class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-set-range'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('start'), a @(tsee regex-ast-literal): the first character.")
    (xdoc::li
     "@('end'), a @(tsee regex-ast-literal): the last character."))))

(defxdoc regex-ast-class-set-rangep
  :parents (regex-ast-class-set-range)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-set-range).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-class-ascii-kind
   (:alnum ())
   (:alpha ())
   (:ascii ())
   (:blank ())
   (:cntrl ())
   (:digit ())
   (:graph ())
   (:lower ())
   (:print ())
   (:punct ())
   (:space ())
   (:upper ())
   (:word ())
   (:xdigit ())
   :pred regex-ast-class-ascii-kindp))

(defxdoc regex-ast-class-ascii-kind
  :short "Fixtype that mirrors the enum @('ClassAsciiKind'): the fourteen
          ASCII classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':alnum') (@('Alnum')): @('[:alnum:]').")
    (xdoc::li
     "@(':alpha') (@('Alpha')): @('[:alpha:]').")
    (xdoc::li
     "@(':ascii') (@('Ascii')): @('[:ascii:]').")
    (xdoc::li
     "@(':blank') (@('Blank')): @('[:blank:]').")
    (xdoc::li
     "@(':cntrl') (@('Cntrl')): @('[:cntrl:]').")
    (xdoc::li
     "@(':digit') (@('Digit')): @('[:digit:]').")
    (xdoc::li
     "@(':graph') (@('Graph')): @('[:graph:]').")
    (xdoc::li
     "@(':lower') (@('Lower')): @('[:lower:]').")
    (xdoc::li
     "@(':print') (@('Print')): @('[:print:]').")
    (xdoc::li
     "@(':punct') (@('Punct')): @('[:punct:]').")
    (xdoc::li
     "@(':space') (@('Space')): @('[:space:]').")
    (xdoc::li
     "@(':upper') (@('Upper')): @('[:upper:]').")
    (xdoc::li
     "@(':word') (@('Word')): @('[:word:]').")
    (xdoc::li
     "@(':xdigit') (@('Xdigit')): @('[:xdigit:]')."))))

(defxdoc regex-ast-class-ascii-kindp
  :parents (regex-ast-class-ascii-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-ascii-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-class-ascii
   ((span regex-ast-span)
    (kind regex-ast-class-ascii-kind)
    (negated bool))
   :pred regex-ast-class-asciip))

(defxdoc regex-ast-class-ascii
  :short "Fixtype that mirrors the struct @('ClassAscii'): an ASCII class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-ascii'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-class-ascii-kind): which class.")
    (xdoc::li
     "@('negated'), a boolean: whether there is a @('^') before the name, as
      in @('[:^alpha:]')."))))

(defxdoc regex-ast-class-asciip
  :parents (regex-ast-class-ascii)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-ascii).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-class-set-binary-op-kind
   (:intersection ())
   (:difference ())
   (:symmetric-difference ())
   :pred regex-ast-class-set-binary-op-kindp))

(defxdoc regex-ast-class-set-binary-op-kind
  :short "Fixtype that mirrors the enum @('ClassSetBinaryOpKind'): the three
          set operations of bracketed classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructors have no fields:")
   (xdoc::ul
    (xdoc::li
     "@(':intersection') (@('Intersection')): @('&&').")
    (xdoc::li
     "@(':difference') (@('Difference')): @('--').")
    (xdoc::li
     "@(':symmetric-difference') (@('SymmetricDifference')): @('~~')."))))

(defxdoc regex-ast-class-set-binary-op-kindp
  :parents (regex-ast-class-set-binary-op-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-set-binary-op-kind).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction.
  (local (set-induction-depth-limit 1))

  (xdoc::without-xdoc
   (fty::deftypes regex-ast-class-sets

     (fty::defprod regex-ast-class-bracketed
       ((span regex-ast-span)
        (negated bool)
        (kind regex-ast-class-set))
       :pred regex-ast-class-bracketedp
       :measure (two-nats-measure (acl2-count x) 2))

     (fty::deftagsum regex-ast-class-set
       (:item ((a0 regex-ast-class-set-item))
        :base-name regex-ast-class-set-of-item)
       (:binary-op ((a0 regex-ast-class-set-binary-op))
        :base-name regex-ast-class-set-of-binary-op)
       :base-case-override :item
       :pred regex-ast-class-setp
       :measure (two-nats-measure (acl2-count x) 1))

     (fty::deftagsum regex-ast-class-set-item
       (:empty ((a0 regex-ast-span)))
       (:literal ((a0 regex-ast-literal)))
       (:range ((a0 regex-ast-class-set-range)))
       (:ascii ((a0 regex-ast-class-ascii)))
       (:unicode ((a0 regex-ast-class-unicode)))
       (:perl ((a0 regex-ast-class-perl)))
       (:bracketed ((a0 regex-ast-class-bracketed)))
       (:union ((a0 regex-ast-class-set-union)))
       :pred regex-ast-class-set-itemp
       :measure (two-nats-measure (acl2-count x) 0))

     (fty::deflist regex-ast-class-set-item-list
       :elt-type regex-ast-class-set-item
       :true-listp t
       :elementp-of-nil nil
       :pred regex-ast-class-set-item-listp
       :measure (two-nats-measure (acl2-count x) 0))

     (fty::defprod regex-ast-class-set-union
       ((span regex-ast-span)
        (items regex-ast-class-set-item-list))
       :pred regex-ast-class-set-unionp
       :measure (two-nats-measure (acl2-count x) 1))

     (fty::defprod regex-ast-class-set-binary-op
       ((span regex-ast-span)
        (kind regex-ast-class-set-binary-op-kind)
        (lhs regex-ast-class-set)
        (rhs regex-ast-class-set))
       :pred regex-ast-class-set-binary-opp
       :measure (two-nats-measure (acl2-count x) 2)))))

(defxdoc regex-ast-class-bracketed
  :short "Fixtype that mirrors the struct @('ClassBracketed'): a bracketed
          class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-bracketed'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('negated'), a boolean: whether there is a @('^') after the opening
      bracket.")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-class-set): what is between the
      brackets."))))

(defxdoc regex-ast-class-bracketedp
  :parents (regex-ast-class-bracketed)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-bracketed).")

(defxdoc regex-ast-class-set
  :short "Fixtype that mirrors the enum @('ClassSet'): what is between the
          brackets of a bracketed class."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':item') (@('Item')), with the field @('a0'), a
      @(tsee regex-ast-class-set-item): an item, which can be a union of
      items.")
    (xdoc::li
     "@(':binary-op') (@('BinaryOp')), with the field @('a0'), a
      @(tsee regex-ast-class-set-binary-op): a set operation."))
   (xdoc::p
    "The constructors of the two kinds are @('regex-ast-class-set-of-item')
     and @('regex-ast-class-set-of-binary-op'): with the usual names they
     would be the names of two other fixtypes.")))

(defxdoc regex-ast-class-setp
  :parents (regex-ast-class-set)
  :short "Recognizer of the values of the type @(tsee regex-ast-class-set).")

(defxdoc regex-ast-class-set-item
  :short "Fixtype that mirrors the enum @('ClassSetItem'): an item of a
          bracketed class."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':empty') (@('Empty')), with the field @('a0'), a
      @(tsee regex-ast-span): nothing, as on the right of @('&&') in
      @('[a&&]').")
    (xdoc::li
     "@(':literal') (@('Literal')), with the field @('a0'), a
      @(tsee regex-ast-literal): a single character.")
    (xdoc::li
     "@(':range') (@('Range')), with the field @('a0'), a
      @(tsee regex-ast-class-set-range): a range, as in @('a-z').")
    (xdoc::li
     "@(':ascii') (@('Ascii')), with the field @('a0'), a
      @(tsee regex-ast-class-ascii): an ASCII class, as in @('[:alpha:]').")
    (xdoc::li
     "@(':unicode') (@('Unicode')), with the field @('a0'), a
      @(tsee regex-ast-class-unicode): a Unicode class.")
    (xdoc::li
     "@(':perl') (@('Perl')), with the field @('a0'), a
      @(tsee regex-ast-class-perl): a Perl class.")
    (xdoc::li
     "@(':bracketed') (@('Bracketed')), with the field @('a0'), a
      @(tsee regex-ast-class-bracketed): a bracketed class inside this one,
      as in @('[a[^b]]').")
    (xdoc::li
     "@(':union') (@('Union')), with the field @('a0'), a
      @(tsee regex-ast-class-set-union): items one after the other."))))

(defxdoc regex-ast-class-set-itemp
  :parents (regex-ast-class-set-item)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-set-item).")

(defxdoc regex-ast-class-set-item-list
  :short "Fixtype of lists of values of the type
          @(tsee regex-ast-class-set-item).")

(defxdoc regex-ast-class-set-item-listp
  :parents (regex-ast-class-set-item-list)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-set-item-list).")

(defxdoc regex-ast-class-set-union
  :short "Fixtype that mirrors the struct @('ClassSetUnion'): items of a
          bracketed class one after the other."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-set-union'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('items'), a @(tsee regex-ast-class-set-item-list): the items."))))

(defxdoc regex-ast-class-set-unionp
  :parents (regex-ast-class-set-union)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-set-union).")

(defxdoc regex-ast-class-set-binary-op
  :short "Fixtype that mirrors the struct @('ClassSetBinaryOp'): a set
          operation in a bracketed class."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-class-set-binary-op'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-class-set-binary-op-kind): which
      operation.")
    (xdoc::li
     "@('lhs'), a @(tsee regex-ast-class-set): what is on its left.")
    (xdoc::li
     "@('rhs'), a @(tsee regex-ast-class-set): what is on its right."))))

(defxdoc regex-ast-class-set-binary-opp
  :parents (regex-ast-class-set-binary-op)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-class-set-binary-op).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp)))

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-repetition-range
   (:exactly ((a0 nat)))
   (:at-least ((a0 nat)))
   (:bounded ((a0 nat)
              (a1 nat)))
   :pred regex-ast-repetition-rangep))

(local (in-theory (disable nfix natp)))

(defxdoc regex-ast-repetition-range
  :short "Fixtype that mirrors the enum @('RepetitionRange'): the repetition
          operators with numbers."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':exactly') (@('Exactly')), with the field @('a0'), a natural
      number: @('{n}').")
    (xdoc::li
     "@(':at-least') (@('AtLeast')), with the field @('a0'), a natural
      number: @('{n,}').")
    (xdoc::li
     "@(':bounded') (@('Bounded')), with the fields @('a0') and @('a1'):
      @('{n,m}'). Both are natural numbers."))))

(defxdoc regex-ast-repetition-rangep
  :parents (regex-ast-repetition-range)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-repetition-range).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-repetition-kind
   (:zero-or-one ())
   (:zero-or-more ())
   (:one-or-more ())
   (:range ((a0 regex-ast-repetition-range)))
   :pred regex-ast-repetition-kindp))

(defxdoc regex-ast-repetition-kind
  :short "Fixtype that mirrors the enum @('RepetitionKind'): the kinds of
          repetition operators."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':zero-or-one') (@('ZeroOrOne')), without fields: @('?').")
    (xdoc::li
     "@(':zero-or-more') (@('ZeroOrMore')), without fields: @('*').")
    (xdoc::li
     "@(':one-or-more') (@('OneOrMore')), without fields: @('+').")
    (xdoc::li
     "@(':range') (@('Range')), with the field @('a0'), a
      @(tsee regex-ast-repetition-range): an operator with numbers."))))

(defxdoc regex-ast-repetition-kindp
  :parents (regex-ast-repetition-kind)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-repetition-kind).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-repetition-op
   ((span regex-ast-span)
    (kind regex-ast-repetition-kind))
   :pred regex-ast-repetition-opp))

(defxdoc regex-ast-repetition-op
  :short "Fixtype that mirrors the struct @('RepetitionOp'): a repetition
          operator."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-repetition-op'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-repetition-kind): which operator."))))

(defxdoc regex-ast-repetition-opp
  :parents (regex-ast-repetition-op)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-repetition-op).")

;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp)))

(xdoc::without-xdoc
 (fty::defprod regex-ast-capture-name
   ((span regex-ast-span)
    (name unicode::scalar-value-list)
    (index nat))
   :pred regex-ast-capture-namep))

(local (in-theory (disable nfix natp)))

(defxdoc regex-ast-capture-name
  :short "Fixtype that mirrors the struct @('CaptureName'): the name of a
          capture group."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-capture-name'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span): the name.")
    (xdoc::li
     "@('name'), a @(tsee unicode::scalar-value-list): its characters.")
    (xdoc::li
     "@('index'), a natural number: the number of the group."))))

(defxdoc regex-ast-capture-namep
  :parents (regex-ast-capture-name)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-capture-name).")

;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable nfix natp)))

(xdoc::without-xdoc
 (fty::deftagsum regex-ast-group-kind
   (:capture-index ((a0 nat)))
   (:capture-name ((starts-with-p bool)
                   (name regex-ast-capture-name)))
   (:non-capturing ((a0 regex-ast-flags)))
   :pred regex-ast-group-kindp))

(local (in-theory (disable nfix natp)))

(defxdoc regex-ast-group-kind
  :short "Fixtype that mirrors the enum @('GroupKind'): the kinds of groups."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':capture-index') (@('CaptureIndex')), with the field @('a0'), a
      natural number: a capture group without a name, with its number.")
    (xdoc::li
     "@(':capture-name') (@('CaptureName')), with the fields
      @('starts-with-p') and @('name'): a capture group with a name. The
      field @('starts-with-p'), a boolean, is whether it is written with
      @('(?P<') and not with @('(?<'). The field @('name'), a
      @(tsee regex-ast-capture-name), is the name.")
    (xdoc::li
     "@(':non-capturing') (@('NonCapturing')), with the field @('a0'), a
      @(tsee regex-ast-flags): a group that does not capture, with its
      flags, as in @('(?i:a)')."))))

(defxdoc regex-ast-group-kindp
  :parents (regex-ast-group-kind)
  :short "Recognizer of the values of the type @(tsee regex-ast-group-kind).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the types need induction.
  (local (set-induction-depth-limit 1))

  (xdoc::without-xdoc
   (fty::deftypes regex-ast-asts

     (fty::deftagsum regex-ast-ast
       (:empty ((a0 regex-ast-span)))
       (:flags ((a0 regex-ast-set-flags)))
       (:literal ((a0 regex-ast-literal)))
       (:dot ((a0 regex-ast-span)))
       (:assertion ((a0 regex-ast-assertion)))
       (:class-unicode ((a0 regex-ast-class-unicode)))
       (:class-perl ((a0 regex-ast-class-perl)))
       (:class-bracketed ((a0 regex-ast-class-bracketed)))
       (:repetition ((a0 regex-ast-repetition)))
       (:group ((a0 regex-ast-group)))
       (:alternation ((a0 regex-ast-alternation)))
       (:concat ((a0 regex-ast-concat)))
       :pred regex-ast-astp
       :measure (two-nats-measure (acl2-count x) 0))

     (fty::deflist regex-ast-ast-list
       :elt-type regex-ast-ast
       :true-listp t
       :elementp-of-nil nil
       :pred regex-ast-ast-listp
       :measure (two-nats-measure (acl2-count x) 0))

     (fty::defprod regex-ast-alternation
       ((span regex-ast-span)
        (asts regex-ast-ast-list))
       :pred regex-ast-alternationp
       :measure (two-nats-measure (acl2-count x) 1))

     (fty::defprod regex-ast-concat
       ((span regex-ast-span)
        (asts regex-ast-ast-list))
       :pred regex-ast-concatp
       :measure (two-nats-measure (acl2-count x) 1))

     (fty::defprod regex-ast-repetition
       ((span regex-ast-span)
        (op regex-ast-repetition-op)
        (greedy bool)
        (ast regex-ast-ast))
       :pred regex-ast-repetitionp
       :measure (two-nats-measure (acl2-count x) 1))

     (fty::defprod regex-ast-group
       ((span regex-ast-span)
        (kind regex-ast-group-kind)
        (ast regex-ast-ast))
       :pred regex-ast-groupp
       :measure (two-nats-measure (acl2-count x) 1)))))

(defxdoc regex-ast-ast
  :short "Fixtype that mirrors the enum @('Ast'): a syntax tree of a
          pattern."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li
     "@(':empty') (@('Empty')), with the field @('a0'), a
      @(tsee regex-ast-span): the pattern with no character.")
    (xdoc::li
     "@(':flags') (@('Flags')), with the field @('a0'), a
      @(tsee regex-ast-set-flags): an item that changes flags, as in
      @('(?i)').")
    (xdoc::li
     "@(':literal') (@('Literal')), with the field @('a0'), a
      @(tsee regex-ast-literal): a single character.")
    (xdoc::li
     "@(':dot') (@('Dot')), with the field @('a0'), a
      @(tsee regex-ast-span): @('.').")
    (xdoc::li
     "@(':assertion') (@('Assertion')), with the field @('a0'), a
      @(tsee regex-ast-assertion): an assertion, as in @('^').")
    (xdoc::li
     "@(':class-unicode') (@('ClassUnicode')), with the field @('a0'), a
      @(tsee regex-ast-class-unicode): a Unicode class, as in @('\\pL').")
    (xdoc::li
     "@(':class-perl') (@('ClassPerl')), with the field @('a0'), a
      @(tsee regex-ast-class-perl): a Perl class, as in @('\\d').")
    (xdoc::li
     "@(':class-bracketed') (@('ClassBracketed')), with the field @('a0'), a
      @(tsee regex-ast-class-bracketed): a bracketed class, as in
      @('[a-z]').")
    (xdoc::li
     "@(':repetition') (@('Repetition')), with the field @('a0'), a
      @(tsee regex-ast-repetition): a repetition, as in @('a*').")
    (xdoc::li
     "@(':group') (@('Group')), with the field @('a0'), a
      @(tsee regex-ast-group): a group, as in @('(a)').")
    (xdoc::li
     "@(':alternation') (@('Alternation')), with the field @('a0'), a
      @(tsee regex-ast-alternation): an alternation, as in @('a|b').")
    (xdoc::li
     "@(':concat') (@('Concat')), with the field @('a0'), a
      @(tsee regex-ast-concat): a concatenation, as in @('ab')."))))

(defxdoc regex-ast-astp
  :parents (regex-ast-ast)
  :short "Recognizer of the values of the type @(tsee regex-ast-ast).")

(defxdoc regex-ast-ast-list
  :short "Fixtype of lists of values of the type @(tsee regex-ast-ast).")

(defxdoc regex-ast-ast-listp
  :parents (regex-ast-ast-list)
  :short "Recognizer of the values of the type @(tsee regex-ast-ast-list).")

(defxdoc regex-ast-alternation
  :short "Fixtype that mirrors the struct @('Alternation'): an alternation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-alternation'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('asts'), a @(tsee regex-ast-ast-list): the alternatives."))))

(defxdoc regex-ast-alternationp
  :parents (regex-ast-alternation)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-alternation).")

(defxdoc regex-ast-concat
  :short "Fixtype that mirrors the struct @('Concat'): a concatenation."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-concat'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('asts'), a @(tsee regex-ast-ast-list): the items."))))

(defxdoc regex-ast-concatp
  :parents (regex-ast-concat)
  :short "Recognizer of the values of the type @(tsee regex-ast-concat).")

(defxdoc regex-ast-repetition
  :short "Fixtype that mirrors the struct @('Repetition'): a repetition."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-repetition'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('op'), a @(tsee regex-ast-repetition-op): the operator.")
    (xdoc::li
     "@('greedy'), a boolean: whether no @('?') follows the operator.")
    (xdoc::li
     "@('ast'), a @(tsee regex-ast-ast): what is repeated."))))

(defxdoc regex-ast-repetitionp
  :parents (regex-ast-repetition)
  :short "Recognizer of the values of the type @(tsee regex-ast-repetition).")

(defxdoc regex-ast-group
  :short "Fixtype that mirrors the struct @('Group'): a group."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-group'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span).")
    (xdoc::li
     "@('kind'), a @(tsee regex-ast-group-kind): which kind of group.")
    (xdoc::li
     "@('ast'), a @(tsee regex-ast-ast): what is inside the group."))))

(defxdoc regex-ast-groupp
  :parents (regex-ast-group)
  :short "Recognizer of the values of the type @(tsee regex-ast-group).")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-comment
   ((span regex-ast-span)
    (comment unicode::scalar-value-list))
   :pred regex-ast-commentp))

(defxdoc regex-ast-comment
  :short "Fixtype that mirrors the struct @('Comment'): a comment of a
          pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-comment'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('span'), a @(tsee regex-ast-span): the comment, from its @('#') to
      the end of its line, with the line feed that ends the line if there is
      one.")
    (xdoc::li
     "@('comment'), a @(tsee unicode::scalar-value-list): the text after the
      @('#'), without the line feed."))))

(defxdoc regex-ast-commentp
  :parents (regex-ast-comment)
  :short "Recognizer of the values of the type @(tsee regex-ast-comment).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::deflist regex-ast-comment-list
   :elt-type regex-ast-comment
   :true-listp t
   :elementp-of-nil nil
   :pred regex-ast-comment-listp))

(defxdoc regex-ast-comment-list
  :short "Fixtype of lists of values of the type @(tsee regex-ast-comment).")

(defxdoc regex-ast-comment-listp
  :parents (regex-ast-comment-list)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-comment-list).")

;;;;;;;;;;;;;;;;;;;;

(xdoc::without-xdoc
 (fty::defprod regex-ast-with-comments
   ((ast regex-ast-ast)
    (comments regex-ast-comment-list))
   :pred regex-ast-with-commentsp))

(defxdoc regex-ast-with-comments
  :short "Fixtype that mirrors the struct @('WithComments'): a tree with the
          comments of its pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The constructor is @('regex-ast-with-comments'), with the fields:")
   (xdoc::ul
    (xdoc::li
     "@('ast'), a @(tsee regex-ast-ast): the tree.")
    (xdoc::li
     "@('comments'), a @(tsee regex-ast-comment-list): the comments, which a
      pattern can have where the flag @('x') is on."))))

(defxdoc regex-ast-with-commentsp
  :parents (regex-ast-with-comments)
  :short "Recognizer of the values of the type
          @(tsee regex-ast-with-comments).")
