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
(include-book "extra-grammatical-restrictions")
(include-book "input-format")
(include-book "rustc-abstract-syntax-operations")

(include-book "std/util/error-value-tuples" :dir :system)

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc-abstract-syntax-mapping
  :parents (syntax-for-tools)
  :short "Mapping of our abstract syntax trees to the shape of rustc 1.87.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "Our @(see abstract-syntax-trees) follow the syntax rules of the Reference;
     rustc's parser builds trees of other types,
     which the @(see rustc-abstract-syntax-trees) mirror.
     We map a tree of ours to a tree of rustc's shape,
     so that it can be compared with the tree that rustc makes
     of the same text, modulo node information
     (see @(see rustc-abstract-syntax-erasure)),
     and so that the stages after the parser,
     which follow rustc, can work on rustc's shape.
     The tree of rustc 1.100.0 has another shape,
     to which @(see rustc100-abstract-syntax-mapping) maps.")
   (xdoc::p
    "There is a function @('<fixtype>-to-rustc') for each fixtype of ours,
     such as @(tsee type-to-rustc), which maps a @(tsee type)
     to a @(tsee rustc-ty).
     Mostly the mapping renames: a constructor of ours
     is a variant of rustc's, part for part.
     Where it does more, it follows the notes of the table of rules
     that relates the Reference's rules to rustc's types
     (@('M3-parser-rule-table.md')):
     a path that starts with @('::') has a first segment @('{{root}}'),
     and a qualified path is a @(tsee rustc-q-self)
     with the segments of the trait before the others;
     a reference type or pattern written with @('&&') is two references;
     a lifetime's name has its quote;
     a parameter of a function pointer type that has no name
     has the empty identifier as its pattern;
     the parameters of @('self') are ordinary parameters
     whose type is @(':implicit-self') or a reference to it;
     a literal pattern holds an expression, the literal or its negation;
     a pattern is an or-pattern when it has two or more alternatives,
     or one with @('|') before it;
     the final operand of a block is its last statement,
     an expression statement is one with a semicolon or without,
     and a macro invocation in braces followed by @(';')
     is one statement of rustc;
     @('if let') and @('while let') have the condition @(':let');
     the kinds of blocks are rustc's block with its rules, its label,
     or a constant around it,
     and the inner attributes of a block, a match, or an item
     go after the outer attributes of the expression or the item;
     an item has its name and visibility outside its kind,
     and the generic parameters and the where clause of an item
     are rustc's generics.
     The token trees of a macro invocation are rustc's token stream,
     whose tokens each have their spacing:
     whether the next token follows at once, and is punctuation.")
   (xdoc::p
    "rustc's tree does not record some of the tokens that ours records:
     a separator after the last element of a list,
     @('::') before the arguments of a segment of a type path,
     the parentheses of a trait bound and of a @('use') bound,
     whether an identifier is raw, and the spelling of an identifier
     where it is not the name.
     The mapping drops them.")
   (xdoc::p
    "The functions return an error and a witness,
     or @('nil') and the result
     (see @(see acl2::error-value-tuples)).
     An error is a list that starts with a keyword:
     @(':ungrammatical') for a value of our fixtypes
     that the grammar does not admit and that rustc's shape cannot hold,
     such as a segment with both generic arguments
     and the arguments of a function trait,
     or inner attributes in the block of an @('if');
     and @(':not-utf-8') for a string of ours that does not hold UTF-8.
     The mapping covers the whole abstract syntax,
     from a crate (see @(tsee crate-to-rustc)) to its tokens.")
   (xdoc::p
    "The span of each node of ours goes into the span of the node of rustc
     that stands for it, with its offsets as they are:
     they count code points, where rustc's count bytes,
     so they are comparable with rustc's after a conversion
     that knows the text.
     Neither covers the outer attributes of the node,
     but for the parameters that @(tsee param-span-to-rustc) maps.
     A span of rustc's tree that no node of ours stands for,
     such as the span of the @('?') of @('?Sized'),
     of the keyword @('unsafe') of a function pointer type,
     or of the inner reference of @('&&T'),
     is @(':none').
     The attributes that the mapping makes have the id 0,
     and the nodes that it makes keep no tokens of their text
     (see @(see rustc-abstract-syntax-erasure)):
     our tree does not hold them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Leaves: spans, names, literals, qualifiers.

(define span-to-rustc ((span spanp))
  :returns (span1 rustc-spanp)
  :short "Map a span to a span of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The offsets are those of our span, which count code points."))
  (b* (((span span) span))
    (make-rustc-span-offsets :lo span.start :hi span.end)))

(define node-info-to-rustc ((info node-infop))
  :returns (span rustc-spanp)
  :short "Map the node information of a node to the span of rustc's node."
  (span-to-rustc (node-info->span info)))

(define rustc-span-join ((span1 rustc-spanp) (span2 rustc-spanp))
  :returns (span rustc-spanp)
  :short "The span from the start of a span to the end of another,
          or @(':none') if either is @(':none')."
  (rustc-span-case
   span1
   :none (rustc-span-none)
   :offsets (rustc-span-case
             span2
             :none (rustc-span-none)
             :offsets (make-rustc-span-offsets :lo span1.lo :hi span2.hi))))

(define param-span-to-rustc ((attrs attribute-listp) (info node-infop))
  :returns (span rustc-spanp)
  :short "Map the node information of a parameter
          to the span of rustc's parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of a node of ours does not cover its outer attributes,
     and neither does the span of rustc's node,
     but for the parameters of functions, of function pointer types,
     and of closures, other than @('self'):
     rustc's parser takes the start of their spans
     before their outer attributes
     (@('parse_param_general') and @('parse_fn_block_param')).
     So the span of rustc's parameter starts
     at its first outer attribute, if it has one."))
  (b* ((span (node-info->span info))
       ((when (endp attrs)) (span-to-rustc span))
       (attr (car attrs))
       (attr-info (attribute-case attr
                                  :inner-attribute attr.info
                                  :outer-attribute attr.info
                                  :doc-comment attr.info)))
    (span-to-rustc (span-join (node-info->span attr-info) span))))

;;;;;;;;;;;;;;;;;;;;

(define string-to-rustc-symbol ((string stringp))
  :returns (mv erp (symbol nat-listp))
  :short "Map a string of ours, which holds UTF-8, to a symbol of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "A symbol of rustc is its code points (see @(tsee rustc-ident))."))
  (b* (((reterr) nil)
       (codes (utf-8-string-to-code-points string))
       ((unless (nat-listp codes))
        (reterr (list :not-utf-8 (str-fix string)))))
    (retok codes)))

;;;;;;;;;;;;;;;;;;;;

(define suffix-to-rustc ((suffix stringp))
  :returns (mv erp (suffix1 rustc-symbol-optionp))
  :short "Map the suffix of a literal to rustc's optional suffix."
  :long
  (xdoc::topstring
   (xdoc::p
    "Our literals have the empty string for no suffix."))
  (b* (((reterr) (rustc-symbol-option-none))
       ((when (equal (str-fix suffix) "")) (retok (rustc-symbol-option-none)))
       ((erp codes) (string-to-rustc-symbol suffix)))
    (retok (rustc-symbol-option-some codes))))

;;;;;;;;;;;;;;;;;;;;

(define rustc-keyword-ident ((name stringp) (info node-infop))
  :returns (ident rustc-identp)
  :short "The identifier of rustc for a keyword that is a segment of a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is one of
     @('super'), @('self'), @('Self'), @('crate'), and @('$crate'),
     which are in ASCII."))
  (make-rustc-ident :name (string=>nats (str-fix name))
                    :span (node-info-to-rustc info)))

;;;;;;;;;;;;;;;;;;;;

(define identifier-to-rustc ((x identifierp))
  :returns (mv erp (ident rustc-identp))
  :short "Map an identifier to an identifier of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's identifier has the name, in Normalization Form C,
     as ours has it;
     it does not record whether the identifier is raw,
     nor how it is spelled."))
  (b* (((reterr) (irr-rustc-ident))
       ((identifier x) x)
       ((erp name) (string-to-rustc-symbol x.name)))
    (retok (make-rustc-ident :name name :span (node-info-to-rustc x.info)))))

;;;;;;;;;;;;;;;;;;;;

(define lifetime-to-rustc ((x lifetimep))
  :returns (mv erp (lifetime rustc-lifetimep))
  :short "Map a lifetime to a lifetime of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name of rustc's identifier starts with the quote,
     as rustc's lexer makes it, also for a raw lifetime,
     whose @('r#') it does not keep.
     It is the spelling of the lifetime:
     rustc 1.87.0 does not normalize the names of lifetimes
     (see @(tsee lifetime-names-normalized-p))."))
  (b* (((reterr) (irr-rustc-lifetime))
       ((lifetime x) x)
       ((erp name) (string-to-rustc-symbol x.spelling)))
    (retok (make-rustc-lifetime
            :ident (make-rustc-ident :name (cons (char-code #\') name)
                                     :span (node-info-to-rustc x.info))))))

(define lifetime-option-to-rustc ((x lifetime-optionp))
  :returns (mv erp (lifetime rustc-lifetime-optionp))
  :short "Map an optional lifetime to an optional lifetime of rustc."
  (b* (((reterr) (rustc-lifetime-option-none)))
    (lifetime-option-case
     x
     :none (retok (rustc-lifetime-option-none))
     :some (b* (((erp lifetime) (lifetime-to-rustc x.val)))
             (retok (rustc-lifetime-option-some lifetime))))))

(define lifetime-list-to-rustc-bounds ((x lifetime-listp))
  :returns (mv erp (bounds rustc-generic-bound-listp))
  :short "Map lifetimes to bounds of rustc that they outlive."
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil))
       ((erp lifetime) (lifetime-to-rustc (car x)))
       ((erp bounds) (lifetime-list-to-rustc-bounds (cdr x))))
    (retok (cons (rustc-generic-bound-outlives lifetime) bounds))))

(define lifetime-bounds-option-to-rustc ((x lifetime-bounds-optionp))
  :returns (mv erp (bounds rustc-generic-bound-listp))
  :short "Map the optional bounds of a lifetime parameter to rustc's bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "Bounds that are absent, and bounds without elements,
     are both no bounds;
     the generic parameter says whether the colon is there
     (see @(tsee generic-param-to-rustc))."))
  (b* (((reterr) nil))
    (lifetime-bounds-option-case
     x
     :none (retok nil)
     :some (lifetime-list-to-rustc-bounds
            (lifetime-bounds->lifetimes x.val)))))

;;;;;;;;;;;;;;;;;;;;

(define rustc-path-root-segment ()
  :returns (segment rustc-path-segmentp)
  :short "The first segment of rustc's path for a path that starts with
          @('::')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser makes it with the name @('{{root}}'),
     and an empty span where the path starts."))
  (make-rustc-path-segment
   :ident (make-rustc-ident :name (string=>nats "{{root}}")
                            :span (rustc-span-none))
   :args (rustc-generic-args-option-none)))

(define rustc-path-of-ident ((ident rustc-identp))
  :returns (path rustc-pathp)
  :short "The path of rustc of one identifier, without arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('Path::from_ident'), whose span is the identifier's."))
  (make-rustc-path
   :span (rustc-ident->span ident)
   :segments (list (make-rustc-path-segment
                    :ident ident
                    :args (rustc-generic-args-option-none)))
   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define path-ident-segment-to-rustc ((x path-ident-segmentp))
  :returns (mv erp (ident rustc-identp))
  :short "Map a path identifier segment to an identifier of rustc."
  (b* (((reterr) (irr-rustc-ident)))
    (path-ident-segment-case
     x
     :identifier (identifier-to-rustc x.identifier)
     :super (retok (rustc-keyword-ident "super" x.info))
     :self-lower (retok (rustc-keyword-ident "self" x.info))
     :self-upper (retok (rustc-keyword-ident "Self" x.info))
     :crate (retok (rustc-keyword-ident "crate" x.info))
     :dollar-crate (retok (rustc-keyword-ident "$crate" x.info)))))

(define path-ident-segment-list-to-rustc ((x path-ident-segment-listp))
  :returns (mv erp (segments rustc-path-segment-listp))
  :short "Map path identifier segments to segments of rustc's path,
          without arguments."
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil))
       ((erp ident) (path-ident-segment-to-rustc (car x)))
       ((erp segments) (path-ident-segment-list-to-rustc (cdr x))))
    (retok (cons (make-rustc-path-segment
                  :ident ident
                  :args (rustc-generic-args-option-none))
                 segments))))

(define simple-path-to-rustc ((x simple-pathp))
  :returns (mv erp (path rustc-pathp))
  :short "Map a simple path to a path of rustc."
  (b* (((reterr) (irr-rustc-path))
       ((simple-path x) x)
       ((erp segments) (path-ident-segment-list-to-rustc x.segments)))
    (retok (make-rustc-path
            :span (node-info-to-rustc x.info)
            :segments (if x.leading-colons
                          (cons (rustc-path-root-segment) segments)
                        segments)
            :tokens (rustc-lazy-attr-token-stream-option-none)))))

;;;;;;;;;;;;;;;;;;;;

(define radix-prefix-codes ((radix radixp))
  :returns (codes nat-listp)
  :short "The code points of the prefix of an integer literal of a radix."
  (radix-case radix
              :dec nil
              :bin (string=>nats "0b")
              :oct (string=>nats "0o")
              :hex (string=>nats "0x")))

(define lit-to-rustc ((x litp))
  :returns (mv erp (lit rustc-litp))
  :short "Map a literal token to a literal of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's literal has its kind, its text without the suffix,
     and the suffix.
     The text of an integer literal has the prefix of its radix;
     the text of a character, byte, or string literal
     is what is between the quotes, as written,
     which is what ours holds.
     A raw string literal has the number of its @('#') in its kind."))
  (b* (((reterr) (irr-rustc-lit)))
    (lit-case
     x
     :int (b* (((int-lit l) x.int)
               ((erp digits) (string-to-rustc-symbol l.digits))
               ((erp suffix) (suffix-to-rustc l.suffix)))
            (retok (make-rustc-lit
                    :kind (rustc-lit-kind-integer)
                    :symbol (append (radix-prefix-codes l.radix) digits)
                    :suffix suffix)))
     :float (b* (((float-lit l) x.float)
                 ((erp text) (string-to-rustc-symbol l.text))
                 ((erp suffix) (suffix-to-rustc l.suffix)))
              (retok (make-rustc-lit :kind (rustc-lit-kind-float)
                                     :symbol text
                                     :suffix suffix)))
     :char (b* (((char-lit l) x.char)
                ((erp text) (string-to-rustc-symbol l.text))
                ((erp suffix) (suffix-to-rustc l.suffix)))
             (retok (make-rustc-lit :kind (if l.byte
                                              (rustc-lit-kind-byte)
                                            (rustc-lit-kind-char))
                                    :symbol text
                                    :suffix suffix)))
     :str (b* (((str-lit l) x.str)
               ((erp text) (string-to-rustc-symbol l.text))
               ((erp suffix) (suffix-to-rustc l.suffix))
               (kind (str-kind-case
                      l.kind
                      :plain (if l.raw
                                 (rustc-lit-kind-str-raw l.raw)
                               (rustc-lit-kind-str))
                      :byte (if l.raw
                                (rustc-lit-kind-byte-str-raw l.raw)
                              (rustc-lit-kind-byte-str))
                      :c (if l.raw
                             (rustc-lit-kind-c-str-raw l.raw)
                           (rustc-lit-kind-c-str)))))
            (retok (make-rustc-lit :kind kind :symbol text :suffix suffix))))))

(define literal-to-rustc ((x literalp))
  :returns (mv erp (lit rustc-litp))
  :short "Map the literal of a literal expression to a literal of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('true') and @('false') are literals of rustc of the kind @(':bool'),
     whose text is the keyword."))
  (b* (((reterr) (irr-rustc-lit)))
    (literal-case
     x
     :lit (lit-to-rustc x.lit)
     :bool (retok (make-rustc-lit :kind (rustc-lit-kind-bool)
                                  :symbol (string=>nats
                                           (if x.value "true" "false"))
                                  :suffix (rustc-symbol-option-none))))))

;;;;;;;;;;;;;;;;;;;;

(define skip-ascii-whitespace-codes ((codes nat-listp))
  :returns (rest nat-listp)
  :short "The code points after the ASCII whitespace at their start:
          space, tab, line feed, and carriage return."
  (cond ((endp codes) nil)
        ((member (lnfix (car codes)) '(32 9 10 13))
         (skip-ascii-whitespace-codes (cdr codes)))
        (t (nat-list-fix codes)))
  :hooks nil
  ///
  (fty::deffixequiv skip-ascii-whitespace-codes
    :hints (("Goal"
             :induct t
             :in-theory (enable skip-ascii-whitespace-codes))))

  (defret len-of-skip-ascii-whitespace-codes
    (<= (len rest) (len codes))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable skip-ascii-whitespace-codes)))))

(define unicode-escape-split ((codes nat-listp))
  :returns (mv (digits nat-listp) (rest nat-listp))
  :short "The code points of a Unicode escape before its closing brace,
          and the code points after it."
  (b* (((when (endp codes)) (mv nil nil))
       (c (lnfix (car codes)))
       ((when (eql c 125)) (mv nil (nat-list-fix (cdr codes))))
       ((mv digits rest) (unicode-escape-split (cdr codes))))
    (mv (cons c digits) rest))
  :hooks nil
  ///
  (fty::deffixequiv unicode-escape-split
    :hints (("Goal"
             :induct t
             :in-theory (enable unicode-escape-split))))

  (defret len-of-unicode-escape-split.rest
    (<= (len rest) (len codes))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable unicode-escape-split)))))

(define unescape-string-codes ((codes nat-listp))
  :returns (unescaped nat-listp)
  :short "The code points of the text of a string literal,
          with the value of each escape in place of the escape."
  :long
  (xdoc::topstring
   (xdoc::p
    "This follows rustc's @('unescape_str'),
     for a text whose escapes are valid, as the tokenizer checks:
     the escapes of quotes, of @('\\'), @('n'), @('r'), @('t'), and @('0'),
     two hexadecimal digits after @('x'),
     the digits between braces after @('u'),
     and @('\\') before a line feed,
     which skips the ASCII whitespace that follows it,
     the line feed included."))
  (b* (((when (endp codes)) nil)
       (c (lnfix (car codes)))
       ((unless (eql c 92)) (cons c (unescape-string-codes (cdr codes))))
       (rest (cdr codes))
       ((when (endp rest)) nil)
       (e (lnfix (car rest)))
       (after (cdr rest)))
    (case e
      (10 (unescape-string-codes (skip-ascii-whitespace-codes rest)))
      (110 (cons 10 (unescape-string-codes after)))
      (114 (cons 13 (unescape-string-codes after)))
      (116 (cons 9 (unescape-string-codes after)))
      (48 (cons 0 (unescape-string-codes after)))
      (120 (b* (((unless (and (consp after) (consp (cdr after)))) nil))
             (cons (hex-digits/underscores-value (list (car after)
                                                       (cadr after))
                                                 0)
                   (unescape-string-codes (cddr after)))))
      (117 (b* (((mv digits after) (unicode-escape-split (cdr after))))
             (cons (hex-digits/underscores-value digits 0)
                   (unescape-string-codes after))))
      (otherwise (cons e (unescape-string-codes after)))))
  :measure (len codes)
  :hooks nil
  ///
  (fty::deffixequiv unescape-string-codes
    :hints (("Goal"
             :induct t
             :in-theory (enable unescape-string-codes)
             :expand ((unescape-string-codes (nat-list-fix codes)))))))

(define abi-to-rustc ((x abip))
  :returns (mv erp (lit rustc-str-litp))
  :short "Map an ABI to a string literal of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's string literal has the text as written,
     and the text without escapes
     (see @(tsee unescape-string-codes)),
     which is the same for a raw literal."))
  (b* (((reterr) (irr-rustc-str-lit))
       ((abi x) x)
       ((str-lit l) x.literal)
       ((unless (str-kind-case l.kind :plain))
        (reterr (list :ungrammatical :abi-not-a-string)))
       ((unless (equal l.suffix ""))
        (reterr (list :ungrammatical :abi-with-a-suffix)))
       ((erp text) (string-to-rustc-symbol l.text)))
    (retok (make-rustc-str-lit :symbol text
                               :suffix (rustc-symbol-option-none)
                               :symbol-unescaped (if l.raw
                                                     text
                                                   (unescape-string-codes text))
                               :style (if l.raw
                                          (rustc-str-style-raw l.raw)
                                        (rustc-str-style-cooked))
                               :span (node-info-to-rustc x.info)))))

(define item-safety-option-to-rustc ((x item-safety-optionp))
  :returns (safety rustc-safetyp)
  :short "Map an optional @('safe') or @('unsafe') to rustc's safety."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's safety has the span of the keyword,
     which no node of ours has."))
  (item-safety-option-case
   x
   :none (rustc-safety-default)
   :some (item-safety-case x.val
                           :safe (rustc-safety-safe (rustc-span-none))
                           :unsafe (rustc-safety-unsafe (rustc-span-none)))))

(define function-type-qualifiers-to-rustc ((x function-type-qualifiersp))
  :returns (mv erp
               (safety rustc-safetyp)
               (ext rustc-externp))
  :short "Map the qualifiers of a function pointer type
          to rustc's safety and @('extern')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('extern') has the span of the keyword,
     which no node of ours has.
     An ABI without @('extern') is not grammatical."))
  (b* (((reterr) (irr-rustc-safety) (irr-rustc-extern))
       ((function-type-qualifiers x) x)
       (safety (item-safety-option-to-rustc x.safety)))
    (abi-option-case
     x.abi
     :none (retok safety (if x.extern
                             (rustc-extern-implicit (rustc-span-none))
                           (rustc-extern-none)))
     :some (b* (((unless x.extern)
                 (reterr (list :ungrammatical :abi-without-extern)))
                ((erp abi) (abi-to-rustc x.abi.val)))
             (retok safety (rustc-extern-explicit abi (rustc-span-none)))))))

;;;;;;;;;;;;;;;;;;;;

(define use-bound-generic-arg-to-rustc ((x use-bound-generic-argp))
  :returns (mv erp (arg rustc-precise-capturing-argp))
  :short "Map an argument of a @('use') bound to rustc's argument."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier or @('Self') is a path of one segment in rustc."))
  (b* (((reterr) (irr-rustc-precise-capturing-arg)))
    (use-bound-generic-arg-case
     x
     :lifetime (b* (((erp lifetime) (lifetime-to-rustc x.lifetime)))
                 (retok (rustc-precise-capturing-arg-lifetime lifetime)))
     :identifier (b* (((erp ident) (identifier-to-rustc x.identifier)))
                   (retok (rustc-precise-capturing-arg-arg
                           (rustc-path-of-ident ident))))
     :self-upper (retok (rustc-precise-capturing-arg-arg
                         (rustc-path-of-ident
                          (rustc-keyword-ident "Self" x.info)))))))

(define use-bound-generic-arg-list-to-rustc
  ((x use-bound-generic-arg-listp))
  :returns (mv erp (args rustc-precise-capturing-arg-listp))
  :short "Map the arguments of a @('use') bound to rustc's arguments."
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil))
       ((erp arg) (use-bound-generic-arg-to-rustc (car x)))
       ((erp args) (use-bound-generic-arg-list-to-rustc (cdr x))))
    (retok (cons arg args))))

;;;;;;;;;;;;;;;;;;;;

(define rustc-empty-ident ()
  :returns (ident rustc-identp)
  :short "The identifier of rustc's item that has no name."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser gives an item without a name,
     such as an implementation or a @('use') declaration,
     the empty name without a span (@('Ident::empty()'))."))
  (make-rustc-ident :name nil :span (rustc-span-none)))

(define identifier-or-underscore-to-rustc ((x identifier-or-underscorep))
  :returns (mv erp (ident rustc-identp))
  :short "Map an identifier or @('_') to an identifier of rustc."
  (b* (((reterr) (irr-rustc-ident)))
    (identifier-or-underscore-case
     x
     :identifier (identifier-to-rustc x.identifier)
     :underscore (retok (make-rustc-ident :name (list (char-code #\_))
                                          :span (node-info-to-rustc x.info))))))

(define identifier-or-underscore-option-to-rustc
  ((x identifier-or-underscore-optionp))
  :returns (mv erp (ident rustc-ident-optionp))
  :short "Map an optional identifier or @('_')
          to an optional identifier of rustc."
  (b* (((reterr) (rustc-ident-option-none)))
    (identifier-or-underscore-option-case
     x
     :none (retok (rustc-ident-option-none))
     :some (b* (((erp ident) (identifier-or-underscore-to-rustc x.val)))
             (retok (rustc-ident-option-some ident))))))

(define abi-option-to-rustc ((x abi-optionp))
  :returns (mv erp (lit rustc-str-lit-optionp))
  :short "Map an optional ABI to an optional string literal of rustc."
  (b* (((reterr) (rustc-str-lit-option-none)))
    (abi-option-case
     x
     :none (retok (rustc-str-lit-option-none))
     :some (b* (((erp lit) (abi-to-rustc x.val)))
             (retok (rustc-str-lit-option-some lit))))))

(define rustc-keyword-path ((name stringp))
  :returns (path rustc-pathp)
  :short "rustc's path of one keyword,
          such as @('crate') in @('pub(crate)')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its span is that of the keyword, which is not a node of ours."))
  (rustc-path-of-ident (make-rustc-ident :name (string=>nats (str-fix name))
                                         :span (rustc-span-none))))

(define rustc-visibility-restricted ((path rustc-pathp)
                                     (shorthand booleanp)
                                     (span rustc-spanp))
  :returns (vis rustc-visibilityp)
  :short "rustc's restricted visibility of a path."
  (make-rustc-visibility
   :kind (make-rustc-visibility-kind-restricted :path path
                                                :shorthand shorthand)
   :span span
   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define visibility-to-rustc ((x visibilityp))
  :returns (mv erp (vis rustc-visibilityp))
  :short "Map a visibility to a visibility of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('pub(crate)'), @('pub(self)'), and @('pub(super)')
     are rustc's restricted visibility with the path of the keyword,
     which rustc calls shorthand;
     @('pub(in path)') is the same with the path, not in shorthand.
     The path of a keyword is not a node of ours."))
  (b* (((reterr) (irr-rustc-visibility)))
    (visibility-case
     x
     :pub (retok (make-rustc-visibility
                  :kind (rustc-visibility-kind-public)
                  :span (node-info-to-rustc x.info)
                  :tokens (rustc-lazy-attr-token-stream-option-none)))
     :pub-crate (retok (rustc-visibility-restricted
                        (rustc-keyword-path "crate")
                        t
                        (node-info-to-rustc x.info)))
     :pub-self (retok (rustc-visibility-restricted
                       (rustc-keyword-path "self")
                       t
                       (node-info-to-rustc x.info)))
     :pub-super (retok (rustc-visibility-restricted
                        (rustc-keyword-path "super")
                        t
                        (node-info-to-rustc x.info)))
     :pub-in (b* (((erp path) (simple-path-to-rustc x.path)))
               (retok (rustc-visibility-restricted
                       path
                       nil
                       (node-info-to-rustc x.info)))))))

(define visibility-option-to-rustc ((x visibility-optionp))
  :returns (mv erp (vis rustc-visibilityp))
  :short "Map an optional visibility to a visibility of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "No visibility is rustc's inherited visibility,
     with an empty span at the start of the item, not a node of ours."))
  (b* (((reterr) (irr-rustc-visibility)))
    (visibility-option-case
     x
     :none (retok (make-rustc-visibility
                   :kind (rustc-visibility-kind-inherited)
                   :span (rustc-span-none)
                   :tokens (rustc-lazy-attr-token-stream-option-none)))
     :some (visibility-to-rustc x.val))))

(define function-qualifiers-to-rustc ((x function-qualifiersp))
  :returns (mv erp (header rustc-fn-headerp))
  :short "Map the qualifiers of a function to rustc's header of a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('const') and @('async') have the spans of their keywords,
     which are not nodes of ours, as for @('unsafe') and @('extern')
     (see @(tsee function-type-qualifiers-to-rustc))."))
  (b* (((reterr) (irr-rustc-fn-header))
       ((function-qualifiers x) x)
       ((erp safety ext)
        (function-type-qualifiers-to-rustc
         (make-function-type-qualifiers :safety x.safety
                                        :extern x.extern
                                        :abi x.abi))))
    (retok (make-rustc-fn-header
            :safety safety
            :coroutine-kind (if x.async
                                (rustc-coroutine-kind-option-some
                                 (rustc-coroutine-kind-async (rustc-span-none)))
                              (rustc-coroutine-kind-option-none))
            :constness (if x.const
                           (rustc-const-yes (rustc-span-none))
                         (rustc-const-no))
            :ext ext))))

(define use-tree-prefix-to-rustc ((prefix simple-path-optionp)
                                  (colons booleanp))
  :returns (mv erp (path rustc-pathp))
  :short "Map the prefix of a glob or of nested @('use') trees
          to rustc's prefix path."
  (b* (((reterr) (irr-rustc-path)))
    (simple-path-option-case
     prefix
     :some (simple-path-to-rustc prefix.val)
     :none (retok (make-rustc-path
                   :span (rustc-span-none)
                   :segments (if colons (list (rustc-path-root-segment)) nil)
                   :tokens (rustc-lazy-attr-token-stream-option-none))))))

(defines use-trees-to-rustc
  :short "Mapping of @('use') trees to rustc's @('use') trees."

  (define use-tree-to-rustc ((x use-treep))
    :returns (mv erp (tree rustc-use-treep))
    :short "Map a @('use') tree to a @('use') tree of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's tree is a prefix path and a kind (note N11):
       a glob, nested trees, or a simple path with an optional rename.
       For a glob or nested trees,
       the prefix is the path before @('::'),
       the path of @('{{root}}') alone if there is @('::') without a path,
       and the empty path if there is neither.
       The span of the nested trees in braces is not that of a node of ours."))
    (b* (((reterr) (irr-rustc-use-tree)))
      (use-tree-case
       x
       :glob
       (b* (((erp prefix) (use-tree-prefix-to-rustc x.prefix x.colons)))
         (retok (make-rustc-use-tree :prefix prefix
                                     :kind (rustc-use-tree-kind-glob)
                                     :span (node-info-to-rustc x.info))))
       :nested
       (b* (((erp prefix) (use-tree-prefix-to-rustc x.prefix x.colons))
            ((erp trees) (use-tree-list-to-rustc x.trees)))
         (retok (make-rustc-use-tree
                 :prefix prefix
                 :kind (make-rustc-use-tree-kind-nested :items trees
                                                        :span (rustc-span-none))
                 :span (node-info-to-rustc x.info))))
       :simple
       (b* (((erp path) (simple-path-to-rustc x.path))
            ((erp rename) (identifier-or-underscore-option-to-rustc x.rename)))
         (retok (make-rustc-use-tree :prefix path
                                     :kind (rustc-use-tree-kind-simple rename)
                                     :span (node-info-to-rustc x.info))))))
    :measure (use-tree-count x))

  (define use-tree-list-to-rustc ((x use-tree-listp))
    :returns (mv erp (trees rustc-use-tree-listp))
    :short "Map @('use') trees to @('use') trees of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp tree) (use-tree-to-rustc (car x)))
         ((erp trees) (use-tree-list-to-rustc (cdr x))))
      (retok (cons tree trees)))
    :measure (use-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual use-trees-to-rustc))

;;;;;;;;;;;;;;;;;;;;

(define tuple-index-to-rustc-ident ((x tuple-indexp))
  :returns (mv erp (ident rustc-identp))
  :short "Map a tuple index to an identifier of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser names a field of a struct pattern
     that is a tuple index by the text of its integer literal
     (@('parse_field_name'))."))
  (b* (((reterr) (irr-rustc-ident))
       ((tuple-index x) x)
       ((erp lit) (lit-to-rustc x.literal)))
    (retok (make-rustc-ident :name (rustc-lit->symbol lit)
                             :span (node-info-to-rustc x.info)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Token streams: the token trees that the abstract syntax holds,
; such as the argument of a macro invocation.

(define delim-to-rustc ((x delimp))
  :returns (delim rustc-delimiterp)
  :short "Map a delimiter to a delimiter of rustc."
  (delim-case x
              :paren (rustc-delimiter-parenthesis)
              :bracket (rustc-delimiter-bracket)
              :brace (rustc-delimiter-brace)))

(define rustc-ident-is-raw-of ((raw booleanp))
  :returns (is-raw rustc-ident-is-rawp)
  :short "rustc's indication of whether an identifier token is raw."
  (if raw (rustc-ident-is-raw-yes) (rustc-ident-is-raw-no)))

(define punct-to-rustc-kind ((value stringp))
  :returns (mv erp (kind rustc-token-kindp))
  :short "Map a punctuation token to the kind of rustc's token."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each punctuation token is a kind of token of rustc,
     but for @('_'), which is an identifier for rustc.
     rustc's lexer makes a token of each character of punctuation,
     and joins those that follow each other without space
     as it builds its token trees (@('Token::glue')),
     from the left, as long as they make a token:
     this gives the tokens that maximal munch gives."))
  (b* (((reterr) (irr-rustc-token-kind))
       (value (str-fix value)))
    (cond ((equal value "+") (retok (rustc-token-kind-plus)))
          ((equal value "-") (retok (rustc-token-kind-minus)))
          ((equal value "*") (retok (rustc-token-kind-star)))
          ((equal value "/") (retok (rustc-token-kind-slash)))
          ((equal value "%") (retok (rustc-token-kind-percent)))
          ((equal value "^") (retok (rustc-token-kind-caret)))
          ((equal value "!") (retok (rustc-token-kind-bang)))
          ((equal value "&") (retok (rustc-token-kind-and)))
          ((equal value "|") (retok (rustc-token-kind-or)))
          ((equal value "&&") (retok (rustc-token-kind-and-and)))
          ((equal value "||") (retok (rustc-token-kind-or-or)))
          ((equal value "<<") (retok (rustc-token-kind-shl)))
          ((equal value ">>") (retok (rustc-token-kind-shr)))
          ((equal value "+=") (retok (rustc-token-kind-plus-eq)))
          ((equal value "-=") (retok (rustc-token-kind-minus-eq)))
          ((equal value "*=") (retok (rustc-token-kind-star-eq)))
          ((equal value "/=") (retok (rustc-token-kind-slash-eq)))
          ((equal value "%=") (retok (rustc-token-kind-percent-eq)))
          ((equal value "^=") (retok (rustc-token-kind-caret-eq)))
          ((equal value "&=") (retok (rustc-token-kind-and-eq)))
          ((equal value "|=") (retok (rustc-token-kind-or-eq)))
          ((equal value "<<=") (retok (rustc-token-kind-shl-eq)))
          ((equal value ">>=") (retok (rustc-token-kind-shr-eq)))
          ((equal value "=") (retok (rustc-token-kind-eq)))
          ((equal value "==") (retok (rustc-token-kind-eq-eq)))
          ((equal value "!=") (retok (rustc-token-kind-ne)))
          ((equal value ">") (retok (rustc-token-kind-gt)))
          ((equal value "<") (retok (rustc-token-kind-lt)))
          ((equal value ">=") (retok (rustc-token-kind-ge)))
          ((equal value "<=") (retok (rustc-token-kind-le)))
          ((equal value "@") (retok (rustc-token-kind-at)))
          ((equal value "_")
           (retok (rustc-token-kind-ident (list (char-code #\_))
                                          (rustc-ident-is-raw-no))))
          ((equal value ".") (retok (rustc-token-kind-dot)))
          ((equal value "..") (retok (rustc-token-kind-dot-dot)))
          ((equal value "...") (retok (rustc-token-kind-dot-dot-dot)))
          ((equal value "..=") (retok (rustc-token-kind-dot-dot-eq)))
          ((equal value ",") (retok (rustc-token-kind-comma)))
          ((equal value ";") (retok (rustc-token-kind-semi)))
          ((equal value ":") (retok (rustc-token-kind-colon)))
          ((equal value "::") (retok (rustc-token-kind-path-sep)))
          ((equal value "->") (retok (rustc-token-kind-r-arrow)))
          ((equal value "=>") (retok (rustc-token-kind-fat-arrow)))
          ((equal value "<-") (retok (rustc-token-kind-l-arrow)))
          ((equal value "#") (retok (rustc-token-kind-pound)))
          ((equal value "$") (retok (rustc-token-kind-dollar)))
          ((equal value "?") (retok (rustc-token-kind-question)))
          ((equal value "~") (retok (rustc-token-kind-tilde)))
          (t (reterr (list :ungrammatical :punctuation value))))))

(define token-to-rustc-kind ((x tokenp))
  :returns (mv erp (kind rustc-token-kindp))
  :short "Map a token to the kind of rustc's token."
  :long
  (xdoc::topstring
   (xdoc::p
    "Identifiers and keywords are identifiers of rustc,
     which say whether they are raw;
     in a token stream, @('true') and @('false') are identifiers too.
     The name of a lifetime has its quote, also when it is raw;
     it is the spelling, as for a lifetime in the syntax tree
     (see @(tsee lifetime-to-rustc)).
     A literal is rustc's literal, as in an expression.
     A doc comment has the kind of comment, its style, and its content.
     A delimiter is not a token of a token tree:
     its groups hold the delimiters."))
  (b* (((reterr) (irr-rustc-token-kind)))
    (token-case
     x
     :ident (b* (((erp name) (string-to-rustc-symbol x.name)))
              (retok (rustc-token-kind-ident name (rustc-ident-is-raw-of x.raw))))
     :keyword (b* (((erp name) (string-to-rustc-symbol x.name)))
                (retok (rustc-token-kind-ident name (rustc-ident-is-raw-no))))
     :lifetime (b* (((erp name) (string-to-rustc-symbol x.spelling)))
                 (retok (rustc-token-kind-lifetime (cons (char-code #\') name)
                                                   (rustc-ident-is-raw-of x.raw))))
     :lit (b* (((erp lit) (lit-to-rustc x.lit)))
            (retok (rustc-token-kind-literal lit)))
     :punct (punct-to-rustc-kind x.value)
     :open-delim (reterr (list :ungrammatical :delimiter-token))
     :close-delim (reterr (list :ungrammatical :delimiter-token))
     :doc-comment (b* (((erp content) (string-to-rustc-symbol x.content)))
                    (retok (rustc-token-kind-doc-comment
                            (if x.block
                                (rustc-comment-kind-block)
                              (rustc-comment-kind-line))
                            (doc-style-case x.style
                                            :outer (rustc-attr-style-outer)
                                            :inner (rustc-attr-style-inner))
                            content))))))

(define token-rustc-punctp ((x tokenp))
  :returns (yes/no booleanp)
  :short "Check if a token is punctuation for rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('Token::is_punct') of the token
     that @(tsee token-to-rustc-kind) gives:
     all punctuation but @('_'), which is an identifier for rustc."))
  (token-case x
              :punct (not (equal x.value "_"))
              :otherwise nil))

(define rustc-spacing-of ((end natp) (next-start natp) (next-punctp booleanp))
  :returns (spacing rustc-spacingp)
  :short "rustc's spacing of a token,
          from where it ends and from the token after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's lexer gives each token of a token tree its spacing,
     from the token after it in the text
     (@('bump') and @('bump_minimal') in @('lexer/tokentrees.rs')):
     @(':alone') if whitespace or a comment is between them,
     @(':joint') if the next token follows at once and is punctuation,
     and @(':joint-hidden') if it follows at once and is not.
     After the last token of a group comes the closing delimiter,
     which is not punctuation.
     Only whitespace and comments can be between two tokens,
     so the next token follows at once if it starts where this one ends."))
  (cond ((< (lnfix end) (lnfix next-start)) (rustc-spacing-alone))
        (next-punctp (rustc-spacing-joint))
        (t (rustc-spacing-joint-hidden))))

(define token-tree-list-next ((x token-tree-listp) (close-start natp))
  :returns (mv (start natp) (punctp booleanp))
  :short "Where the first token of token trees starts,
          and whether it is punctuation for rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first token of a group is its opening delimiter.
     Without token trees, the next token is the closing delimiter
     that follows them, which starts at @('close-start')."))
  (b* (((when (endp x)) (mv (lnfix close-start) nil))
       (tree (car x)))
    (token-tree-case
     tree
     :leaf (mv (span->start (token+span->span tree.token))
               (token-rustc-punctp (token+span->token tree.token)))
     :delimited (mv (span->start tree.open-span) nil))))

(defines token-trees-to-rustc
  :short "Mapping of token trees to rustc's token trees."

  (define token-tree-to-rustc ((x token-treep)
                               (next-start natp)
                               (next-punctp booleanp))
    :returns (mv erp (tree rustc-token-treep))
    :short "Map a token tree to a token tree of rustc,
            given where the token after it starts
            and whether that token is punctuation for rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A group has the spans of its delimiters, and the spacing of each:
       that of the opening one comes from the first token in the group,
       or from the closing one if the group is empty,
       and that of the closing one from the token after the group."))
    (b* (((reterr) (irr-rustc-token-tree)))
      (token-tree-case
       x
       :leaf
       (b* (((token+span tok) x.token)
            ((erp kind) (token-to-rustc-kind tok.token)))
         (retok (rustc-token-tree-token
                 (make-rustc-token :kind kind :span (span-to-rustc tok.span))
                 (rustc-spacing-of (span->end tok.span) next-start next-punctp))))
       :delimited
       (b* ((close-start (span->start x.close-span))
            ((erp trees) (token-tree-list-to-rustc x.trees close-start))
            ((mv first-start first-punctp)
             (token-tree-list-next x.trees close-start)))
         (retok (rustc-token-tree-delimited
                 (make-rustc-delim-span :open (span-to-rustc x.open-span)
                                        :close (span-to-rustc x.close-span))
                 (make-rustc-delim-spacing
                  :open (rustc-spacing-of (span->end x.open-span)
                                          first-start
                                          first-punctp)
                  :close (rustc-spacing-of (span->end x.close-span)
                                           next-start
                                           next-punctp))
                 (delim-to-rustc x.delim)
                 (make-rustc-token-stream :a0 trees))))))
    :measure (token-tree-count x))

  (define token-tree-list-to-rustc ((x token-tree-listp) (close-start natp))
    :returns (mv erp (trees rustc-token-tree-listp))
    :short "Map token trees to token trees of rustc,
            given where the closing delimiter after them starts."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((mv next-start next-punctp)
          (token-tree-list-next (cdr x) close-start))
         ((erp tree) (token-tree-to-rustc (car x) next-start next-punctp))
         ((erp trees) (token-tree-list-to-rustc (cdr x) close-start)))
      (retok (cons tree trees)))
    :measure (token-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual token-trees-to-rustc))

(define delim-token-tree-to-rustc ((x token-treep))
  :returns (mv erp (args rustc-delim-argsp))
  :short "Map the delimited token tree of a macro invocation
          to rustc's delimited arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc keeps the delimiters, their spans, and the tokens between them,
     but not the spacing of the delimiters."))
  (b* (((reterr) (irr-rustc-delim-args)))
    (token-tree-case
     x
     :leaf (reterr (list :ungrammatical :macro-argument-without-delimiters))
     :delimited
     (b* (((erp trees)
           (token-tree-list-to-rustc x.trees (span->start x.close-span))))
       (retok (make-rustc-delim-args
               :dspan (make-rustc-delim-span :open (span-to-rustc x.open-span)
                                             :close (span-to-rustc x.close-span))
               :delim (delim-to-rustc x.delim)
               :tokens (make-rustc-token-stream :a0 trees)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Constructions of rustc's nodes, and the parts of other families
; whose mapping is not written yet.

(defrulel rustc-path-segment-listp-of-append
  (implies (and (rustc-path-segment-listp x)
                (rustc-path-segment-listp y))
           (rustc-path-segment-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc-path-segment-listp append true-listp))

(defrulel rustc-param-listp-of-append
  (implies (and (rustc-param-listp x)
                (rustc-param-listp y))
           (rustc-param-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc-param-listp append true-listp))

(defrulel true-listp-when-rustc-path-segment-listp
  (implies (rustc-path-segment-listp x)
           (true-listp x)))

(defrulel true-listp-when-rustc-param-listp
  (implies (rustc-param-listp x)
           (true-listp x)))

(defrulel rustc-attribute-listp-of-append
  (implies (and (rustc-attribute-listp x)
                (rustc-attribute-listp y))
           (rustc-attribute-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc-attribute-listp append true-listp))

(defrulel rustc-stmt-listp-of-append
  (implies (and (rustc-stmt-listp x)
                (rustc-stmt-listp y))
           (rustc-stmt-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc-stmt-listp append true-listp))

(defrulel true-listp-when-rustc-attribute-listp
  (implies (rustc-attribute-listp x)
           (true-listp x)))

(defrulel true-listp-when-rustc-stmt-listp
  (implies (rustc-stmt-listp x)
           (true-listp x)))

(defrulel rustc-where-predicate-listp-of-append
  (implies (and (rustc-where-predicate-listp x)
                (rustc-where-predicate-listp y))
           (rustc-where-predicate-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc-where-predicate-listp append true-listp))

(defrulel true-listp-when-rustc-where-predicate-listp
  (implies (rustc-where-predicate-listp x)
           (true-listp x)))

(define rustc-ty-of-kind ((kind rustc-ty-kindp) (span rustc-spanp))
  :returns (ty rustc-typ)
  :short "rustc's type of a kind, with a span and without tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser keeps the tokens of a type
     only when expansion asks for them."))
  (make-rustc-ty :kind kind
                 :span span
                 :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-mutability-of ((mut booleanp))
  :returns (mutbl rustc-mutabilityp)
  :short "rustc's mutability of whether @('mut') is written."
  (if mut (rustc-mutability-mut) (rustc-mutability-not)))

(define rustc-fn-ret-ty-of ((output rustc-ty-optionp))
  :returns (ret rustc-fn-ret-typ)
  :short "rustc's return type of an optional type."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without a type, rustc's return type is @(':default'),
     with an empty span after the parameters,
     which no node of ours has."))
  (rustc-ty-option-case output
                        :none (rustc-fn-ret-ty-default (rustc-span-none))
                        :some (rustc-fn-ret-ty-ty output.value)))

(define rustc-segment-args ((angle rustc-generic-args-optionp)
                            (paren rustc-generic-args-optionp))
  :returns (mv erp (args rustc-generic-args-optionp))
  :short "rustc's arguments of a segment of a path,
          from its generic arguments and its function arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "A segment of ours has at most one of the two,
     as rustc's segment has."))
  (b* (((reterr) (rustc-generic-args-option-none)))
    (rustc-generic-args-option-case
     angle
     :none (retok (rustc-generic-args-option-fix paren))
     :some (if (rustc-generic-args-option-case paren :none)
               (retok (rustc-generic-args-option-fix angle))
             (reterr (list :ungrammatical :segment-with-two-kinds-of-arguments))))))

(define rustc-anon-const-option-of ((x rustc-expr-optionp))
  :returns (anon rustc-anon-const-optionp)
  :short "rustc's optional anonymous constant of an optional expression."
  (rustc-expr-option-case
   x
   :none (rustc-anon-const-option-none)
   :some (rustc-anon-const-option-some
          (make-rustc-anon-const :value x.value))))

(define type-param-bound-paren-modified-p ((x type-param-boundp))
  :returns (yes/no booleanp)
  :short "Check if a type parameter bound is a trait bound in parentheses
          with @('?') or with @('for')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser reads a type that starts with @('(') as a type
     (@('parse_paren_start_ty')),
     and if @('+') follows the parentheses,
     the type in them becomes the first bound of a trait object
     without @('dyn').
     A bound with @('?') or @('for') in the parentheses,
     as in @('(?Sized) + Sync'),
     is read as a trait object of one bound,
     and becomes that bound, with the span of what is in the parentheses.
     Our bound has the span of the parentheses."))
  (type-param-bound-case
   x
   :trait-bound (and x.paren
                     (or x.maybe
                         (generic-params-option-case x.for-lifetimes :some)))
   :otherwise nil))

(define rustc-unparen-first-bound ((bounds rustc-generic-bound-listp))
  :returns (new-bounds rustc-generic-bound-listp)
  :short "rustc's bounds with the first one, if it is a trait bound,
          without a span."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the first bound of a trait object without @('dyn')
     that is in parentheses and has @('?') or @('for')
     (see @(tsee type-param-bound-paren-modified-p)):
     rustc's span of the bound is that of what is in the parentheses,
     which is not a node of ours."))
  (b* ((bounds (rustc-generic-bound-list-fix bounds))
       ((when (endp bounds)) nil)
       (first (car bounds)))
    (rustc-generic-bound-case
     first
     :trait (cons (rustc-generic-bound-trait
                   (change-rustc-poly-trait-ref first.a0
                                                :span (rustc-span-none)))
                  (cdr bounds))
     :otherwise bounds)))

(define rustc-unnamed-param-pat ()
  :returns (pat rustc-patp)
  :short "rustc's pattern of a parameter without a name."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser gives a parameter of a function pointer type
     that has no name an identifier pattern with the empty name.
     Its spans are those of the type, which is not a node of ours
     in this place."))
  (make-rustc-pat
   :kind (rustc-pat-kind-ident
          (make-rustc-binding-mode :a0 (rustc-by-ref-no)
                                   :a1 (rustc-mutability-not))
          (make-rustc-ident :name nil :span (rustc-span-none))
          (rustc-pat-option-none))
   :span (rustc-span-none)
   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-self-param-pat ((mut booleanp))
  :returns (pat rustc-patp)
  :short "rustc's pattern of a @('self') parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the identifier @('self'), with @('mut') or not
     (note N8 of the table of rules)."))
  (make-rustc-pat
   :kind (rustc-pat-kind-ident
          (make-rustc-binding-mode :a0 (rustc-by-ref-no)
                                   :a1 (rustc-mutability-of mut))
          (make-rustc-ident :name (string=>nats "self")
                            :span (rustc-span-none))
          (rustc-pat-option-none))
   :span (rustc-span-none)
   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-pat-of-kind ((kind rustc-pat-kindp) (span rustc-spanp))
  :returns (pat rustc-patp)
  :short "rustc's pattern of a kind, with a span and without tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser keeps the tokens of a pattern
     only when expansion asks for them."))
  (make-rustc-pat :kind kind
                  :span span
                  :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-expr-of-kind ((kind rustc-expr-kindp) (span rustc-spanp))
  :returns (expr rustc-exprp)
  :short "rustc's expression of a kind, with a span,
          without attributes, and without tokens."
  (make-rustc-expr :kind kind
                   :span span
                   :attrs nil
                   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-expr-of ((kind rustc-expr-kindp)
                       (span rustc-spanp)
                       (attrs rustc-attribute-listp))
  :returns (expr rustc-exprp)
  :short "rustc's expression of a kind, with a span and attributes,
          and without tokens."
  (make-rustc-expr :kind kind
                   :span span
                   :attrs attrs
                   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define arithmetic-or-logical-operator-to-rustc
  ((x arithmetic-or-logical-operatorp))
  :returns (kind rustc-bin-op-kindp)
  :short "Map an arithmetic or logical operator to rustc's binary operator."
  (arithmetic-or-logical-operator-case x
                                       :add (rustc-bin-op-kind-add)
                                       :sub (rustc-bin-op-kind-sub)
                                       :mul (rustc-bin-op-kind-mul)
                                       :div (rustc-bin-op-kind-div)
                                       :rem (rustc-bin-op-kind-rem)
                                       :bit-and (rustc-bin-op-kind-bit-and)
                                       :bit-or (rustc-bin-op-kind-bit-or)
                                       :bit-xor (rustc-bin-op-kind-bit-xor)
                                       :shl (rustc-bin-op-kind-shl)
                                       :shr (rustc-bin-op-kind-shr)))

(define comparison-operator-to-rustc ((x comparison-operatorp))
  :returns (kind rustc-bin-op-kindp)
  :short "Map a comparison operator to rustc's binary operator."
  (comparison-operator-case x
                            :eq (rustc-bin-op-kind-eq)
                            :ne (rustc-bin-op-kind-ne)
                            :gt (rustc-bin-op-kind-gt)
                            :lt (rustc-bin-op-kind-lt)
                            :ge (rustc-bin-op-kind-ge)
                            :le (rustc-bin-op-kind-le)))

(define lazy-boolean-operator-to-rustc ((x lazy-boolean-operatorp))
  :returns (kind rustc-bin-op-kindp)
  :short "Map a lazy boolean operator to rustc's binary operator."
  (lazy-boolean-operator-case x
                              :or (rustc-bin-op-kind-or)
                              :and (rustc-bin-op-kind-and)))

(define rustc-bin-op-of ((kind rustc-bin-op-kindp))
  :returns (op rustc-bin-opp)
  :short "rustc's binary operator of a kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its span is that of the operator's token, which is not a node of ours."))
  (make-rustc-bin-op :node kind :span (rustc-span-none)))

(define lifetime-option-to-rustc-label ((x lifetime-optionp))
  :returns (mv erp (label rustc-label-optionp))
  :short "Map the optional label of a loop or a block to rustc's label."
  :long
  (xdoc::topstring
   (xdoc::p
    "A label of rustc is an identifier, whose name has the quote,
     as the name of a lifetime has."))
  (b* (((reterr) (rustc-label-option-none)))
    (lifetime-option-case
     x
     :none (retok (rustc-label-option-none))
     :some (b* (((erp lifetime) (lifetime-to-rustc x.val)))
             (retok (rustc-label-option-some
                     (make-rustc-label
                      :ident (rustc-lifetime->ident lifetime))))))))

(define statement-braced-macro-p ((x statementp))
  :returns (yes/no booleanp)
  :short "Check if a statement is a macro invocation
          whose argument is in braces."
  (and (statement-case x :item)
       (b* ((item (statement-item->item x)))
         (and (item-case item :macro-invocation-semi)
              (b* ((tree (macro-invocation->tree
                          (macro-invocation-semi->invocation item))))
                (and (token-tree-case tree :delimited)
                     (delim-case (token-tree-delimited->delim tree)
                                 :brace)))))))

(define rustc-item-kind-to-assoc ((kind rustc-item-kindp))
  :returns (mv erp (assoc-kind rustc-assoc-item-kindp))
  :short "The kind of rustc's associated item of the kind of an item of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item of a trait or of an implementation is a constant,
     a function, a type alias, or a macro invocation;
     rustc's parser reads it as an item and converts its kind."))
  (b* (((reterr) (irr-rustc-assoc-item-kind)))
    (rustc-item-kind-case
     kind
     :const (retok (rustc-assoc-item-kind-const kind.a0))
     :fn (retok (rustc-assoc-item-kind-fn kind.a0))
     :ty-alias (retok (rustc-assoc-item-kind-type kind.a0))
     :mac-call (retok (rustc-assoc-item-kind-mac-call kind.a0))
     :otherwise (reterr (list :ungrammatical
                              :associated-item
                              (rustc-item-kind-kind kind))))))

(define rustc-item-kind-to-foreign ((kind rustc-item-kindp))
  :returns (mv erp (foreign-kind rustc-foreign-item-kindp))
  :short "The kind of rustc's foreign item of the kind of an item of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item of an extern block is a static item,
     a function, a type alias, or a macro invocation."))
  (b* (((reterr) (irr-rustc-foreign-item-kind)))
    (rustc-item-kind-case
     kind
     :static (retok (rustc-foreign-item-kind-static kind.a0))
     :fn (retok (rustc-foreign-item-kind-fn kind.a0))
     :ty-alias (retok (rustc-foreign-item-kind-ty-alias kind.a0))
     :mac-call (retok (rustc-foreign-item-kind-mac-call kind.a0))
     :otherwise (reterr (list :ungrammatical
                              :foreign-item
                              (rustc-item-kind-kind kind))))))

(define rustc-item-list-to-assoc ((items rustc-item-listp))
  :returns (mv erp (assoc-items rustc-assoc-item-listp))
  :short "rustc's associated items of items of rustc."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((rustc-item item) (car items))
       ((erp kind) (rustc-item-kind-to-assoc item.kind))
       ((erp rest) (rustc-item-list-to-assoc (cdr items))))
    (retok (cons (make-rustc-assoc-item :attrs item.attrs
                                        :span item.span
                                        :vis item.vis
                                        :ident item.ident
                                        :kind kind
                                        :tokens item.tokens)
                 rest))))

(define rustc-item-list-to-foreign ((items rustc-item-listp))
  :returns (mv erp (foreign-items rustc-foreign-item-listp))
  :short "rustc's foreign items of items of rustc."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((rustc-item item) (car items))
       ((erp kind) (rustc-item-kind-to-foreign item.kind))
       ((erp rest) (rustc-item-list-to-foreign (cdr items))))
    (retok (cons (make-rustc-foreign-item :attrs item.attrs
                                          :span item.span
                                          :vis item.vis
                                          :ident item.ident
                                          :kind kind
                                          :tokens item.tokens)
                 rest))))

(define rustc-generics-of ((params rustc-generic-param-listp)
                           (span rustc-spanp)
                           (where-clause rustc-where-clausep))
  :returns (generics rustc-genericsp)
  :short "rustc's generics of generic parameters, their span,
          and a where clause (note N9)."
  (make-rustc-generics :params params
                       :where-clause where-clause
                       :span span))

(define generic-params-option-span ((x generic-params-optionp))
  :returns (span rustc-spanp)
  :short "The span of rustc's generics of optional generic parameters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without generic parameters, rustc's generics have an empty span
     after the name, which is not a node of ours."))
  (generic-params-option-case
   x
   :none (rustc-span-none)
   :some (node-info-to-rustc (generic-params->info x.val))))

(define rustc-where-clause-none ()
  :returns (clause rustc-where-clausep)
  :short "rustc's where clause of an item that has none."
  (make-rustc-where-clause :has-where-token nil
                           :predicates nil
                           :span (rustc-span-none)))

(define rustc-visibility-inherited ()
  :returns (vis rustc-visibilityp)
  :short "rustc's visibility of an item without one."
  (make-rustc-visibility :kind (rustc-visibility-kind-inherited)
                         :span (rustc-span-none)
                         :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-item-of ((attrs rustc-attribute-listp)
                       (span rustc-spanp)
                       (vis rustc-visibilityp)
                       (ident rustc-identp)
                       (kind rustc-item-kindp))
  :returns (item rustc-itemp)
  :short "rustc's item of its parts, without tokens."
  (make-rustc-item :attrs attrs
                   :span span
                   :vis vis
                   :ident ident
                   :kind kind
                   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define rustc-ty-alias-of ((params rustc-generic-param-listp)
                           (span rustc-spanp)
                           (before rustc-where-clausep)
                           (after rustc-where-clausep)
                           (bounds rustc-generic-bound-listp)
                           (ty rustc-ty-optionp))
  :returns (alias rustc-ty-aliasp)
  :short "rustc's type alias of its parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "A type alias has a where clause before @('=') and one after the type.
     rustc's parser puts the predicates of both in the generics,
     the first ones first, with @('where') if either has it,
     and records the number of the first ones
     and whether each has @('where'), with its span
     (@('parse_type_alias'))."))
  (b* (((rustc-where-clause before) before)
       ((rustc-where-clause after) after))
    (make-rustc-ty-alias
     :defaultness (rustc-defaultness-final)
     :generics (make-rustc-generics
                :params params
                :where-clause (make-rustc-where-clause
                               :has-where-token (or before.has-where-token
                                                    after.has-where-token)
                               :predicates (append before.predicates
                                                   after.predicates)
                               :span (rustc-span-none))
                :span span)
     :where-clauses (make-rustc-ty-alias-where-clauses
                     :before (make-rustc-ty-alias-where-clause
                              :has-where-token before.has-where-token
                              :span before.span)
                     :after (make-rustc-ty-alias-where-clause
                             :has-where-token after.has-where-token
                             :span after.span)
                     :split (len before.predicates))
     :bounds bounds
     :ty ty)))

(define rustc-stmt-add-semicolon ((stmt rustc-stmtp))
  :returns (new-stmt rustc-stmtp)
  :short "rustc's statement with a semicolon after it, for a macro statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what rustc's @('add_trailing_semicolon') does
     to a macro statement: its style becomes @(':semicolon').
     Other statements are unchanged."))
  (b* ((kind (rustc-stmt->kind stmt)))
    (rustc-stmt-kind-case
     kind
     :mac-call (change-rustc-stmt
                stmt
                :kind (rustc-stmt-kind-mac-call
                       (change-rustc-mac-call-stmt
                        kind.a0
                        :style (rustc-mac-stmt-style-semicolon))))
     :otherwise (rustc-stmt-fix stmt))))

(define rustc-binding-mode-of ((ref booleanp) (mut booleanp))
  :returns (mode rustc-binding-modep)
  :short "rustc's binding mode of whether @('ref') and @('mut') are written."
  :long
  (xdoc::topstring
   (xdoc::p
    "With @('ref'), @('mut') is the mutability of the reference;
     without it, @('mut') is the mutability of the binding."))
  (make-rustc-binding-mode :a0 (if ref
                                   (rustc-by-ref-yes (rustc-mutability-of mut))
                                 (rustc-by-ref-no))
                           :a1 (rustc-mutability-of (and mut (not ref)))))

(define rustc-literal-maybe-minus ((negative booleanp)
                                   (lit rustc-litp)
                                   (span rustc-spanp))
  :returns (expr rustc-exprp)
  :short "rustc's expression of a literal, with @('-') or not."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser makes a literal written with @('-')
     the negation of the literal (@('parse_literal_maybe_minus')),
     in a literal pattern and in a bound of a range pattern
     (note N3 of the table of rules).
     The span is that of the outer expression;
     the literal under @('-') is not a node of ours."))
  (b* ((lit-expr (rustc-expr-of-kind (rustc-expr-kind-lit lit)
                                     (if negative (rustc-span-none) span))))
    (if negative
        (rustc-expr-of-kind (rustc-expr-kind-unary (rustc-un-op-neg) lit-expr)
                            span)
      lit-expr)))

(define rustc-range-pat ((lower rustc-expr-optionp)
                         (upper rustc-expr-optionp)
                         (end rustc-range-endp)
                         (span rustc-spanp))
  :returns (pat rustc-patp)
  :short "rustc's range pattern of its bounds and of the kind of its end."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of the end is that of the token
     @('..'), @('..='), or @('...'),
     which is not a node of ours."))
  (rustc-pat-of-kind
   (rustc-pat-kind-range lower
                         upper
                         (make-rustc-spanned-range-end :node end
                                                       :span (rustc-span-none)))
   span))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines abstract-syntax-to-rustc
  :short "Mapping of the abstract syntax to rustc's shape."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fixtypes of types, paths, generic arguments, trait bounds,
     generic parameters, parameters, expressions, patterns, attributes,
     and macro invocations refer to each other,
     so their functions are defined together."))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Types.

  (define type-to-rustc ((x typep))
    :returns (mv erp (ty rustc-typ))
    :short "Map a type to a type of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A type path is rustc's path without a qualified self type,
       and a qualified path in a type is rustc's path with one
       (see @(tsee qualified-path-type-to-rustc)).
       A reference type written with @('&&') is two references of rustc:
       the outer one without lifetime and without @('mut'),
       the inner one with those of ours.
       The parameters of a function pointer type are
       its self parameter, if any, and its other parameters.
       The first bound of a trait object without @('dyn')
       may be left without a span
       (see @(tsee rustc-unparen-first-bound))."))
    (b* (((reterr) (irr-rustc-ty)))
      (type-case
       x
       :parenthesized-type
       (b* (((erp ty) (type-to-rustc x.type)))
         (retok (rustc-ty-of-kind (rustc-ty-kind-paren ty)
                                  (node-info-to-rustc x.info))))
       :impl-trait-type
       (b* (((erp bounds) (type-param-bounds-to-rustc x.bounds)))
         (retok (rustc-ty-of-kind (rustc-ty-kind-impl-trait bounds)
                                  (node-info-to-rustc x.info))))
       :trait-object-type
       (b* (((erp bounds) (type-param-bounds-to-rustc x.bounds))
            (ours (type-param-bounds->bounds x.bounds))
            (bounds (if (and (not x.dyn)
                             (consp ours)
                             (type-param-bound-paren-modified-p (car ours)))
                        (rustc-unparen-first-bound bounds)
                      bounds)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-trait-object
                  bounds
                  (if x.dyn
                      (rustc-trait-object-syntax-dyn)
                    (rustc-trait-object-syntax-none)))
                 (node-info-to-rustc x.info))))
       :type-path
       (b* (((erp path) (type-path-to-rustc x.path)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-path (rustc-q-self-option-none) path)
                 (rustc-path->span path))))
       :tuple-type
       (b* (((erp elements) (type-list-to-rustc x.elements)))
         (retok (rustc-ty-of-kind (rustc-ty-kind-tup elements)
                                  (node-info-to-rustc x.info))))
       :never-type
       (retok (rustc-ty-of-kind (rustc-ty-kind-never)
                                (node-info-to-rustc x.info)))
       :raw-pointer-type
       (b* (((erp ty) (type-to-rustc x.type)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-ptr
                  (make-rustc-mut-ty :ty ty :mutbl (rustc-mutability-of x.mut)))
                 (node-info-to-rustc x.info))))
       :reference-type
       (b* (((erp lifetime) (lifetime-option-to-rustc x.lifetime))
            ((erp ty) (type-to-rustc x.type))
            (span (node-info-to-rustc x.info))
            (kind (rustc-ty-kind-ref
                   lifetime
                   (make-rustc-mut-ty :ty ty
                                      :mutbl (rustc-mutability-of x.mut))))
            ((unless x.and-and) (retok (rustc-ty-of-kind kind span)))
            (inner (rustc-ty-of-kind kind (rustc-span-none))))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-ref
                  (rustc-lifetime-option-none)
                  (make-rustc-mut-ty :ty inner :mutbl (rustc-mutability-not)))
                 span)))
       :array-type
       (b* (((erp ty) (type-to-rustc x.type))
            ((erp length) (expression-to-rustc x.length)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-array ty (make-rustc-anon-const :value length))
                 (node-info-to-rustc x.info))))
       :slice-type
       (b* (((erp ty) (type-to-rustc x.type)))
         (retok (rustc-ty-of-kind (rustc-ty-kind-slice ty)
                                  (node-info-to-rustc x.info))))
       :inferred-type
       (retok (rustc-ty-of-kind (rustc-ty-kind-infer)
                                (node-info-to-rustc x.info)))
       :qualified-path-in-type
       (b* (((erp qself prefix)
             (qualified-path-type-to-rustc x.qualified-path-type))
            ((erp segments) (type-path-segment-list-to-rustc x.segments))
            (span (node-info-to-rustc x.info)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-path
                  (rustc-q-self-option-some qself)
                  (make-rustc-path
                   :span span
                   :segments (append prefix segments)
                   :tokens (rustc-lazy-attr-token-stream-option-none)))
                 span)))
       :bare-function-type
       (b* (((erp params) (generic-params-option-to-rustc x.for-lifetimes))
            ((erp safety ext) (function-type-qualifiers-to-rustc x.qualifiers))
            ((erp self) (self-param-option-to-rustc x.self-param))
            ((erp inputs) (function-param-list-to-rustc x.parameters))
            ((erp output) (type-option-to-rustc x.return-type)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-bare-fn
                  (make-rustc-bare-fn-ty
                   :safety safety
                   :ext ext
                   :generic-params params
                   :decl (make-rustc-fn-decl
                          :inputs (append self inputs)
                          :output (rustc-fn-ret-ty-of output))
                   :decl-span (rustc-span-none)))
                 (node-info-to-rustc x.info))))
       :macro-invocation
       (b* (((erp mac) (macro-invocation-to-rustc x.invocation)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-mac-call mac)
                 (node-info-to-rustc (macro-invocation->info x.invocation)))))
       :typeof-type
       (b* (((erp expr) (expression-to-rustc x.expression)))
         (retok (rustc-ty-of-kind
                 (rustc-ty-kind-typeof (make-rustc-anon-const :value expr))
                 (node-info-to-rustc x.info))))))
    :measure (type-count x))

  (define type-list-to-rustc ((x type-listp))
    :returns (mv erp (tys rustc-ty-listp))
    :short "Map types to types of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp ty) (type-to-rustc (car x)))
         ((erp tys) (type-list-to-rustc (cdr x))))
      (retok (cons ty tys)))
    :measure (type-list-count x))

  (define type-option-to-rustc ((x type-optionp))
    :returns (mv erp (ty rustc-ty-optionp))
    :short "Map an optional type to an optional type of rustc."
    (b* (((reterr) (rustc-ty-option-none)))
      (type-option-case
       x
       :none (retok (rustc-ty-option-none))
       :some (b* (((erp ty) (type-to-rustc x.val)))
               (retok (rustc-ty-option-some ty)))))
    :measure (type-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Paths.

  (define path-in-expression-to-rustc ((x path-in-expressionp))
    :returns (mv erp (path rustc-pathp))
    :short "Map a path in an expression to a path of rustc."
    (b* (((reterr) (irr-rustc-path))
         ((path-in-expression x) x)
         ((erp segments) (path-expr-segment-list-to-rustc x.segments)))
      (retok (make-rustc-path
              :span (node-info-to-rustc x.info)
              :segments (if x.leading-colons
                            (cons (rustc-path-root-segment) segments)
                          segments)
              :tokens (rustc-lazy-attr-token-stream-option-none))))
    :measure (path-in-expression-count x))

  (define path-expr-segment-to-rustc ((x path-expr-segmentp))
    :returns (mv erp (segment rustc-path-segmentp))
    :short "Map a segment of a path in an expression
            to a segment of rustc's path."
    (b* (((reterr) (irr-rustc-path-segment))
         ((path-expr-segment x) x)
         ((erp ident) (path-ident-segment-to-rustc x.ident))
         ((erp angle) (generic-args-option-to-rustc x.generic-args))
         ((erp paren) (type-path-fn-option-to-rustc x.type-path-fn))
         ((erp args) (rustc-segment-args angle paren)))
      (retok (make-rustc-path-segment :ident ident :args args)))
    :measure (path-expr-segment-count x))

  (define path-expr-segment-list-to-rustc ((x path-expr-segment-listp))
    :returns (mv erp (segments rustc-path-segment-listp))
    :short "Map segments of a path in an expression
            to segments of rustc's path."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp segment) (path-expr-segment-to-rustc (car x)))
         ((erp segments) (path-expr-segment-list-to-rustc (cdr x))))
      (retok (cons segment segments)))
    :measure (path-expr-segment-list-count x))

  (define path-expression-to-rustc ((x path-expressionp))
    :returns (mv erp
                 (qself rustc-q-self-optionp)
                 (path rustc-pathp))
    :short "Map a path expression to rustc's optional qualified self type
            and path."
    (b* (((reterr) (rustc-q-self-option-none) (irr-rustc-path)))
      (path-expression-case
       x
       :path-in-expression
       (b* (((erp path) (path-in-expression-to-rustc x.path)))
         (retok (rustc-q-self-option-none) path))
       :qualified-path-in-expression
       (b* (((erp qself prefix)
             (qualified-path-type-to-rustc x.qualified-path-type))
            ((erp segments) (path-expr-segment-list-to-rustc x.segments)))
         (retok (rustc-q-self-option-some qself)
                (make-rustc-path
                 :span (node-info-to-rustc x.info)
                 :segments (append prefix segments)
                 :tokens (rustc-lazy-attr-token-stream-option-none))))))
    :measure (path-expression-count x))

  (define qualified-path-type-to-rustc ((x qualified-path-typep))
    :returns (mv erp
                 (qself rustc-q-selfp)
                 (prefix rustc-path-segment-listp))
    :short "Map a qualified path type to rustc's qualified self type,
            and the segments of the trait."
    :long
    (xdoc::topstring
     (xdoc::p
      "In rustc, @('<T as a::Tr>::X') is the path @('a::Tr::X')
       with a qualified self type whose position, 2,
       is the number of the segments of the trait,
       with @('{{root}}') if the trait's path starts with @('::').
       Without @('as'), the trait has no segments."))
    (b* (((reterr) (irr-rustc-q-self) nil)
         ((qualified-path-type x) x)
         ((erp ty) (type-to-rustc x.type))
         ((erp trait) (type-path-option-to-rustc x.trait))
         (prefix (rustc-path->segments trait)))
      (retok (make-rustc-q-self :ty ty
                                :path-span (rustc-path->span trait)
                                :position (len prefix))
             prefix))
    :measure (qualified-path-type-count x))

  (define type-path-to-rustc ((x type-pathp))
    :returns (mv erp (path rustc-pathp))
    :short "Map a type path to a path of rustc."
    (b* (((reterr) (irr-rustc-path))
         ((type-path x) x)
         ((erp segments) (type-path-segment-list-to-rustc x.segments)))
      (retok (make-rustc-path
              :span (node-info-to-rustc x.info)
              :segments (if x.leading-colons
                            (cons (rustc-path-root-segment) segments)
                          segments)
              :tokens (rustc-lazy-attr-token-stream-option-none))))
    :measure (type-path-count x))

  (define type-path-option-to-rustc ((x type-path-optionp))
    :returns (mv erp (path rustc-pathp))
    :short "Map an optional type path to a path of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "No path is the path without segments,
       which is what rustc's parser makes
       for a qualified path type without @('as')."))
    (b* (((reterr) (irr-rustc-path)))
      (type-path-option-case
       x
       :none (retok (make-rustc-path
                     :span (rustc-span-none)
                     :segments nil
                     :tokens (rustc-lazy-attr-token-stream-option-none)))
       :some (type-path-to-rustc x.val)))
    :measure (type-path-option-count x))

  (define type-path-segment-to-rustc ((x type-path-segmentp))
    :returns (mv erp (segment rustc-path-segmentp))
    :short "Map a segment of a type path to a segment of rustc's path."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc does not record whether @('::') comes before the arguments."))
    (b* (((reterr) (irr-rustc-path-segment))
         ((type-path-segment x) x)
         ((erp ident) (path-ident-segment-to-rustc x.ident))
         ((erp angle) (generic-args-option-to-rustc x.generic-args))
         ((erp paren) (type-path-fn-option-to-rustc x.type-path-fn))
         ((erp args) (rustc-segment-args angle paren)))
      (retok (make-rustc-path-segment :ident ident :args args)))
    :measure (type-path-segment-count x))

  (define type-path-segment-list-to-rustc ((x type-path-segment-listp))
    :returns (mv erp (segments rustc-path-segment-listp))
    :short "Map segments of a type path to segments of rustc's path."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp segment) (type-path-segment-to-rustc (car x)))
         ((erp segments) (type-path-segment-list-to-rustc (cdr x))))
      (retok (cons segment segments)))
    :measure (type-path-segment-list-count x))

  (define type-path-fn-to-rustc ((x type-path-fnp))
    :returns (mv erp (args rustc-parenthesized-argsp))
    :short "Map the function arguments of a segment
            to rustc's parenthesized arguments."
    :long
    (xdoc::topstring
     (xdoc::p
      "The span of the inputs between the parentheses
       is not the span of a node of ours."))
    (b* (((reterr) (irr-rustc-parenthesized-args))
         ((type-path-fn x) x)
         ((erp inputs) (type-list-to-rustc x.inputs))
         ((erp output) (type-option-to-rustc x.output)))
      (retok (make-rustc-parenthesized-args
              :span (node-info-to-rustc x.info)
              :inputs inputs
              :inputs-span (rustc-span-none)
              :output (rustc-fn-ret-ty-of output))))
    :measure (type-path-fn-count x))

  (define type-path-fn-option-to-rustc ((x type-path-fn-optionp))
    :returns (mv erp (args rustc-generic-args-optionp))
    :short "Map optional function arguments of a segment
            to rustc's optional generic arguments."
    (b* (((reterr) (rustc-generic-args-option-none)))
      (type-path-fn-option-case
       x
       :none (retok (rustc-generic-args-option-none))
       :some (b* (((erp args) (type-path-fn-to-rustc x.val)))
               (retok (rustc-generic-args-option-some
                       (rustc-generic-args-parenthesized args))))))
    :measure (type-path-fn-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic arguments.

  (define generic-args-to-rustc ((x generic-argsp))
    :returns (mv erp (args rustc-angle-bracketed-argsp))
    :short "Map generic arguments to rustc's angle-bracketed arguments."
    (b* (((reterr) (irr-rustc-angle-bracketed-args))
         ((generic-args x) x)
         ((erp args) (generic-arg-list-to-rustc x.args)))
      (retok (make-rustc-angle-bracketed-args :span (node-info-to-rustc x.info)
                                              :args args)))
    :measure (generic-args-count x))

  (define generic-args-option-to-rustc ((x generic-args-optionp))
    :returns (mv erp (args rustc-generic-args-optionp))
    :short "Map optional generic arguments
            to rustc's optional generic arguments."
    (b* (((reterr) (rustc-generic-args-option-none)))
      (generic-args-option-case
       x
       :none (retok (rustc-generic-args-option-none))
       :some (b* (((erp args) (generic-args-to-rustc x.val)))
               (retok (rustc-generic-args-option-some
                       (rustc-generic-args-angle-bracketed args))))))
    :measure (generic-args-option-count x))

  (define generic-arg-to-rustc ((x generic-argp))
    :returns (mv erp (arg rustc-angle-bracketed-argp))
    :short "Map a generic argument to rustc's angle-bracketed argument."
    :long
    (xdoc::topstring
     (xdoc::p
      "A binding or a bound is a constraint of rustc,
       with the identifier and the arguments of our segment."))
    (b* (((reterr) (irr-rustc-angle-bracketed-arg)))
      (generic-arg-case
       x
       :lifetime
       (b* (((erp lifetime) (lifetime-to-rustc x.lifetime)))
         (retok (rustc-angle-bracketed-arg-arg
                 (rustc-generic-arg-lifetime lifetime))))
       :type
       (b* (((erp ty) (type-to-rustc x.type)))
         (retok (rustc-angle-bracketed-arg-arg (rustc-generic-arg-type ty))))
       :generic-args-const
       (b* (((erp expr) (expression-to-rustc x.expression)))
         (retok (rustc-angle-bracketed-arg-arg
                 (rustc-generic-arg-const
                  (make-rustc-anon-const :value expr)))))
       :generic-args-binding
       (b* (((erp segment) (type-path-segment-to-rustc x.segment))
            ((erp ty) (type-to-rustc x.type)))
         (retok (rustc-angle-bracketed-arg-constraint
                 (make-rustc-assoc-item-constraint
                  :ident (rustc-path-segment->ident segment)
                  :gen-args (rustc-path-segment->args segment)
                  :kind (make-rustc-assoc-item-constraint-kind-equality
                         :term (rustc-term-ty ty))
                  :span (node-info-to-rustc x.info)))))
       :generic-args-bounds
       (b* (((erp segment) (type-path-segment-to-rustc x.segment))
            ((erp bounds) (type-param-bounds-to-rustc x.bounds)))
         (retok (rustc-angle-bracketed-arg-constraint
                 (make-rustc-assoc-item-constraint
                  :ident (rustc-path-segment->ident segment)
                  :gen-args (rustc-path-segment->args segment)
                  :kind (make-rustc-assoc-item-constraint-kind-bound
                         :bounds bounds)
                  :span (node-info-to-rustc x.info)))))))
    :measure (generic-arg-count x))

  (define generic-arg-list-to-rustc ((x generic-arg-listp))
    :returns (mv erp (args rustc-angle-bracketed-arg-listp))
    :short "Map generic arguments to rustc's angle-bracketed arguments."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp arg) (generic-arg-to-rustc (car x)))
         ((erp args) (generic-arg-list-to-rustc (cdr x))))
      (retok (cons arg args)))
    :measure (generic-arg-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Trait bounds.

  (define type-param-bounds-to-rustc ((x type-param-boundsp))
    :returns (mv erp (bounds rustc-generic-bound-listp))
    :short "Map type parameter bounds to rustc's bounds."
    (type-param-bound-list-to-rustc (type-param-bounds->bounds x))
    :measure (type-param-bounds-count x))

  (define type-param-bounds-option-to-rustc ((x type-param-bounds-optionp))
    :returns (mv erp (bounds rustc-generic-bound-listp))
    :short "Map optional type parameter bounds to rustc's bounds."
    :long
    (xdoc::topstring
     (xdoc::p
      "Bounds that are absent, and bounds without elements,
       are both no bounds;
       the generic parameter says whether the colon is there
       (see @(tsee generic-param-to-rustc))."))
    (b* (((reterr) nil))
      (type-param-bounds-option-case
       x
       :none (retok nil)
       :some (type-param-bounds-to-rustc x.val)))
    :measure (type-param-bounds-option-count x))

  (define type-param-bound-to-rustc ((x type-param-boundp))
    :returns (mv erp (bound rustc-generic-boundp))
    :short "Map a type parameter bound to a bound of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A trait bound has the parameters after @('for') and the modifiers,
       of which only @('?') is not the syntax of an unstable feature.
       rustc does not record the parentheses of a bound."))
    (b* (((reterr) (irr-rustc-generic-bound)))
      (type-param-bound-case
       x
       :lifetime
       (b* (((erp lifetime) (lifetime-to-rustc x.lifetime)))
         (retok (rustc-generic-bound-outlives lifetime)))
       :trait-bound
       (b* (((erp params) (generic-params-option-to-rustc x.for-lifetimes))
            ((erp path) (type-path-to-rustc x.path)))
         (retok (rustc-generic-bound-trait
                 (make-rustc-poly-trait-ref
                  :bound-generic-params params
                  :modifiers (make-rustc-trait-bound-modifiers
                              :constness (rustc-bound-constness-never)
                              :asyncness (rustc-bound-asyncness-normal)
                              :polarity (if x.maybe
                                            (rustc-bound-polarity-maybe
                                             (rustc-span-none))
                                          (rustc-bound-polarity-positive)))
                  :trait-ref (make-rustc-trait-ref :path path)
                  :span (node-info-to-rustc x.info)))))
       :use-bound
       (b* (((erp args) (use-bound-generic-arg-list-to-rustc x.args)))
         (retok (rustc-generic-bound-use args (node-info-to-rustc x.info))))))
    :measure (type-param-bound-count x))

  (define type-param-bound-list-to-rustc ((x type-param-bound-listp))
    :returns (mv erp (bounds rustc-generic-bound-listp))
    :short "Map type parameter bounds to bounds of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp bound) (type-param-bound-to-rustc (car x)))
         ((erp bounds) (type-param-bound-list-to-rustc (cdr x))))
      (retok (cons bound bounds)))
    :measure (type-param-bound-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic parameters.

  (define generic-params-to-rustc ((x generic-paramsp))
    :returns (mv erp (params rustc-generic-param-listp))
    :short "Map generic parameters to rustc's generic parameters."
    (generic-param-list-to-rustc (generic-params->params x))
    :measure (generic-params-count x))

  (define generic-params-option-to-rustc ((x generic-params-optionp))
    :returns (mv erp (params rustc-generic-param-listp))
    :short "Map optional generic parameters to rustc's generic parameters."
    (b* (((reterr) nil))
      (generic-params-option-case
       x
       :none (retok nil)
       :some (generic-params-to-rustc x.val)))
    :measure (generic-params-option-count x))

  (define generic-param-to-rustc ((x generic-paramp))
    :returns (mv erp (param rustc-generic-paramp))
    :short "Map a generic parameter to a generic parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parameter records the span of the colon
       of a lifetime or type parameter that has one,
       which no node of ours has.
       A const parameter has no bounds and no colon of this kind
       in rustc's parameter;
       the span of its keyword @('const') is not a node of ours either."))
    (b* (((reterr) (irr-rustc-generic-param)))
      (generic-param-case
       x
       :lifetime-param
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lifetime) (lifetime-to-rustc x.lifetime))
            ((erp bounds) (lifetime-bounds-option-to-rustc x.bounds)))
         (retok (make-rustc-generic-param
                 :ident (rustc-lifetime->ident lifetime)
                 :attrs attrs
                 :bounds bounds
                 :kind (rustc-generic-param-kind-lifetime)
                 :colon-span (if x.bounds
                                 (rustc-span-option-some (rustc-span-none))
                               (rustc-span-option-none)))))
       :type-param
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp bounds) (type-param-bounds-option-to-rustc x.bounds))
            ((erp default) (type-option-to-rustc x.default)))
         (retok (make-rustc-generic-param
                 :ident ident
                 :attrs attrs
                 :bounds bounds
                 :kind (make-rustc-generic-param-kind-type :default default)
                 :colon-span (if x.bounds
                                 (rustc-span-option-some (rustc-span-none))
                               (rustc-span-option-none)))))
       :const-param
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp ty) (type-to-rustc x.type))
            ((erp default) (expression-option-to-rustc x.default)))
         (retok (make-rustc-generic-param
                 :ident ident
                 :attrs attrs
                 :bounds nil
                 :kind (make-rustc-generic-param-kind-const
                        :ty ty
                        :kw-span (rustc-span-none)
                        :default (rustc-anon-const-option-of default))
                 :colon-span (rustc-span-option-none))))))
    :measure (generic-param-count x))

  (define generic-param-list-to-rustc ((x generic-param-listp))
    :returns (mv erp (params rustc-generic-param-listp))
    :short "Map generic parameters to generic parameters of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp param) (generic-param-to-rustc (car x)))
         ((erp params) (generic-param-list-to-rustc (cdr x))))
      (retok (cons param params)))
    :measure (generic-param-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Parameters.

  (define function-param-to-rustc ((x function-paramp))
    :returns (mv erp (param rustc-paramp))
    :short "Map a function parameter to a parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "@('...') is the type @(':c-var-args') of rustc,
       whose span is not that of a node of ours.
       A parameter without a pattern has the pattern
       of @(tsee rustc-unnamed-param-pat)."))
    (b* (((reterr) (irr-rustc-param))
         (c-var-args (rustc-ty-of-kind (rustc-ty-kind-c-var-args)
                                       (rustc-span-none))))
      (function-param-case
       x
       :function-param-pattern
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp pat) (pattern-no-top-alt-to-rustc x.pattern))
            ((erp ty) (type-option-to-rustc x.type)))
         (retok (make-rustc-param
                 :attrs attrs
                 :ty (rustc-ty-option-case ty
                                           :none c-var-args
                                           :some ty.value)
                 :pat pat
                 :span (param-span-to-rustc x.attrs x.info))))
       :variadic
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs)))
         (retok (make-rustc-param :attrs attrs
                                  :ty c-var-args
                                  :pat (rustc-unnamed-param-pat)
                                  :span (param-span-to-rustc x.attrs x.info))))
       :type
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ty) (type-to-rustc x.type)))
         (retok (make-rustc-param
                 :attrs attrs
                 :ty ty
                 :pat (rustc-unnamed-param-pat)
                 :span (param-span-to-rustc x.attrs x.info))))))
    :measure (function-param-count x))

  (define function-param-list-to-rustc ((x function-param-listp))
    :returns (mv erp (params rustc-param-listp))
    :short "Map function parameters to parameters of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp param) (function-param-to-rustc (car x)))
         ((erp params) (function-param-list-to-rustc (cdr x))))
      (retok (cons param params)))
    :measure (function-param-list-count x))

  (define self-param-to-rustc ((x self-paramp))
    :returns (mv erp (param rustc-paramp))
    :short "Map a self parameter to a parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "In rustc, a self parameter is an ordinary parameter
       whose pattern is the identifier @('self')
       (see @(tsee rustc-self-param-pat))
       and whose type is @(':implicit-self'),
       a reference to it for @('&self'),
       or the type written after the colon
       (note N8 of the table of rules).
       With @('&'), @('mut') is the mutability of the reference;
       otherwise it is the mutability of the binding."))
    (b* (((reterr) (irr-rustc-param)))
      (self-param-case
       x
       :shorthand-self
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lifetime) (lifetime-option-to-rustc x.lifetime))
            (self-ty (rustc-ty-of-kind (rustc-ty-kind-implicit-self)
                                       (rustc-span-none)))
            (ty (if x.reference
                    (rustc-ty-of-kind
                     (rustc-ty-kind-ref
                      lifetime
                      (make-rustc-mut-ty :ty self-ty
                                         :mutbl (rustc-mutability-of x.mut)))
                     (rustc-span-none))
                  self-ty)))
         (retok (make-rustc-param
                 :attrs attrs
                 :ty ty
                 :pat (rustc-self-param-pat (and x.mut (not x.reference)))
                 :span (node-info-to-rustc x.info))))
       :typed-self
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ty) (type-to-rustc x.type)))
         (retok (make-rustc-param :attrs attrs
                                  :ty ty
                                  :pat (rustc-self-param-pat x.mut)
                                  :span (node-info-to-rustc x.info))))))
    :measure (self-param-count x))

  (define self-param-option-to-rustc ((x self-param-optionp))
    :returns (mv erp (params rustc-param-listp))
    :short "Map an optional self parameter to rustc's parameters:
            none, or the one of the self parameter."
    (b* (((reterr) nil))
      (self-param-option-case
       x
       :none (retok nil)
       :some (b* (((erp param) (self-param-to-rustc x.val)))
               (retok (list param)))))
    :measure (self-param-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Expressions.

  (define expression-to-rustc ((x expressionp))
    :returns (mv erp (expr rustc-exprp))
    :short "Map an expression to an expression of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "Where it is more than a renaming (checked in rustc's @('expr.rs')):
       a borrow written with @('&&') is two borrows (note N2),
       the outer one a reference without @('mut');
       the operators of binary expressions and of compound assignments
       are rustc's binary operators,
       whose span is that of the token, not a node of ours,
       as are the spans of @('='), @('await'), and the brackets of an index;
       a tuple index after @('.') is a field
       named by the text of its literal (see @(tsee tuple-index-to-rustc-ident));
       a closure without a type for a parameter has the inferred type;
       @('if let') and @('while let') have a condition
       that is the expression @(':let') (note N7),
       which has the attributes between @('if') or @('while') and @('let');
       and the kinds of blocks (note N10) are a block of rustc
       with its rules (@('unsafe')), its label, or a constant around it.")
     (xdoc::p
      "rustc's parser puts the inner attributes of a block or a match
       that is an expression on the expression, after its outer attributes:
       those of a block expression, @('unsafe'), @('const'), and @('async')
       blocks, labeled blocks, loops, and match expressions.
       It rejects inner attributes in the blocks of @('if') and @('else'),
       so a tree that has them is not grammatical.")
     (xdoc::p
      "rustc's parser keeps the tokens of an expression
       only when its outer attributes need them;
       they are node information (see @(see rustc-abstract-syntax-erasure)),
       and the mapping gives none."))
    (b* (((reterr) (irr-rustc-expr)))
      (expression-case
       x
       :literal-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lit) (literal-to-rustc x.literal)))
         (retok (rustc-expr-of (rustc-expr-kind-lit lit)
                               (node-info-to-rustc x.info)
                               attrs)))
       :path-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp qself path) (path-expression-to-rustc x.path)))
         (retok (rustc-expr-of (rustc-expr-kind-path qself path)
                               (node-info-to-rustc x.info)
                               attrs)))
       :borrow-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression))
            (kind (rustc-expr-kind-addr-of (if x.raw
                                               (rustc-borrow-kind-raw)
                                             (rustc-borrow-kind-ref))
                                           (rustc-mutability-of x.mut)
                                           operand))
            ((unless x.and-and)
             (retok (rustc-expr-of kind (node-info-to-rustc x.info) attrs))))
         (retok (rustc-expr-of
                 (rustc-expr-kind-addr-of (rustc-borrow-kind-ref)
                                          (rustc-mutability-not)
                                          (rustc-expr-of-kind kind
                                                              (rustc-span-none)))
                 (node-info-to-rustc x.info)
                 attrs)))
       :dereference-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-unary (rustc-un-op-deref) operand)
                               (node-info-to-rustc x.info)
                               attrs)))
       :error-propagation-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-try operand)
                               (node-info-to-rustc x.info)
                               attrs)))
       :negation-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-unary
                                (negation-operator-case x.operator
                                                        :neg (rustc-un-op-neg)
                                                        :not (rustc-un-op-not))
                                operand)
                               (node-info-to-rustc x.info)
                               attrs)))
       :arithmetic-or-logical-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp left) (expression-to-rustc x.left))
            ((erp right) (expression-to-rustc x.right)))
         (retok (rustc-expr-of (rustc-expr-kind-binary
                                (rustc-bin-op-of
                                 (arithmetic-or-logical-operator-to-rustc
                                  x.operator))
                                left
                                right)
                               (node-info-to-rustc x.info)
                               attrs)))
       :comparison-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp left) (expression-to-rustc x.left))
            ((erp right) (expression-to-rustc x.right)))
         (retok (rustc-expr-of (rustc-expr-kind-binary
                                (rustc-bin-op-of
                                 (comparison-operator-to-rustc x.operator))
                                left
                                right)
                               (node-info-to-rustc x.info)
                               attrs)))
       :lazy-boolean-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp left) (expression-to-rustc x.left))
            ((erp right) (expression-to-rustc x.right)))
         (retok (rustc-expr-of (rustc-expr-kind-binary
                                (rustc-bin-op-of
                                 (lazy-boolean-operator-to-rustc x.operator))
                                left
                                right)
                               (node-info-to-rustc x.info)
                               attrs)))
       :type-cast-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression))
            ((erp ty) (type-to-rustc x.type)))
         (retok (rustc-expr-of (rustc-expr-kind-cast operand ty)
                               (node-info-to-rustc x.info)
                               attrs)))
       :assignment-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp left) (expression-to-rustc x.left))
            ((erp right) (expression-to-rustc x.right)))
         (retok (rustc-expr-of (rustc-expr-kind-assign left
                                                       right
                                                       (rustc-span-none))
                               (node-info-to-rustc x.info)
                               attrs)))
       :compound-assignment-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp left) (expression-to-rustc x.left))
            ((erp right) (expression-to-rustc x.right)))
         (retok (rustc-expr-of (rustc-expr-kind-assign-op
                                (rustc-bin-op-of
                                 (arithmetic-or-logical-operator-to-rustc
                                  x.operator))
                                left
                                right)
                               (node-info-to-rustc x.info)
                               attrs)))
       :grouped-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-paren operand)
                               (node-info-to-rustc x.info)
                               attrs)))
       :array-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp kind) (array-elements-option-to-rustc x.elements)))
         (retok (rustc-expr-of kind (node-info-to-rustc x.info) attrs)))
       :await-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-await operand (rustc-span-none))
                               (node-info-to-rustc x.info)
                               attrs)))
       :index-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression))
            ((erp index) (expression-to-rustc x.index)))
         (retok (rustc-expr-of (rustc-expr-kind-index operand
                                                      index
                                                      (rustc-span-none))
                               (node-info-to-rustc x.info)
                               attrs)))
       :tuple-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp elements) (expression-list-to-rustc x.elements)))
         (retok (rustc-expr-of (rustc-expr-kind-tup elements)
                               (node-info-to-rustc x.info)
                               attrs)))
       :tuple-indexing-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression))
            ((erp ident) (tuple-index-to-rustc-ident x.index)))
         (retok (rustc-expr-of (rustc-expr-kind-field operand ident)
                               (node-info-to-rustc x.info)
                               attrs)))
       :struct-expr-struct
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp path) (path-in-expression-to-rustc x.path))
            ((erp fields) (struct-expr-field-list-to-rustc x.fields))
            ((erp base) (expression-option-to-rustc x.base))
            (rest (rustc-expr-option-case
                   base
                   :some (rustc-struct-rest-base base.value)
                   :none (if x.et-cetera
                             (rustc-struct-rest-rest (rustc-span-none))
                           (rustc-struct-rest-none)))))
         (retok (rustc-expr-of (rustc-expr-kind-struct
                                (make-rustc-struct-expr
                                 :qself (rustc-q-self-option-none)
                                 :path path
                                 :fields fields
                                 :rest rest))
                               (node-info-to-rustc x.info)
                               attrs)))
       :call-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp function) (expression-to-rustc x.function))
            ((erp arguments) (expression-list-to-rustc x.arguments)))
         (retok (rustc-expr-of (rustc-expr-kind-call function arguments)
                               (node-info-to-rustc x.info)
                               attrs)))
       :method-call-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp receiver) (expression-to-rustc x.receiver))
            ((erp segment) (path-expr-segment-to-rustc x.segment))
            ((erp arguments) (expression-list-to-rustc x.arguments)))
         (retok (rustc-expr-of (rustc-expr-kind-method-call
                                (make-rustc-method-call :seg segment
                                                        :receiver receiver
                                                        :args arguments
                                                        :span (rustc-span-none)))
                               (node-info-to-rustc x.info)
                               attrs)))
       :field-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression))
            ((erp ident) (path-ident-segment-to-rustc x.name)))
         (retok (rustc-expr-of (rustc-expr-kind-field operand ident)
                               (node-info-to-rustc x.info)
                               attrs)))
       :closure-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp params) (closure-param-list-to-rustc x.parameters))
            ((erp output) (type-option-to-rustc x.return-type))
            ((erp body) (expression-to-rustc x.body)))
         (retok (rustc-expr-of
                 (rustc-expr-kind-closure
                  (make-rustc-closure
                   :binder (rustc-closure-binder-not-present)
                   :capture-clause (if x.move
                                       (rustc-capture-by-value (rustc-span-none))
                                     (rustc-capture-by-ref))
                   :constness (rustc-const-no)
                   :coroutine-kind (if x.async
                                       (rustc-coroutine-kind-option-some
                                        (rustc-coroutine-kind-async
                                         (rustc-span-none)))
                                     (rustc-coroutine-kind-option-none))
                   :movability (rustc-movability-movable)
                   :fn-decl (make-rustc-fn-decl
                             :inputs params
                             :output (rustc-fn-ret-ty-of output))
                   :body body
                   :fn-decl-span (rustc-span-none)
                   :fn-arg-span (rustc-span-none)))
                 (node-info-to-rustc x.info)
                 attrs)))
       :async-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (rustc-expr-kind-gen
                                (if x.move
                                    (rustc-capture-by-value (rustc-span-none))
                                  (rustc-capture-by-ref))
                                block
                                (rustc-gen-block-kind-async)
                                (rustc-span-none))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :continue-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp label) (lifetime-option-to-rustc-label x.label)))
         (retok (rustc-expr-of (rustc-expr-kind-continue label)
                               (node-info-to-rustc x.info)
                               attrs)))
       :break-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp label) (lifetime-option-to-rustc-label x.label))
            ((erp operand) (expression-option-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-break label operand)
                               (node-info-to-rustc x.info)
                               attrs)))
       :range-expr
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lower) (expression-to-rustc x.lower))
            ((erp upper) (expression-to-rustc x.upper)))
         (retok (rustc-expr-of (rustc-expr-kind-range
                                (rustc-expr-option-some lower)
                                (rustc-expr-option-some upper)
                                (rustc-range-limits-half-open))
                               (node-info-to-rustc x.info)
                               attrs)))
       :range-from-expr
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lower) (expression-to-rustc x.lower)))
         (retok (rustc-expr-of (rustc-expr-kind-range
                                (rustc-expr-option-some lower)
                                (rustc-expr-option-none)
                                (rustc-range-limits-half-open))
                               (node-info-to-rustc x.info)
                               attrs)))
       :range-to-expr
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp upper) (expression-to-rustc x.upper)))
         (retok (rustc-expr-of (rustc-expr-kind-range
                                (rustc-expr-option-none)
                                (rustc-expr-option-some upper)
                                (rustc-range-limits-half-open))
                               (node-info-to-rustc x.info)
                               attrs)))
       :range-full-expr
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs)))
         (retok (rustc-expr-of (rustc-expr-kind-range
                                (rustc-expr-option-none)
                                (rustc-expr-option-none)
                                (rustc-range-limits-half-open))
                               (node-info-to-rustc x.info)
                               attrs)))
       :range-inclusive-expr
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lower) (expression-to-rustc x.lower))
            ((erp upper) (expression-to-rustc x.upper)))
         (retok (rustc-expr-of (rustc-expr-kind-range
                                (rustc-expr-option-some lower)
                                (rustc-expr-option-some upper)
                                (rustc-range-limits-closed))
                               (node-info-to-rustc x.info)
                               attrs)))
       :range-to-inclusive-expr
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp upper) (expression-to-rustc x.upper)))
         (retok (rustc-expr-of (rustc-expr-kind-range
                                (rustc-expr-option-none)
                                (rustc-expr-option-some upper)
                                (rustc-range-limits-closed))
                               (node-info-to-rustc x.info)
                               attrs)))
       :return-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-option-to-rustc x.expression)))
         (retok (rustc-expr-of (rustc-expr-kind-ret operand)
                               (node-info-to-rustc x.info)
                               attrs)))
       :underscore-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs)))
         (retok (rustc-expr-of (rustc-expr-kind-underscore)
                               (node-info-to-rustc x.info)
                               attrs)))
       :macro-invocation
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp mac) (macro-invocation-to-rustc x.invocation)))
         (retok (rustc-expr-of (rustc-expr-kind-mac-call mac)
                               (node-info-to-rustc x.info)
                               attrs)))
       :block-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (rustc-expr-kind-block block
                                                      (rustc-label-option-none))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :const-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (rustc-expr-kind-const-block
                                (make-rustc-anon-const
                                 :value (rustc-expr-of-kind
                                         (rustc-expr-kind-block
                                          block
                                          (rustc-label-option-none))
                                         (rustc-block->span block))))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :unsafe-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp block inner)
             (block-expression-to-rustc x.block
                                        (rustc-block-check-mode-unsafe
                                         (rustc-unsafe-source-user-provided)))))
         (retok (rustc-expr-of (rustc-expr-kind-block block
                                                      (rustc-label-option-none))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :infinite-loop-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp label) (lifetime-option-to-rustc-label x.label))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (rustc-expr-kind-loop block label (rustc-span-none))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :predicate-loop-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp label) (lifetime-option-to-rustc-label x.label))
            ((erp condition) (conditions-to-rustc x.conditions))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (rustc-expr-kind-while condition block label)
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :iterator-loop-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp label) (lifetime-option-to-rustc-label x.label))
            ((erp pat) (pattern-to-rustc x.pattern))
            ((erp iterator) (expression-to-rustc x.iterator))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (make-rustc-expr-kind-for-loop
                                :pat pat
                                :iter iterator
                                :body block
                                :label label
                                :kind (rustc-for-loop-kind-for))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :label-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lifetime) (lifetime-to-rustc x.label))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default))))
         (retok (rustc-expr-of (rustc-expr-kind-block
                                block
                                (rustc-label-option-some
                                 (make-rustc-label
                                  :ident (rustc-lifetime->ident lifetime))))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))
       :if-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp condition) (conditions-to-rustc x.conditions))
            ((erp block inner)
             (block-expression-to-rustc x.block (rustc-block-check-mode-default)))
            ((when inner)
             (reterr (list :ungrammatical :inner-attributes-in-if)))
            ((erp else) (expression-option-to-rustc x.else)))
         (retok (rustc-expr-of (rustc-expr-kind-if condition block else)
                               (node-info-to-rustc x.info)
                               attrs)))
       :match-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp scrutinee) (expression-to-rustc x.scrutinee))
            ((erp inner) (attribute-list-to-rustc x.inner-attrs))
            ((erp arms) (match-arm-list-to-rustc x.arms)))
         (retok (rustc-expr-of (rustc-expr-kind-match scrutinee
                                                      arms
                                                      (rustc-match-kind-prefix))
                               (node-info-to-rustc x.info)
                               (append attrs inner))))))
    :measure (expression-count x))

  (define expression-list-to-rustc ((x expression-listp))
    :returns (mv erp (exprs rustc-expr-listp))
    :short "Map expressions to expressions of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp expr) (expression-to-rustc (car x)))
         ((erp exprs) (expression-list-to-rustc (cdr x))))
      (retok (cons expr exprs)))
    :measure (expression-list-count x))

  (define expression-option-to-rustc ((x expression-optionp))
    :returns (mv erp (expr rustc-expr-optionp))
    :short "Map an optional expression to an optional expression of rustc."
    (b* (((reterr) (rustc-expr-option-none)))
      (expression-option-case
       x
       :none (retok (rustc-expr-option-none))
       :some (b* (((erp expr) (expression-to-rustc x.val)))
               (retok (rustc-expr-option-some expr)))))
    :measure (expression-option-count x))

  (define array-elements-option-to-rustc ((x array-elements-optionp))
    :returns (mv erp (kind rustc-expr-kindp))
    :short "Map the optional elements of an array expression
            to the kind of rustc's expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "Elements separated by commas, or none, are an array of rustc;
       a repeat operand and a length operand are rustc's @(':repeat'),
       whose length is an anonymous constant."))
    (b* (((reterr) (irr-rustc-expr-kind)))
      (array-elements-option-case
       x
       :none (retok (rustc-expr-kind-array nil))
       :some (array-elements-to-rustc x.val)))
    :measure (array-elements-option-count x))

  (define array-elements-to-rustc ((x array-elementsp))
    :returns (mv erp (kind rustc-expr-kindp))
    :short "Map the elements of an array expression
            to the kind of rustc's expression."
    (b* (((reterr) (irr-rustc-expr-kind)))
      (array-elements-case
       x
       :list (b* (((erp elements) (expression-list-to-rustc x.elements)))
               (retok (rustc-expr-kind-array elements)))
       :repeat (b* (((erp operand) (expression-to-rustc x.repeat-operand))
                    ((erp length) (expression-to-rustc x.length-operand)))
                 (retok (rustc-expr-kind-repeat
                         operand
                         (make-rustc-anon-const :value length))))))
    :measure (array-elements-count x))

  (define struct-expr-field-to-rustc ((x struct-expr-fieldp))
    :returns (mv erp (field rustc-expr-fieldp))
    :short "Map a field of a struct expression
            to a field of rustc's struct expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "In the shorthand, rustc's field has the path of the name
       as its expression, with the span of the name.
       The name of a field that is a tuple index is the text of its literal
       (see @(tsee tuple-index-to-rustc-ident))."))
    (b* (((reterr) (irr-rustc-expr-field)))
      (struct-expr-field-case
       x
       :shorthand
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name)))
         (retok (make-rustc-expr-field
                 :attrs attrs
                 :span (node-info-to-rustc x.info)
                 :ident ident
                 :expr (rustc-expr-of-kind
                        (rustc-expr-kind-path (rustc-q-self-option-none)
                                              (rustc-path-of-ident ident))
                        (rustc-ident->span ident))
                 :is-shorthand t)))
       :identifier
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp expr) (expression-to-rustc x.expression)))
         (retok (make-rustc-expr-field :attrs attrs
                                       :span (node-info-to-rustc x.info)
                                       :ident ident
                                       :expr expr
                                       :is-shorthand nil)))
       :tuple-index
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (tuple-index-to-rustc-ident x.index))
            ((erp expr) (expression-to-rustc x.expression)))
         (retok (make-rustc-expr-field :attrs attrs
                                       :span (node-info-to-rustc x.info)
                                       :ident ident
                                       :expr expr
                                       :is-shorthand nil)))))
    :measure (struct-expr-field-count x))

  (define struct-expr-field-list-to-rustc ((x struct-expr-field-listp))
    :returns (mv erp (fields rustc-expr-field-listp))
    :short "Map fields of a struct expression
            to fields of rustc's struct expression."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (struct-expr-field-to-rustc (car x)))
         ((erp fields) (struct-expr-field-list-to-rustc (cdr x))))
      (retok (cons field fields)))
    :measure (struct-expr-field-list-count x))

  (define closure-param-to-rustc ((x closure-paramp))
    :returns (mv erp (param rustc-paramp))
    :short "Map a parameter of a closure to a parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A parameter without a type has the inferred type in rustc,
       which is not a node of ours."))
    (b* (((reterr) (irr-rustc-param))
         ((closure-param x) x)
         ((erp attrs) (attribute-list-to-rustc x.attrs))
         ((erp pat) (pattern-no-top-alt-to-rustc x.pattern))
         ((erp ty) (type-option-to-rustc x.type)))
      (retok (make-rustc-param
              :attrs attrs
              :ty (rustc-ty-option-case
                   ty
                   :none (rustc-ty-of-kind (rustc-ty-kind-infer) (rustc-span-none))
                   :some ty.value)
              :pat pat
              :span (param-span-to-rustc x.attrs x.info))))
    :measure (closure-param-count x))

  (define closure-param-list-to-rustc ((x closure-param-listp))
    :returns (mv erp (params rustc-param-listp))
    :short "Map parameters of a closure to parameters of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp param) (closure-param-to-rustc (car x)))
         ((erp params) (closure-param-list-to-rustc (cdr x))))
      (retok (cons param params)))
    :measure (closure-param-list-count x))

  (define match-arm-to-rustc ((x match-armp))
    :returns (mv erp (arm rustc-armp))
    :short "Map a match arm to an arm of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's arm has an optional body,
       which only an arm with a never pattern, unstable syntax, lacks.
       rustc does not record the comma after the body."))
    (b* (((reterr) (irr-rustc-arm))
         ((match-arm x) x)
         ((erp attrs) (attribute-list-to-rustc x.attrs))
         ((erp pat) (pattern-to-rustc x.pattern))
         ((erp guard) (conditions-option-to-rustc x.guard))
         ((erp body) (expression-to-rustc x.body)))
      (retok (make-rustc-arm :attrs attrs
                             :pat pat
                             :guard guard
                             :body (rustc-expr-option-some body)
                             :span (node-info-to-rustc x.info))))
    :measure (match-arm-count x))

  (define match-arm-list-to-rustc ((x match-arm-listp))
    :returns (mv erp (arms rustc-arm-listp))
    :short "Map match arms to arms of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp arm) (match-arm-to-rustc (car x)))
         ((erp arms) (match-arm-list-to-rustc (cdr x))))
      (retok (cons arm arms)))
    :measure (match-arm-list-count x))

  (define conditions-to-rustc ((x conditionsp))
    :returns (mv erp (expr rustc-exprp))
    :short "Map conditions to an expression of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parser reads conditions as one expression,
       in which each @('let') is a let expression,
       and a let chain is its conditions as the operands of @('&&'),
       which associates to the left
       (see @(tsee let-chain-rest-to-rustc))."))
    (b* (((reterr) (irr-rustc-expr)))
      (conditions-case
       x
       :expression (expression-to-rustc x.expression)
       :let-chain (b* (((unless (consp x.conditions))
                        (reterr (list :ungrammatical :empty-let-chain)))
                       ((erp first)
                        (let-chain-condition-to-rustc (car x.conditions))))
                    (let-chain-rest-to-rustc first (cdr x.conditions)))))
    :measure (conditions-count x))

  (define let-chain-rest-to-rustc ((left rustc-exprp)
                                   (x let-chain-condition-listp))
    :returns (mv erp (expr rustc-exprp))
    :short "Map the conditions of a let chain after the first,
            given the expression of rustc of the ones before them."
    :long
    (xdoc::topstring
     (xdoc::p
      "Each condition is the right operand of an @('&&')
       whose left operand is the expression of the conditions before it.
       The span of the expression of @('&&')
       goes from its left operand to its right one;
       that of the operator is left @(':none')."))
    (b* (((reterr) (irr-rustc-expr))
         (left (rustc-expr-fix left))
         ((when (endp x)) (retok left))
         ((erp right) (let-chain-condition-to-rustc (car x))))
      (let-chain-rest-to-rustc
       (rustc-expr-of-kind (rustc-expr-kind-binary
                            (rustc-bin-op-of (rustc-bin-op-kind-and))
                            left
                            right)
                           (rustc-span-join (rustc-expr->span left)
                                            (rustc-expr->span right)))
       (cdr x)))
    :measure (let-chain-condition-list-count x))

  (define let-chain-condition-to-rustc ((x let-chain-conditionp))
    :returns (mv erp (expr rustc-exprp))
    :short "Map a condition of a let chain to an expression of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A @('let') is rustc's let expression,
       with the outer attributes before @('let'),
       and with the span of the @('let') twice,
       as rustc's @('parse_expr_let') makes it."))
    (b* (((reterr) (irr-rustc-expr)))
      (let-chain-condition-case
       x
       :expression (expression-to-rustc x.expression)
       :let (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
                 ((erp pat) (pattern-to-rustc x.pattern))
                 ((erp scrutinee) (expression-to-rustc x.scrutinee))
                 (span (node-info-to-rustc x.info)))
              (retok (rustc-expr-of (rustc-expr-kind-let pat scrutinee span)
                                    span
                                    attrs)))))
    :measure (let-chain-condition-count x))

  (define conditions-option-to-rustc ((x conditions-optionp))
    :returns (mv erp (expr rustc-expr-optionp))
    :short "Map optional conditions to an optional expression of rustc."
    (b* (((reterr) (rustc-expr-option-none)))
      (conditions-option-case
       x
       :none (retok (rustc-expr-option-none))
       :some (b* (((erp expr) (conditions-to-rustc x.val)))
               (retok (rustc-expr-option-some expr)))))
    :measure (conditions-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Blocks and statements.

  (define block-expression-to-rustc ((x block-expressionp)
                                     (rules rustc-block-check-modep))
    :returns (mv erp
                 (block rustc-blockp)
                 (inner-attrs rustc-attribute-listp))
    :short "Map a block expression to a block of rustc,
            with given rules, and its inner attributes."
    :long
    (xdoc::topstring
     (xdoc::p
      "A block of rustc has statements, and no final operand:
       ours is its last statement, of the kind @(':expr')
       (note N1 of the table of rules).
       rustc's block has no inner attributes:
       the caller puts them where rustc's parser does
       (see @(tsee expression-to-rustc))."))
    (b* (((reterr) (irr-rustc-block) nil)
         ((block-expression x) x)
         ((erp inner) (attribute-list-to-rustc x.inner-attrs))
         ((erp stmts) (statement-list-to-rustc x.statements))
         ((erp final) (expression-option-to-rustc x.final-operand))
         (stmts (rustc-expr-option-case
                 final
                 :none stmts
                 :some (append stmts
                               (list (make-rustc-stmt
                                      :kind (rustc-stmt-kind-expr final.value)
                                      :span (rustc-expr->span final.value)))))))
      (retok (make-rustc-block
              :stmts stmts
              :rules rules
              :span (node-info-to-rustc x.info)
              :tokens (rustc-lazy-attr-token-stream-option-none))
             inner))
    :measure (block-expression-count x))

  (define block-expression-option-to-rustc ((x block-expression-optionp))
    :returns (mv erp (block rustc-block-optionp))
    :short "Map an optional block expression to an optional block of rustc,
            for the block of a let statement after @('else')."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parser rejects inner attributes in that block."))
    (b* (((reterr) (rustc-block-option-none)))
      (block-expression-option-case
       x
       :none (retok (rustc-block-option-none))
       :some (b* (((erp block inner)
                   (block-expression-to-rustc x.val
                                              (rustc-block-check-mode-default)))
                  ((when inner)
                   (reterr (list :ungrammatical :inner-attributes-in-else))))
               (retok (rustc-block-option-some block)))))
    :measure (block-expression-option-count x))

  (define statement-to-rustc ((x statementp))
    :returns (mv erp (stmt rustc-stmtp))
    :short "Map a statement to a statement of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "An expression statement is rustc's @(':semi') with its semicolon
       and @(':expr') without (note N1).
       A let statement is rustc's local,
       which records whether a colon is written, that is, a type.
       A macro invocation that is a statement, which is an item of ours,
       is rustc's macro statement,
       whose style says whether its argument is in braces
       or a semicolon follows it
       (and see @(tsee statement-list-to-rustc) for @('m! {};'))."))
    (b* (((reterr) (irr-rustc-stmt)))
      (statement-case
       x
       :empty
       (retok (make-rustc-stmt :kind (rustc-stmt-kind-empty)
                               :span (node-info-to-rustc x.info)))
       :item
       (b* ((item x.item)
            ((unless (item-case item :macro-invocation-semi))
             (b* (((erp item1) (item-to-rustc item)))
               (retok (make-rustc-stmt
                       :kind (rustc-stmt-kind-item item1)
                       :span (rustc-item->span item1)))))
            ((erp attrs)
             (attribute-list-to-rustc (macro-invocation-semi->attrs item)))
            ((erp mac) (macro-invocation-to-rustc
                        (macro-invocation-semi->invocation item)))
            (style (if (rustc-delimiter-case
                        (rustc-delim-args->delim (rustc-mac-call->args mac))
                        :brace)
                       (rustc-mac-stmt-style-braces)
                     (rustc-mac-stmt-style-semicolon))))
         (retok (make-rustc-stmt
                 :kind (rustc-stmt-kind-mac-call
                        (make-rustc-mac-call-stmt
                         :mac mac
                         :style style
                         :attrs attrs
                         :tokens (rustc-lazy-attr-token-stream-option-none)))
                 :span (node-info-to-rustc
                        (macro-invocation-semi->info item)))))
       :let-statement
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp pat) (pattern-no-top-alt-to-rustc x.pattern))
            ((erp ty) (type-option-to-rustc x.type))
            ((erp init) (expression-option-to-rustc x.expression))
            ((erp else) (block-expression-option-to-rustc x.else))
            ((when (and (rustc-expr-option-case init :none)
                        (rustc-block-option-case else :some)))
             (reterr (list :ungrammatical :let-else-without-expression)))
            (kind (rustc-expr-option-case
                   init
                   :none (rustc-local-kind-decl)
                   :some (rustc-block-option-case
                          else
                          :none (rustc-local-kind-init init.value)
                          :some (rustc-local-kind-init-else init.value
                                                            else.value)))))
         (retok (make-rustc-stmt
                 :kind (rustc-stmt-kind-let
                        (make-rustc-local
                         :pat pat
                         :ty ty
                         :kind kind
                         :span (node-info-to-rustc x.info)
                         :colon-sp (rustc-ty-option-case
                                    ty
                                    :none (rustc-span-option-none)
                                    :some (rustc-span-option-some
                                           (rustc-span-none)))
                         :attrs attrs
                         :tokens (rustc-lazy-attr-token-stream-option-none)))
                 :span (node-info-to-rustc x.info))))
       :expression-statement
       (b* (((erp expr) (expression-to-rustc x.expression)))
         (retok (make-rustc-stmt :kind (if x.semicolon
                                           (rustc-stmt-kind-semi expr)
                                         (rustc-stmt-kind-expr expr))
                                 :span (node-info-to-rustc x.info))))))
    :measure (statement-count x))

  (define statement-list-to-rustc ((x statement-listp))
    :returns (mv erp (stmts rustc-stmt-listp))
    :short "Map statements to statements of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A macro invocation in braces that is a statement,
       followed by an empty statement, as in @('m! {};'),
       is one statement of rustc,
       whose style says that a semicolon follows it
       (point S15 of the table of rules):
       rustc's parser takes the semicolon into the macro statement
       (@('add_trailing_semicolon')).
       Since our empty statement is rustc's empty statement,
       the mapping looks at the statement of rustc after the macro."))
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp stmt) (statement-to-rustc (car x)))
         ((erp stmts) (statement-list-to-rustc (cdr x)))
         ((when (and (statement-braced-macro-p (car x))
                     (consp stmts)
                     (rustc-stmt-kind-case (rustc-stmt->kind (car stmts))
                                           :empty)))
          (retok (cons (rustc-stmt-add-semicolon stmt) (cdr stmts)))))
      (retok (cons stmt stmts)))
    :measure (statement-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Where clauses.

  (define where-clause-to-rustc ((x where-clausep))
    :returns (mv erp (clause rustc-where-clausep))
    :short "Map a where clause to a where clause of rustc."
    (b* (((reterr) (irr-rustc-where-clause))
         ((where-clause x) x)
         ((erp predicates) (where-clause-item-list-to-rustc x.items)))
      (retok (make-rustc-where-clause :has-where-token t
                                      :predicates predicates
                                      :span (node-info-to-rustc x.info))))
    :measure (where-clause-count x))

  (define where-clause-option-to-rustc ((x where-clause-optionp))
    :returns (mv erp (clause rustc-where-clausep))
    :short "Map an optional where clause to a where clause of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "No where clause is rustc's where clause without @('where')
       and without predicates,
       whose empty span is not a node of ours."))
    (b* (((reterr) (irr-rustc-where-clause)))
      (where-clause-option-case
       x
       :none (retok (make-rustc-where-clause :has-where-token nil
                                             :predicates nil
                                             :span (rustc-span-none)))
       :some (where-clause-to-rustc x.val)))
    :measure (where-clause-option-count x))

  (define where-clause-item-to-rustc ((x where-clause-itemp))
    :returns (mv erp (predicate rustc-where-predicatep))
    :short "Map an item of a where clause to a predicate of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parser drops the parameters after @('for')
       of an equality of types (@('parse_ty_where_predicate_kind')),
       a predicate that a later check rejects."))
    (b* (((reterr) (irr-rustc-where-predicate)))
      (where-clause-item-case
       x
       :lifetime-where-clause-item
       (b* (((erp lifetime) (lifetime-to-rustc x.lifetime))
            ((erp bounds) (lifetime-list-to-rustc-bounds
                           (lifetime-bounds->lifetimes x.bounds))))
         (retok (make-rustc-where-predicate
                 :attrs nil
                 :kind (rustc-where-predicate-kind-region-predicate
                        (make-rustc-where-region-predicate :lifetime lifetime
                                                           :bounds bounds))
                 :span (node-info-to-rustc x.info))))
       :type-bound-where-clause-item
       (b* (((erp params) (generic-params-option-to-rustc x.for-lifetimes))
            ((erp ty) (type-to-rustc x.type))
            ((erp bounds) (type-param-bounds-to-rustc x.bounds)))
         (retok (make-rustc-where-predicate
                 :attrs nil
                 :kind (rustc-where-predicate-kind-bound-predicate
                        (make-rustc-where-bound-predicate
                         :bound-generic-params params
                         :bounded-ty ty
                         :bounds bounds))
                 :span (node-info-to-rustc x.info))))
       :type-equality-where-clause-item
       (b* (((erp left) (type-to-rustc x.left))
            ((erp right) (type-to-rustc x.right)))
         (retok (make-rustc-where-predicate
                 :attrs nil
                 :kind (rustc-where-predicate-kind-eq-predicate
                        (make-rustc-where-eq-predicate :lhs-ty left
                                                       :rhs-ty right))
                 :span (node-info-to-rustc x.info))))))
    :measure (where-clause-item-count x))

  (define where-clause-item-list-to-rustc ((x where-clause-item-listp))
    :returns (mv erp (predicates rustc-where-predicate-listp))
    :short "Map items of a where clause to predicates of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp predicate) (where-clause-item-to-rustc (car x)))
         ((erp predicates) (where-clause-item-list-to-rustc (cdr x))))
      (retok (cons predicate predicates)))
    :measure (where-clause-item-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Items.

  (define item-to-rustc ((x itemp))
    :returns (mv erp (item rustc-itemp))
    :short "Map an item to an item of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's item has the outer attributes, the visibility, the name,
       and the kind of the item (note N6);
       an item without a name has the empty identifier
       (see @(tsee rustc-empty-ident)).
       The inner attributes of a module, a trait, an implementation,
       an extern block, and the body of a function
       come after the outer attributes of the item,
       where rustc's parser puts them.
       The generic parameters and the where clause of an item
       are rustc's generics (note N9);
       a type alias has the predicates of its two where clauses
       in its generics, and the number of the first ones.
       A struct with @(';') in place of braces is a unit struct of rustc.
       An implementation of a trait whose type is written @('..')
       has rustc's type @(':dummy').
       The keywords @('unsafe'), @('extern'), and @('!') have spans
       that are not nodes of ours."))
    (b* (((reterr) (irr-rustc-item)))
      (item-case
       x
       :module
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp inner) (attribute-list-to-rustc x.inner-attrs))
            ((erp items) (item-list-to-rustc x.items)))
         (retok (rustc-item-of
                 (append attrs inner)
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-mod
                  (if x.unsafe
                      (rustc-safety-unsafe (rustc-span-none))
                    (rustc-safety-default))
                  (if x.semicolon
                      (rustc-mod-kind-unloaded)
                    (rustc-mod-kind-loaded
                     items
                     (rustc-inline-yes)
                     (make-rustc-mod-spans :inner-span (rustc-span-none)
                                           :inject-use-span
                                           (rustc-span-none))))))))
       :extern-crate
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp crate) (path-ident-segment-to-rustc x.crate-ref))
            ((erp rename)
             (identifier-or-underscore-option-to-rustc x.as-clause)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 (rustc-ident-option-case rename
                                          :some rename.value
                                          :none crate)
                 (rustc-item-kind-extern-crate
                  (rustc-ident-option-case
                   rename
                   :some (rustc-symbol-option-some (rustc-ident->name crate))
                   :none (rustc-symbol-option-none))))))
       :use-declaration
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp tree) (use-tree-to-rustc x.tree)))
         (retok (rustc-item-of attrs
                               (node-info-to-rustc x.info)
                               vis
                               (rustc-empty-ident)
                               (rustc-item-kind-use tree))))
       :function
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp header) (function-qualifiers-to-rustc x.qualifiers))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp self) (self-param-option-to-rustc x.self-param))
            ((erp inputs) (function-param-list-to-rustc x.parameters))
            ((erp output) (type-option-to-rustc x.return-type))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp body inner) (function-body-to-rustc x.body)))
         (retok (rustc-item-of
                 (append attrs inner)
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-fn
                  (make-rustc-fn
                   :defaultness (rustc-defaultness-final)
                   :generics (rustc-generics-of
                              params
                              (generic-params-option-span x.generic-params)
                              where)
                   :sig (make-rustc-fn-sig
                         :header header
                         :decl (make-rustc-fn-decl
                                :inputs (append self inputs)
                                :output (rustc-fn-ret-ty-of output))
                         :span (rustc-span-none))
                   :body body)))))
       :type-alias
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp bounds) (type-param-bounds-option-to-rustc x.bounds))
            ((erp before) (where-clause-option-to-rustc x.where-clause))
            ((erp ty) (type-option-to-rustc x.type))
            ((erp after)
             (where-clause-option-to-rustc x.where-clause-after-type)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-ty-alias
                  (rustc-ty-alias-of params
                                     (generic-params-option-span
                                      x.generic-params)
                                     before
                                     after
                                     bounds
                                     ty)))))
       :struct-struct
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp fields) (struct-field-list-to-rustc x.fields)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-struct
                  (if x.semicolon
                      (rustc-variant-data-unit)
                    (rustc-variant-data-struct fields))
                  (rustc-generics-of params
                                     (generic-params-option-span
                                      x.generic-params)
                                     where)))))
       :tuple-struct
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp fields) (tuple-field-list-to-rustc x.fields))
            ((erp where) (where-clause-option-to-rustc x.where-clause)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-struct
                  (rustc-variant-data-tuple fields)
                  (rustc-generics-of params
                                     (generic-params-option-span
                                      x.generic-params)
                                     where)))))
       :enumeration
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp variants) (enum-item-list-to-rustc x.items)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-enum
                  (make-rustc-enum-def :variants variants)
                  (rustc-generics-of params
                                     (generic-params-option-span
                                      x.generic-params)
                                     where)))))
       :union
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp fields) (struct-field-list-to-rustc x.fields)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-union
                  (rustc-variant-data-struct fields)
                  (rustc-generics-of params
                                     (generic-params-option-span
                                      x.generic-params)
                                     where)))))
       :constant-item
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-or-underscore-to-rustc x.name))
            ((erp ty) (type-to-rustc x.type))
            ((erp expr) (expression-option-to-rustc x.expression)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-const
                  (make-rustc-const-item
                   :defaultness (rustc-defaultness-final)
                   :generics (rustc-generics-of nil
                                                (rustc-span-none)
                                                (rustc-where-clause-none))
                   :ty ty
                   :expr expr)))))
       :static-item
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp ty) (type-to-rustc x.type))
            ((erp expr) (expression-option-to-rustc x.expression)))
         (retok (rustc-item-of
                 attrs
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-static
                  (make-rustc-static-item
                   :ty ty
                   :safety (item-safety-option-to-rustc x.safety)
                   :mutability (rustc-mutability-of x.mut)
                   :expr expr)))))
       :trait
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp bounds) (type-param-bounds-option-to-rustc x.bounds))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp inner) (attribute-list-to-rustc x.inner-attrs))
            ((erp items) (item-list-to-rustc x.items))
            ((erp items) (rustc-item-list-to-assoc items)))
         (retok (rustc-item-of
                 (append attrs inner)
                 (node-info-to-rustc x.info)
                 vis
                 ident
                 (rustc-item-kind-trait
                  (make-rustc-trait
                   :safety (if x.unsafe
                               (rustc-safety-unsafe (rustc-span-none))
                             (rustc-safety-default))
                   :is-auto (rustc-is-auto-no)
                   :generics (rustc-generics-of params
                                                (generic-params-option-span
                                                 x.generic-params)
                                                where)
                   :bounds bounds
                   :items items)))))
       :inherent-impl
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp ty) (type-to-rustc x.type))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp inner) (attribute-list-to-rustc x.inner-attrs))
            ((erp items) (item-list-to-rustc x.items))
            ((erp items) (rustc-item-list-to-assoc items)))
         (retok (rustc-item-of
                 (append attrs inner)
                 (node-info-to-rustc x.info)
                 vis
                 (rustc-empty-ident)
                 (rustc-item-kind-impl
                  (make-rustc-impl
                   :defaultness (rustc-defaultness-final)
                   :safety (if x.unsafe
                               (rustc-safety-unsafe (rustc-span-none))
                             (rustc-safety-default))
                   :generics (rustc-generics-of params
                                                (generic-params-option-span
                                                 x.generic-params)
                                                where)
                   :constness (rustc-const-no)
                   :polarity (if x.negative
                                 (rustc-impl-polarity-negative
                                  (rustc-span-none))
                               (rustc-impl-polarity-positive))
                   :of-trait (rustc-trait-ref-option-none)
                   :self-ty ty
                   :items items)))))
       :trait-impl
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp params) (generic-params-option-to-rustc x.generic-params))
            ((erp trait) (type-path-to-rustc x.trait))
            ((erp ty) (type-option-to-rustc x.type))
            ((erp where) (where-clause-option-to-rustc x.where-clause))
            ((erp inner) (attribute-list-to-rustc x.inner-attrs))
            ((erp items) (item-list-to-rustc x.items))
            ((erp items) (rustc-item-list-to-assoc items)))
         (retok (rustc-item-of
                 (append attrs inner)
                 (node-info-to-rustc x.info)
                 vis
                 (rustc-empty-ident)
                 (rustc-item-kind-impl
                  (make-rustc-impl
                   :defaultness (rustc-defaultness-final)
                   :safety (if x.unsafe
                               (rustc-safety-unsafe (rustc-span-none))
                             (rustc-safety-default))
                   :generics (rustc-generics-of params
                                                (generic-params-option-span
                                                 x.generic-params)
                                                where)
                   :constness (rustc-const-no)
                   :polarity (if x.negative
                                 (rustc-impl-polarity-negative
                                  (rustc-span-none))
                               (rustc-impl-polarity-positive))
                   :of-trait (rustc-trait-ref-option-some
                              (make-rustc-trait-ref :path trait))
                   :self-ty (rustc-ty-option-case
                             ty
                             :some ty.value
                             :none (rustc-ty-of-kind (rustc-ty-kind-dummy)
                                                     (rustc-span-none)))
                   :items items)))))
       :extern-block
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp vis) (visibility-option-to-rustc x.vis))
            ((erp abi) (abi-option-to-rustc x.abi))
            ((erp inner) (attribute-list-to-rustc x.inner-attrs))
            ((erp items) (item-list-to-rustc x.items))
            ((erp items) (rustc-item-list-to-foreign items)))
         (retok (rustc-item-of
                 (append attrs inner)
                 (node-info-to-rustc x.info)
                 vis
                 (rustc-empty-ident)
                 (rustc-item-kind-foreign-mod
                  (make-rustc-foreign-mod
                   :extern-span (rustc-span-none)
                   :safety (if x.unsafe
                               (rustc-safety-unsafe (rustc-span-none))
                             (rustc-safety-default))
                   :abi abi
                   :items items)))))
       :macro-invocation-semi
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp mac) (macro-invocation-to-rustc x.invocation)))
         (retok (rustc-item-of attrs
                               (node-info-to-rustc x.info)
                               (rustc-visibility-inherited)
                               (rustc-empty-ident)
                               (rustc-item-kind-mac-call mac))))
       :macro-rules-definition
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp body) (delim-token-tree-to-rustc x.tree)))
         (retok (rustc-item-of attrs
                               (node-info-to-rustc x.info)
                               (rustc-visibility-inherited)
                               ident
                               (rustc-item-kind-macro-def
                                (make-rustc-macro-def :body body
                                                      :macro-rules t)))))))
    :measure (item-count x))

  (define item-list-to-rustc ((x item-listp))
    :returns (mv erp (items rustc-item-listp))
    :short "Map items to items of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp item) (item-to-rustc (car x)))
         ((erp items) (item-list-to-rustc (cdr x))))
      (retok (cons item items)))
    :measure (item-list-count x))

  (define function-body-to-rustc ((x block-expression-optionp))
    :returns (mv erp
                 (body rustc-block-optionp)
                 (inner-attrs rustc-attribute-listp))
    :short "Map the optional body of a function
            to rustc's optional block and its inner attributes."
    (b* (((reterr) (rustc-block-option-none) nil))
      (block-expression-option-case
       x
       :none (retok (rustc-block-option-none) nil)
       :some (b* (((erp block inner)
                   (block-expression-to-rustc x.val
                                              (rustc-block-check-mode-default))))
               (retok (rustc-block-option-some block) inner))))
    :measure (block-expression-option-count x))

  (define struct-field-to-rustc ((x struct-fieldp))
    :returns (mv erp (field rustc-field-defp))
    :short "Map a field of a struct to a field of rustc."
    (b* (((reterr) (irr-rustc-field-def))
         ((struct-field x) x)
         ((erp attrs) (attribute-list-to-rustc x.attrs))
         ((erp vis) (visibility-option-to-rustc x.vis))
         ((erp ident) (identifier-to-rustc x.name))
         ((erp ty) (type-to-rustc x.type)))
      (retok (make-rustc-field-def :attrs attrs
                                   :span (node-info-to-rustc x.info)
                                   :vis vis
                                   :safety (rustc-safety-default)
                                   :ident (rustc-ident-option-some ident)
                                   :ty ty)))
    :measure (struct-field-count x))

  (define struct-field-list-to-rustc ((x struct-field-listp))
    :returns (mv erp (fields rustc-field-def-listp))
    :short "Map fields of a struct to fields of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (struct-field-to-rustc (car x)))
         ((erp fields) (struct-field-list-to-rustc (cdr x))))
      (retok (cons field fields)))
    :measure (struct-field-list-count x))

  (define tuple-field-to-rustc ((x tuple-fieldp))
    :returns (mv erp (field rustc-field-defp))
    :short "Map a field of a tuple struct to a field of rustc without a name."
    (b* (((reterr) (irr-rustc-field-def))
         ((tuple-field x) x)
         ((erp attrs) (attribute-list-to-rustc x.attrs))
         ((erp vis) (visibility-option-to-rustc x.vis))
         ((erp ty) (type-to-rustc x.type)))
      (retok (make-rustc-field-def :attrs attrs
                                   :span (node-info-to-rustc x.info)
                                   :vis vis
                                   :safety (rustc-safety-default)
                                   :ident (rustc-ident-option-none)
                                   :ty ty)))
    :measure (tuple-field-count x))

  (define tuple-field-list-to-rustc ((x tuple-field-listp))
    :returns (mv erp (fields rustc-field-def-listp))
    :short "Map fields of a tuple struct to fields of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (tuple-field-to-rustc (car x)))
         ((erp fields) (tuple-field-list-to-rustc (cdr x))))
      (retok (cons field fields)))
    :measure (tuple-field-list-count x))

  (define enum-item-to-rustc ((x enum-itemp))
    :returns (mv erp (variant rustc-variantp))
    :short "Map an item of an enumeration to a variant of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "The discriminant is an anonymous constant of rustc."))
    (b* (((reterr) (irr-rustc-variant))
         ((enum-item x) x)
         ((erp attrs) (attribute-list-to-rustc x.attrs))
         ((erp vis) (visibility-option-to-rustc x.vis))
         ((erp ident) (identifier-to-rustc x.name))
         ((erp data) (enum-item-fields-option-to-rustc x.fields))
         ((erp discriminant) (expression-option-to-rustc x.discriminant)))
      (retok (make-rustc-variant :attrs attrs
                                 :span (node-info-to-rustc x.info)
                                 :vis vis
                                 :ident ident
                                 :data data
                                 :disr-expr (rustc-anon-const-option-of
                                             discriminant))))
    :measure (enum-item-count x))

  (define enum-item-list-to-rustc ((x enum-item-listp))
    :returns (mv erp (variants rustc-variant-listp))
    :short "Map items of an enumeration to variants of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp variant) (enum-item-to-rustc (car x)))
         ((erp variants) (enum-item-list-to-rustc (cdr x))))
      (retok (cons variant variants)))
    :measure (enum-item-list-count x))

  (define enum-item-fields-option-to-rustc ((x enum-item-fields-optionp))
    :returns (mv erp (data rustc-variant-datap))
    :short "Map the optional fields of an item of an enumeration
            to rustc's data of a variant."
    :long
    (xdoc::topstring
     (xdoc::p
      "No fields is rustc's unit variant."))
    (b* (((reterr) (irr-rustc-variant-data)))
      (enum-item-fields-option-case
       x
       :none (retok (rustc-variant-data-unit))
       :some (enum-item-fields-to-rustc x.val)))
    :measure (enum-item-fields-option-count x))

  (define enum-item-fields-to-rustc ((x enum-item-fieldsp))
    :returns (mv erp (data rustc-variant-datap))
    :short "Map the fields of an item of an enumeration
            to rustc's data of a variant."
    (b* (((reterr) (irr-rustc-variant-data)))
      (enum-item-fields-case
       x
       :enum-item-tuple
       (b* (((erp fields) (tuple-field-list-to-rustc x.fields)))
         (retok (rustc-variant-data-tuple fields)))
       :enum-item-struct
       (b* (((erp fields) (struct-field-list-to-rustc x.fields)))
         (retok (rustc-variant-data-struct fields)))))
    :measure (enum-item-fields-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Patterns.

  (define pattern-to-rustc ((x patternp))
    :returns (mv erp (pat rustc-patp))
    :short "Map a pattern to a pattern of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's pattern is an or-pattern of the alternatives
       when there are two or more,
       and also when there is one with @('|') before it
       (@('parse_pat_no_top_guard_inner'));
       otherwise it is the one alternative
       (note N5 of the table of rules)."))
    (b* (((reterr) (irr-rustc-pat))
         ((pattern x) x)
         ((erp pats) (pattern-no-top-alt-list-to-rustc x.alternatives))
         ((unless (consp pats))
          (reterr (list :ungrammatical :pattern-without-alternatives)))
         ((when (and (not (consp (cdr pats))) (not x.leading-bar)))
          (retok (rustc-pat-fix (car pats)))))
      (retok (rustc-pat-of-kind (rustc-pat-kind-or pats)
                                (node-info-to-rustc x.info))))
    :measure (pattern-count x))

  (define pattern-list-to-rustc ((x pattern-listp))
    :returns (mv erp (pats rustc-pat-listp))
    :short "Map patterns to patterns of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp pat) (pattern-to-rustc (car x)))
         ((erp pats) (pattern-list-to-rustc (cdr x))))
      (retok (cons pat pats)))
    :measure (pattern-list-count x))

  (define pattern-no-top-alt-to-rustc ((x pattern-no-top-altp))
    :returns (mv erp (pat rustc-patp))
    :short "Map a pattern without alternatives to a pattern of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A literal pattern, and a literal bound of a range pattern,
       is an expression of rustc: the literal, or its negation
       (see @(tsee rustc-literal-maybe-minus)).
       A reference pattern written with @('&&') is two references of rustc:
       the outer one without @('mut'), the inner one with that of ours.
       A path pattern has the optional qualified self type of rustc's path.
       rustc's range pattern has optional bounds and the kind of its end:
       excluded for @('..'), included for @('..=') and @('...'),
       which it tells apart."))
    (b* (((reterr) (irr-rustc-pat)))
      (pattern-no-top-alt-case
       x
       :literal-pattern
       (b* (((erp lit) (literal-to-rustc x.literal)))
         (retok (rustc-pat-of-kind
                 (rustc-pat-kind-expr
                  (rustc-literal-maybe-minus x.negative lit (rustc-span-none)))
                 (node-info-to-rustc x.info))))
       :identifier-pattern
       (b* (((erp ident) (identifier-to-rustc x.name))
            ((erp sub) (pattern-no-top-alt-option-to-rustc x.subpattern)))
         (retok (rustc-pat-of-kind
                 (rustc-pat-kind-ident (rustc-binding-mode-of x.ref x.mut)
                                       ident
                                       sub)
                 (node-info-to-rustc x.info))))
       :wildcard-pattern
       (retok (rustc-pat-of-kind (rustc-pat-kind-wild)
                                 (node-info-to-rustc x.info)))
       :rest-pattern
       (retok (rustc-pat-of-kind (rustc-pat-kind-rest)
                                 (node-info-to-rustc x.info)))
       :reference-pattern
       (b* (((erp pat) (pattern-no-top-alt-to-rustc x.pattern))
            (span (node-info-to-rustc x.info))
            (kind (rustc-pat-kind-ref pat (rustc-mutability-of x.mut)))
            ((unless x.and-and) (retok (rustc-pat-of-kind kind span))))
         (retok (rustc-pat-of-kind
                 (rustc-pat-kind-ref (rustc-pat-of-kind kind (rustc-span-none))
                                     (rustc-mutability-not))
                 span)))
       :struct-pattern
       (b* (((erp path) (path-in-expression-to-rustc x.path))
            ((erp fields) (struct-pattern-field-list-to-rustc x.fields)))
         (retok (rustc-pat-of-kind
                 (rustc-pat-kind-struct (rustc-q-self-option-none)
                                        path
                                        fields
                                        (if x.et-cetera
                                            (rustc-pat-fields-rest-rest)
                                          (rustc-pat-fields-rest-none)))
                 (node-info-to-rustc x.info))))
       :tuple-struct-pattern
       (b* (((erp path) (path-in-expression-to-rustc x.path))
            ((erp pats) (pattern-list-to-rustc x.items)))
         (retok (rustc-pat-of-kind
                 (rustc-pat-kind-tuple-struct (rustc-q-self-option-none)
                                              path
                                              pats)
                 (node-info-to-rustc x.info))))
       :tuple-pattern
       (b* (((erp pats) (pattern-list-to-rustc x.items)))
         (retok (rustc-pat-of-kind (rustc-pat-kind-tuple pats)
                                   (node-info-to-rustc x.info))))
       :grouped-pattern
       (b* (((erp pat) (pattern-to-rustc x.pattern)))
         (retok (rustc-pat-of-kind (rustc-pat-kind-paren pat)
                                   (node-info-to-rustc x.info))))
       :slice-pattern
       (b* (((erp pats) (pattern-list-to-rustc x.items)))
         (retok (rustc-pat-of-kind (rustc-pat-kind-slice pats)
                                   (node-info-to-rustc x.info))))
       :path-pattern
       (b* (((erp qself path) (path-expression-to-rustc x.path)))
         (retok (rustc-pat-of-kind (rustc-pat-kind-path qself path)
                                   (rustc-path->span path))))
       :macro-invocation
       (b* (((erp mac) (macro-invocation-to-rustc x.invocation)))
         (retok (rustc-pat-of-kind
                 (rustc-pat-kind-mac-call mac)
                 (node-info-to-rustc (macro-invocation->info x.invocation)))))
       :range-exclusive-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc x.lower))
            ((erp upper) (range-pattern-bound-to-rustc x.upper)))
         (retok (rustc-range-pat (rustc-expr-option-some lower)
                                 (rustc-expr-option-some upper)
                                 (rustc-range-end-excluded)
                                 (node-info-to-rustc x.info))))
       :range-inclusive-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc x.lower))
            ((erp upper) (range-pattern-bound-to-rustc x.upper)))
         (retok (rustc-range-pat (rustc-expr-option-some lower)
                                 (rustc-expr-option-some upper)
                                 (rustc-range-end-included
                                  (rustc-range-syntax-dot-dot-eq))
                                 (node-info-to-rustc x.info))))
       :range-from-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc x.lower)))
         (retok (rustc-range-pat (rustc-expr-option-some lower)
                                 (rustc-expr-option-none)
                                 (rustc-range-end-excluded)
                                 (node-info-to-rustc x.info))))
       :range-to-exclusive-pattern
       (b* (((erp upper) (range-pattern-bound-to-rustc x.upper)))
         (retok (rustc-range-pat (rustc-expr-option-none)
                                 (rustc-expr-option-some upper)
                                 (rustc-range-end-excluded)
                                 (node-info-to-rustc x.info))))
       :range-to-inclusive-pattern
       (b* (((erp upper) (range-pattern-bound-to-rustc x.upper)))
         (retok (rustc-range-pat (rustc-expr-option-none)
                                 (rustc-expr-option-some upper)
                                 (rustc-range-end-included
                                  (rustc-range-syntax-dot-dot-eq))
                                 (node-info-to-rustc x.info))))
       :obsolete-range-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc x.lower))
            ((erp upper) (range-pattern-bound-to-rustc x.upper)))
         (retok (rustc-range-pat (rustc-expr-option-some lower)
                                 (rustc-expr-option-some upper)
                                 (rustc-range-end-included
                                  (rustc-range-syntax-dot-dot-dot))
                                 (node-info-to-rustc x.info))))))
    :measure (pattern-no-top-alt-count x))

  (define pattern-no-top-alt-list-to-rustc ((x pattern-no-top-alt-listp))
    :returns (mv erp (pats rustc-pat-listp))
    :short "Map patterns without alternatives to patterns of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp pat) (pattern-no-top-alt-to-rustc (car x)))
         ((erp pats) (pattern-no-top-alt-list-to-rustc (cdr x))))
      (retok (cons pat pats)))
    :measure (pattern-no-top-alt-list-count x))

  (define pattern-no-top-alt-option-to-rustc
    ((x pattern-no-top-alt-optionp))
    :returns (mv erp (pat rustc-pat-optionp))
    :short "Map an optional pattern without alternatives
            to an optional pattern of rustc."
    (b* (((reterr) (rustc-pat-option-none)))
      (pattern-no-top-alt-option-case
       x
       :none (retok (rustc-pat-option-none))
       :some (b* (((erp pat) (pattern-no-top-alt-to-rustc x.val)))
               (retok (rustc-pat-option-some pat)))))
    :measure (pattern-no-top-alt-option-count x))

  (define range-pattern-bound-to-rustc ((x range-pattern-boundp))
    :returns (mv erp (expr rustc-exprp))
    :short "Map a bound of a range pattern to an expression of rustc."
    (b* (((reterr) (irr-rustc-expr)))
      (range-pattern-bound-case
       x
       :literal
       (b* (((erp lit) (literal-to-rustc x.literal)))
         (retok (rustc-literal-maybe-minus x.negative
                                           lit
                                           (node-info-to-rustc x.info))))
       :path-expression
       (b* (((erp qself path) (path-expression-to-rustc x.path)))
         (retok (rustc-expr-of-kind (rustc-expr-kind-path qself path)
                                    (rustc-path->span path))))))
    :measure (range-pattern-bound-count x))

  (define struct-pattern-field-to-rustc ((x struct-pattern-fieldp))
    :returns (mv erp (field rustc-pat-fieldp))
    :short "Map a field of a struct pattern to a field of rustc's pattern."
    :long
    (xdoc::topstring
     (xdoc::p
      "The name of a field that is a tuple index
       is the text of its literal (see @(tsee tuple-index-to-rustc-ident)).
       In the shorthand, rustc's field has an identifier pattern
       with the name of the field;
       that pattern is not a node of ours."))
    (b* (((reterr) (irr-rustc-pat-field)))
      (struct-pattern-field-case
       x
       :tuple-index
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (tuple-index-to-rustc-ident x.index))
            ((erp pat) (pattern-to-rustc x.pattern)))
         (retok (make-rustc-pat-field :ident ident
                                      :pat pat
                                      :is-shorthand nil
                                      :attrs attrs
                                      :span (node-info-to-rustc x.info))))
       :identifier
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name))
            ((erp pat) (pattern-to-rustc x.pattern)))
         (retok (make-rustc-pat-field :ident ident
                                      :pat pat
                                      :is-shorthand nil
                                      :attrs attrs
                                      :span (node-info-to-rustc x.info))))
       :shorthand
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (identifier-to-rustc x.name)))
         (retok (make-rustc-pat-field
                 :ident ident
                 :pat (rustc-pat-of-kind
                       (rustc-pat-kind-ident (rustc-binding-mode-of x.ref x.mut)
                                             ident
                                             (rustc-pat-option-none))
                       (rustc-span-none))
                 :is-shorthand t
                 :attrs attrs
                 :span (node-info-to-rustc x.info))))
       :tuple-index-shorthand
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ident) (tuple-index-to-rustc-ident x.index)))
         (retok (make-rustc-pat-field
                 :ident ident
                 :pat (rustc-pat-of-kind
                       (rustc-pat-kind-ident (rustc-binding-mode-of x.ref x.mut)
                                             ident
                                             (rustc-pat-option-none))
                       (rustc-span-none))
                 :is-shorthand t
                 :attrs attrs
                 :span (node-info-to-rustc x.info))))))
    :measure (struct-pattern-field-count x))

  (define struct-pattern-field-list-to-rustc ((x struct-pattern-field-listp))
    :returns (mv erp (fields rustc-pat-field-listp))
    :short "Map fields of a struct pattern to fields of rustc's pattern."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (struct-pattern-field-to-rustc (car x)))
         ((erp fields) (struct-pattern-field-list-to-rustc (cdr x))))
      (retok (cons field fields)))
    :measure (struct-pattern-field-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Attributes.

  (define attribute-to-rustc ((x attributep))
    :returns (mv erp (attr rustc-attributep))
    :short "Map an attribute to an attribute of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "An attribute of rustc has its kind, its style, its span, and an id,
       which the mapping makes 0.
       A doc comment is an attribute of the kind @(':doc-comment'),
       with the kind of comment and its content;
       the others are of the kind @(':normal').
       rustc's parser keeps the tokens of the text of such an attribute,
       which our tree does not hold (they are node information:
       see @(see rustc-abstract-syntax-erasure)),
       so the mapping gives none."))
    (b* (((reterr) (irr-rustc-attribute)))
      (attribute-case
       x
       :inner-attribute
       (b* (((erp item) (attr-to-rustc x.attr)))
         (retok (make-rustc-attribute
                 :kind (rustc-attr-kind-normal
                        (make-rustc-normal-attr
                         :item item
                         :tokens (rustc-lazy-attr-token-stream-option-none)))
                 :id 0
                 :style (rustc-attr-style-inner)
                 :span (node-info-to-rustc x.info))))
       :outer-attribute
       (b* (((erp item) (attr-to-rustc x.attr)))
         (retok (make-rustc-attribute
                 :kind (rustc-attr-kind-normal
                        (make-rustc-normal-attr
                         :item item
                         :tokens (rustc-lazy-attr-token-stream-option-none)))
                 :id 0
                 :style (rustc-attr-style-outer)
                 :span (node-info-to-rustc x.info))))
       :doc-comment
       (b* (((erp content) (string-to-rustc-symbol x.content)))
         (retok (make-rustc-attribute
                 :kind (rustc-attr-kind-doc-comment
                        (if x.block
                            (rustc-comment-kind-block)
                          (rustc-comment-kind-line))
                        content)
                 :id 0
                 :style (doc-style-case x.style
                                        :outer (rustc-attr-style-outer)
                                        :inner (rustc-attr-style-inner))
                 :span (node-info-to-rustc x.info))))))
    :measure (attribute-count x))

  (define attribute-list-to-rustc ((x attribute-listp))
    :returns (mv erp (attrs rustc-attribute-listp))
    :short "Map attributes to attributes of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp attr) (attribute-to-rustc (car x)))
         ((erp attrs) (attribute-list-to-rustc (cdr x))))
      (retok (cons attr attrs)))
    :measure (attribute-list-count x))

  (define attr-to-rustc ((x attrp))
    :returns (mv erp (item rustc-attr-itemp))
    :short "Map the contents of an attribute to rustc's attribute item."
    :long
    (xdoc::topstring
     (xdoc::p
      "@('unsafe( ... )') is rustc's safety @(':unsafe'),
       with the span of the keyword, which is not a node of ours.
       rustc's parser keeps no tokens for the item."))
    (b* (((reterr) (irr-rustc-attr-item))
         ((attr x) x)
         ((erp path) (simple-path-to-rustc x.path))
         ((erp args) (attr-input-option-to-rustc x.input)))
      (retok (make-rustc-attr-item
              :unsafety (if x.unsafe
                            (rustc-safety-unsafe (rustc-span-none))
                          (rustc-safety-default))
              :path path
              :args args
              :tokens (rustc-lazy-attr-token-stream-option-none))))
    :measure (attr-count x))

  (define attr-input-to-rustc ((x attr-inputp))
    :returns (mv erp (args rustc-attr-argsp))
    :short "Map the input of an attribute to rustc's arguments of an attribute."
    :long
    (xdoc::topstring
     (xdoc::p
      "A delimited token tree is rustc's delimited arguments,
       as for a macro invocation (see @(tsee delim-token-tree-to-rustc)).
       @('=') and an expression are rustc's @(':eq'),
       with the span of @('='), which is not a node of ours."))
    (b* (((reterr) (irr-rustc-attr-args)))
      (attr-input-case
       x
       :delim-token-tree
       (b* (((erp args) (delim-token-tree-to-rustc x.tree)))
         (retok (rustc-attr-args-delimited args)))
       :expression
       (b* (((erp expr) (expression-to-rustc x.expression)))
         (retok (make-rustc-attr-args-eq :eq-span (rustc-span-none)
                                         :expr expr)))))
    :measure (attr-input-count x))

  (define attr-input-option-to-rustc ((x attr-input-optionp))
    :returns (mv erp (args rustc-attr-argsp))
    :short "Map the optional input of an attribute
            to rustc's arguments of an attribute."
    :long
    (xdoc::topstring
     (xdoc::p
      "No input is rustc's @(':empty')."))
    (b* (((reterr) (irr-rustc-attr-args)))
      (attr-input-option-case
       x
       :none (retok (rustc-attr-args-empty))
       :some (attr-input-to-rustc x.val)))
    :measure (attr-input-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Macro invocations.

  (define macro-invocation-to-rustc ((x macro-invocationp))
    :returns (mv erp (mac rustc-mac-callp))
    :short "Map a macro invocation to a macro call of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "The argument is rustc's token stream of the token trees
       that the invocation holds (see @(tsee delim-token-tree-to-rustc))."))
    (b* (((reterr) (irr-rustc-mac-call))
         ((macro-invocation x) x)
         ((erp path) (type-path-to-rustc x.path))
         ((erp args) (delim-token-tree-to-rustc x.tree)))
      (retok (make-rustc-mac-call :path path :args args)))
    :measure (macro-invocation-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual abstract-syntax-to-rustc))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-to-rustc ((x cratep))
  :returns (mv erp (crate rustc-cratep))
  :short "Map a crate to a crate of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's crate has the inner attributes of the file and its items.
     Its spans, of the text and of the place where expansion
     puts the prelude, are not those of nodes of ours."))
  (b* (((reterr) (irr-rustc-crate))
       ((crate x) x)
       ((erp attrs) (attribute-list-to-rustc x.attrs))
       ((erp items) (item-list-to-rustc x.items)))
    (retok (make-rustc-crate
            :attrs attrs
            :items items
            :spans (make-rustc-mod-spans :inner-span (rustc-span-none)
                                         :inject-use-span (rustc-span-none))))))
