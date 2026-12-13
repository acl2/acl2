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
(include-book "input-format")
(include-book "rustc-abstract-syntax-operations")

(include-book "std/util/error-value-tuples" :dir :system)

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc-abstract-syntax-mapping
  :parents (syntax-for-tools)
  :short "Mapping of our abstract syntax trees to rustc's shape."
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
     which follow rustc, can work on rustc's shape.")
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
     a reference type written with @('&&') is two references;
     a lifetime's name has its quote;
     a parameter of a function pointer type that has no name
     has the empty identifier as its pattern;
     and the parameters of @('self') are ordinary parameters
     whose type is @(':implicit-self') or a reference to it.")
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
     @(':not-yet') for a construct whose mapping is not written yet,
     with the family and the kind of the construct;
     @(':ungrammatical') for a value of our fixtypes
     that the grammar does not admit and that rustc's shape cannot hold,
     such as a segment with both generic arguments
     and the arguments of a function trait;
     and @(':not-utf-8') for a string of ours that does not hold UTF-8.
     The mapping is written family by family:
     so far types, paths, generic arguments, trait bounds,
     the generic parameters after @('for'),
     the parameters of function pointer types,
     and the expressions and patterns that these hold most often.")
   (xdoc::p
    "The span of each node of ours goes into the span of the node of rustc
     that stands for it, with its offsets as they are:
     they count code points, where rustc's count bytes,
     so they are comparable with rustc's after a conversion
     that knows the text.
     A span of rustc's tree that no node of ours stands for,
     such as the span of the @('?') of @('?Sized'),
     of the keyword @('unsafe') of a function pointer type,
     or of the inner reference of @('&&T'),
     is @(':none').
     The attributes that the mapping makes have the id 0."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Leaves: spans, names, literals, qualifiers.

(define node-info-to-rustc ((info node-infop))
  :returns (span rustc-spanp)
  :short "Map the node information of a node to the span of rustc's node."
  :long
  (xdoc::topstring
   (xdoc::p
    "The offsets are those of our span, which count code points."))
  (b* (((span span) (node-info->span info)))
    (make-rustc-span-offsets :lo span.start :hi span.end)))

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
     whose @('r#') it does not keep."))
  (b* (((reterr) (irr-rustc-lifetime))
       ((lifetime x) x)
       ((erp name) (string-to-rustc-symbol x.name)))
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

(define abi-to-rustc ((x abip))
  :returns (mv erp (lit rustc-str-litp))
  :short "Map an ABI to a string literal of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's string literal has the text as written,
     and the text without escapes.
     For a literal with escapes,
     which no ABI that rustc knows has,
     the mapping is not written yet."))
  (b* (((reterr) (irr-rustc-str-lit))
       ((abi x) x)
       ((str-lit l) x.literal)
       ((unless (str-kind-case l.kind :plain))
        (reterr (list :ungrammatical :abi-not-a-string)))
       ((unless (equal l.suffix ""))
        (reterr (list :ungrammatical :abi-with-a-suffix)))
       ((when (and (not l.raw) (member-equal #\\ (coerce l.text 'list))))
        (reterr (list :not-yet :abi-with-escapes)))
       ((erp text) (string-to-rustc-symbol l.text)))
    (retok (make-rustc-str-lit :symbol text
                               :suffix (rustc-symbol-option-none)
                               :symbol-unescaped text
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

(define attribute-list-to-rustc ((x attribute-listp))
  :returns (mv erp (attrs rustc-attribute-listp))
  :short "Map attributes to attributes of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The mapping of attributes is not written yet:
     there must be none."))
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil)))
    (reterr (list :not-yet :attribute))))

(define pattern-no-top-alt-to-rustc ((x pattern-no-top-altp))
  :returns (mv erp (pat rustc-patp))
  :short "Map a pattern without alternatives to a pattern of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "So far, only the patterns of the parameters
     of function pointer types:
     identifiers, without a pattern after @('@'), and @('_').
     In rustc's binding mode, @('ref mut') is a reference
     whose mutability is @('mut'),
     and @('mut') alone is the mutability of the binding."))
  (b* (((reterr) (irr-rustc-pat)))
    (pattern-no-top-alt-case
     x
     :identifier-pattern
     (b* (((when x.subpattern)
           (reterr (list :not-yet :pattern :identifier-pattern-with-subpattern)))
          ((erp ident) (identifier-to-rustc x.name))
          (mode (make-rustc-binding-mode
                 :a0 (if x.ref
                         (rustc-by-ref-yes (rustc-mutability-of x.mut))
                       (rustc-by-ref-no))
                 :a1 (rustc-mutability-of (and x.mut (not x.ref))))))
       (retok (make-rustc-pat
               :kind (rustc-pat-kind-ident mode ident (rustc-pat-option-none))
               :span (node-info-to-rustc x.info)
               :tokens (rustc-lazy-attr-token-stream-option-none))))
     :wildcard-pattern
     (retok (make-rustc-pat
             :kind (rustc-pat-kind-wild)
             :span (node-info-to-rustc x.info)
             :tokens (rustc-lazy-attr-token-stream-option-none)))
     :otherwise (reterr (list :not-yet :pattern (pattern-no-top-alt-kind x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines abstract-syntax-to-rustc
  :short "Mapping of the abstract syntax to rustc's shape."
  :long
  (xdoc::topstring
   (xdoc::p
    "The fixtypes of types, paths, generic arguments, trait bounds,
     generic parameters, parameters, and expressions refer to each other,
     so their functions are defined together.
     The functions for expressions map only what types hold most often
     so far: literals, paths, and negations."))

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
       its self parameter, if any, and its other parameters."))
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
       (b* (((erp bounds) (type-param-bounds-to-rustc x.bounds)))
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
       :macro-invocation (reterr (list :not-yet :macro-invocation))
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
                 :span (node-info-to-rustc x.info))))
       :variadic
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs)))
         (retok (make-rustc-param :attrs attrs
                                  :ty c-var-args
                                  :pat (rustc-unnamed-param-pat)
                                  :span (node-info-to-rustc x.info))))
       :type
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp ty) (type-to-rustc x.type)))
         (retok (make-rustc-param :attrs attrs
                                  :ty ty
                                  :pat (rustc-unnamed-param-pat)
                                  :span (node-info-to-rustc x.info))))))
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
      "So far, literal expressions, path expressions,
       and negation expressions.
       rustc's parser keeps the tokens of an expression
       only when its outer attributes need them,
       and the mapping of attributes is not written yet."))
    (b* (((reterr) (irr-rustc-expr)))
      (expression-case
       x
       :literal-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp lit) (literal-to-rustc x.literal)))
         (retok (make-rustc-expr
                 :kind (rustc-expr-kind-lit lit)
                 :span (node-info-to-rustc x.info)
                 :attrs attrs
                 :tokens (rustc-lazy-attr-token-stream-option-none))))
       :path-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp qself path) (path-expression-to-rustc x.path)))
         (retok (make-rustc-expr
                 :kind (rustc-expr-kind-path qself path)
                 :span (node-info-to-rustc x.info)
                 :attrs attrs
                 :tokens (rustc-lazy-attr-token-stream-option-none))))
       :negation-expression
       (b* (((erp attrs) (attribute-list-to-rustc x.attrs))
            ((erp operand) (expression-to-rustc x.expression)))
         (retok (make-rustc-expr
                 :kind (rustc-expr-kind-unary
                        (negation-operator-case x.operator
                                                :neg (rustc-un-op-neg)
                                                :not (rustc-un-op-not))
                        operand)
                 :span (node-info-to-rustc x.info)
                 :attrs attrs
                 :tokens (rustc-lazy-attr-token-stream-option-none))))
       :otherwise (reterr (list :not-yet :expression (expression-kind x)))))
    :measure (expression-count x))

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

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual abstract-syntax-to-rustc))
