; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "rustc-abstract-syntax-mapping")
(include-book "rustc100-abstract-syntax-operations")

(include-book "std/util/error-value-tuples" :dir :system)

(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc100-abstract-syntax-mapping
  :parents (syntax-for-tools)
  :short "Mapping of our abstract syntax trees to the shape of rustc 1.100.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the mapping of @(see rustc-abstract-syntax-mapping)
     for the tree of rustc 1.100.0,
     which the @(see rustc100-abstract-syntax-trees) mirror,
     so that a tree of ours can be compared with the tree
     that rustc 1.100.0 makes of the same text, modulo node information
     (see @(see rustc100-abstract-syntax-erasure)).
     There is a function @('<fixtype>-to-rustc100') for each fixtype of ours,
     such as @(tsee type-to-rustc100), which maps a @(tsee type)
     to a @(tsee rustc100-ty);
     the mapping covers the whole abstract syntax,
     from a crate (see @(tsee crate-to-rustc100)) to its tokens.
     It does what the mapping to the shape of rustc 1.87.0 does,
     with the same spans, ids, and tokens,
     and it uses the functions of that mapping
     that do not depend on the version,
     such as @(tsee string-to-rustc-symbol).")
   (xdoc::p
    "Where the trees of the two versions differ,
     the mapping follows rustc 1.100.0:")
   (xdoc::ul
    (xdoc::li
     "The name of an item is in the kind of the item,
      and the kind of an enumeration, a struct, or a union
      has the generics before the definition.
      An item without @('default') has the defaultness @(':implicit').")
    (xdoc::li
     "The safety and the polarity of an implementation of a trait
      are in a header that only such an implementation has.
      A trait has an impl restriction, @(':unrestricted') in stable code,
      and a constness.")
    (xdoc::li
     "A type alias has the where clause before @('=') in its generics,
      and the one after the type beside them.")
    (xdoc::li
     "The guard of a match arm has the span from @('if').")
    (xdoc::li
     "A parameter without a name has the missing pattern,
      and the arguments of a function trait, as in @('F(u8)'),
      are such parameters.")
    (xdoc::li
     "A trait bound says whether it is in parentheses,
      but for the first bound of a trait object without @('dyn')
      that has @('?') or @('for')
      (see @(tsee rustc100-unparen-first-bound)).")
    (xdoc::li
     "@('async') on a function or a closure is a marker
      with the kind of coroutine and the span of the keyword,
      and an @('async') block has the kind of coroutine.")
    (xdoc::li
     "A @('for') loop holds a struct of its parts,
      and the operators of compound assignments have kinds of their own.")
    (xdoc::li
     "Reference patterns and bindings by reference say whether they are pinned,
      and @('..') in a struct pattern has its span.")
    (xdoc::li
     "A const parameter has its span in its kind.
      A @('use') tree has no span of its own:
      the kind of a glob or of nested trees gets the span of our tree,
      which the spans step narrows to the span of @('*')
      or of the nested trees in braces
      (see @(see rustc100-abstract-syntax-spans)).")
    (xdoc::li
     "Paths, types, patterns, blocks, and visibilities keep no tokens,
      and an attribute item has a span in place of its tokens.
      An identifier token has a kind, normal or raw."))
   (xdoc::p
    "The functions return an error and a witness,
     or @('nil') and the result
     (see @(see acl2::error-value-tuples)).
     An error is a list that starts with a keyword:
     @(':ungrammatical') and @(':not-utf-8') as for rustc 1.87.0,
     and @(':restricted') for a construct
     that rustc 1.100.0 does not allow,
     in any edition, and that its tree cannot hold:
     an equality of types in a where clause, a @('typeof') type,
     and @('unsafe') or @('!') on an inherent implementation
     (see @(see version-restrictions))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Leaves: spans, names, literals, qualifiers.

(define span-to-rustc100 ((span spanp))
  :returns (span1 rustc100-spanp)
  :short "Map a span to a span of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The offsets are those of our span, which count code points."))
  (b* (((span span) span))
    (make-rustc100-span-offsets :lo span.start :hi span.end)))

(define node-info-to-rustc100 ((info node-infop))
  :returns (span rustc100-spanp)
  :short "Map the node information of a node to the span of rustc's node."
  (span-to-rustc100 (node-info->span info)))

(define rustc100-span-join ((span1 rustc100-spanp) (span2 rustc100-spanp))
  :returns (span rustc100-spanp)
  :short "The span from the start of a span to the end of another,
          or @(':none') if either is @(':none')."
  (rustc100-span-case
   span1
   :none (rustc100-span-none)
   :offsets (rustc100-span-case
             span2
             :none (rustc100-span-none)
             :offsets (make-rustc100-span-offsets :lo span1.lo :hi span2.hi))))

(define param-span-to-rustc100 ((attrs attribute-listp) (info node-infop))
  :returns (span rustc100-spanp)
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
       ((when (endp attrs)) (span-to-rustc100 span))
       (attr (car attrs))
       (attr-info (attribute-case attr
                                  :inner-attribute attr.info
                                  :outer-attribute attr.info
                                  :doc-comment attr.info)))
    (span-to-rustc100 (span-join (node-info->span attr-info) span))))

;;;;;;;;;;;;;;;;;;;;

(define suffix-to-rustc100 ((suffix stringp))
  :returns (mv erp (suffix1 rustc100-symbol-optionp))
  :short "Map the suffix of a literal to rustc's optional suffix."
  :long
  (xdoc::topstring
   (xdoc::p
    "Our literals have the empty string for no suffix."))
  (b* (((reterr) (rustc100-symbol-option-none))
       ((when (equal (str-fix suffix) "")) (retok (rustc100-symbol-option-none)))
       ((erp codes) (string-to-rustc-symbol suffix)))
    (retok (rustc100-symbol-option-some codes))))

;;;;;;;;;;;;;;;;;;;;

(define rustc100-keyword-ident ((name stringp) (info node-infop))
  :returns (ident rustc100-identp)
  :short "The identifier of rustc for a keyword that is a segment of a path."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name is one of
     @('super'), @('self'), @('Self'), @('crate'), and @('$crate'),
     which are in ASCII."))
  (make-rustc100-ident :name (string=>nats (str-fix name))
                       :span (node-info-to-rustc100 info)))

;;;;;;;;;;;;;;;;;;;;

(define identifier-to-rustc100 ((x identifierp))
  :returns (mv erp (ident rustc100-identp))
  :short "Map an identifier to an identifier of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's identifier has the name, in Normalization Form C,
     as ours has it;
     it does not record whether the identifier is raw,
     nor how it is spelled."))
  (b* (((reterr) (irr-rustc100-ident))
       ((identifier x) x)
       ((erp name) (string-to-rustc-symbol x.name)))
    (retok (make-rustc100-ident :name name :span (node-info-to-rustc100 x.info)))))

;;;;;;;;;;;;;;;;;;;;

(define lifetime-to-rustc100 ((x lifetimep))
  :returns (mv erp (lifetime rustc100-lifetimep))
  :short "Map a lifetime to a lifetime of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name of rustc's identifier starts with the quote,
     as rustc's lexer makes it, also for a raw lifetime,
     whose @('r#') it does not keep.
     It is the name of the lifetime,
     which the tokenizer normalizes under rustc 1.100.0, as rustc does
     (see @(tsee lifetime-names-normalized-p))."))
  (b* (((reterr) (irr-rustc100-lifetime))
       ((lifetime x) x)
       ((erp name) (string-to-rustc-symbol x.name)))
    (retok (make-rustc100-lifetime
            :ident (make-rustc100-ident :name (cons (char-code #\') name)
                                        :span (node-info-to-rustc100 x.info))))))

(define lifetime-option-to-rustc100 ((x lifetime-optionp))
  :returns (mv erp (lifetime rustc100-lifetime-optionp))
  :short "Map an optional lifetime to an optional lifetime of rustc."
  (b* (((reterr) (rustc100-lifetime-option-none)))
    (lifetime-option-case
     x
     :none (retok (rustc100-lifetime-option-none))
     :some (b* (((erp lifetime) (lifetime-to-rustc100 x.val)))
             (retok (rustc100-lifetime-option-some lifetime))))))

(define lifetime-list-to-rustc100-bounds ((x lifetime-listp))
  :returns (mv erp (bounds rustc100-generic-bound-listp))
  :short "Map lifetimes to bounds of rustc that they outlive."
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil))
       ((erp lifetime) (lifetime-to-rustc100 (car x)))
       ((erp bounds) (lifetime-list-to-rustc100-bounds (cdr x))))
    (retok (cons (rustc100-generic-bound-outlives lifetime) bounds))))

(define lifetime-bounds-option-to-rustc100 ((x lifetime-bounds-optionp))
  :returns (mv erp (bounds rustc100-generic-bound-listp))
  :short "Map the optional bounds of a lifetime parameter to rustc's bounds."
  :long
  (xdoc::topstring
   (xdoc::p
    "Bounds that are absent, and bounds without elements,
     are both no bounds;
     the generic parameter says whether the colon is there
     (see @(tsee generic-param-to-rustc100))."))
  (b* (((reterr) nil))
    (lifetime-bounds-option-case
     x
     :none (retok nil)
     :some (lifetime-list-to-rustc100-bounds
            (lifetime-bounds->lifetimes x.val)))))

;;;;;;;;;;;;;;;;;;;;

(define rustc100-path-root-segment ()
  :returns (segment rustc100-path-segmentp)
  :short "The first segment of rustc's path for a path that starts with
          @('::')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser makes it with the name @('{{root}}'),
     and an empty span where the path starts."))
  (make-rustc100-path-segment
   :ident (make-rustc100-ident :name (string=>nats "{{root}}")
                               :span (rustc100-span-none))
   :args (rustc100-generic-args-option-none)))

(define rustc100-path-of-ident ((ident rustc100-identp))
  :returns (path rustc100-pathp)
  :short "The path of rustc of one identifier, without arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is rustc's @('Path::from_ident'), whose span is the identifier's."))
  (make-rustc100-path
   :span (rustc100-ident->span ident)
   :segments (list (make-rustc100-path-segment
                    :ident ident
                    :args (rustc100-generic-args-option-none)))))

(define path-ident-segment-to-rustc100 ((x path-ident-segmentp))
  :returns (mv erp (ident rustc100-identp))
  :short "Map a path identifier segment to an identifier of rustc."
  (b* (((reterr) (irr-rustc100-ident)))
    (path-ident-segment-case
     x
     :identifier (identifier-to-rustc100 x.identifier)
     :super (retok (rustc100-keyword-ident "super" x.info))
     :self-lower (retok (rustc100-keyword-ident "self" x.info))
     :self-upper (retok (rustc100-keyword-ident "Self" x.info))
     :crate (retok (rustc100-keyword-ident "crate" x.info))
     :dollar-crate (retok (rustc100-keyword-ident "$crate" x.info)))))

(define path-ident-segment-list-to-rustc100 ((x path-ident-segment-listp))
  :returns (mv erp (segments rustc100-path-segment-listp))
  :short "Map path identifier segments to segments of rustc's path,
          without arguments."
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil))
       ((erp ident) (path-ident-segment-to-rustc100 (car x)))
       ((erp segments) (path-ident-segment-list-to-rustc100 (cdr x))))
    (retok (cons (make-rustc100-path-segment
                  :ident ident
                  :args (rustc100-generic-args-option-none))
                 segments))))

(define simple-path-to-rustc100 ((x simple-pathp))
  :returns (mv erp (path rustc100-pathp))
  :short "Map a simple path to a path of rustc."
  (b* (((reterr) (irr-rustc100-path))
       ((simple-path x) x)
       ((erp segments) (path-ident-segment-list-to-rustc100 x.segments)))
    (retok (make-rustc100-path
            :span (node-info-to-rustc100 x.info)
            :segments (if x.leading-colons
                          (cons (rustc100-path-root-segment) segments)
                        segments)))))

;;;;;;;;;;;;;;;;;;;;

(define lit-to-rustc100 ((x litp))
  :returns (mv erp (lit rustc100-litp))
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
  (b* (((reterr) (irr-rustc100-lit)))
    (lit-case
     x
     :int (b* (((int-lit l) x.int)
               ((erp digits) (string-to-rustc-symbol l.digits))
               ((erp suffix) (suffix-to-rustc100 l.suffix)))
            (retok (make-rustc100-lit
                    :kind (rustc100-lit-kind-integer)
                    :symbol (append (radix-prefix-codes l.radix) digits)
                    :suffix suffix)))
     :float (b* (((float-lit l) x.float)
                 ((erp text) (string-to-rustc-symbol l.text))
                 ((erp suffix) (suffix-to-rustc100 l.suffix)))
              (retok (make-rustc100-lit :kind (rustc100-lit-kind-float)
                                        :symbol text
                                        :suffix suffix)))
     :char (b* (((char-lit l) x.char)
                ((erp text) (string-to-rustc-symbol l.text))
                ((erp suffix) (suffix-to-rustc100 l.suffix)))
             (retok (make-rustc100-lit :kind (if l.byte
                                                 (rustc100-lit-kind-byte)
                                               (rustc100-lit-kind-char))
                                       :symbol text
                                       :suffix suffix)))
     :str (b* (((str-lit l) x.str)
               ((erp text) (string-to-rustc-symbol l.text))
               ((erp suffix) (suffix-to-rustc100 l.suffix))
               (kind (str-kind-case
                      l.kind
                      :plain (if l.raw
                                 (rustc100-lit-kind-str-raw l.raw)
                               (rustc100-lit-kind-str))
                      :byte (if l.raw
                                (rustc100-lit-kind-byte-str-raw l.raw)
                              (rustc100-lit-kind-byte-str))
                      :c (if l.raw
                             (rustc100-lit-kind-c-str-raw l.raw)
                           (rustc100-lit-kind-c-str)))))
            (retok (make-rustc100-lit :kind kind :symbol text :suffix suffix))))))

(define literal-to-rustc100 ((x literalp))
  :returns (mv erp (lit rustc100-litp))
  :short "Map the literal of a literal expression to a literal of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('true') and @('false') are literals of rustc of the kind @(':bool'),
     whose text is the keyword."))
  (b* (((reterr) (irr-rustc100-lit)))
    (literal-case
     x
     :lit (lit-to-rustc100 x.lit)
     :bool (retok (make-rustc100-lit :kind (rustc100-lit-kind-bool)
                                     :symbol (string=>nats
                                              (if x.value "true" "false"))
                                     :suffix (rustc100-symbol-option-none))))))

;;;;;;;;;;;;;;;;;;;;

(define abi-to-rustc100 ((x abip))
  :returns (mv erp (lit rustc100-str-litp))
  :short "Map an ABI to a string literal of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's string literal has the text as written,
     and the text without escapes
     (see @(tsee unescape-string-codes)),
     which is the same for a raw literal."))
  (b* (((reterr) (irr-rustc100-str-lit))
       ((abi x) x)
       ((str-lit l) x.literal)
       ((unless (str-kind-case l.kind :plain))
        (reterr (list :ungrammatical :abi-not-a-string)))
       ((unless (equal l.suffix ""))
        (reterr (list :ungrammatical :abi-with-a-suffix)))
       ((erp text) (string-to-rustc-symbol l.text)))
    (retok (make-rustc100-str-lit :symbol text
                                  :suffix (rustc100-symbol-option-none)
                                  :symbol-unescaped (if l.raw
                                                        text
                                                      (unescape-string-codes text))
                                  :style (if l.raw
                                             (rustc100-str-style-raw l.raw)
                                           (rustc100-str-style-cooked))
                                  :span (node-info-to-rustc100 x.info)))))

(define item-safety-option-to-rustc100 ((x item-safety-optionp))
  :returns (safety rustc100-safetyp)
  :short "Map an optional @('safe') or @('unsafe') to rustc's safety."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's safety has the span of the keyword,
     which no node of ours has."))
  (item-safety-option-case
   x
   :none (rustc100-safety-default)
   :some (item-safety-case x.val
                           :safe (rustc100-safety-safe (rustc100-span-none))
                           :unsafe (rustc100-safety-unsafe (rustc100-span-none)))))

(define function-type-qualifiers-to-rustc100 ((x function-type-qualifiersp))
  :returns (mv erp
               (safety rustc100-safetyp)
               (ext rustc100-externp))
  :short "Map the qualifiers of a function pointer type
          to rustc's safety and @('extern')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('extern') has the span of the keyword,
     which no node of ours has.
     An ABI without @('extern') is not grammatical."))
  (b* (((reterr) (irr-rustc100-safety) (irr-rustc100-extern))
       ((function-type-qualifiers x) x)
       (safety (item-safety-option-to-rustc100 x.safety)))
    (abi-option-case
     x.abi
     :none (retok safety (if x.extern
                             (rustc100-extern-implicit (rustc100-span-none))
                           (rustc100-extern-none)))
     :some (b* (((unless x.extern)
                 (reterr (list :ungrammatical :abi-without-extern)))
                ((erp abi) (abi-to-rustc100 x.abi.val)))
             (retok safety (rustc100-extern-explicit abi (rustc100-span-none)))))))

;;;;;;;;;;;;;;;;;;;;

(define use-bound-generic-arg-to-rustc100 ((x use-bound-generic-argp))
  :returns (mv erp (arg rustc100-precise-capturing-argp))
  :short "Map an argument of a @('use') bound to rustc's argument."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier or @('Self') is a path of one segment in rustc."))
  (b* (((reterr) (irr-rustc100-precise-capturing-arg)))
    (use-bound-generic-arg-case
     x
     :lifetime (b* (((erp lifetime) (lifetime-to-rustc100 x.lifetime)))
                 (retok (rustc100-precise-capturing-arg-lifetime lifetime)))
     :identifier (b* (((erp ident) (identifier-to-rustc100 x.identifier)))
                   (retok (rustc100-precise-capturing-arg-arg
                           (rustc100-path-of-ident ident))))
     :self-upper (retok (rustc100-precise-capturing-arg-arg
                         (rustc100-path-of-ident
                          (rustc100-keyword-ident "Self" x.info)))))))

(define use-bound-generic-arg-list-to-rustc100
  ((x use-bound-generic-arg-listp))
  :returns (mv erp (args rustc100-precise-capturing-arg-listp))
  :short "Map the arguments of a @('use') bound to rustc's arguments."
  (b* (((reterr) nil)
       ((when (endp x)) (retok nil))
       ((erp arg) (use-bound-generic-arg-to-rustc100 (car x)))
       ((erp args) (use-bound-generic-arg-list-to-rustc100 (cdr x))))
    (retok (cons arg args))))

;;;;;;;;;;;;;;;;;;;;

(define identifier-or-underscore-to-rustc100 ((x identifier-or-underscorep))
  :returns (mv erp (ident rustc100-identp))
  :short "Map an identifier or @('_') to an identifier of rustc."
  (b* (((reterr) (irr-rustc100-ident)))
    (identifier-or-underscore-case
     x
     :identifier (identifier-to-rustc100 x.identifier)
     :underscore (retok (make-rustc100-ident :name (list (char-code #\_))
                                             :span (node-info-to-rustc100 x.info))))))

(define identifier-or-underscore-option-to-rustc100
  ((x identifier-or-underscore-optionp))
  :returns (mv erp (ident rustc100-ident-optionp))
  :short "Map an optional identifier or @('_')
          to an optional identifier of rustc."
  (b* (((reterr) (rustc100-ident-option-none)))
    (identifier-or-underscore-option-case
     x
     :none (retok (rustc100-ident-option-none))
     :some (b* (((erp ident) (identifier-or-underscore-to-rustc100 x.val)))
             (retok (rustc100-ident-option-some ident))))))

(define abi-option-to-rustc100 ((x abi-optionp))
  :returns (mv erp (lit rustc100-str-lit-optionp))
  :short "Map an optional ABI to an optional string literal of rustc."
  (b* (((reterr) (rustc100-str-lit-option-none)))
    (abi-option-case
     x
     :none (retok (rustc100-str-lit-option-none))
     :some (b* (((erp lit) (abi-to-rustc100 x.val)))
             (retok (rustc100-str-lit-option-some lit))))))

(define rustc100-keyword-path ((name stringp))
  :returns (path rustc100-pathp)
  :short "rustc's path of one keyword,
          such as @('crate') in @('pub(crate)')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its span is that of the keyword, which is not a node of ours."))
  (rustc100-path-of-ident (make-rustc100-ident :name (string=>nats (str-fix name))
                                               :span (rustc100-span-none))))

(define rustc100-visibility-restricted ((path rustc100-pathp)
                                        (shorthand booleanp)
                                        (span rustc100-spanp))
  :returns (vis rustc100-visibilityp)
  :short "rustc's restricted visibility of a path."
  (make-rustc100-visibility
   :kind (make-rustc100-visibility-kind-restricted :path path
                                                   :shorthand shorthand)
   :span span))

(define visibility-to-rustc100 ((x visibilityp))
  :returns (mv erp (vis rustc100-visibilityp))
  :short "Map a visibility to a visibility of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('pub(crate)'), @('pub(self)'), and @('pub(super)')
     are rustc's restricted visibility with the path of the keyword,
     which rustc calls shorthand;
     @('pub(in path)') is the same with the path, not in shorthand.
     The path of a keyword is not a node of ours."))
  (b* (((reterr) (irr-rustc100-visibility)))
    (visibility-case
     x
     :pub (retok (make-rustc100-visibility
                  :kind (rustc100-visibility-kind-public)
                  :span (node-info-to-rustc100 x.info)))
     :pub-crate (retok (rustc100-visibility-restricted
                        (rustc100-keyword-path "crate")
                        t
                        (node-info-to-rustc100 x.info)))
     :pub-self (retok (rustc100-visibility-restricted
                       (rustc100-keyword-path "self")
                       t
                       (node-info-to-rustc100 x.info)))
     :pub-super (retok (rustc100-visibility-restricted
                        (rustc100-keyword-path "super")
                        t
                        (node-info-to-rustc100 x.info)))
     :pub-in (b* (((erp path) (simple-path-to-rustc100 x.path)))
               (retok (rustc100-visibility-restricted
                       path
                       nil
                       (node-info-to-rustc100 x.info)))))))

(define visibility-option-to-rustc100 ((x visibility-optionp))
  :returns (mv erp (vis rustc100-visibilityp))
  :short "Map an optional visibility to a visibility of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "No visibility is rustc's inherited visibility,
     with an empty span at the start of the item, not a node of ours."))
  (b* (((reterr) (irr-rustc100-visibility)))
    (visibility-option-case
     x
     :none (retok (make-rustc100-visibility
                   :kind (rustc100-visibility-kind-inherited)
                   :span (rustc100-span-none)))
     :some (visibility-to-rustc100 x.val))))

(define rustc100-coroutine-marker-of ((async booleanp))
  :returns (marker rustc100-coroutine-marker-optionp)
  :short "rustc's marker of @('async') on a function or a closure,
          if there is @('async')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The marker has the kind and the span of the keyword,
     which is not a node of ours."))
  (if async
      (rustc100-coroutine-marker-option-some
       (make-rustc100-coroutine-marker :kind (rustc100-coroutine-kind-async)
                                       :span (rustc100-span-none)))
    (rustc100-coroutine-marker-option-none)))

(define function-qualifiers-to-rustc100 ((x function-qualifiersp))
  :returns (mv erp (header rustc100-fn-headerp))
  :short "Map the qualifiers of a function to rustc's header of a function."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('const') and @('async') have the spans of their keywords,
     which are not nodes of ours, as for @('unsafe') and @('extern')
     (see @(tsee function-type-qualifiers-to-rustc100))."))
  (b* (((reterr) (irr-rustc100-fn-header))
       ((function-qualifiers x) x)
       ((erp safety ext)
        (function-type-qualifiers-to-rustc100
         (make-function-type-qualifiers :safety x.safety
                                        :extern x.extern
                                        :abi x.abi))))
    (retok (make-rustc100-fn-header
            :constness (if x.const
                           (rustc100-const-yes (rustc100-span-none))
                         (rustc100-const-no))
            :coroutine-marker (rustc100-coroutine-marker-of x.async)
            :safety safety
            :ext ext))))

(define use-tree-prefix-to-rustc100 ((prefix simple-path-optionp)
                                     (colons booleanp))
  :returns (mv erp (path rustc100-pathp))
  :short "Map the prefix of a glob or of nested @('use') trees
          to rustc's prefix path."
  (b* (((reterr) (irr-rustc100-path)))
    (simple-path-option-case
     prefix
     :some (simple-path-to-rustc100 prefix.val)
     :none (retok (make-rustc100-path
                   :span (rustc100-span-none)
                   :segments (if colons (list (rustc100-path-root-segment)) nil))))))

(defines use-trees-to-rustc100
  :short "Mapping of @('use') trees to rustc's @('use') trees."

  (define use-tree-to-rustc100 ((x use-treep))
    :returns (mv erp (tree rustc100-use-treep))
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
       rustc's tree has no span of its own:
       the kind of a glob or of nested trees gets the span of our tree,
       which the spans step narrows to the span that rustc gives the kind,
       that of the @('*') of a glob,
       and that of the nested trees in braces
       (see @(see rustc100-abstract-syntax-spans))."))
    (b* (((reterr) (irr-rustc100-use-tree)))
      (use-tree-case
       x
       :glob
       (b* (((erp prefix) (use-tree-prefix-to-rustc100 x.prefix x.colons)))
         (retok (make-rustc100-use-tree
                 :prefix prefix
                 :kind (rustc100-use-tree-kind-glob
                        (node-info-to-rustc100 x.info)))))
       :nested
       (b* (((erp prefix) (use-tree-prefix-to-rustc100 x.prefix x.colons))
            ((erp trees) (use-tree-list-to-rustc100 x.trees)))
         (retok (make-rustc100-use-tree
                 :prefix prefix
                 :kind (make-rustc100-use-tree-kind-nested
                        :items trees
                        :span (node-info-to-rustc100 x.info)))))
       :simple
       (b* (((erp path) (simple-path-to-rustc100 x.path))
            ((erp rename) (identifier-or-underscore-option-to-rustc100 x.rename)))
         (retok (make-rustc100-use-tree
                 :prefix path
                 :kind (rustc100-use-tree-kind-simple rename))))))
    :measure (use-tree-count x))

  (define use-tree-list-to-rustc100 ((x use-tree-listp))
    :returns (mv erp (trees rustc100-use-tree-and-id-listp))
    :short "Map @('use') trees to the nested @('use') trees of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "Each of rustc's nested trees comes with its node id,
       which the mirror leaves out."))
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp tree) (use-tree-to-rustc100 (car x)))
         ((erp trees) (use-tree-list-to-rustc100 (cdr x))))
      (retok (cons (make-rustc100-use-tree-and-id :inner tree) trees)))
    :measure (use-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual use-trees-to-rustc100))

;;;;;;;;;;;;;;;;;;;;

(define tuple-index-to-rustc100-ident ((x tuple-indexp))
  :returns (mv erp (ident rustc100-identp))
  :short "Map a tuple index to an identifier of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser names a field of a struct pattern
     that is a tuple index by the text of its integer literal
     (@('parse_field_name'))."))
  (b* (((reterr) (irr-rustc100-ident))
       ((tuple-index x) x)
       ((erp lit) (lit-to-rustc100 x.literal)))
    (retok (make-rustc100-ident :name (rustc100-lit->symbol lit)
                                :span (node-info-to-rustc100 x.info)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Token streams: the token trees that the abstract syntax holds,
; such as the argument of a macro invocation.

(define delim-to-rustc100 ((x delimp))
  :returns (delim rustc100-delimiterp)
  :short "Map a delimiter to a delimiter of rustc."
  (delim-case x
              :paren (rustc100-delimiter-parenthesis)
              :bracket (rustc100-delimiter-bracket)
              :brace (rustc100-delimiter-brace)))

(define rustc100-ident-kind-of ((raw booleanp))
  :returns (kind rustc100-ident-kindp)
  :short "rustc's kind of an identifier token: raw or not."
  (if raw (rustc100-ident-kind-raw) (rustc100-ident-kind-normal)))

(define punct-to-rustc100-kind ((value stringp))
  :returns (mv erp (kind rustc100-token-kindp))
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
  (b* (((reterr) (irr-rustc100-token-kind))
       (value (str-fix value)))
    (cond ((equal value "+") (retok (rustc100-token-kind-plus)))
          ((equal value "-") (retok (rustc100-token-kind-minus)))
          ((equal value "*") (retok (rustc100-token-kind-star)))
          ((equal value "/") (retok (rustc100-token-kind-slash)))
          ((equal value "%") (retok (rustc100-token-kind-percent)))
          ((equal value "^") (retok (rustc100-token-kind-caret)))
          ((equal value "!") (retok (rustc100-token-kind-bang)))
          ((equal value "&") (retok (rustc100-token-kind-and)))
          ((equal value "|") (retok (rustc100-token-kind-or)))
          ((equal value "&&") (retok (rustc100-token-kind-and-and)))
          ((equal value "||") (retok (rustc100-token-kind-or-or)))
          ((equal value "<<") (retok (rustc100-token-kind-shl)))
          ((equal value ">>") (retok (rustc100-token-kind-shr)))
          ((equal value "+=") (retok (rustc100-token-kind-plus-eq)))
          ((equal value "-=") (retok (rustc100-token-kind-minus-eq)))
          ((equal value "*=") (retok (rustc100-token-kind-star-eq)))
          ((equal value "/=") (retok (rustc100-token-kind-slash-eq)))
          ((equal value "%=") (retok (rustc100-token-kind-percent-eq)))
          ((equal value "^=") (retok (rustc100-token-kind-caret-eq)))
          ((equal value "&=") (retok (rustc100-token-kind-and-eq)))
          ((equal value "|=") (retok (rustc100-token-kind-or-eq)))
          ((equal value "<<=") (retok (rustc100-token-kind-shl-eq)))
          ((equal value ">>=") (retok (rustc100-token-kind-shr-eq)))
          ((equal value "=") (retok (rustc100-token-kind-eq)))
          ((equal value "==") (retok (rustc100-token-kind-eq-eq)))
          ((equal value "!=") (retok (rustc100-token-kind-ne)))
          ((equal value ">") (retok (rustc100-token-kind-gt)))
          ((equal value "<") (retok (rustc100-token-kind-lt)))
          ((equal value ">=") (retok (rustc100-token-kind-ge)))
          ((equal value "<=") (retok (rustc100-token-kind-le)))
          ((equal value "@") (retok (rustc100-token-kind-at)))
          ((equal value "_")
           (retok (rustc100-token-kind-ident (list (char-code #\_))
                                             (rustc100-ident-kind-normal))))
          ((equal value ".") (retok (rustc100-token-kind-dot)))
          ((equal value "..") (retok (rustc100-token-kind-dot-dot)))
          ((equal value "...") (retok (rustc100-token-kind-dot-dot-dot)))
          ((equal value "..=") (retok (rustc100-token-kind-dot-dot-eq)))
          ((equal value ",") (retok (rustc100-token-kind-comma)))
          ((equal value ";") (retok (rustc100-token-kind-semi)))
          ((equal value ":") (retok (rustc100-token-kind-colon)))
          ((equal value "::") (retok (rustc100-token-kind-path-sep)))
          ((equal value "->") (retok (rustc100-token-kind-r-arrow)))
          ((equal value "=>") (retok (rustc100-token-kind-fat-arrow)))
          ((equal value "<-") (retok (rustc100-token-kind-l-arrow)))
          ((equal value "#") (retok (rustc100-token-kind-pound)))
          ((equal value "$") (retok (rustc100-token-kind-dollar)))
          ((equal value "?") (retok (rustc100-token-kind-question)))
          ((equal value "~") (retok (rustc100-token-kind-tilde)))
          (t (reterr (list :ungrammatical :punctuation value))))))

(define token-to-rustc100-kind ((x tokenp))
  :returns (mv erp (kind rustc100-token-kindp))
  :short "Map a token to the kind of rustc's token."
  :long
  (xdoc::topstring
   (xdoc::p
    "Identifiers and keywords are identifiers of rustc,
     which say whether they are raw;
     in a token stream, @('true') and @('false') are identifiers too.
     The name of a lifetime has its quote, also when it is raw;
     it is the normalized name, as for a lifetime in the syntax tree
     (see @(tsee lifetime-to-rustc100)).
     A literal is rustc's literal, as in an expression.
     A doc comment has the kind of comment, its style, and its content.
     A delimiter is not a token of a token tree:
     its groups hold the delimiters."))
  (b* (((reterr) (irr-rustc100-token-kind)))
    (token-case
     x
     :ident (b* (((erp name) (string-to-rustc-symbol x.name)))
              (retok (rustc100-token-kind-ident name (rustc100-ident-kind-of x.raw))))
     :keyword (b* (((erp name) (string-to-rustc-symbol x.name)))
                (retok (rustc100-token-kind-ident name (rustc100-ident-kind-normal))))
     :lifetime (b* (((erp name) (string-to-rustc-symbol x.name)))
                 (retok (rustc100-token-kind-lifetime (cons (char-code #\') name)
                                                      (rustc100-ident-kind-of x.raw))))
     :lit (b* (((erp lit) (lit-to-rustc100 x.lit)))
            (retok (rustc100-token-kind-literal lit)))
     :punct (punct-to-rustc100-kind x.value)
     :open-delim (reterr (list :ungrammatical :delimiter-token))
     :close-delim (reterr (list :ungrammatical :delimiter-token))
     :doc-comment (b* (((erp content) (string-to-rustc-symbol x.content)))
                    (retok (rustc100-token-kind-doc-comment
                            (if x.block
                                (rustc100-comment-kind-block)
                              (rustc100-comment-kind-line))
                            (doc-style-case x.style
                                            :outer (rustc100-attr-style-outer)
                                            :inner (rustc100-attr-style-inner))
                            content))))))

(define rustc100-spacing-of ((end natp) (next-start natp) (next-punctp booleanp))
  :returns (spacing rustc100-spacingp)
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
  (cond ((< (lnfix end) (lnfix next-start)) (rustc100-spacing-alone))
        (next-punctp (rustc100-spacing-joint))
        (t (rustc100-spacing-joint-hidden))))

(defines token-trees-to-rustc100
  :short "Mapping of token trees to rustc's token trees."

  (define token-tree-to-rustc100 ((x token-treep)
                                  (next-start natp)
                                  (next-punctp booleanp))
    :returns (mv erp (tree rustc100-token-treep))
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
    (b* (((reterr) (irr-rustc100-token-tree)))
      (token-tree-case
       x
       :leaf
       (b* (((token+span tok) x.token)
            ((erp kind) (token-to-rustc100-kind tok.token)))
         (retok (rustc100-token-tree-token
                 (make-rustc100-token :kind kind :span (span-to-rustc100 tok.span))
                 (rustc100-spacing-of (span->end tok.span) next-start next-punctp))))
       :delimited
       (b* ((close-start (span->start x.close-span))
            ((erp trees) (token-tree-list-to-rustc100 x.trees close-start))
            ((mv first-start first-punctp)
             (token-tree-list-next x.trees close-start)))
         (retok (rustc100-token-tree-delimited
                 (make-rustc100-delim-span :open (span-to-rustc100 x.open-span)
                                           :close (span-to-rustc100 x.close-span))
                 (make-rustc100-delim-spacing
                  :open (rustc100-spacing-of (span->end x.open-span)
                                             first-start
                                             first-punctp)
                  :close (rustc100-spacing-of (span->end x.close-span)
                                              next-start
                                              next-punctp))
                 (delim-to-rustc100 x.delim)
                 (make-rustc100-token-stream :a0 trees))))))
    :measure (token-tree-count x))

  (define token-tree-list-to-rustc100 ((x token-tree-listp) (close-start natp))
    :returns (mv erp (trees rustc100-token-tree-listp))
    :short "Map token trees to token trees of rustc,
            given where the closing delimiter after them starts."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((mv next-start next-punctp)
          (token-tree-list-next (cdr x) close-start))
         ((erp tree) (token-tree-to-rustc100 (car x) next-start next-punctp))
         ((erp trees) (token-tree-list-to-rustc100 (cdr x) close-start)))
      (retok (cons tree trees)))
    :measure (token-tree-list-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual token-trees-to-rustc100))

(define delim-token-tree-to-rustc100 ((x token-treep))
  :returns (mv erp (args rustc100-delim-argsp))
  :short "Map the delimited token tree of a macro invocation
          to rustc's delimited arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc keeps the delimiters, their spans, and the tokens between them,
     but not the spacing of the delimiters."))
  (b* (((reterr) (irr-rustc100-delim-args)))
    (token-tree-case
     x
     :leaf (reterr (list :ungrammatical :macro-argument-without-delimiters))
     :delimited
     (b* (((erp trees)
           (token-tree-list-to-rustc100 x.trees (span->start x.close-span))))
       (retok (make-rustc100-delim-args
               :dspan (make-rustc100-delim-span :open (span-to-rustc100 x.open-span)
                                                :close (span-to-rustc100 x.close-span))
               :delim (delim-to-rustc100 x.delim)
               :tokens (make-rustc100-token-stream :a0 trees)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Constructions of rustc's nodes, and the parts of other families
; whose mapping is not written yet.

(defrulel rustc100-path-segment-listp-of-append
  (implies (and (rustc100-path-segment-listp x)
                (rustc100-path-segment-listp y))
           (rustc100-path-segment-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc100-path-segment-listp append true-listp))

(defrulel rustc100-param-listp-of-append
  (implies (and (rustc100-param-listp x)
                (rustc100-param-listp y))
           (rustc100-param-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc100-param-listp append true-listp))

(defrulel true-listp-when-rustc100-path-segment-listp
  (implies (rustc100-path-segment-listp x)
           (true-listp x)))

(defrulel true-listp-when-rustc100-param-listp
  (implies (rustc100-param-listp x)
           (true-listp x)))

(defrulel rustc100-attribute-listp-of-append
  (implies (and (rustc100-attribute-listp x)
                (rustc100-attribute-listp y))
           (rustc100-attribute-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc100-attribute-listp append true-listp))

(defrulel rustc100-stmt-listp-of-append
  (implies (and (rustc100-stmt-listp x)
                (rustc100-stmt-listp y))
           (rustc100-stmt-listp (append x y)))
  :induct (true-listp x)
  :enable (rustc100-stmt-listp append true-listp))

(defrulel true-listp-when-rustc100-attribute-listp
  (implies (rustc100-attribute-listp x)
           (true-listp x)))

(defrulel true-listp-when-rustc100-stmt-listp
  (implies (rustc100-stmt-listp x)
           (true-listp x)))

(define rustc100-ty-of-kind ((kind rustc100-ty-kindp) (span rustc100-spanp))
  :returns (ty rustc100-typ)
  :short "rustc's type of a kind, with a span."
  (make-rustc100-ty :kind kind :span span))

(define rustc100-mutability-of ((mut booleanp))
  :returns (mutbl rustc100-mutabilityp)
  :short "rustc's mutability of whether @('mut') is written."
  (if mut (rustc100-mutability-mut) (rustc100-mutability-not)))

(define rustc100-fn-ret-ty-of ((output rustc100-ty-optionp))
  :returns (ret rustc100-fn-ret-typ)
  :short "rustc's return type of an optional type."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without a type, rustc's return type is @(':default'),
     with an empty span after the parameters,
     which no node of ours has."))
  (rustc100-ty-option-case output
                           :none (rustc100-fn-ret-ty-default (rustc100-span-none))
                           :some (rustc100-fn-ret-ty-ty output.value)))

(define rustc100-segment-args ((angle rustc100-generic-args-optionp)
                               (paren rustc100-generic-args-optionp))
  :returns (mv erp (args rustc100-generic-args-optionp))
  :short "rustc's arguments of a segment of a path,
          from its generic arguments and its function arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "A segment of ours has at most one of the two,
     as rustc's segment has."))
  (b* (((reterr) (rustc100-generic-args-option-none)))
    (rustc100-generic-args-option-case
     angle
     :none (retok (rustc100-generic-args-option-fix paren))
     :some (if (rustc100-generic-args-option-case paren :none)
               (retok (rustc100-generic-args-option-fix angle))
             (reterr (list :ungrammatical :segment-with-two-kinds-of-arguments))))))

(define rustc100-anon-const-option-of ((x rustc100-expr-optionp))
  :returns (anon rustc100-anon-const-optionp)
  :short "rustc's optional anonymous constant of an optional expression."
  (rustc100-expr-option-case
   x
   :none (rustc100-anon-const-option-none)
   :some (rustc100-anon-const-option-some
          (make-rustc100-anon-const :value x.value))))

(define rustc100-unparen-first-bound ((bounds rustc100-generic-bound-listp))
  :returns (new-bounds rustc100-generic-bound-listp)
  :short "rustc's bounds with the first one, if it is a trait bound,
          not in parentheses."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser reads a type that starts with @('(') as a type
     (@('parse_paren_start_ty')),
     and if @('+') follows the parentheses,
     the type in them becomes the first bound of a trait object
     without @('dyn').
     A path in parentheses becomes a trait bound in parentheses,
     but a bound with @('?') or @('for'),
     which the parser reads as a trait object of one bound,
     becomes that bound, which does not say that it is in parentheses
     (see @(tsee type-param-bound-paren-modified-p)).
     So the first bound of a trait object without @('dyn'),
     if it is in parentheses and has @('?') or @('for'),
     is not in parentheses in rustc's tree,
     and its span is that of what is in the parentheses,
     which is not a node of ours."))
  (b* ((bounds (rustc100-generic-bound-list-fix bounds))
       ((when (endp bounds)) nil)
       (first (car bounds)))
    (rustc100-generic-bound-case
     first
     :trait (cons (rustc100-generic-bound-trait
                   (change-rustc100-poly-trait-ref
                    first.a0
                    :span (rustc100-span-none)
                    :parens (rustc100-parens-no)))
                  (cdr bounds))
     :otherwise bounds)))

(define rustc100-guard-option-of ((x rustc100-expr-optionp))
  :returns (guard rustc100-guard-optionp)
  :short "rustc's optional guard of a match arm
          of an optional expression of its conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's guard has the conditions and the span
     from @('if') to the end of the conditions,
     which is not that of a node of ours."))
  (rustc100-expr-option-case
   x
   :none (rustc100-guard-option-none)
   :some (rustc100-guard-option-some
          (make-rustc100-guard :cond x.value
                               :span-with-leading-if (rustc100-span-none)))))

(define rustc100-unnamed-param-pat ()
  :returns (pat rustc100-patp)
  :short "rustc's pattern of a parameter without a name."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser gives a parameter without a name,
     of a function pointer type or of a function trait,
     the missing pattern.
     Its span is that of the type, which is not a node of ours
     in this place."))
  (make-rustc100-pat :kind (rustc100-pat-kind-missing)
                     :span (rustc100-span-none)))

(define rustc100-ty-list-to-unnamed-params ((tys rustc100-ty-listp))
  :returns (params rustc100-param-listp)
  :short "rustc's parameters without names of types,
          as the arguments of a function trait are."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc 1.100.0's parser reads each argument of a function trait,
     as in @('F(u8)'), as a parameter of a function
     (@('parse_param_general')),
     without attributes, which it does not allow there,
     and without a pattern
     (see @(tsee rustc100-unnamed-param-pat)).
     The span of the parameter is that of its type."))
  (b* (((when (endp tys)) nil)
       (ty (rustc100-ty-fix (car tys))))
    (cons (make-rustc100-param :attrs nil
                               :ty ty
                               :pat (rustc100-unnamed-param-pat)
                               :span (rustc100-ty->span ty))
          (rustc100-ty-list-to-unnamed-params (cdr tys)))))

(define rustc100-self-param-pat ((mut booleanp))
  :returns (pat rustc100-patp)
  :short "rustc's pattern of a @('self') parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the identifier @('self'), with @('mut') or not
     (note N8 of the table of rules)."))
  (make-rustc100-pat
   :kind (rustc100-pat-kind-ident
          (make-rustc100-binding-mode :a0 (rustc100-by-ref-no)
                                      :a1 (rustc100-mutability-of mut))
          (make-rustc100-ident :name (string=>nats "self")
                               :span (rustc100-span-none))
          (rustc100-pat-option-none))
   :span (rustc100-span-none)))

(define rustc100-pat-of-kind ((kind rustc100-pat-kindp) (span rustc100-spanp))
  :returns (pat rustc100-patp)
  :short "rustc's pattern of a kind, with a span."
  (make-rustc100-pat :kind kind :span span))

(define rustc100-expr-of-kind ((kind rustc100-expr-kindp) (span rustc100-spanp))
  :returns (expr rustc100-exprp)
  :short "rustc's expression of a kind, with a span,
          without attributes, and without tokens."
  (make-rustc100-expr :kind kind
                      :span span
                      :attrs nil
                      :tokens (rustc100-lazy-attr-token-stream-option-none)))

(define rustc100-expr-of ((kind rustc100-expr-kindp)
                          (span rustc100-spanp)
                          (attrs rustc100-attribute-listp))
  :returns (expr rustc100-exprp)
  :short "rustc's expression of a kind, with a span and attributes,
          and without tokens."
  (make-rustc100-expr :kind kind
                      :span span
                      :attrs attrs
                      :tokens (rustc100-lazy-attr-token-stream-option-none)))

(define arithmetic-or-logical-operator-to-rustc100
  ((x arithmetic-or-logical-operatorp))
  :returns (kind rustc100-bin-op-kindp)
  :short "Map an arithmetic or logical operator to rustc's binary operator."
  (arithmetic-or-logical-operator-case x
                                       :add (rustc100-bin-op-kind-add)
                                       :sub (rustc100-bin-op-kind-sub)
                                       :mul (rustc100-bin-op-kind-mul)
                                       :div (rustc100-bin-op-kind-div)
                                       :rem (rustc100-bin-op-kind-rem)
                                       :bit-and (rustc100-bin-op-kind-bit-and)
                                       :bit-or (rustc100-bin-op-kind-bit-or)
                                       :bit-xor (rustc100-bin-op-kind-bit-xor)
                                       :shl (rustc100-bin-op-kind-shl)
                                       :shr (rustc100-bin-op-kind-shr)))

(define comparison-operator-to-rustc100 ((x comparison-operatorp))
  :returns (kind rustc100-bin-op-kindp)
  :short "Map a comparison operator to rustc's binary operator."
  (comparison-operator-case x
                            :eq (rustc100-bin-op-kind-eq)
                            :ne (rustc100-bin-op-kind-ne)
                            :gt (rustc100-bin-op-kind-gt)
                            :lt (rustc100-bin-op-kind-lt)
                            :ge (rustc100-bin-op-kind-ge)
                            :le (rustc100-bin-op-kind-le)))

(define lazy-boolean-operator-to-rustc100 ((x lazy-boolean-operatorp))
  :returns (kind rustc100-bin-op-kindp)
  :short "Map a lazy boolean operator to rustc's binary operator."
  (lazy-boolean-operator-case x
                              :or (rustc100-bin-op-kind-or)
                              :and (rustc100-bin-op-kind-and)))

(define rustc100-bin-op-of ((kind rustc100-bin-op-kindp))
  :returns (op rustc100-bin-opp)
  :short "rustc's binary operator of a kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its span is that of the operator's token, which is not a node of ours."))
  (make-rustc100-bin-op :node kind :span (rustc100-span-none)))

(define arithmetic-or-logical-operator-to-rustc100-assign-op
  ((x arithmetic-or-logical-operatorp))
  :returns (op rustc100-assign-opp)
  :short "Map the operator of a compound assignment
          to rustc's operator of a compound assignment."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's operators of compound assignment have kinds of their own,
     one for each arithmetic or logical operator.
     The span is that of the operator's token,
     which is not a node of ours."))
  (make-rustc100-assign-op
   :node (arithmetic-or-logical-operator-case
          x
          :add (rustc100-assign-op-kind-add-assign)
          :sub (rustc100-assign-op-kind-sub-assign)
          :mul (rustc100-assign-op-kind-mul-assign)
          :div (rustc100-assign-op-kind-div-assign)
          :rem (rustc100-assign-op-kind-rem-assign)
          :bit-and (rustc100-assign-op-kind-bit-and-assign)
          :bit-or (rustc100-assign-op-kind-bit-or-assign)
          :bit-xor (rustc100-assign-op-kind-bit-xor-assign)
          :shl (rustc100-assign-op-kind-shl-assign)
          :shr (rustc100-assign-op-kind-shr-assign))
   :span (rustc100-span-none)))

(define lifetime-option-to-rustc100-label ((x lifetime-optionp))
  :returns (mv erp (label rustc100-label-optionp))
  :short "Map the optional label of a loop or a block to rustc's label."
  :long
  (xdoc::topstring
   (xdoc::p
    "A label of rustc is an identifier, whose name has the quote,
     as the name of a lifetime has."))
  (b* (((reterr) (rustc100-label-option-none)))
    (lifetime-option-case
     x
     :none (retok (rustc100-label-option-none))
     :some (b* (((erp lifetime) (lifetime-to-rustc100 x.val)))
             (retok (rustc100-label-option-some
                     (make-rustc100-label
                      :ident (rustc100-lifetime->ident lifetime))))))))

(define rustc100-item-kind-to-assoc ((kind rustc100-item-kindp))
  :returns (mv erp (assoc-kind rustc100-assoc-item-kindp))
  :short "The kind of rustc's associated item of the kind of an item of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item of a trait or of an implementation is a constant,
     a function, a type alias, or a macro invocation;
     rustc's parser reads it as an item and converts its kind."))
  (b* (((reterr) (irr-rustc100-assoc-item-kind)))
    (rustc100-item-kind-case
     kind
     :const (retok (rustc100-assoc-item-kind-const kind.a0))
     :fn (retok (rustc100-assoc-item-kind-fn kind.a0))
     :ty-alias (retok (rustc100-assoc-item-kind-type kind.a0))
     :mac-call (retok (rustc100-assoc-item-kind-mac-call kind.a0))
     :otherwise (reterr (list :ungrammatical
                              :associated-item
                              (rustc100-item-kind-kind kind))))))

(define rustc100-item-kind-to-foreign ((kind rustc100-item-kindp))
  :returns (mv erp (foreign-kind rustc100-foreign-item-kindp))
  :short "The kind of rustc's foreign item of the kind of an item of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item of an extern block is a static item,
     a function, a type alias, or a macro invocation."))
  (b* (((reterr) (irr-rustc100-foreign-item-kind)))
    (rustc100-item-kind-case
     kind
     :static (retok (rustc100-foreign-item-kind-static kind.a0))
     :fn (retok (rustc100-foreign-item-kind-fn kind.a0))
     :ty-alias (retok (rustc100-foreign-item-kind-ty-alias kind.a0))
     :mac-call (retok (rustc100-foreign-item-kind-mac-call kind.a0))
     :otherwise (reterr (list :ungrammatical
                              :foreign-item
                              (rustc100-item-kind-kind kind))))))

(define rustc100-item-list-to-assoc ((items rustc100-item-listp))
  :returns (mv erp (assoc-items rustc100-assoc-item-listp))
  :short "rustc's associated items of items of rustc."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((rustc100-item item) (car items))
       ((erp kind) (rustc100-item-kind-to-assoc item.kind))
       ((erp rest) (rustc100-item-list-to-assoc (cdr items))))
    (retok (cons (make-rustc100-assoc-item :attrs item.attrs
                                           :span item.span
                                           :vis item.vis
                                           :kind kind
                                           :tokens item.tokens)
                 rest))))

(define rustc100-item-list-to-foreign ((items rustc100-item-listp))
  :returns (mv erp (foreign-items rustc100-foreign-item-listp))
  :short "rustc's foreign items of items of rustc."
  (b* (((reterr) nil)
       ((when (endp items)) (retok nil))
       ((rustc100-item item) (car items))
       ((erp kind) (rustc100-item-kind-to-foreign item.kind))
       ((erp rest) (rustc100-item-list-to-foreign (cdr items))))
    (retok (cons (make-rustc100-foreign-item :attrs item.attrs
                                             :span item.span
                                             :vis item.vis
                                             :kind kind
                                             :tokens item.tokens)
                 rest))))

(define rustc100-generics-of ((params rustc100-generic-param-listp)
                              (span rustc100-spanp)
                              (where-clause rustc100-where-clausep))
  :returns (generics rustc100-genericsp)
  :short "rustc's generics of generic parameters, their span,
          and a where clause (note N9)."
  (make-rustc100-generics :params params
                          :where-clause where-clause
                          :span span))

(define generic-params-option-to-rustc100-span ((x generic-params-optionp))
  :returns (span rustc100-spanp)
  :short "The span of rustc's generics of optional generic parameters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Without generic parameters, rustc's generics have an empty span
     after the name, which is not a node of ours."))
  (generic-params-option-case
   x
   :none (rustc100-span-none)
   :some (node-info-to-rustc100 (generic-params->info x.val))))

(define rustc100-where-clause-none ()
  :returns (clause rustc100-where-clausep)
  :short "rustc's where clause of an item that has none."
  (make-rustc100-where-clause :has-where-token nil
                              :predicates nil
                              :span (rustc100-span-none)))

(define rustc100-visibility-inherited ()
  :returns (vis rustc100-visibilityp)
  :short "rustc's visibility of an item without one."
  (make-rustc100-visibility :kind (rustc100-visibility-kind-inherited)
                            :span (rustc100-span-none)))

(define rustc100-item-of ((attrs rustc100-attribute-listp)
                          (span rustc100-spanp)
                          (vis rustc100-visibilityp)
                          (kind rustc100-item-kindp))
  :returns (item rustc100-itemp)
  :short "rustc's item of its parts, without tokens."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name of an item, if it has one, is in its kind."))
  (make-rustc100-item :attrs attrs
                      :span span
                      :vis vis
                      :kind kind
                      :tokens (rustc100-lazy-attr-token-stream-option-none)))

(define rustc100-ty-alias-of ((ident rustc100-identp)
                              (params rustc100-generic-param-listp)
                              (span rustc100-spanp)
                              (before rustc100-where-clausep)
                              (after rustc100-where-clausep)
                              (bounds rustc100-generic-bound-listp)
                              (ty rustc100-ty-optionp))
  :returns (alias rustc100-ty-aliasp)
  :short "rustc's type alias of its parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "A type alias has a where clause before @('=') and one after the type.
     rustc's parser puts the first in the generics,
     and keeps the second beside them
     (@('parse_type_alias'))."))
  (make-rustc100-ty-alias
   :defaultness (rustc100-defaultness-implicit)
   :ident ident
   :generics (make-rustc100-generics :params params
                                     :where-clause before
                                     :span span)
   :after-where-clause after
   :bounds bounds
   :ty ty))

(define rustc100-stmt-add-semicolon ((stmt rustc100-stmtp))
  :returns (new-stmt rustc100-stmtp)
  :short "rustc's statement with a semicolon after it, for a macro statement."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is what rustc's @('add_trailing_semicolon') does
     to a macro statement: its style becomes @(':semicolon').
     Other statements are unchanged."))
  (b* ((kind (rustc100-stmt->kind stmt)))
    (rustc100-stmt-kind-case
     kind
     :mac-call (change-rustc100-stmt
                stmt
                :kind (rustc100-stmt-kind-mac-call
                       (change-rustc100-mac-call-stmt
                        kind.a0
                        :style (rustc100-mac-stmt-style-semicolon))))
     :otherwise (rustc100-stmt-fix stmt))))

(define rustc100-binding-mode-of ((ref booleanp) (mut booleanp))
  :returns (mode rustc100-binding-modep)
  :short "rustc's binding mode of whether @('ref') and @('mut') are written."
  :long
  (xdoc::topstring
   (xdoc::p
    "With @('ref'), @('mut') is the mutability of the reference;
     without it, @('mut') is the mutability of the binding."))
  (make-rustc100-binding-mode :a0 (if ref
                                      (rustc100-by-ref-yes (rustc100-pinnedness-not)
                                                           (rustc100-mutability-of mut))
                                    (rustc100-by-ref-no))
                              :a1 (rustc100-mutability-of (and mut (not ref)))))

(define rustc100-literal-maybe-minus ((negative booleanp)
                                      (lit rustc100-litp)
                                      (span rustc100-spanp))
  :returns (expr rustc100-exprp)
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
  (b* ((lit-expr (rustc100-expr-of-kind (rustc100-expr-kind-lit lit)
                                        (if negative (rustc100-span-none) span))))
    (if negative
        (rustc100-expr-of-kind (rustc100-expr-kind-unary (rustc100-un-op-neg) lit-expr)
                               span)
      lit-expr)))

(define rustc100-range-pat ((lower rustc100-expr-optionp)
                            (upper rustc100-expr-optionp)
                            (end rustc100-range-endp)
                            (span rustc100-spanp))
  :returns (pat rustc100-patp)
  :short "rustc's range pattern of its bounds and of the kind of its end."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of the end is that of the token
     @('..'), @('..='), or @('...'),
     which is not a node of ours."))
  (rustc100-pat-of-kind
   (rustc100-pat-kind-range lower
                            upper
                            (make-rustc100-spanned-range-end :node end
                                                             :span (rustc100-span-none)))
   span))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines abstract-syntax-to-rustc100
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

  (define type-to-rustc100 ((x typep))
    :returns (mv erp (ty rustc100-typ))
    :short "Map a type to a type of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A type path is rustc's path without a qualified self type,
       and a qualified path in a type is rustc's path with one
       (see @(tsee qualified-path-type-to-rustc100)).
       A reference type written with @('&&') is two references of rustc:
       the outer one without lifetime and without @('mut'),
       the inner one with those of ours.
       The parameters of a function pointer type are
       its self parameter, if any, and its other parameters.
       The first bound of a trait object without @('dyn')
       may lose its parentheses
       (see @(tsee rustc100-unparen-first-bound)).
       rustc 1.100.0 has no @('typeof') type
       (see @(see version-restrictions))."))
    (b* (((reterr) (irr-rustc100-ty)))
      (type-case
       x
       :parenthesized-type
       (b* (((erp ty) (type-to-rustc100 x.type)))
         (retok (rustc100-ty-of-kind (rustc100-ty-kind-paren ty)
                                     (node-info-to-rustc100 x.info))))
       :impl-trait-type
       (b* (((erp bounds) (type-param-bounds-to-rustc100 x.bounds)))
         (retok (rustc100-ty-of-kind (rustc100-ty-kind-impl-trait bounds)
                                     (node-info-to-rustc100 x.info))))
       :trait-object-type
       (b* (((erp bounds) (type-param-bounds-to-rustc100 x.bounds))
            (ours (type-param-bounds->bounds x.bounds))
            (bounds (if (and (not x.dyn)
                             (consp ours)
                             (type-param-bound-paren-modified-p (car ours)))
                        (rustc100-unparen-first-bound bounds)
                      bounds)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-trait-object
                  bounds
                  (if x.dyn
                      (rustc100-trait-object-syntax-dyn)
                    (rustc100-trait-object-syntax-none)))
                 (node-info-to-rustc100 x.info))))
       :type-path
       (b* (((erp path) (type-path-to-rustc100 x.path)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-path (rustc100-q-self-option-none) path)
                 (rustc100-path->span path))))
       :tuple-type
       (b* (((erp elements) (type-list-to-rustc100 x.elements)))
         (retok (rustc100-ty-of-kind (rustc100-ty-kind-tup elements)
                                     (node-info-to-rustc100 x.info))))
       :never-type
       (retok (rustc100-ty-of-kind (rustc100-ty-kind-never)
                                   (node-info-to-rustc100 x.info)))
       :raw-pointer-type
       (b* (((erp ty) (type-to-rustc100 x.type)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-ptr
                  (make-rustc100-mut-ty :ty ty :mutbl (rustc100-mutability-of x.mut)))
                 (node-info-to-rustc100 x.info))))
       :reference-type
       (b* (((erp lifetime) (lifetime-option-to-rustc100 x.lifetime))
            ((erp ty) (type-to-rustc100 x.type))
            (span (node-info-to-rustc100 x.info))
            (kind (rustc100-ty-kind-ref
                   lifetime
                   (make-rustc100-mut-ty :ty ty
                                         :mutbl (rustc100-mutability-of x.mut))))
            ((unless x.and-and) (retok (rustc100-ty-of-kind kind span)))
            (inner (rustc100-ty-of-kind kind (rustc100-span-none))))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-ref
                  (rustc100-lifetime-option-none)
                  (make-rustc100-mut-ty :ty inner :mutbl (rustc100-mutability-not)))
                 span)))
       :array-type
       (b* (((erp ty) (type-to-rustc100 x.type))
            ((erp length) (expression-to-rustc100 x.length)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-array ty (make-rustc100-anon-const :value length))
                 (node-info-to-rustc100 x.info))))
       :slice-type
       (b* (((erp ty) (type-to-rustc100 x.type)))
         (retok (rustc100-ty-of-kind (rustc100-ty-kind-slice ty)
                                     (node-info-to-rustc100 x.info))))
       :inferred-type
       (retok (rustc100-ty-of-kind (rustc100-ty-kind-infer)
                                   (node-info-to-rustc100 x.info)))
       :qualified-path-in-type
       (b* (((erp qself prefix)
             (qualified-path-type-to-rustc100 x.qualified-path-type))
            ((erp segments) (type-path-segment-list-to-rustc100 x.segments))
            (span (node-info-to-rustc100 x.info)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-path
                  (rustc100-q-self-option-some qself)
                  (make-rustc100-path :span span
                                      :segments (append prefix segments)))
                 span)))
       :bare-function-type
       (b* (((erp params) (generic-params-option-to-rustc100 x.for-lifetimes))
            ((erp safety ext) (function-type-qualifiers-to-rustc100 x.qualifiers))
            ((erp self) (self-param-option-to-rustc100 x.self-param))
            ((erp inputs) (function-param-list-to-rustc100 x.parameters))
            ((erp output) (type-option-to-rustc100 x.return-type)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-fn-ptr
                  (make-rustc100-fn-ptr-ty
                   :safety safety
                   :ext ext
                   :generic-params params
                   :decl (make-rustc100-fn-decl
                          :inputs (append self inputs)
                          :output (rustc100-fn-ret-ty-of output))
                   :decl-span (rustc100-span-none)))
                 (node-info-to-rustc100 x.info))))
       :macro-invocation
       (b* (((erp mac) (macro-invocation-to-rustc100 x.invocation)))
         (retok (rustc100-ty-of-kind
                 (rustc100-ty-kind-mac-call mac)
                 (node-info-to-rustc100 (macro-invocation->info x.invocation)))))
       :typeof-type
       (reterr (list :restricted :typeof-type))))
    :measure (type-count x))

  (define type-list-to-rustc100 ((x type-listp))
    :returns (mv erp (tys rustc100-ty-listp))
    :short "Map types to types of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp ty) (type-to-rustc100 (car x)))
         ((erp tys) (type-list-to-rustc100 (cdr x))))
      (retok (cons ty tys)))
    :measure (type-list-count x))

  (define type-option-to-rustc100 ((x type-optionp))
    :returns (mv erp (ty rustc100-ty-optionp))
    :short "Map an optional type to an optional type of rustc."
    (b* (((reterr) (rustc100-ty-option-none)))
      (type-option-case
       x
       :none (retok (rustc100-ty-option-none))
       :some (b* (((erp ty) (type-to-rustc100 x.val)))
               (retok (rustc100-ty-option-some ty)))))
    :measure (type-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Paths.

  (define path-in-expression-to-rustc100 ((x path-in-expressionp))
    :returns (mv erp (path rustc100-pathp))
    :short "Map a path in an expression to a path of rustc."
    (b* (((reterr) (irr-rustc100-path))
         ((path-in-expression x) x)
         ((erp segments) (path-expr-segment-list-to-rustc100 x.segments)))
      (retok (make-rustc100-path
              :span (node-info-to-rustc100 x.info)
              :segments (if x.leading-colons
                            (cons (rustc100-path-root-segment) segments)
                          segments))))
    :measure (path-in-expression-count x))

  (define path-expr-segment-to-rustc100 ((x path-expr-segmentp))
    :returns (mv erp (segment rustc100-path-segmentp))
    :short "Map a segment of a path in an expression
            to a segment of rustc's path."
    (b* (((reterr) (irr-rustc100-path-segment))
         ((path-expr-segment x) x)
         ((erp ident) (path-ident-segment-to-rustc100 x.ident))
         ((erp angle) (generic-args-option-to-rustc100 x.generic-args))
         ((erp paren) (type-path-fn-option-to-rustc100 x.type-path-fn))
         ((erp args) (rustc100-segment-args angle paren)))
      (retok (make-rustc100-path-segment :ident ident :args args)))
    :measure (path-expr-segment-count x))

  (define path-expr-segment-list-to-rustc100 ((x path-expr-segment-listp))
    :returns (mv erp (segments rustc100-path-segment-listp))
    :short "Map segments of a path in an expression
            to segments of rustc's path."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp segment) (path-expr-segment-to-rustc100 (car x)))
         ((erp segments) (path-expr-segment-list-to-rustc100 (cdr x))))
      (retok (cons segment segments)))
    :measure (path-expr-segment-list-count x))

  (define path-expression-to-rustc100 ((x path-expressionp))
    :returns (mv erp
                 (qself rustc100-q-self-optionp)
                 (path rustc100-pathp))
    :short "Map a path expression to rustc's optional qualified self type
            and path."
    (b* (((reterr) (rustc100-q-self-option-none) (irr-rustc100-path)))
      (path-expression-case
       x
       :path-in-expression
       (b* (((erp path) (path-in-expression-to-rustc100 x.path)))
         (retok (rustc100-q-self-option-none) path))
       :qualified-path-in-expression
       (b* (((erp qself prefix)
             (qualified-path-type-to-rustc100 x.qualified-path-type))
            ((erp segments) (path-expr-segment-list-to-rustc100 x.segments)))
         (retok (rustc100-q-self-option-some qself)
                (make-rustc100-path
                 :span (node-info-to-rustc100 x.info)
                 :segments (append prefix segments))))))
    :measure (path-expression-count x))

  (define qualified-path-type-to-rustc100 ((x qualified-path-typep))
    :returns (mv erp
                 (qself rustc100-q-selfp)
                 (prefix rustc100-path-segment-listp))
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
    (b* (((reterr) (irr-rustc100-q-self) nil)
         ((qualified-path-type x) x)
         ((erp ty) (type-to-rustc100 x.type))
         ((erp trait) (type-path-option-to-rustc100 x.trait))
         (prefix (rustc100-path->segments trait)))
      (retok (make-rustc100-q-self :ty ty
                                   :path-span (rustc100-path->span trait)
                                   :position (len prefix))
             prefix))
    :measure (qualified-path-type-count x))

  (define type-path-to-rustc100 ((x type-pathp))
    :returns (mv erp (path rustc100-pathp))
    :short "Map a type path to a path of rustc."
    (b* (((reterr) (irr-rustc100-path))
         ((type-path x) x)
         ((erp segments) (type-path-segment-list-to-rustc100 x.segments)))
      (retok (make-rustc100-path
              :span (node-info-to-rustc100 x.info)
              :segments (if x.leading-colons
                            (cons (rustc100-path-root-segment) segments)
                          segments))))
    :measure (type-path-count x))

  (define type-path-option-to-rustc100 ((x type-path-optionp))
    :returns (mv erp (path rustc100-pathp))
    :short "Map an optional type path to a path of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "No path is the path without segments,
       which is what rustc's parser makes
       for a qualified path type without @('as')."))
    (b* (((reterr) (irr-rustc100-path)))
      (type-path-option-case
       x
       :none (retok (make-rustc100-path :span (rustc100-span-none)
                                        :segments nil))
       :some (type-path-to-rustc100 x.val)))
    :measure (type-path-option-count x))

  (define type-path-segment-to-rustc100 ((x type-path-segmentp))
    :returns (mv erp (segment rustc100-path-segmentp))
    :short "Map a segment of a type path to a segment of rustc's path."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc does not record whether @('::') comes before the arguments."))
    (b* (((reterr) (irr-rustc100-path-segment))
         ((type-path-segment x) x)
         ((erp ident) (path-ident-segment-to-rustc100 x.ident))
         ((erp angle) (generic-args-option-to-rustc100 x.generic-args))
         ((erp paren) (type-path-fn-option-to-rustc100 x.type-path-fn))
         ((erp args) (rustc100-segment-args angle paren)))
      (retok (make-rustc100-path-segment :ident ident :args args)))
    :measure (type-path-segment-count x))

  (define type-path-segment-list-to-rustc100 ((x type-path-segment-listp))
    :returns (mv erp (segments rustc100-path-segment-listp))
    :short "Map segments of a type path to segments of rustc's path."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp segment) (type-path-segment-to-rustc100 (car x)))
         ((erp segments) (type-path-segment-list-to-rustc100 (cdr x))))
      (retok (cons segment segments)))
    :measure (type-path-segment-list-count x))

  (define type-path-fn-to-rustc100 ((x type-path-fnp))
    :returns (mv erp (args rustc100-parenthesized-argsp))
    :short "Map the function arguments of a segment
            to rustc's parenthesized arguments."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's inputs are parameters without names
       (see @(tsee rustc100-ty-list-to-unnamed-params)).
       The span of the inputs between the parentheses
       is not the span of a node of ours."))
    (b* (((reterr) (irr-rustc100-parenthesized-args))
         ((type-path-fn x) x)
         ((erp inputs) (type-list-to-rustc100 x.inputs))
         ((erp output) (type-option-to-rustc100 x.output)))
      (retok (make-rustc100-parenthesized-args
              :span (node-info-to-rustc100 x.info)
              :inputs (rustc100-ty-list-to-unnamed-params inputs)
              :inputs-span (rustc100-span-none)
              :output (rustc100-fn-ret-ty-of output))))
    :measure (type-path-fn-count x))

  (define type-path-fn-option-to-rustc100 ((x type-path-fn-optionp))
    :returns (mv erp (args rustc100-generic-args-optionp))
    :short "Map optional function arguments of a segment
            to rustc's optional generic arguments."
    (b* (((reterr) (rustc100-generic-args-option-none)))
      (type-path-fn-option-case
       x
       :none (retok (rustc100-generic-args-option-none))
       :some (b* (((erp args) (type-path-fn-to-rustc100 x.val)))
               (retok (rustc100-generic-args-option-some
                       (rustc100-generic-args-parenthesized args))))))
    :measure (type-path-fn-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic arguments.

  (define generic-args-to-rustc100 ((x generic-argsp))
    :returns (mv erp (args rustc100-angle-bracketed-argsp))
    :short "Map generic arguments to rustc's angle-bracketed arguments."
    (b* (((reterr) (irr-rustc100-angle-bracketed-args))
         ((generic-args x) x)
         ((erp args) (generic-arg-list-to-rustc100 x.args)))
      (retok (make-rustc100-angle-bracketed-args :span (node-info-to-rustc100 x.info)
                                                 :args args)))
    :measure (generic-args-count x))

  (define generic-args-option-to-rustc100 ((x generic-args-optionp))
    :returns (mv erp (args rustc100-generic-args-optionp))
    :short "Map optional generic arguments
            to rustc's optional generic arguments."
    (b* (((reterr) (rustc100-generic-args-option-none)))
      (generic-args-option-case
       x
       :none (retok (rustc100-generic-args-option-none))
       :some (b* (((erp args) (generic-args-to-rustc100 x.val)))
               (retok (rustc100-generic-args-option-some
                       (rustc100-generic-args-angle-bracketed args))))))
    :measure (generic-args-option-count x))

  (define generic-arg-to-rustc100 ((x generic-argp))
    :returns (mv erp (arg rustc100-angle-bracketed-argp))
    :short "Map a generic argument to rustc's angle-bracketed argument."
    :long
    (xdoc::topstring
     (xdoc::p
      "A binding or a bound is a constraint of rustc,
       with the identifier and the arguments of our segment."))
    (b* (((reterr) (irr-rustc100-angle-bracketed-arg)))
      (generic-arg-case
       x
       :lifetime
       (b* (((erp lifetime) (lifetime-to-rustc100 x.lifetime)))
         (retok (rustc100-angle-bracketed-arg-arg
                 (rustc100-generic-arg-lifetime lifetime))))
       :type
       (b* (((erp ty) (type-to-rustc100 x.type)))
         (retok (rustc100-angle-bracketed-arg-arg (rustc100-generic-arg-type ty))))
       :generic-args-const
       (b* (((erp expr) (expression-to-rustc100 x.expression)))
         (retok (rustc100-angle-bracketed-arg-arg
                 (rustc100-generic-arg-const
                  (make-rustc100-anon-const :value expr)))))
       :generic-args-binding
       (b* (((erp segment) (type-path-segment-to-rustc100 x.segment))
            ((erp ty) (type-to-rustc100 x.type)))
         (retok (rustc100-angle-bracketed-arg-constraint
                 (make-rustc100-assoc-item-constraint
                  :ident (rustc100-path-segment->ident segment)
                  :gen-args (rustc100-path-segment->args segment)
                  :kind (make-rustc100-assoc-item-constraint-kind-equality
                         :term (rustc100-term-ty ty))
                  :span (node-info-to-rustc100 x.info)))))
       :generic-args-bounds
       (b* (((erp segment) (type-path-segment-to-rustc100 x.segment))
            ((erp bounds) (type-param-bounds-to-rustc100 x.bounds)))
         (retok (rustc100-angle-bracketed-arg-constraint
                 (make-rustc100-assoc-item-constraint
                  :ident (rustc100-path-segment->ident segment)
                  :gen-args (rustc100-path-segment->args segment)
                  :kind (make-rustc100-assoc-item-constraint-kind-bound
                         :bounds bounds)
                  :span (node-info-to-rustc100 x.info)))))))
    :measure (generic-arg-count x))

  (define generic-arg-list-to-rustc100 ((x generic-arg-listp))
    :returns (mv erp (args rustc100-angle-bracketed-arg-listp))
    :short "Map generic arguments to rustc's angle-bracketed arguments."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp arg) (generic-arg-to-rustc100 (car x)))
         ((erp args) (generic-arg-list-to-rustc100 (cdr x))))
      (retok (cons arg args)))
    :measure (generic-arg-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Trait bounds.

  (define type-param-bounds-to-rustc100 ((x type-param-boundsp))
    :returns (mv erp (bounds rustc100-generic-bound-listp))
    :short "Map type parameter bounds to rustc's bounds."
    (type-param-bound-list-to-rustc100 (type-param-bounds->bounds x))
    :measure (type-param-bounds-count x))

  (define type-param-bounds-option-to-rustc100 ((x type-param-bounds-optionp))
    :returns (mv erp (bounds rustc100-generic-bound-listp))
    :short "Map optional type parameter bounds to rustc's bounds."
    :long
    (xdoc::topstring
     (xdoc::p
      "Bounds that are absent, and bounds without elements,
       are both no bounds;
       the generic parameter says whether the colon is there
       (see @(tsee generic-param-to-rustc100))."))
    (b* (((reterr) nil))
      (type-param-bounds-option-case
       x
       :none (retok nil)
       :some (type-param-bounds-to-rustc100 x.val)))
    :measure (type-param-bounds-option-count x))

  (define type-param-bound-to-rustc100 ((x type-param-boundp))
    :returns (mv erp (bound rustc100-generic-boundp))
    :short "Map a type parameter bound to a bound of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A trait bound has the parameters after @('for') and the modifiers,
       of which only @('?') is not the syntax of an unstable feature,
       and says whether it is in parentheses.
       rustc does not record the parentheses of a @('use') bound."))
    (b* (((reterr) (irr-rustc100-generic-bound)))
      (type-param-bound-case
       x
       :lifetime
       (b* (((erp lifetime) (lifetime-to-rustc100 x.lifetime)))
         (retok (rustc100-generic-bound-outlives lifetime)))
       :trait-bound
       (b* (((erp params) (generic-params-option-to-rustc100 x.for-lifetimes))
            ((erp path) (type-path-to-rustc100 x.path)))
         (retok (rustc100-generic-bound-trait
                 (make-rustc100-poly-trait-ref
                  :bound-generic-params params
                  :modifiers (make-rustc100-trait-bound-modifiers
                              :constness (rustc100-bound-constness-never)
                              :asyncness (rustc100-bound-asyncness-normal)
                              :polarity (if x.maybe
                                            (rustc100-bound-polarity-maybe
                                             (rustc100-span-none))
                                          (rustc100-bound-polarity-positive)))
                  :trait-ref (make-rustc100-trait-ref :path path)
                  :span (node-info-to-rustc100 x.info)
                  :parens (if x.paren
                              (rustc100-parens-yes)
                            (rustc100-parens-no))))))
       :use-bound
       (b* (((erp args) (use-bound-generic-arg-list-to-rustc100 x.args)))
         (retok (rustc100-generic-bound-use args (node-info-to-rustc100 x.info))))))
    :measure (type-param-bound-count x))

  (define type-param-bound-list-to-rustc100 ((x type-param-bound-listp))
    :returns (mv erp (bounds rustc100-generic-bound-listp))
    :short "Map type parameter bounds to bounds of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp bound) (type-param-bound-to-rustc100 (car x)))
         ((erp bounds) (type-param-bound-list-to-rustc100 (cdr x))))
      (retok (cons bound bounds)))
    :measure (type-param-bound-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Generic parameters.

  (define generic-params-to-rustc100 ((x generic-paramsp))
    :returns (mv erp (params rustc100-generic-param-listp))
    :short "Map generic parameters to rustc's generic parameters."
    (generic-param-list-to-rustc100 (generic-params->params x))
    :measure (generic-params-count x))

  (define generic-params-option-to-rustc100 ((x generic-params-optionp))
    :returns (mv erp (params rustc100-generic-param-listp))
    :short "Map optional generic parameters to rustc's generic parameters."
    (b* (((reterr) nil))
      (generic-params-option-case
       x
       :none (retok nil)
       :some (generic-params-to-rustc100 x.val)))
    :measure (generic-params-option-count x))

  (define generic-param-to-rustc100 ((x generic-paramp))
    :returns (mv erp (param rustc100-generic-paramp))
    :short "Map a generic parameter to a generic parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parameter records the span of the colon
       of a lifetime or type parameter that has one,
       which no node of ours has.
       A const parameter has no bounds and no colon of this kind
       in rustc's parameter;
       its kind has the span of the parameter,
       from @('const') to the end of its type or of its default."))
    (b* (((reterr) (irr-rustc100-generic-param)))
      (generic-param-case
       x
       :lifetime-param
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lifetime) (lifetime-to-rustc100 x.lifetime))
            ((erp bounds) (lifetime-bounds-option-to-rustc100 x.bounds)))
         (retok (make-rustc100-generic-param
                 :ident (rustc100-lifetime->ident lifetime)
                 :attrs attrs
                 :bounds bounds
                 :kind (rustc100-generic-param-kind-lifetime)
                 :colon-span (if x.bounds
                                 (rustc100-span-option-some (rustc100-span-none))
                               (rustc100-span-option-none)))))
       :type-param
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp bounds) (type-param-bounds-option-to-rustc100 x.bounds))
            ((erp default) (type-option-to-rustc100 x.default)))
         (retok (make-rustc100-generic-param
                 :ident ident
                 :attrs attrs
                 :bounds bounds
                 :kind (make-rustc100-generic-param-kind-type :default default)
                 :colon-span (if x.bounds
                                 (rustc100-span-option-some (rustc100-span-none))
                               (rustc100-span-option-none)))))
       :const-param
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp ty) (type-to-rustc100 x.type))
            ((erp default) (expression-option-to-rustc100 x.default)))
         (retok (make-rustc100-generic-param
                 :ident ident
                 :attrs attrs
                 :bounds nil
                 :kind (make-rustc100-generic-param-kind-const
                        :ty ty
                        :span (node-info-to-rustc100 x.info)
                        :default (rustc100-anon-const-option-of default))
                 :colon-span (rustc100-span-option-none))))))
    :measure (generic-param-count x))

  (define generic-param-list-to-rustc100 ((x generic-param-listp))
    :returns (mv erp (params rustc100-generic-param-listp))
    :short "Map generic parameters to generic parameters of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp param) (generic-param-to-rustc100 (car x)))
         ((erp params) (generic-param-list-to-rustc100 (cdr x))))
      (retok (cons param params)))
    :measure (generic-param-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Parameters.

  (define function-param-to-rustc100 ((x function-paramp))
    :returns (mv erp (param rustc100-paramp))
    :short "Map a function parameter to a parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "@('...') is the type @(':c-var-args') of rustc,
       whose span is not that of a node of ours.
       A parameter without a pattern has the pattern
       of @(tsee rustc100-unnamed-param-pat)."))
    (b* (((reterr) (irr-rustc100-param))
         (c-var-args (rustc100-ty-of-kind (rustc100-ty-kind-c-var-args)
                                          (rustc100-span-none))))
      (function-param-case
       x
       :function-param-pattern
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp pat) (pattern-no-top-alt-to-rustc100 x.pattern))
            ((erp ty) (type-option-to-rustc100 x.type)))
         (retok (make-rustc100-param
                 :attrs attrs
                 :ty (rustc100-ty-option-case ty
                                              :none c-var-args
                                              :some ty.value)
                 :pat pat
                 :span (param-span-to-rustc100 x.attrs x.info))))
       :variadic
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs)))
         (retok (make-rustc100-param :attrs attrs
                                     :ty c-var-args
                                     :pat (rustc100-unnamed-param-pat)
                                     :span (param-span-to-rustc100 x.attrs x.info))))
       :type
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ty) (type-to-rustc100 x.type)))
         (retok (make-rustc100-param
                 :attrs attrs
                 :ty ty
                 :pat (rustc100-unnamed-param-pat)
                 :span (param-span-to-rustc100 x.attrs x.info))))))
    :measure (function-param-count x))

  (define function-param-list-to-rustc100 ((x function-param-listp))
    :returns (mv erp (params rustc100-param-listp))
    :short "Map function parameters to parameters of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp param) (function-param-to-rustc100 (car x)))
         ((erp params) (function-param-list-to-rustc100 (cdr x))))
      (retok (cons param params)))
    :measure (function-param-list-count x))

  (define self-param-to-rustc100 ((x self-paramp))
    :returns (mv erp (param rustc100-paramp))
    :short "Map a self parameter to a parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "In rustc, a self parameter is an ordinary parameter
       whose pattern is the identifier @('self')
       (see @(tsee rustc100-self-param-pat))
       and whose type is @(':implicit-self'),
       a reference to it for @('&self'),
       or the type written after the colon
       (note N8 of the table of rules).
       With @('&'), @('mut') is the mutability of the reference;
       otherwise it is the mutability of the binding."))
    (b* (((reterr) (irr-rustc100-param)))
      (self-param-case
       x
       :shorthand-self
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lifetime) (lifetime-option-to-rustc100 x.lifetime))
            (self-ty (rustc100-ty-of-kind (rustc100-ty-kind-implicit-self)
                                          (rustc100-span-none)))
            (ty (if x.reference
                    (rustc100-ty-of-kind
                     (rustc100-ty-kind-ref
                      lifetime
                      (make-rustc100-mut-ty :ty self-ty
                                            :mutbl (rustc100-mutability-of x.mut)))
                     (rustc100-span-none))
                  self-ty)))
         (retok (make-rustc100-param
                 :attrs attrs
                 :ty ty
                 :pat (rustc100-self-param-pat (and x.mut (not x.reference)))
                 :span (node-info-to-rustc100 x.info))))
       :typed-self
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ty) (type-to-rustc100 x.type)))
         (retok (make-rustc100-param :attrs attrs
                                     :ty ty
                                     :pat (rustc100-self-param-pat x.mut)
                                     :span (node-info-to-rustc100 x.info))))))
    :measure (self-param-count x))

  (define self-param-option-to-rustc100 ((x self-param-optionp))
    :returns (mv erp (params rustc100-param-listp))
    :short "Map an optional self parameter to rustc's parameters:
            none, or the one of the self parameter."
    (b* (((reterr) nil))
      (self-param-option-case
       x
       :none (retok nil)
       :some (b* (((erp param) (self-param-to-rustc100 x.val)))
               (retok (list param)))))
    :measure (self-param-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Expressions.

  (define expression-to-rustc100 ((x expressionp))
    :returns (mv erp (expr rustc100-exprp))
    :short "Map an expression to an expression of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "Where it is more than a renaming (checked in rustc's @('expr.rs')):
       a borrow written with @('&&') is two borrows (note N2),
       the outer one a reference without @('mut');
       the operators of binary expressions are rustc's binary operators,
       and those of compound assignments rustc's operators of assignment
       (see @(tsee arithmetic-or-logical-operator-to-rustc100-assign-op)),
       whose span is that of the token, not a node of ours,
       as are the spans of @('='), @('await'), and the brackets of an index;
       a tuple index after @('.') is a field
       named by the text of its literal (see @(tsee tuple-index-to-rustc100-ident));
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
       they are node information (see @(see rustc100-abstract-syntax-erasure)),
       and the mapping gives none."))
    (b* (((reterr) (irr-rustc100-expr)))
      (expression-case
       x
       :literal-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lit) (literal-to-rustc100 x.literal)))
         (retok (rustc100-expr-of (rustc100-expr-kind-lit lit)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :path-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp qself path) (path-expression-to-rustc100 x.path)))
         (retok (rustc100-expr-of (rustc100-expr-kind-path qself path)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :borrow-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression))
            (kind (rustc100-expr-kind-addr-of (if x.raw
                                                  (rustc100-borrow-kind-raw)
                                                (rustc100-borrow-kind-ref))
                                              (rustc100-mutability-of x.mut)
                                              operand))
            ((unless x.and-and)
             (retok (rustc100-expr-of kind (node-info-to-rustc100 x.info) attrs))))
         (retok (rustc100-expr-of
                 (rustc100-expr-kind-addr-of (rustc100-borrow-kind-ref)
                                             (rustc100-mutability-not)
                                             (rustc100-expr-of-kind kind
                                                                    (rustc100-span-none)))
                 (node-info-to-rustc100 x.info)
                 attrs)))
       :dereference-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-unary (rustc100-un-op-deref) operand)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :error-propagation-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-try operand)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :negation-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-unary
                                   (negation-operator-case x.operator
                                                           :neg (rustc100-un-op-neg)
                                                           :not (rustc100-un-op-not))
                                   operand)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :arithmetic-or-logical-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp left) (expression-to-rustc100 x.left))
            ((erp right) (expression-to-rustc100 x.right)))
         (retok (rustc100-expr-of (rustc100-expr-kind-binary
                                   (rustc100-bin-op-of
                                    (arithmetic-or-logical-operator-to-rustc100
                                     x.operator))
                                   left
                                   right)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :comparison-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp left) (expression-to-rustc100 x.left))
            ((erp right) (expression-to-rustc100 x.right)))
         (retok (rustc100-expr-of (rustc100-expr-kind-binary
                                   (rustc100-bin-op-of
                                    (comparison-operator-to-rustc100 x.operator))
                                   left
                                   right)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :lazy-boolean-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp left) (expression-to-rustc100 x.left))
            ((erp right) (expression-to-rustc100 x.right)))
         (retok (rustc100-expr-of (rustc100-expr-kind-binary
                                   (rustc100-bin-op-of
                                    (lazy-boolean-operator-to-rustc100 x.operator))
                                   left
                                   right)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :type-cast-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression))
            ((erp ty) (type-to-rustc100 x.type)))
         (retok (rustc100-expr-of (rustc100-expr-kind-cast operand ty)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :assignment-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp left) (expression-to-rustc100 x.left))
            ((erp right) (expression-to-rustc100 x.right)))
         (retok (rustc100-expr-of (rustc100-expr-kind-assign left
                                                             right
                                                             (rustc100-span-none))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :compound-assignment-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp left) (expression-to-rustc100 x.left))
            ((erp right) (expression-to-rustc100 x.right)))
         (retok (rustc100-expr-of (rustc100-expr-kind-assign-op
                                   (arithmetic-or-logical-operator-to-rustc100-assign-op
                                    x.operator)
                                   left
                                   right)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :grouped-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-paren operand)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :array-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp kind) (array-elements-option-to-rustc100 x.elements)))
         (retok (rustc100-expr-of kind (node-info-to-rustc100 x.info) attrs)))
       :await-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-await operand (rustc100-span-none))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :index-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression))
            ((erp index) (expression-to-rustc100 x.index)))
         (retok (rustc100-expr-of (rustc100-expr-kind-index operand
                                                            index
                                                            (rustc100-span-none))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :tuple-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp elements) (expression-list-to-rustc100 x.elements)))
         (retok (rustc100-expr-of (rustc100-expr-kind-tup elements)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :tuple-indexing-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression))
            ((erp ident) (tuple-index-to-rustc100-ident x.index)))
         (retok (rustc100-expr-of (rustc100-expr-kind-field operand ident)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :struct-expr-struct
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp path) (path-in-expression-to-rustc100 x.path))
            ((erp fields) (struct-expr-field-list-to-rustc100 x.fields))
            ((erp base) (expression-option-to-rustc100 x.base))
            (rest (rustc100-expr-option-case
                   base
                   :some (rustc100-struct-rest-base base.value)
                   :none (if x.et-cetera
                             (rustc100-struct-rest-rest (rustc100-span-none))
                           (rustc100-struct-rest-none)))))
         (retok (rustc100-expr-of (rustc100-expr-kind-struct
                                   (make-rustc100-struct-expr
                                    :qself (rustc100-q-self-option-none)
                                    :path path
                                    :fields fields
                                    :rest rest))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :call-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp function) (expression-to-rustc100 x.function))
            ((erp arguments) (expression-list-to-rustc100 x.arguments)))
         (retok (rustc100-expr-of (rustc100-expr-kind-call function arguments)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :method-call-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp receiver) (expression-to-rustc100 x.receiver))
            ((erp segment) (path-expr-segment-to-rustc100 x.segment))
            ((erp arguments) (expression-list-to-rustc100 x.arguments)))
         (retok (rustc100-expr-of (rustc100-expr-kind-method-call
                                   (make-rustc100-method-call :seg segment
                                                              :receiver receiver
                                                              :args arguments
                                                              :span (rustc100-span-none)))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :field-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-to-rustc100 x.expression))
            ((erp ident) (path-ident-segment-to-rustc100 x.name)))
         (retok (rustc100-expr-of (rustc100-expr-kind-field operand ident)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :closure-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp params) (closure-param-list-to-rustc100 x.parameters))
            ((erp output) (type-option-to-rustc100 x.return-type))
            ((erp body) (expression-to-rustc100 x.body)))
         (retok (rustc100-expr-of
                 (rustc100-expr-kind-closure
                  (make-rustc100-closure
                   :binder (rustc100-closure-binder-not-present)
                   :capture-clause (if x.move
                                       (rustc100-capture-by-value (rustc100-span-none))
                                     (rustc100-capture-by-ref))
                   :constness (rustc100-const-no)
                   :coroutine-marker (rustc100-coroutine-marker-of x.async)
                   :movability (rustc100-movability-movable)
                   :fn-decl (make-rustc100-fn-decl
                             :inputs params
                             :output (rustc100-fn-ret-ty-of output))
                   :body body
                   :fn-decl-span (rustc100-span-none)
                   :fn-arg-span (rustc100-span-none)))
                 (node-info-to-rustc100 x.info)
                 attrs)))
       :async-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-gen
                                   (if x.move
                                       (rustc100-capture-by-value (rustc100-span-none))
                                     (rustc100-capture-by-ref))
                                   block
                                   (rustc100-coroutine-kind-async)
                                   (rustc100-span-none))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :continue-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp label) (lifetime-option-to-rustc100-label x.label)))
         (retok (rustc100-expr-of (rustc100-expr-kind-continue label)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :break-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp label) (lifetime-option-to-rustc100-label x.label))
            ((erp operand) (expression-option-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-break label operand)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :range-expr
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lower) (expression-to-rustc100 x.lower))
            ((erp upper) (expression-to-rustc100 x.upper)))
         (retok (rustc100-expr-of (rustc100-expr-kind-range
                                   (rustc100-expr-option-some lower)
                                   (rustc100-expr-option-some upper)
                                   (rustc100-range-limits-half-open))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :range-from-expr
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lower) (expression-to-rustc100 x.lower)))
         (retok (rustc100-expr-of (rustc100-expr-kind-range
                                   (rustc100-expr-option-some lower)
                                   (rustc100-expr-option-none)
                                   (rustc100-range-limits-half-open))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :range-to-expr
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp upper) (expression-to-rustc100 x.upper)))
         (retok (rustc100-expr-of (rustc100-expr-kind-range
                                   (rustc100-expr-option-none)
                                   (rustc100-expr-option-some upper)
                                   (rustc100-range-limits-half-open))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :range-full-expr
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs)))
         (retok (rustc100-expr-of (rustc100-expr-kind-range
                                   (rustc100-expr-option-none)
                                   (rustc100-expr-option-none)
                                   (rustc100-range-limits-half-open))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :range-inclusive-expr
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lower) (expression-to-rustc100 x.lower))
            ((erp upper) (expression-to-rustc100 x.upper)))
         (retok (rustc100-expr-of (rustc100-expr-kind-range
                                   (rustc100-expr-option-some lower)
                                   (rustc100-expr-option-some upper)
                                   (rustc100-range-limits-closed))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :range-to-inclusive-expr
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp upper) (expression-to-rustc100 x.upper)))
         (retok (rustc100-expr-of (rustc100-expr-kind-range
                                   (rustc100-expr-option-none)
                                   (rustc100-expr-option-some upper)
                                   (rustc100-range-limits-closed))
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :return-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp operand) (expression-option-to-rustc100 x.expression)))
         (retok (rustc100-expr-of (rustc100-expr-kind-ret operand)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :underscore-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs)))
         (retok (rustc100-expr-of (rustc100-expr-kind-underscore)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :macro-invocation
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp mac) (macro-invocation-to-rustc100 x.invocation)))
         (retok (rustc100-expr-of (rustc100-expr-kind-mac-call mac)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :block-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-block block
                                                            (rustc100-label-option-none))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :const-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-const-block
                                   (make-rustc100-anon-const
                                    :value (rustc100-expr-of-kind
                                            (rustc100-expr-kind-block
                                             block
                                             (rustc100-label-option-none))
                                            (rustc100-block->span block))))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :unsafe-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp block inner)
             (block-expression-to-rustc100 x.block
                                           (rustc100-block-check-mode-unsafe
                                            (rustc100-unsafe-source-user-provided)))))
         (retok (rustc100-expr-of (rustc100-expr-kind-block block
                                                            (rustc100-label-option-none))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :infinite-loop-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp label) (lifetime-option-to-rustc100-label x.label))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-loop block label (rustc100-span-none))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :predicate-loop-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp label) (lifetime-option-to-rustc100-label x.label))
            ((erp condition) (conditions-to-rustc100 x.conditions))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-while condition block label)
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :iterator-loop-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp label) (lifetime-option-to-rustc100-label x.label))
            ((erp pat) (pattern-to-rustc100 x.pattern))
            ((erp iterator) (expression-to-rustc100 x.iterator))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-for-loop
                                   (make-rustc100-for-loop
                                    :pat pat
                                    :iter iterator
                                    :body block
                                    :label label
                                    :kind (rustc100-for-loop-kind-for)))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :label-block-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp lifetime) (lifetime-to-rustc100 x.label))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default))))
         (retok (rustc100-expr-of (rustc100-expr-kind-block
                                   block
                                   (rustc100-label-option-some
                                    (make-rustc100-label
                                     :ident (rustc100-lifetime->ident lifetime))))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))
       :if-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp condition) (conditions-to-rustc100 x.conditions))
            ((erp block inner)
             (block-expression-to-rustc100 x.block (rustc100-block-check-mode-default)))
            ((when inner)
             (reterr (list :ungrammatical :inner-attributes-in-if)))
            ((erp else) (expression-option-to-rustc100 x.else)))
         (retok (rustc100-expr-of (rustc100-expr-kind-if condition block else)
                                  (node-info-to-rustc100 x.info)
                                  attrs)))
       :match-expression
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp scrutinee) (expression-to-rustc100 x.scrutinee))
            ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
            ((erp arms) (match-arm-list-to-rustc100 x.arms)))
         (retok (rustc100-expr-of (rustc100-expr-kind-match scrutinee
                                                            arms
                                                            (rustc100-match-kind-prefix))
                                  (node-info-to-rustc100 x.info)
                                  (append attrs inner))))))
    :measure (expression-count x))

  (define expression-list-to-rustc100 ((x expression-listp))
    :returns (mv erp (exprs rustc100-expr-listp))
    :short "Map expressions to expressions of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp expr) (expression-to-rustc100 (car x)))
         ((erp exprs) (expression-list-to-rustc100 (cdr x))))
      (retok (cons expr exprs)))
    :measure (expression-list-count x))

  (define expression-option-to-rustc100 ((x expression-optionp))
    :returns (mv erp (expr rustc100-expr-optionp))
    :short "Map an optional expression to an optional expression of rustc."
    (b* (((reterr) (rustc100-expr-option-none)))
      (expression-option-case
       x
       :none (retok (rustc100-expr-option-none))
       :some (b* (((erp expr) (expression-to-rustc100 x.val)))
               (retok (rustc100-expr-option-some expr)))))
    :measure (expression-option-count x))

  (define array-elements-option-to-rustc100 ((x array-elements-optionp))
    :returns (mv erp (kind rustc100-expr-kindp))
    :short "Map the optional elements of an array expression
            to the kind of rustc's expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "Elements separated by commas, or none, are an array of rustc;
       a repeat operand and a length operand are rustc's @(':repeat'),
       whose length is an anonymous constant."))
    (b* (((reterr) (irr-rustc100-expr-kind)))
      (array-elements-option-case
       x
       :none (retok (rustc100-expr-kind-array nil))
       :some (array-elements-to-rustc100 x.val)))
    :measure (array-elements-option-count x))

  (define array-elements-to-rustc100 ((x array-elementsp))
    :returns (mv erp (kind rustc100-expr-kindp))
    :short "Map the elements of an array expression
            to the kind of rustc's expression."
    (b* (((reterr) (irr-rustc100-expr-kind)))
      (array-elements-case
       x
       :list (b* (((erp elements) (expression-list-to-rustc100 x.elements)))
               (retok (rustc100-expr-kind-array elements)))
       :repeat (b* (((erp operand) (expression-to-rustc100 x.repeat-operand))
                    ((erp length) (expression-to-rustc100 x.length-operand)))
                 (retok (rustc100-expr-kind-repeat
                         operand
                         (make-rustc100-anon-const :value length))))))
    :measure (array-elements-count x))

  (define struct-expr-field-to-rustc100 ((x struct-expr-fieldp))
    :returns (mv erp (field rustc100-expr-fieldp))
    :short "Map a field of a struct expression
            to a field of rustc's struct expression."
    :long
    (xdoc::topstring
     (xdoc::p
      "In the shorthand, rustc's field has the path of the name
       as its expression, with the span of the name.
       The name of a field that is a tuple index is the text of its literal
       (see @(tsee tuple-index-to-rustc100-ident))."))
    (b* (((reterr) (irr-rustc100-expr-field)))
      (struct-expr-field-case
       x
       :shorthand
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name)))
         (retok (make-rustc100-expr-field
                 :attrs attrs
                 :span (node-info-to-rustc100 x.info)
                 :ident ident
                 :expr (rustc100-expr-of-kind
                        (rustc100-expr-kind-path (rustc100-q-self-option-none)
                                                 (rustc100-path-of-ident ident))
                        (rustc100-ident->span ident))
                 :is-shorthand t)))
       :identifier
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp expr) (expression-to-rustc100 x.expression)))
         (retok (make-rustc100-expr-field :attrs attrs
                                          :span (node-info-to-rustc100 x.info)
                                          :ident ident
                                          :expr expr
                                          :is-shorthand nil)))
       :tuple-index
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (tuple-index-to-rustc100-ident x.index))
            ((erp expr) (expression-to-rustc100 x.expression)))
         (retok (make-rustc100-expr-field :attrs attrs
                                          :span (node-info-to-rustc100 x.info)
                                          :ident ident
                                          :expr expr
                                          :is-shorthand nil)))))
    :measure (struct-expr-field-count x))

  (define struct-expr-field-list-to-rustc100 ((x struct-expr-field-listp))
    :returns (mv erp (fields rustc100-expr-field-listp))
    :short "Map fields of a struct expression
            to fields of rustc's struct expression."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (struct-expr-field-to-rustc100 (car x)))
         ((erp fields) (struct-expr-field-list-to-rustc100 (cdr x))))
      (retok (cons field fields)))
    :measure (struct-expr-field-list-count x))

  (define closure-param-to-rustc100 ((x closure-paramp))
    :returns (mv erp (param rustc100-paramp))
    :short "Map a parameter of a closure to a parameter of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A parameter without a type has the inferred type in rustc,
       which is not a node of ours."))
    (b* (((reterr) (irr-rustc100-param))
         ((closure-param x) x)
         ((erp attrs) (attribute-list-to-rustc100 x.attrs))
         ((erp pat) (pattern-no-top-alt-to-rustc100 x.pattern))
         ((erp ty) (type-option-to-rustc100 x.type)))
      (retok (make-rustc100-param
              :attrs attrs
              :ty (rustc100-ty-option-case
                   ty
                   :none (rustc100-ty-of-kind (rustc100-ty-kind-infer) (rustc100-span-none))
                   :some ty.value)
              :pat pat
              :span (param-span-to-rustc100 x.attrs x.info))))
    :measure (closure-param-count x))

  (define closure-param-list-to-rustc100 ((x closure-param-listp))
    :returns (mv erp (params rustc100-param-listp))
    :short "Map parameters of a closure to parameters of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp param) (closure-param-to-rustc100 (car x)))
         ((erp params) (closure-param-list-to-rustc100 (cdr x))))
      (retok (cons param params)))
    :measure (closure-param-list-count x))

  (define match-arm-to-rustc100 ((x match-armp))
    :returns (mv erp (arm rustc100-armp))
    :short "Map a match arm to an arm of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's arm has an optional body,
       which only an arm with a never pattern, unstable syntax, lacks.
       rustc does not record the comma after the body."))
    (b* (((reterr) (irr-rustc100-arm))
         ((match-arm x) x)
         ((erp attrs) (attribute-list-to-rustc100 x.attrs))
         ((erp pat) (pattern-to-rustc100 x.pattern))
         ((erp guard) (conditions-option-to-rustc100 x.guard))
         ((erp body) (expression-to-rustc100 x.body)))
      (retok (make-rustc100-arm :attrs attrs
                                :pat pat
                                :guard (rustc100-guard-option-of guard)
                                :body (rustc100-expr-option-some body)
                                :span (node-info-to-rustc100 x.info))))
    :measure (match-arm-count x))

  (define match-arm-list-to-rustc100 ((x match-arm-listp))
    :returns (mv erp (arms rustc100-arm-listp))
    :short "Map match arms to arms of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp arm) (match-arm-to-rustc100 (car x)))
         ((erp arms) (match-arm-list-to-rustc100 (cdr x))))
      (retok (cons arm arms)))
    :measure (match-arm-list-count x))

  (define conditions-to-rustc100 ((x conditionsp))
    :returns (mv erp (expr rustc100-exprp))
    :short "Map conditions to an expression of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parser reads conditions as one expression,
       in which each @('let') is a let expression,
       and a let chain is its conditions as the operands of @('&&'),
       which associates to the left
       (see @(tsee let-chain-rest-to-rustc100))."))
    (b* (((reterr) (irr-rustc100-expr)))
      (conditions-case
       x
       :expression (expression-to-rustc100 x.expression)
       :let-chain (b* (((unless (consp x.conditions))
                        (reterr (list :ungrammatical :empty-let-chain)))
                       ((erp first)
                        (let-chain-condition-to-rustc100 (car x.conditions))))
                    (let-chain-rest-to-rustc100 first (cdr x.conditions)))))
    :measure (conditions-count x))

  (define let-chain-rest-to-rustc100 ((left rustc100-exprp)
                                      (x let-chain-condition-listp))
    :returns (mv erp (expr rustc100-exprp))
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
    (b* (((reterr) (irr-rustc100-expr))
         (left (rustc100-expr-fix left))
         ((when (endp x)) (retok left))
         ((erp right) (let-chain-condition-to-rustc100 (car x))))
      (let-chain-rest-to-rustc100
       (rustc100-expr-of-kind (rustc100-expr-kind-binary
                               (rustc100-bin-op-of (rustc100-bin-op-kind-and))
                               left
                               right)
                              (rustc100-span-join (rustc100-expr->span left)
                                                  (rustc100-expr->span right)))
       (cdr x)))
    :measure (let-chain-condition-list-count x))

  (define let-chain-condition-to-rustc100 ((x let-chain-conditionp))
    :returns (mv erp (expr rustc100-exprp))
    :short "Map a condition of a let chain to an expression of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A @('let') is rustc's let expression,
       with the outer attributes before @('let'),
       and with the span of the @('let') twice,
       as rustc's @('parse_expr_let') makes it."))
    (b* (((reterr) (irr-rustc100-expr)))
      (let-chain-condition-case
       x
       :expression (expression-to-rustc100 x.expression)
       :let (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
                 ((erp pat) (pattern-to-rustc100 x.pattern))
                 ((erp scrutinee) (expression-to-rustc100 x.scrutinee))
                 (span (node-info-to-rustc100 x.info)))
              (retok (rustc100-expr-of (rustc100-expr-kind-let pat scrutinee span)
                                       span
                                       attrs)))))
    :measure (let-chain-condition-count x))

  (define conditions-option-to-rustc100 ((x conditions-optionp))
    :returns (mv erp (expr rustc100-expr-optionp))
    :short "Map optional conditions to an optional expression of rustc."
    (b* (((reterr) (rustc100-expr-option-none)))
      (conditions-option-case
       x
       :none (retok (rustc100-expr-option-none))
       :some (b* (((erp expr) (conditions-to-rustc100 x.val)))
               (retok (rustc100-expr-option-some expr)))))
    :measure (conditions-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Blocks and statements.

  (define block-expression-to-rustc100 ((x block-expressionp)
                                        (rules rustc100-block-check-modep))
    :returns (mv erp
                 (block rustc100-blockp)
                 (inner-attrs rustc100-attribute-listp))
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
       (see @(tsee expression-to-rustc100))."))
    (b* (((reterr) (irr-rustc100-block) nil)
         ((block-expression x) x)
         ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
         ((erp stmts) (statement-list-to-rustc100 x.statements))
         ((erp final) (expression-option-to-rustc100 x.final-operand))
         (stmts (rustc100-expr-option-case
                 final
                 :none stmts
                 :some (append stmts
                               (list (make-rustc100-stmt
                                      :kind (rustc100-stmt-kind-expr final.value)
                                      :span (rustc100-expr->span final.value)))))))
      (retok (make-rustc100-block :stmts stmts
                                  :rules rules
                                  :span (node-info-to-rustc100 x.info))
             inner))
    :measure (block-expression-count x))

  (define block-expression-option-to-rustc100 ((x block-expression-optionp))
    :returns (mv erp (block rustc100-block-optionp))
    :short "Map an optional block expression to an optional block of rustc,
            for the block of a let statement after @('else')."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's parser rejects inner attributes in that block."))
    (b* (((reterr) (rustc100-block-option-none)))
      (block-expression-option-case
       x
       :none (retok (rustc100-block-option-none))
       :some (b* (((erp block inner)
                   (block-expression-to-rustc100 x.val
                                                 (rustc100-block-check-mode-default)))
                  ((when inner)
                   (reterr (list :ungrammatical :inner-attributes-in-else))))
               (retok (rustc100-block-option-some block)))))
    :measure (block-expression-option-count x))

  (define statement-to-rustc100 ((x statementp))
    :returns (mv erp (stmt rustc100-stmtp))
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
       (and see @(tsee statement-list-to-rustc100) for @('m! {};'))."))
    (b* (((reterr) (irr-rustc100-stmt)))
      (statement-case
       x
       :empty
       (retok (make-rustc100-stmt :kind (rustc100-stmt-kind-empty)
                                  :span (node-info-to-rustc100 x.info)))
       :item
       (b* ((item x.item)
            ((unless (item-case item :macro-invocation-semi))
             (b* (((erp item1) (item-to-rustc100 item)))
               (retok (make-rustc100-stmt
                       :kind (rustc100-stmt-kind-item item1)
                       :span (rustc100-item->span item1)))))
            ((erp attrs)
             (attribute-list-to-rustc100 (macro-invocation-semi->attrs item)))
            ((erp mac) (macro-invocation-to-rustc100
                        (macro-invocation-semi->invocation item)))
            (style (if (rustc100-delimiter-case
                        (rustc100-delim-args->delim (rustc100-mac-call->args mac))
                        :brace)
                       (rustc100-mac-stmt-style-braces)
                     (rustc100-mac-stmt-style-semicolon))))
         (retok (make-rustc100-stmt
                 :kind (rustc100-stmt-kind-mac-call
                        (make-rustc100-mac-call-stmt
                         :mac mac
                         :style style
                         :attrs attrs
                         :tokens (rustc100-lazy-attr-token-stream-option-none)))
                 :span (node-info-to-rustc100
                        (macro-invocation-semi->info item)))))
       :let-statement
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp pat) (pattern-no-top-alt-to-rustc100 x.pattern))
            ((erp ty) (type-option-to-rustc100 x.type))
            ((erp init) (expression-option-to-rustc100 x.expression))
            ((erp else) (block-expression-option-to-rustc100 x.else))
            ((when (and (rustc100-expr-option-case init :none)
                        (rustc100-block-option-case else :some)))
             (reterr (list :ungrammatical :let-else-without-expression)))
            (kind (rustc100-expr-option-case
                   init
                   :none (rustc100-local-kind-decl)
                   :some (rustc100-block-option-case
                          else
                          :none (rustc100-local-kind-init init.value)
                          :some (rustc100-local-kind-init-else init.value
                                                               else.value)))))
         (retok (make-rustc100-stmt
                 :kind (rustc100-stmt-kind-let
                        (make-rustc100-local
                         :pat pat
                         :ty ty
                         :kind kind
                         :span (node-info-to-rustc100 x.info)
                         :colon-sp (rustc100-ty-option-case
                                    ty
                                    :none (rustc100-span-option-none)
                                    :some (rustc100-span-option-some
                                           (rustc100-span-none)))
                         :attrs attrs
                         :tokens (rustc100-lazy-attr-token-stream-option-none)))
                 :span (node-info-to-rustc100 x.info))))
       :expression-statement
       (b* (((erp expr) (expression-to-rustc100 x.expression)))
         (retok (make-rustc100-stmt :kind (if x.semicolon
                                              (rustc100-stmt-kind-semi expr)
                                            (rustc100-stmt-kind-expr expr))
                                    :span (node-info-to-rustc100 x.info))))))
    :measure (statement-count x))

  (define statement-list-to-rustc100 ((x statement-listp))
    :returns (mv erp (stmts rustc100-stmt-listp))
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
         ((erp stmt) (statement-to-rustc100 (car x)))
         ((erp stmts) (statement-list-to-rustc100 (cdr x)))
         ((when (and (statement-braced-macro-p (car x))
                     (consp stmts)
                     (rustc100-stmt-kind-case (rustc100-stmt->kind (car stmts))
                                              :empty)))
          (retok (cons (rustc100-stmt-add-semicolon stmt) (cdr stmts)))))
      (retok (cons stmt stmts)))
    :measure (statement-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Where clauses.

  (define where-clause-to-rustc100 ((x where-clausep))
    :returns (mv erp (clause rustc100-where-clausep))
    :short "Map a where clause to a where clause of rustc."
    (b* (((reterr) (irr-rustc100-where-clause))
         ((where-clause x) x)
         ((erp predicates) (where-clause-item-list-to-rustc100 x.items)))
      (retok (make-rustc100-where-clause :has-where-token t
                                         :predicates predicates
                                         :span (node-info-to-rustc100 x.info))))
    :measure (where-clause-count x))

  (define where-clause-option-to-rustc100 ((x where-clause-optionp))
    :returns (mv erp (clause rustc100-where-clausep))
    :short "Map an optional where clause to a where clause of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "No where clause is rustc's where clause without @('where')
       and without predicates,
       whose empty span is not a node of ours."))
    (b* (((reterr) (irr-rustc100-where-clause)))
      (where-clause-option-case
       x
       :none (retok (make-rustc100-where-clause :has-where-token nil
                                                :predicates nil
                                                :span (rustc100-span-none)))
       :some (where-clause-to-rustc100 x.val)))
    :measure (where-clause-option-count x))

  (define where-clause-item-to-rustc100 ((x where-clause-itemp))
    :returns (mv erp (predicate rustc100-where-predicatep))
    :short "Map an item of a where clause to a predicate of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc 1.100.0 has no equality of types in a where clause
       (see @(see version-restrictions))."))
    (b* (((reterr) (irr-rustc100-where-predicate)))
      (where-clause-item-case
       x
       :lifetime-where-clause-item
       (b* (((erp lifetime) (lifetime-to-rustc100 x.lifetime))
            ((erp bounds) (lifetime-list-to-rustc100-bounds
                           (lifetime-bounds->lifetimes x.bounds))))
         (retok (make-rustc100-where-predicate
                 :attrs nil
                 :kind (rustc100-where-predicate-kind-region-predicate
                        (make-rustc100-where-region-predicate :lifetime lifetime
                                                              :bounds bounds))
                 :span (node-info-to-rustc100 x.info))))
       :type-bound-where-clause-item
       (b* (((erp params) (generic-params-option-to-rustc100 x.for-lifetimes))
            ((erp ty) (type-to-rustc100 x.type))
            ((erp bounds) (type-param-bounds-to-rustc100 x.bounds)))
         (retok (make-rustc100-where-predicate
                 :attrs nil
                 :kind (rustc100-where-predicate-kind-bound-predicate
                        (make-rustc100-where-bound-predicate
                         :bound-generic-params params
                         :bounded-ty ty
                         :bounds bounds))
                 :span (node-info-to-rustc100 x.info))))
       :type-equality-where-clause-item
       (reterr (list :restricted :type-equality-where-clause-item))))
    :measure (where-clause-item-count x))

  (define where-clause-item-list-to-rustc100 ((x where-clause-item-listp))
    :returns (mv erp (predicates rustc100-where-predicate-listp))
    :short "Map items of a where clause to predicates of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp predicate) (where-clause-item-to-rustc100 (car x)))
         ((erp predicates) (where-clause-item-list-to-rustc100 (cdr x))))
      (retok (cons predicate predicates)))
    :measure (where-clause-item-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Items.

  (define item-to-rustc100 ((x itemp))
    :returns (mv erp (item rustc100-itemp))
    :short "Map an item to an item of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "rustc's item has the outer attributes, the visibility,
       and the kind of the item (note N6),
       which has the name of the item, if it has one.
       The inner attributes of a module, a trait, an implementation,
       an extern block, and the body of a function
       come after the outer attributes of the item,
       where rustc's parser puts them.
       The generic parameters and the where clause of an item
       are rustc's generics (note N9);
       a type alias has the where clause before @('=') in its generics,
       and the one after the type beside them.
       A struct with @(';') in place of braces is a unit struct of rustc.
       A trait has an impl restriction,
       which in stable code is @(':unrestricted'),
       with an empty span at the start of the trait after its visibility.
       The safety and the polarity of an implementation of a trait
       are in its header, which an inherent implementation does not have:
       rustc 1.100.0 does not allow @('unsafe') or @('!')
       on an inherent implementation
       (see @(see version-restrictions)).
       An implementation of a trait whose type is written @('..')
       has rustc's type @(':dummy').
       The keywords @('unsafe'), @('extern'), and @('!') have spans
       that are not nodes of ours."))
    (b* (((reterr) (irr-rustc100-item)))
      (item-case
       x
       :module
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
            ((erp items) (item-list-to-rustc100 x.items)))
         (retok (rustc100-item-of
                 (append attrs inner)
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-mod
                  (if x.unsafe
                      (rustc100-safety-unsafe (rustc100-span-none))
                    (rustc100-safety-default))
                  ident
                  (if x.semicolon
                      (rustc100-mod-kind-unloaded)
                    (rustc100-mod-kind-loaded
                     items
                     (rustc100-inline-yes)
                     (make-rustc100-mod-spans :inner-span (rustc100-span-none)
                                              :inject-use-span
                                              (rustc100-span-none))))))))
       :extern-crate
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp crate) (path-ident-segment-to-rustc100 x.crate-ref))
            ((erp rename)
             (identifier-or-underscore-option-to-rustc100 x.as-clause)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-extern-crate
                  (rustc100-ident-option-case
                   rename
                   :some (rustc100-symbol-option-some (rustc100-ident->name crate))
                   :none (rustc100-symbol-option-none))
                  (rustc100-ident-option-case rename
                                              :some rename.value
                                              :none crate)))))
       :use-declaration
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp tree) (use-tree-to-rustc100 x.tree)))
         (retok (rustc100-item-of attrs
                                  (node-info-to-rustc100 x.info)
                                  vis
                                  (rustc100-item-kind-use tree))))
       :function
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp header) (function-qualifiers-to-rustc100 x.qualifiers))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp self) (self-param-option-to-rustc100 x.self-param))
            ((erp inputs) (function-param-list-to-rustc100 x.parameters))
            ((erp output) (type-option-to-rustc100 x.return-type))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp body inner) (function-body-to-rustc100 x.body)))
         (retok (rustc100-item-of
                 (append attrs inner)
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-fn
                  (make-rustc100-fn
                   :defaultness (rustc100-defaultness-implicit)
                   :ident ident
                   :generics (rustc100-generics-of
                              params
                              (generic-params-option-to-rustc100-span
                               x.generic-params)
                              where)
                   :sig (make-rustc100-fn-sig
                         :header header
                         :decl (make-rustc100-fn-decl
                                :inputs (append self inputs)
                                :output (rustc100-fn-ret-ty-of output))
                         :span (rustc100-span-none))
                   :body body)))))
       :type-alias
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp bounds) (type-param-bounds-option-to-rustc100 x.bounds))
            ((erp before) (where-clause-option-to-rustc100 x.where-clause))
            ((erp ty) (type-option-to-rustc100 x.type))
            ((erp after)
             (where-clause-option-to-rustc100 x.where-clause-after-type)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-ty-alias
                  (rustc100-ty-alias-of ident
                                        params
                                        (generic-params-option-to-rustc100-span
                                         x.generic-params)
                                        before
                                        after
                                        bounds
                                        ty)))))
       :struct-struct
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp fields) (struct-field-list-to-rustc100 x.fields)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-struct
                  ident
                  (rustc100-generics-of params
                                        (generic-params-option-to-rustc100-span
                                         x.generic-params)
                                        where)
                  (if x.semicolon
                      (rustc100-variant-data-unit)
                    (rustc100-variant-data-struct fields))))))
       :tuple-struct
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp fields) (tuple-field-list-to-rustc100 x.fields))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-struct
                  ident
                  (rustc100-generics-of params
                                        (generic-params-option-to-rustc100-span
                                         x.generic-params)
                                        where)
                  (rustc100-variant-data-tuple fields)))))
       :enumeration
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp variants) (enum-item-list-to-rustc100 x.items)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-enum
                  ident
                  (rustc100-generics-of params
                                        (generic-params-option-to-rustc100-span
                                         x.generic-params)
                                        where)
                  (make-rustc100-enum-def :variants variants)))))
       :union
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp fields) (struct-field-list-to-rustc100 x.fields)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-union
                  ident
                  (rustc100-generics-of params
                                        (generic-params-option-to-rustc100-span
                                         x.generic-params)
                                        where)
                  (rustc100-variant-data-struct fields)))))
       :constant-item
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-or-underscore-to-rustc100 x.name))
            ((erp ty) (type-to-rustc100 x.type))
            ((erp expr) (expression-option-to-rustc100 x.expression)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-const
                  (make-rustc100-const-item
                   :defaultness (rustc100-defaultness-implicit)
                   :ident ident
                   :generics (rustc100-generics-of nil
                                                   (rustc100-span-none)
                                                   (rustc100-where-clause-none))
                   :ty ty
                   :body expr)))))
       :static-item
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp ty) (type-to-rustc100 x.type))
            ((erp expr) (expression-option-to-rustc100 x.expression)))
         (retok (rustc100-item-of
                 attrs
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-static
                  (make-rustc100-static-item
                   :ident ident
                   :ty ty
                   :safety (item-safety-option-to-rustc100 x.safety)
                   :mutability (rustc100-mutability-of x.mut)
                   :expr expr)))))
       :trait
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp bounds) (type-param-bounds-option-to-rustc100 x.bounds))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
            ((erp items) (item-list-to-rustc100 x.items))
            ((erp items) (rustc100-item-list-to-assoc items)))
         (retok (rustc100-item-of
                 (append attrs inner)
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-trait
                  (make-rustc100-trait
                   :impl-restriction (make-rustc100-impl-restriction
                                      :kind (rustc100-restriction-kind-unrestricted)
                                      :span (rustc100-span-none))
                   :constness (rustc100-const-no)
                   :safety (if x.unsafe
                               (rustc100-safety-unsafe (rustc100-span-none))
                             (rustc100-safety-default))
                   :is-auto (rustc100-is-auto-no)
                   :ident ident
                   :generics (rustc100-generics-of
                              params
                              (generic-params-option-to-rustc100-span
                               x.generic-params)
                              where)
                   :bounds bounds
                   :items items)))))
       :inherent-impl
       (b* (((when x.unsafe)
             (reterr (list :restricted :unsafe-inherent-impl)))
            ((when x.negative)
             (reterr (list :restricted :negative-inherent-impl)))
            ((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp ty) (type-to-rustc100 x.type))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
            ((erp items) (item-list-to-rustc100 x.items))
            ((erp items) (rustc100-item-list-to-assoc items)))
         (retok (rustc100-item-of
                 (append attrs inner)
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-impl
                  (make-rustc100-impl
                   :generics (rustc100-generics-of
                              params
                              (generic-params-option-to-rustc100-span
                               x.generic-params)
                              where)
                   :constness (rustc100-const-no)
                   :of-trait (rustc100-trait-impl-header-option-none)
                   :self-ty ty
                   :items items)))))
       :trait-impl
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp params) (generic-params-option-to-rustc100 x.generic-params))
            ((erp trait) (type-path-to-rustc100 x.trait))
            ((erp ty) (type-option-to-rustc100 x.type))
            ((erp where) (where-clause-option-to-rustc100 x.where-clause))
            ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
            ((erp items) (item-list-to-rustc100 x.items))
            ((erp items) (rustc100-item-list-to-assoc items)))
         (retok (rustc100-item-of
                 (append attrs inner)
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-impl
                  (make-rustc100-impl
                   :generics (rustc100-generics-of
                              params
                              (generic-params-option-to-rustc100-span
                               x.generic-params)
                              where)
                   :constness (rustc100-const-no)
                   :of-trait (rustc100-trait-impl-header-option-some
                              (make-rustc100-trait-impl-header
                               :defaultness (rustc100-defaultness-implicit)
                               :safety (if x.unsafe
                                           (rustc100-safety-unsafe
                                            (rustc100-span-none))
                                         (rustc100-safety-default))
                               :polarity (if x.negative
                                             (rustc100-impl-polarity-negative
                                              (rustc100-span-none))
                                           (rustc100-impl-polarity-positive))
                               :trait-ref (make-rustc100-trait-ref :path trait)))
                   :self-ty (rustc100-ty-option-case
                             ty
                             :some ty.value
                             :none (rustc100-ty-of-kind (rustc100-ty-kind-dummy)
                                                        (rustc100-span-none)))
                   :items items)))))
       :extern-block
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp vis) (visibility-option-to-rustc100 x.vis))
            ((erp abi) (abi-option-to-rustc100 x.abi))
            ((erp inner) (attribute-list-to-rustc100 x.inner-attrs))
            ((erp items) (item-list-to-rustc100 x.items))
            ((erp items) (rustc100-item-list-to-foreign items)))
         (retok (rustc100-item-of
                 (append attrs inner)
                 (node-info-to-rustc100 x.info)
                 vis
                 (rustc100-item-kind-foreign-mod
                  (make-rustc100-foreign-mod
                   :extern-span (rustc100-span-none)
                   :safety (if x.unsafe
                               (rustc100-safety-unsafe (rustc100-span-none))
                             (rustc100-safety-default))
                   :abi abi
                   :items items)))))
       :macro-invocation-semi
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp mac) (macro-invocation-to-rustc100 x.invocation)))
         (retok (rustc100-item-of attrs
                                  (node-info-to-rustc100 x.info)
                                  (rustc100-visibility-inherited)
                                  (rustc100-item-kind-mac-call mac))))
       :macro-rules-definition
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp body) (delim-token-tree-to-rustc100 x.tree)))
         (retok (rustc100-item-of attrs
                                  (node-info-to-rustc100 x.info)
                                  (rustc100-visibility-inherited)
                                  (rustc100-item-kind-macro-def
                                   ident
                                   (make-rustc100-macro-def :body body
                                                            :macro-rules t)))))))
    :measure (item-count x))

  (define item-list-to-rustc100 ((x item-listp))
    :returns (mv erp (items rustc100-item-listp))
    :short "Map items to items of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp item) (item-to-rustc100 (car x)))
         ((erp items) (item-list-to-rustc100 (cdr x))))
      (retok (cons item items)))
    :measure (item-list-count x))

  (define function-body-to-rustc100 ((x block-expression-optionp))
    :returns (mv erp
                 (body rustc100-block-optionp)
                 (inner-attrs rustc100-attribute-listp))
    :short "Map the optional body of a function
            to rustc's optional block and its inner attributes."
    (b* (((reterr) (rustc100-block-option-none) nil))
      (block-expression-option-case
       x
       :none (retok (rustc100-block-option-none) nil)
       :some (b* (((erp block inner)
                   (block-expression-to-rustc100 x.val
                                                 (rustc100-block-check-mode-default))))
               (retok (rustc100-block-option-some block) inner))))
    :measure (block-expression-option-count x))

  (define struct-field-to-rustc100 ((x struct-fieldp))
    :returns (mv erp (field rustc100-field-defp))
    :short "Map a field of a struct to a field of rustc."
    (b* (((reterr) (irr-rustc100-field-def))
         ((struct-field x) x)
         ((erp attrs) (attribute-list-to-rustc100 x.attrs))
         ((erp vis) (visibility-option-to-rustc100 x.vis))
         ((erp ident) (identifier-to-rustc100 x.name))
         ((erp ty) (type-to-rustc100 x.type)))
      (retok (make-rustc100-field-def :attrs attrs
                                      :span (node-info-to-rustc100 x.info)
                                      :vis vis
                                      :ident (rustc100-ident-option-some ident)
                                      :ty ty)))
    :measure (struct-field-count x))

  (define struct-field-list-to-rustc100 ((x struct-field-listp))
    :returns (mv erp (fields rustc100-field-def-listp))
    :short "Map fields of a struct to fields of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (struct-field-to-rustc100 (car x)))
         ((erp fields) (struct-field-list-to-rustc100 (cdr x))))
      (retok (cons field fields)))
    :measure (struct-field-list-count x))

  (define tuple-field-to-rustc100 ((x tuple-fieldp))
    :returns (mv erp (field rustc100-field-defp))
    :short "Map a field of a tuple struct to a field of rustc without a name."
    (b* (((reterr) (irr-rustc100-field-def))
         ((tuple-field x) x)
         ((erp attrs) (attribute-list-to-rustc100 x.attrs))
         ((erp vis) (visibility-option-to-rustc100 x.vis))
         ((erp ty) (type-to-rustc100 x.type)))
      (retok (make-rustc100-field-def :attrs attrs
                                      :span (node-info-to-rustc100 x.info)
                                      :vis vis
                                      :ident (rustc100-ident-option-none)
                                      :ty ty)))
    :measure (tuple-field-count x))

  (define tuple-field-list-to-rustc100 ((x tuple-field-listp))
    :returns (mv erp (fields rustc100-field-def-listp))
    :short "Map fields of a tuple struct to fields of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (tuple-field-to-rustc100 (car x)))
         ((erp fields) (tuple-field-list-to-rustc100 (cdr x))))
      (retok (cons field fields)))
    :measure (tuple-field-list-count x))

  (define enum-item-to-rustc100 ((x enum-itemp))
    :returns (mv erp (variant rustc100-variantp))
    :short "Map an item of an enumeration to a variant of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "The discriminant is an anonymous constant of rustc."))
    (b* (((reterr) (irr-rustc100-variant))
         ((enum-item x) x)
         ((erp attrs) (attribute-list-to-rustc100 x.attrs))
         ((erp vis) (visibility-option-to-rustc100 x.vis))
         ((erp ident) (identifier-to-rustc100 x.name))
         ((erp data) (enum-item-fields-option-to-rustc100 x.fields))
         ((erp discriminant) (expression-option-to-rustc100 x.discriminant)))
      (retok (make-rustc100-variant :attrs attrs
                                    :span (node-info-to-rustc100 x.info)
                                    :vis vis
                                    :ident ident
                                    :data data
                                    :disr-expr (rustc100-anon-const-option-of
                                                discriminant))))
    :measure (enum-item-count x))

  (define enum-item-list-to-rustc100 ((x enum-item-listp))
    :returns (mv erp (variants rustc100-variant-listp))
    :short "Map items of an enumeration to variants of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp variant) (enum-item-to-rustc100 (car x)))
         ((erp variants) (enum-item-list-to-rustc100 (cdr x))))
      (retok (cons variant variants)))
    :measure (enum-item-list-count x))

  (define enum-item-fields-option-to-rustc100 ((x enum-item-fields-optionp))
    :returns (mv erp (data rustc100-variant-datap))
    :short "Map the optional fields of an item of an enumeration
            to rustc's data of a variant."
    :long
    (xdoc::topstring
     (xdoc::p
      "No fields is rustc's unit variant."))
    (b* (((reterr) (irr-rustc100-variant-data)))
      (enum-item-fields-option-case
       x
       :none (retok (rustc100-variant-data-unit))
       :some (enum-item-fields-to-rustc100 x.val)))
    :measure (enum-item-fields-option-count x))

  (define enum-item-fields-to-rustc100 ((x enum-item-fieldsp))
    :returns (mv erp (data rustc100-variant-datap))
    :short "Map the fields of an item of an enumeration
            to rustc's data of a variant."
    (b* (((reterr) (irr-rustc100-variant-data)))
      (enum-item-fields-case
       x
       :enum-item-tuple
       (b* (((erp fields) (tuple-field-list-to-rustc100 x.fields)))
         (retok (rustc100-variant-data-tuple fields)))
       :enum-item-struct
       (b* (((erp fields) (struct-field-list-to-rustc100 x.fields)))
         (retok (rustc100-variant-data-struct fields)))))
    :measure (enum-item-fields-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Patterns.

  (define pattern-to-rustc100 ((x patternp))
    :returns (mv erp (pat rustc100-patp))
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
    (b* (((reterr) (irr-rustc100-pat))
         ((pattern x) x)
         ((erp pats) (pattern-no-top-alt-list-to-rustc100 x.alternatives))
         ((unless (consp pats))
          (reterr (list :ungrammatical :pattern-without-alternatives)))
         ((when (and (not (consp (cdr pats))) (not x.leading-bar)))
          (retok (rustc100-pat-fix (car pats)))))
      (retok (rustc100-pat-of-kind (rustc100-pat-kind-or pats)
                                   (node-info-to-rustc100 x.info))))
    :measure (pattern-count x))

  (define pattern-list-to-rustc100 ((x pattern-listp))
    :returns (mv erp (pats rustc100-pat-listp))
    :short "Map patterns to patterns of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp pat) (pattern-to-rustc100 (car x)))
         ((erp pats) (pattern-list-to-rustc100 (cdr x))))
      (retok (cons pat pats)))
    :measure (pattern-list-count x))

  (define pattern-no-top-alt-to-rustc100 ((x pattern-no-top-altp))
    :returns (mv erp (pat rustc100-patp))
    :short "Map a pattern without alternatives to a pattern of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "A literal pattern, and a literal bound of a range pattern,
       is an expression of rustc: the literal, or its negation
       (see @(tsee rustc100-literal-maybe-minus)).
       A reference pattern written with @('&&') is two references of rustc:
       the outer one without @('mut'), the inner one with that of ours.
       rustc's reference patterns, and its bindings by reference,
       say whether they are pinned, which in stable code they are not.
       A path pattern has the optional qualified self type of rustc's path.
       rustc's range pattern has optional bounds and the kind of its end:
       excluded for @('..'), included for @('..=') and @('...'),
       which it tells apart."))
    (b* (((reterr) (irr-rustc100-pat)))
      (pattern-no-top-alt-case
       x
       :literal-pattern
       (b* (((erp lit) (literal-to-rustc100 x.literal)))
         (retok (rustc100-pat-of-kind
                 (rustc100-pat-kind-expr
                  (rustc100-literal-maybe-minus x.negative lit (rustc100-span-none)))
                 (node-info-to-rustc100 x.info))))
       :identifier-pattern
       (b* (((erp ident) (identifier-to-rustc100 x.name))
            ((erp sub) (pattern-no-top-alt-option-to-rustc100 x.subpattern)))
         (retok (rustc100-pat-of-kind
                 (rustc100-pat-kind-ident (rustc100-binding-mode-of x.ref x.mut)
                                          ident
                                          sub)
                 (node-info-to-rustc100 x.info))))
       :wildcard-pattern
       (retok (rustc100-pat-of-kind (rustc100-pat-kind-wild)
                                    (node-info-to-rustc100 x.info)))
       :rest-pattern
       (retok (rustc100-pat-of-kind (rustc100-pat-kind-rest)
                                    (node-info-to-rustc100 x.info)))
       :reference-pattern
       (b* (((erp pat) (pattern-no-top-alt-to-rustc100 x.pattern))
            (span (node-info-to-rustc100 x.info))
            (kind (rustc100-pat-kind-ref pat
                                         (rustc100-pinnedness-not)
                                         (rustc100-mutability-of x.mut)))
            ((unless x.and-and) (retok (rustc100-pat-of-kind kind span))))
         (retok (rustc100-pat-of-kind
                 (rustc100-pat-kind-ref (rustc100-pat-of-kind kind (rustc100-span-none))
                                        (rustc100-pinnedness-not)
                                        (rustc100-mutability-not))
                 span)))
       :struct-pattern
       (b* (((erp path) (path-in-expression-to-rustc100 x.path))
            ((erp fields) (struct-pattern-field-list-to-rustc100 x.fields)))
         (retok (rustc100-pat-of-kind
                 (rustc100-pat-kind-struct (rustc100-q-self-option-none)
                                           path
                                           fields
                                           (if x.et-cetera
                                               (rustc100-pat-fields-rest-rest
                                                (rustc100-span-none))
                                             (rustc100-pat-fields-rest-none)))
                 (node-info-to-rustc100 x.info))))
       :tuple-struct-pattern
       (b* (((erp path) (path-in-expression-to-rustc100 x.path))
            ((erp pats) (pattern-list-to-rustc100 x.items)))
         (retok (rustc100-pat-of-kind
                 (rustc100-pat-kind-tuple-struct (rustc100-q-self-option-none)
                                                 path
                                                 pats)
                 (node-info-to-rustc100 x.info))))
       :tuple-pattern
       (b* (((erp pats) (pattern-list-to-rustc100 x.items)))
         (retok (rustc100-pat-of-kind (rustc100-pat-kind-tuple pats)
                                      (node-info-to-rustc100 x.info))))
       :grouped-pattern
       (b* (((erp pat) (pattern-to-rustc100 x.pattern)))
         (retok (rustc100-pat-of-kind (rustc100-pat-kind-paren pat)
                                      (node-info-to-rustc100 x.info))))
       :slice-pattern
       (b* (((erp pats) (pattern-list-to-rustc100 x.items)))
         (retok (rustc100-pat-of-kind (rustc100-pat-kind-slice pats)
                                      (node-info-to-rustc100 x.info))))
       :path-pattern
       (b* (((erp qself path) (path-expression-to-rustc100 x.path)))
         (retok (rustc100-pat-of-kind (rustc100-pat-kind-path qself path)
                                      (rustc100-path->span path))))
       :macro-invocation
       (b* (((erp mac) (macro-invocation-to-rustc100 x.invocation)))
         (retok (rustc100-pat-of-kind
                 (rustc100-pat-kind-mac-call mac)
                 (node-info-to-rustc100 (macro-invocation->info x.invocation)))))
       :range-exclusive-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc100 x.lower))
            ((erp upper) (range-pattern-bound-to-rustc100 x.upper)))
         (retok (rustc100-range-pat (rustc100-expr-option-some lower)
                                    (rustc100-expr-option-some upper)
                                    (rustc100-range-end-excluded)
                                    (node-info-to-rustc100 x.info))))
       :range-inclusive-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc100 x.lower))
            ((erp upper) (range-pattern-bound-to-rustc100 x.upper)))
         (retok (rustc100-range-pat (rustc100-expr-option-some lower)
                                    (rustc100-expr-option-some upper)
                                    (rustc100-range-end-included
                                     (rustc100-range-syntax-dot-dot-eq))
                                    (node-info-to-rustc100 x.info))))
       :range-from-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc100 x.lower)))
         (retok (rustc100-range-pat (rustc100-expr-option-some lower)
                                    (rustc100-expr-option-none)
                                    (rustc100-range-end-excluded)
                                    (node-info-to-rustc100 x.info))))
       :range-to-exclusive-pattern
       (b* (((erp upper) (range-pattern-bound-to-rustc100 x.upper)))
         (retok (rustc100-range-pat (rustc100-expr-option-none)
                                    (rustc100-expr-option-some upper)
                                    (rustc100-range-end-excluded)
                                    (node-info-to-rustc100 x.info))))
       :range-to-inclusive-pattern
       (b* (((erp upper) (range-pattern-bound-to-rustc100 x.upper)))
         (retok (rustc100-range-pat (rustc100-expr-option-none)
                                    (rustc100-expr-option-some upper)
                                    (rustc100-range-end-included
                                     (rustc100-range-syntax-dot-dot-eq))
                                    (node-info-to-rustc100 x.info))))
       :obsolete-range-pattern
       (b* (((erp lower) (range-pattern-bound-to-rustc100 x.lower))
            ((erp upper) (range-pattern-bound-to-rustc100 x.upper)))
         (retok (rustc100-range-pat (rustc100-expr-option-some lower)
                                    (rustc100-expr-option-some upper)
                                    (rustc100-range-end-included
                                     (rustc100-range-syntax-dot-dot-dot))
                                    (node-info-to-rustc100 x.info))))))
    :measure (pattern-no-top-alt-count x))

  (define pattern-no-top-alt-list-to-rustc100 ((x pattern-no-top-alt-listp))
    :returns (mv erp (pats rustc100-pat-listp))
    :short "Map patterns without alternatives to patterns of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp pat) (pattern-no-top-alt-to-rustc100 (car x)))
         ((erp pats) (pattern-no-top-alt-list-to-rustc100 (cdr x))))
      (retok (cons pat pats)))
    :measure (pattern-no-top-alt-list-count x))

  (define pattern-no-top-alt-option-to-rustc100
    ((x pattern-no-top-alt-optionp))
    :returns (mv erp (pat rustc100-pat-optionp))
    :short "Map an optional pattern without alternatives
            to an optional pattern of rustc."
    (b* (((reterr) (rustc100-pat-option-none)))
      (pattern-no-top-alt-option-case
       x
       :none (retok (rustc100-pat-option-none))
       :some (b* (((erp pat) (pattern-no-top-alt-to-rustc100 x.val)))
               (retok (rustc100-pat-option-some pat)))))
    :measure (pattern-no-top-alt-option-count x))

  (define range-pattern-bound-to-rustc100 ((x range-pattern-boundp))
    :returns (mv erp (expr rustc100-exprp))
    :short "Map a bound of a range pattern to an expression of rustc."
    (b* (((reterr) (irr-rustc100-expr)))
      (range-pattern-bound-case
       x
       :literal
       (b* (((erp lit) (literal-to-rustc100 x.literal)))
         (retok (rustc100-literal-maybe-minus x.negative
                                              lit
                                              (node-info-to-rustc100 x.info))))
       :path-expression
       (b* (((erp qself path) (path-expression-to-rustc100 x.path)))
         (retok (rustc100-expr-of-kind (rustc100-expr-kind-path qself path)
                                       (rustc100-path->span path))))))
    :measure (range-pattern-bound-count x))

  (define struct-pattern-field-to-rustc100 ((x struct-pattern-fieldp))
    :returns (mv erp (field rustc100-pat-fieldp))
    :short "Map a field of a struct pattern to a field of rustc's pattern."
    :long
    (xdoc::topstring
     (xdoc::p
      "The name of a field that is a tuple index
       is the text of its literal (see @(tsee tuple-index-to-rustc100-ident)).
       In the shorthand, rustc's field has an identifier pattern
       with the name of the field;
       that pattern is not a node of ours."))
    (b* (((reterr) (irr-rustc100-pat-field)))
      (struct-pattern-field-case
       x
       :tuple-index
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (tuple-index-to-rustc100-ident x.index))
            ((erp pat) (pattern-to-rustc100 x.pattern)))
         (retok (make-rustc100-pat-field :ident ident
                                         :pat pat
                                         :is-shorthand nil
                                         :attrs attrs
                                         :span (node-info-to-rustc100 x.info))))
       :identifier
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name))
            ((erp pat) (pattern-to-rustc100 x.pattern)))
         (retok (make-rustc100-pat-field :ident ident
                                         :pat pat
                                         :is-shorthand nil
                                         :attrs attrs
                                         :span (node-info-to-rustc100 x.info))))
       :shorthand
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (identifier-to-rustc100 x.name)))
         (retok (make-rustc100-pat-field
                 :ident ident
                 :pat (rustc100-pat-of-kind
                       (rustc100-pat-kind-ident (rustc100-binding-mode-of x.ref x.mut)
                                                ident
                                                (rustc100-pat-option-none))
                       (rustc100-span-none))
                 :is-shorthand t
                 :attrs attrs
                 :span (node-info-to-rustc100 x.info))))
       :tuple-index-shorthand
       (b* (((erp attrs) (attribute-list-to-rustc100 x.attrs))
            ((erp ident) (tuple-index-to-rustc100-ident x.index)))
         (retok (make-rustc100-pat-field
                 :ident ident
                 :pat (rustc100-pat-of-kind
                       (rustc100-pat-kind-ident (rustc100-binding-mode-of x.ref x.mut)
                                                ident
                                                (rustc100-pat-option-none))
                       (rustc100-span-none))
                 :is-shorthand t
                 :attrs attrs
                 :span (node-info-to-rustc100 x.info))))))
    :measure (struct-pattern-field-count x))

  (define struct-pattern-field-list-to-rustc100 ((x struct-pattern-field-listp))
    :returns (mv erp (fields rustc100-pat-field-listp))
    :short "Map fields of a struct pattern to fields of rustc's pattern."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp field) (struct-pattern-field-to-rustc100 (car x)))
         ((erp fields) (struct-pattern-field-list-to-rustc100 (cdr x))))
      (retok (cons field fields)))
    :measure (struct-pattern-field-list-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Attributes.

  (define attribute-to-rustc100 ((x attributep))
    :returns (mv erp (attr rustc100-attributep))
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
       see @(see rustc100-abstract-syntax-erasure)),
       so the mapping gives none."))
    (b* (((reterr) (irr-rustc100-attribute)))
      (attribute-case
       x
       :inner-attribute
       (b* (((erp item) (attr-to-rustc100 x.attr)))
         (retok (make-rustc100-attribute
                 :kind (rustc100-attr-kind-normal
                        (make-rustc100-normal-attr
                         :item item
                         :tokens (rustc100-lazy-attr-token-stream-option-none)))
                 :id 0
                 :style (rustc100-attr-style-inner)
                 :span (node-info-to-rustc100 x.info))))
       :outer-attribute
       (b* (((erp item) (attr-to-rustc100 x.attr)))
         (retok (make-rustc100-attribute
                 :kind (rustc100-attr-kind-normal
                        (make-rustc100-normal-attr
                         :item item
                         :tokens (rustc100-lazy-attr-token-stream-option-none)))
                 :id 0
                 :style (rustc100-attr-style-outer)
                 :span (node-info-to-rustc100 x.info))))
       :doc-comment
       (b* (((erp content) (string-to-rustc-symbol x.content)))
         (retok (make-rustc100-attribute
                 :kind (rustc100-attr-kind-doc-comment
                        (if x.block
                            (rustc100-comment-kind-block)
                          (rustc100-comment-kind-line))
                        content)
                 :id 0
                 :style (doc-style-case x.style
                                        :outer (rustc100-attr-style-outer)
                                        :inner (rustc100-attr-style-inner))
                 :span (node-info-to-rustc100 x.info))))))
    :measure (attribute-count x))

  (define attribute-list-to-rustc100 ((x attribute-listp))
    :returns (mv erp (attrs rustc100-attribute-listp))
    :short "Map attributes to attributes of rustc."
    (b* (((reterr) nil)
         ((when (endp x)) (retok nil))
         ((erp attr) (attribute-to-rustc100 (car x)))
         ((erp attrs) (attribute-list-to-rustc100 (cdr x))))
      (retok (cons attr attrs)))
    :measure (attribute-list-count x))

  (define attr-to-rustc100 ((x attrp))
    :returns (mv erp (item rustc100-attr-itemp))
    :short "Map the contents of an attribute to rustc's attribute item."
    :long
    (xdoc::topstring
     (xdoc::p
      "@('unsafe( ... )') is rustc's safety @(':unsafe'),
       with the span of the keyword, which is not a node of ours.
       The span of rustc's item is that of ours:
       from @('unsafe') or the path to the end of the contents."))
    (b* (((reterr) (irr-rustc100-attr-item))
         ((attr x) x)
         ((erp path) (simple-path-to-rustc100 x.path))
         ((erp args) (attr-input-option-to-rustc100 x.input)))
      (retok (make-rustc100-attr-item
              :unsafety (if x.unsafe
                            (rustc100-safety-unsafe (rustc100-span-none))
                          (rustc100-safety-default))
              :path path
              :args args
              :span (node-info-to-rustc100 x.info))))
    :measure (attr-count x))

  (define attr-input-to-rustc100 ((x attr-inputp))
    :returns (mv erp (args rustc100-attr-argsp))
    :short "Map the input of an attribute to rustc's arguments of an attribute."
    :long
    (xdoc::topstring
     (xdoc::p
      "A delimited token tree is rustc's delimited arguments,
       as for a macro invocation (see @(tsee delim-token-tree-to-rustc100)).
       @('=') and an expression are rustc's @(':eq'),
       with the span of @('='), which is not a node of ours."))
    (b* (((reterr) (irr-rustc100-attr-args)))
      (attr-input-case
       x
       :delim-token-tree
       (b* (((erp args) (delim-token-tree-to-rustc100 x.tree)))
         (retok (rustc100-attr-args-delimited args)))
       :expression
       (b* (((erp expr) (expression-to-rustc100 x.expression)))
         (retok (make-rustc100-attr-args-eq :eq-span (rustc100-span-none)
                                            :expr expr)))))
    :measure (attr-input-count x))

  (define attr-input-option-to-rustc100 ((x attr-input-optionp))
    :returns (mv erp (args rustc100-attr-argsp))
    :short "Map the optional input of an attribute
            to rustc's arguments of an attribute."
    :long
    (xdoc::topstring
     (xdoc::p
      "No input is rustc's @(':empty')."))
    (b* (((reterr) (irr-rustc100-attr-args)))
      (attr-input-option-case
       x
       :none (retok (rustc100-attr-args-empty))
       :some (attr-input-to-rustc100 x.val)))
    :measure (attr-input-option-count x))

  ;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
  ;; Macro invocations.

  (define macro-invocation-to-rustc100 ((x macro-invocationp))
    :returns (mv erp (mac rustc100-mac-callp))
    :short "Map a macro invocation to a macro call of rustc."
    :long
    (xdoc::topstring
     (xdoc::p
      "The argument is rustc's token stream of the token trees
       that the invocation holds (see @(tsee delim-token-tree-to-rustc100))."))
    (b* (((reterr) (irr-rustc100-mac-call))
         ((macro-invocation x) x)
         ((erp path) (type-path-to-rustc100 x.path))
         ((erp args) (delim-token-tree-to-rustc100 x.tree)))
      (retok (make-rustc100-mac-call :path path :args args)))
    :measure (macro-invocation-count x))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual abstract-syntax-to-rustc100))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-to-rustc100 ((x cratep))
  :returns (mv erp (crate rustc100-cratep))
  :short "Map a crate to a crate of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's crate has the inner attributes of the file and its items.
     Its spans, of the text and of the place where expansion
     puts the prelude, are not those of nodes of ours."))
  (b* (((reterr) (irr-rustc100-crate))
       ((crate x) x)
       ((erp attrs) (attribute-list-to-rustc100 x.attrs))
       ((erp items) (item-list-to-rustc100 x.items)))
    (retok (make-rustc100-crate
            :attrs attrs
            :items items
            :spans (make-rustc100-mod-spans :inner-span (rustc100-span-none)
                                            :inject-use-span (rustc100-span-none))))))
