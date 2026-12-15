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
(include-book "token-positions")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc-abstract-syntax-spans
  :parents (syntax-for-tools)
  :short "The spans of rustc's syntax tree of a source unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "The mapping to rustc's shape (see @(see rustc-abstract-syntax-mapping))
     gives the span of each node of ours to the node of rustc
     that stands for it,
     and @(':none') to each span of rustc's tree
     that no node of ours stands for,
     such as the span of an operator.
     Here we compute those spans as rustc's parser does,
     from the spans of the nodes around them
     and from the positions of the tokens of the source unit
     (see @(see token-positions)).
     We also change the spans where rustc's convention
     is not the span of the node of ours:
     the span of a block of @('unsafe') covers the keyword,
     and the span of parenthesized generic arguments
     covers the name of the segment.")
   (xdoc::p
    "The functions @('<type>-fill-spans') do this on a value of each fixtype
     of rustc's syntax tree that holds spans
     (see @(see rustc-abstract-syntax-operations)).
     Each rule names the function of rustc's parser that it follows."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Spans and positions.

(define rustc-span-start-point ((span rustc-spanp))
  :returns (point rustc-spanp)
  :short "The empty span at the start of a span, or @(':none')."
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (make-rustc-span-offsets :lo span.lo :hi span.lo)))

(define rustc-span-end-point ((span rustc-spanp))
  :returns (point rustc-spanp)
  :short "The empty span at the end of a span, or @(':none')."
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (make-rustc-span-offsets :lo span.hi :hi span.hi)))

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

(define rustc-span-nonep ((span rustc-spanp))
  :returns (yes/no booleanp)
  :short "Check if a span is @(':none')."
  (rustc-span-case span :none))

(define rustc-span-fill ((span rustc-spanp) (computed rustc-spanp))
  :returns (new-span rustc-spanp)
  :short "A span, or the computed one if the span is @(':none')."
  (if (rustc-span-nonep span)
      (rustc-span-fix computed)
    (rustc-span-fix span)))

(define token-to-rustc-span ((token token+span-optionp))
  :returns (span rustc-spanp)
  :short "The span of a token, or @(':none') if there is no token."
  (token+span-option-case token
                          :some (span-to-rustc (token+span->span token.val))
                          :none (rustc-span-none)))

(define rustc-token-after ((span rustc-spanp) (tp token-position-tablesp))
  :returns (token-span rustc-spanp)
  :short "The span of the first token at the end of a span or after it."
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (token-to-rustc-span (token-after span.hi tp))))

(define rustc-token-before ((span rustc-spanp) (tp token-position-tablesp))
  :returns (token-span rustc-spanp)
  :short "The span of the last token at the start of a span or before it."
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (token-to-rustc-span (token-before span.lo tp))))

(define rustc-token-at-start ((span rustc-spanp) (tp token-position-tablesp))
  :returns (token token+span-optionp)
  :short "The token that starts where a span starts, if any."
  (rustc-span-case span
                   :none (token+span-option-none)
                   :offsets (token-starting-at span.lo tp)))

(define rustc-first-token ((span rustc-spanp) (tp token-position-tablesp))
  :returns (token-span rustc-spanp)
  :short "The span of the first token of a span."
  (rustc-token-after (rustc-span-start-point span) tp))

(define rustc-last-token ((span rustc-spanp) (tp token-position-tablesp))
  :returns (token-span rustc-spanp)
  :short "The span of the last token of a span."
  (rustc-token-before (rustc-span-end-point span) tp))

(define rustc-span-without-first ((span rustc-spanp))
  :returns (new-span rustc-spanp)
  :short "A span without its first character, or @(':none')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser splits the token @('&&') of a type or a pattern
     into two tokens @('&'), each of one character (@('break_and_eat')).
     The inner reference starts at the second one."))
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (make-rustc-span-offsets :lo (1+ span.lo)
                                                     :hi span.hi)))

(define rustc-span-of-character ((offset natp))
  :returns (span rustc-spanp)
  :short "The span of the character at an offset."
  (make-rustc-span-offsets :lo offset :hi (1+ (lnfix offset))))

(define rustc-type-last-token ((span rustc-spanp) (tp token-position-tablesp))
  :returns (token-span rustc-spanp)
  :short "The span of the last token of a type, as rustc's parser reads it."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser splits a token @('>>') that closes
     two lists of generic arguments (@('break_and_eat')):
     a type that ends with it ends with its second @('>'),
     of one character."))
  (rustc-span-case
   span
   :none (rustc-span-none)
   :offsets (b* ((token (token-ending-at span.hi tp))
                 (last-char (rustc-span-of-character (nfix (1- span.hi)))))
              (token+span-option-case
               token
               :some (if (equal (token+span->token token.val)
                                (token-punct ">>"))
                         last-char
                       (span-to-rustc (token+span->span token.val)))
               :none last-char))))

(define rustc-outer-start ((attrs rustc-attribute-listp) (span rustc-spanp))
  :returns (start rustc-spanp)
  :short "The span of the first outer attribute of a node, if any,
          else the span of the node."
  :long
  (xdoc::topstring
   (xdoc::p
    "The outer attributes of a node come first among its attributes,
     before its inner attributes, if any."))
  (if (and (consp attrs)
           (rustc-attr-style-case (rustc-attribute->style (car attrs)) :outer))
      (rustc-attribute->span (car attrs))
    (rustc-span-fix span)))

(define rustc-last-inner-attribute-span ((attrs rustc-attribute-listp))
  :returns (span rustc-spanp)
  :short "The span of the last attribute, if it is inner,
          else @(':none')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The inner attributes of a node come last among its attributes."))
  (cond ((endp attrs) (rustc-span-none))
        ((endp (cdr attrs))
         (if (rustc-attr-style-case (rustc-attribute->style (car attrs))
                                    :inner)
             (rustc-attribute->span (car attrs))
           (rustc-span-none)))
        (t (rustc-last-inner-attribute-span (cdr attrs)))))

(define rustc-last-item-span ((items rustc-item-listp))
  :returns (span rustc-spanp)
  :short "The span of the last item, or @(':none') if there is none."
  (cond ((endp items) (rustc-span-none))
        ((endp (cdr items)) (rustc-item->span (car items)))
        (t (rustc-last-item-span (cdr items)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Keywords.

(define fill-safety-at ((safety rustc-safetyp) (span rustc-spanp))
  :returns (new-safety rustc-safetyp)
  :short "The span of the keyword @('unsafe') or @('safe')
          (rustc's @('parse_safety'))."
  (rustc-safety-case safety
                     :unsafe (rustc-safety-unsafe
                              (rustc-span-fill safety.a0 span))
                     :safe (rustc-safety-safe (rustc-span-fill safety.a0 span))
                     :default (rustc-safety-default)))

(define fill-keywords-before ((ext rustc-externp)
                              (safety rustc-safetyp)
                              (coroutine-kind rustc-coroutine-kind-optionp)
                              (constness rustc-constp)
                              (next rustc-spanp)
                              (tp token-position-tablesp))
  :returns (mv (new-ext rustc-externp)
               (new-safety rustc-safetyp)
               (new-coroutine-kind rustc-coroutine-kind-optionp)
               (new-constness rustc-constp)
               (first rustc-spanp))
  :short "The spans of the qualifiers of a function or of a function type,
          from the token after them,
          and the span of the first of them, or of that token if none."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser reads @('const'), @('async'), @('unsafe') or @('safe'),
     and @('extern') with its ABI, in this order,
     before @('fn') (@('parse_fn_front_matter')).
     So they are found from @('fn') backwards.
     The span of @('extern') covers its ABI (@('parse_extern'))."))
  (b* (((mv ext first)
        (rustc-extern-case
         ext
         :none (mv (rustc-extern-none) (rustc-span-fix next))
         :implicit (b* ((keyword (rustc-token-before next tp)))
                     (mv (rustc-extern-implicit
                          (rustc-span-fill ext.a0 keyword))
                         keyword))
         :explicit (b* ((abi (rustc-token-before next tp))
                        (keyword (rustc-token-before abi tp)))
                     (mv (rustc-extern-explicit
                          ext.a0
                          (rustc-span-fill ext.a1
                                           (rustc-span-join keyword abi)))
                         keyword))))
       ((mv safety first)
        (if (rustc-safety-case safety :default)
            (mv (rustc-safety-default) first)
          (b* ((keyword (rustc-token-before first tp)))
            (mv (fill-safety-at safety keyword) keyword))))
       ((mv coroutine-kind first)
        (rustc-coroutine-kind-option-case
         coroutine-kind
         :some (b* ((keyword (rustc-token-before first tp))
                    (span (rustc-coroutine-kind-async->span
                           coroutine-kind.value)))
                 (mv (rustc-coroutine-kind-option-some
                      (rustc-coroutine-kind-async
                       (rustc-span-fill span keyword)))
                     keyword))
         :none (mv (rustc-coroutine-kind-option-none) first)))
       ((mv constness first)
        (rustc-const-case
         constness
         :yes (b* ((keyword (rustc-token-before first tp)))
                (mv (rustc-const-yes (rustc-span-fill constness.a0 keyword))
                    keyword))
         :no (mv (rustc-const-no) first))))
    (mv ext safety coroutine-kind constness first)))

(define fill-fn-header ((header rustc-fn-headerp)
                        (fn-keyword rustc-spanp)
                        (tp token-position-tablesp))
  :returns (new-header rustc-fn-headerp)
  :short "The spans of the qualifiers of a function,
          from the keyword @('fn')."
  (b* (((rustc-fn-header header) header)
       ((mv ext safety coroutine-kind constness &)
        (fill-keywords-before header.ext
                              header.safety
                              header.coroutine-kind
                              header.constness
                              fn-keyword
                              tp)))
    (make-rustc-fn-header :safety safety
                          :coroutine-kind coroutine-kind
                          :constness constness
                          :ext ext)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items.

(define fill-inherited-visibility ((vis rustc-visibilityp)
                                   (span rustc-spanp))
  :returns (new-vis rustc-visibilityp)
  :short "The span of an inherited visibility:
          the empty span where the node that has it starts
          (rustc's @('parse_visibility'))."
  (b* (((rustc-visibility vis) vis))
    (if (rustc-visibility-kind-case vis.kind :inherited)
        (change-rustc-visibility
         vis :span (rustc-span-fill vis.span (rustc-span-start-point span)))
      (rustc-visibility-fix vis))))

(define fill-generics-after ((generics rustc-genericsp)
                             (prev rustc-spanp))
  :returns (new-generics rustc-genericsp)
  :short "The span of generic parameters that are not written:
          the empty span after the token before them
          (rustc's @('parse_generics'))."
  (b* (((rustc-generics generics) generics))
    (change-rustc-generics
     generics
     :span (rustc-span-fill generics.span (rustc-span-end-point prev)))))

(define fill-where-after ((generics rustc-genericsp)
                          (prev rustc-spanp))
  :returns (new-generics rustc-genericsp)
  :short "The span of a where clause that is not written:
          the empty span after the token before it
          (rustc's @('parse_where_clause') and @('parse_generics'))."
  (b* (((rustc-generics generics) generics)
       ((rustc-where-clause where) generics.where-clause))
    (if where.has-where-token
        (rustc-generics-fix generics)
      (change-rustc-generics
       generics
       :where-clause (change-rustc-where-clause
                      where
                      :span (rustc-span-fill where.span
                                             (rustc-span-end-point prev)))))))

(define fill-fn ((fn rustc-fnp)
                 (item-span rustc-spanp)
                 (ident rustc-identp)
                 (tp token-position-tablesp))
  :returns (new-fn rustc-fnp)
  :short "The spans of a function, from those of its item."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after its name.
     Its signature goes from the start of its item
     to the token before its body,
     or to the end of its item, which is the semicolon,
     if it has no body (rustc's @('parse_fn') and @('parse_fn_body')).
     Its qualifiers are before the keyword @('fn'),
     which is the token before its name."))
  (b* (((rustc-fn fn) fn)
       ((rustc-fn-sig sig) fn.sig)
       ((rustc-fn-decl decl) sig.decl)
       (body fn.body)
       (sig-hi (rustc-block-option-case
                body
                :some (rustc-token-before (rustc-block->span body.value) tp)
                :none item-span))
       (generics (fill-generics-after fn.generics (rustc-ident->span ident)))
       ((rustc-generics generics) generics)
       ((rustc-where-clause where) generics.where-clause)
       ;; The last token of the declaration, before where, the body, or ;
       ;; (rustc's parse_ret_ty and parse_where_clause).
       (anchor (cond (where.has-where-token where.span)
                     ((rustc-block-option-case body :some)
                      (rustc-block->span (rustc-block-option-some->value body)))
                     (t (rustc-token-before (rustc-span-end-point item-span)
                                            tp))))
       (decl-end (rustc-span-end-point (rustc-token-before anchor tp)))
       (where (if where.has-where-token
                  where
                (change-rustc-where-clause
                 where :span (rustc-span-fill where.span decl-end))))
       (output decl.output)
       (output (rustc-fn-ret-ty-case
                output
                :default (rustc-fn-ret-ty-default
                          (rustc-span-fill output.a0 decl-end))
                :ty (rustc-fn-ret-ty-fix output))))
    (change-rustc-fn
     fn
     :generics (change-rustc-generics generics :where-clause where)
     :sig (change-rustc-fn-sig
           sig
           :header (fill-fn-header sig.header
                                   (rustc-token-before (rustc-ident->span ident)
                                                       tp)
                                   tp)
           :decl (change-rustc-fn-decl decl :output output)
           :span (rustc-span-fill sig.span
                                  (rustc-span-join item-span sig-hi))))))

(define impl-keyword-span ((item-span rustc-spanp) (tp token-position-tablesp))
  :returns (span rustc-spanp)
  :short "The span of the keyword @('impl') of an implementation:
          the first token of the item, or the next if that is @('unsafe')."
  (b* ((first (rustc-token-at-start item-span tp)))
    (token+span-option-case
     first
     :some (if (equal (token+span->token first.val) (token-keyword "unsafe"))
               (rustc-token-after (token-to-rustc-span first) tp)
             (token-to-rustc-span first))
     :none (rustc-span-none))))

(define fill-impl ((impl rustc-implp)
                   (item-span rustc-spanp)
                   (tp token-position-tablesp))
  :returns (new-impl rustc-implp)
  :short "The spans of an implementation."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after @('impl'),
     and its where clause, if not written,
     the empty span after its self type.
     Its @('unsafe') is the first token of its item,
     and its @('!') the token before its trait
     (rustc's @('parse_item_impl') and @('parse_polarity'))."))
  (b* (((rustc-impl impl) impl)
       (of-trait impl.of-trait)
       (trait (rustc-trait-ref-option-case
               of-trait
               :some (rustc-path->span (rustc-trait-ref->path of-trait.value))
               :none (rustc-span-none)))
       (polarity impl.polarity)
       (polarity (rustc-impl-polarity-case
                  polarity
                  :negative (rustc-impl-polarity-negative
                             (rustc-span-fill polarity.a0
                                              (rustc-token-before trait tp)))
                  :positive (rustc-impl-polarity-positive))))
    (change-rustc-impl
     impl
     :safety (fill-safety-at impl.safety (rustc-first-token item-span tp))
     :polarity polarity
     :generics (fill-where-after
                (fill-generics-after impl.generics
                                     (impl-keyword-span item-span tp))
                (rustc-ty->span impl.self-ty)))))

(define rustc-generic-bound-span ((bound rustc-generic-boundp))
  :returns (span rustc-spanp)
  :short "The span of a bound."
  (rustc-generic-bound-case
   bound
   :trait (rustc-poly-trait-ref->span bound.a0)
   :outlives (rustc-ident->span (rustc-lifetime->ident bound.a0))
   :use bound.a1))

(define rustc-last-bound-span ((bounds rustc-generic-bound-listp))
  :returns (span rustc-spanp)
  :short "The span of the last bound, or @(':none') if there is none."
  (cond ((endp bounds) (rustc-span-none))
        ((endp (cdr bounds)) (rustc-generic-bound-span (car bounds)))
        (t (rustc-last-bound-span (cdr bounds)))))

(define fill-trait ((trait rustc-traitp)
                    (ident rustc-identp)
                    (tp token-position-tablesp))
  :returns (new-trait rustc-traitp)
  :short "The spans of a trait."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after its name,
     and its where clause, if not written,
     the empty span after its bounds,
     or after its generic parameters if it has no bounds.
     Its @('unsafe') is the token before @('trait'),
     which is the token before its name
     (rustc's @('parse_item_trait'))."))
  (b* (((rustc-trait trait) trait)
       (name (rustc-ident->span ident))
       (generics (fill-generics-after trait.generics name))
       (bounds (rustc-last-bound-span trait.bounds))
       (prev (if (rustc-span-nonep bounds)
                 (rustc-generics->span generics)
               bounds)))
    (change-rustc-trait
     trait
     :safety (fill-safety-at trait.safety
                             (rustc-token-before (rustc-token-before name tp)
                                                 tp))
     :generics (fill-where-after generics prev))))

(define fill-ty-alias ((alias rustc-ty-aliasp)
                       (item-span rustc-spanp)
                       (ident rustc-identp)
                       (tp token-position-tablesp))
  :returns (new-alias rustc-ty-aliasp)
  :short "The spans of a type alias."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after its name.
     It has a where clause before @('=') and one after its type
     (rustc's @('parse_type_alias')).
     If not written, the first one has the empty span
     after the token before @('='),
     and the second one the empty span
     after the token before the semicolon at the end of its item;
     without a type, both have the second span."))
  (b* (((rustc-ty-alias alias) alias)
       (generics (fill-generics-after alias.generics (rustc-ident->span ident)))
       ((rustc-ty-alias-where-clauses clauses) alias.where-clauses)
       ((rustc-ty-alias-where-clause before) clauses.before)
       ((rustc-ty-alias-where-clause after) clauses.after)
       (end (rustc-span-end-point
             (rustc-token-before (rustc-last-token item-span tp) tp)))
       (ty alias.ty)
       (before-end (rustc-ty-option-case
                    ty
                    :some (rustc-span-end-point
                           (rustc-token-before
                            (rustc-token-before (rustc-ty->span ty.value) tp)
                            tp))
                    :none end)))
    (change-rustc-ty-alias
     alias
     :generics generics
     :where-clauses (change-rustc-ty-alias-where-clauses
                     clauses
                     :before (change-rustc-ty-alias-where-clause
                              before
                              :span (rustc-span-fill before.span before-end))
                     :after (change-rustc-ty-alias-where-clause
                             after
                             :span (rustc-span-fill after.span end))))))

(define fill-const-item ((const rustc-const-itemp) (ident rustc-identp))
  :returns (new-const rustc-const-itemp)
  :short "The spans of a constant item."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after its name,
     and its where clause, if not written,
     the empty span after its type
     (rustc's @('parse_const_item'))."))
  (b* (((rustc-const-item const) const)
       (generics (fill-generics-after const.generics
                                      (rustc-ident->span ident))))
    (change-rustc-const-item
     const
     :generics (fill-where-after generics (rustc-ty->span const.ty)))))

(define fill-static ((static rustc-static-itemp)
                     (ident rustc-identp)
                     (tp token-position-tablesp))
  :returns (new-static rustc-static-itemp)
  :short "The span of the @('unsafe') or @('safe') of a static item:
          the token before @('static'),
          which is the token before its name, or before @('mut')
          (rustc's @('parse_global_static_front_matter'))."
  (b* (((rustc-static-item static) static)
       (before-name (rustc-token-before (rustc-ident->span ident) tp))
       (keyword (if (rustc-mutability-case static.mutability :mut)
                    (rustc-token-before before-name tp)
                  before-name)))
    (change-rustc-static-item
     static
     :safety (fill-safety-at static.safety
                             (rustc-token-before keyword tp)))))

(define fill-foreign-mod ((mod rustc-foreign-modp)
                          (item-span rustc-spanp)
                          (tp token-position-tablesp))
  :returns (new-mod rustc-foreign-modp)
  :short "The spans of the keywords of a block of @('extern'):
          its @('unsafe') is the first token of its item,
          and its @('extern') the first token after any @('unsafe')
          (rustc's @('parse_item_foreign_mod'))."
  (b* (((rustc-foreign-mod mod) mod)
       (first (rustc-first-token item-span tp))
       (keyword (if (rustc-safety-case mod.safety :default)
                    first
                  (rustc-token-after first tp))))
    (change-rustc-foreign-mod
     mod
     :extern-span (rustc-span-fill mod.extern-span keyword)
     :safety (fill-safety-at mod.safety first))))

(define fill-mod-kind ((kind rustc-mod-kindp)
                       (attrs rustc-attribute-listp)
                       (ident rustc-identp)
                       (item-span rustc-spanp)
                       (tp token-position-tablesp))
  :returns (new-kind rustc-mod-kindp)
  :short "The spans of a module written in its item."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_mod') reads the module from the token after @('{'),
     which is the token after the name.
     The span of the text of the module goes from that token
     to the @('}') at the end of the item,
     and the span where expansion puts the prelude
     is the empty span at the first token after the inner attributes,
     which come last among the attributes of the item."))
  (rustc-mod-kind-case
   kind
   :loaded (b* (((rustc-mod-spans spans) kind.a2)
                (open (rustc-token-after (rustc-ident->span ident) tp))
                (first (rustc-token-after open tp))
                (inner (rustc-last-inner-attribute-span attrs))
                (post (if (rustc-span-nonep inner)
                          first
                        (rustc-token-after inner tp))))
             (rustc-mod-kind-loaded
              kind.a0
              kind.a1
              (make-rustc-mod-spans
               :inner-span (rustc-span-fill spans.inner-span
                                            (rustc-span-join first item-span))
               :inject-use-span (rustc-span-fill spans.inject-use-span
                                                 (rustc-span-start-point
                                                  post)))))
   :unloaded (rustc-mod-kind-unloaded)))

(define fill-item-kind ((kind rustc-item-kindp)
                        (item-span rustc-spanp)
                        (ident rustc-identp)
                        (attrs rustc-attribute-listp)
                        (tp token-position-tablesp))
  :returns (new-kind rustc-item-kindp)
  :short "The spans of the kind of an item, from those of the item."
  (b* ((name (rustc-ident->span ident)))
    (rustc-item-kind-case
     kind
     :fn (rustc-item-kind-fn (fill-fn kind.a0 item-span ident tp))
     :static (rustc-item-kind-static (fill-static kind.a0 ident tp))
     :const (rustc-item-kind-const (fill-const-item kind.a0 ident))
     :mod (rustc-item-kind-mod kind.a0
                               (fill-mod-kind kind.a1 attrs ident item-span tp))
     :foreign-mod (rustc-item-kind-foreign-mod
                   (fill-foreign-mod kind.a0 item-span tp))
     :struct (b* ((generics (fill-generics-after kind.a1 name))
                  ;; A tuple struct has its where clause after its fields,
                  ;; whose ) is the token before the ; at the end.
                  (prev (if (rustc-variant-data-case kind.a0 :tuple)
                            (rustc-token-before
                             (rustc-token-before
                              (rustc-span-end-point item-span) tp)
                             tp)
                          (rustc-generics->span generics))))
               (rustc-item-kind-struct kind.a0
                                       (fill-where-after generics prev)))
     :enum (b* ((generics (fill-generics-after kind.a1 name)))
             (rustc-item-kind-enum
              kind.a0
              (fill-where-after generics (rustc-generics->span generics))))
     :union (b* ((generics (fill-generics-after kind.a1 name)))
              (rustc-item-kind-union
               kind.a0
               (fill-where-after generics (rustc-generics->span generics))))
     :trait (rustc-item-kind-trait (fill-trait kind.a0 ident tp))
     :ty-alias (rustc-item-kind-ty-alias
                (fill-ty-alias kind.a0 item-span ident tp))
     :impl (rustc-item-kind-impl (fill-impl kind.a0 item-span tp))
     :otherwise (rustc-item-kind-fix kind))))

(define fill-assoc-item-kind ((kind rustc-assoc-item-kindp)
                              (item-span rustc-spanp)
                              (ident rustc-identp)
                              (tp token-position-tablesp))
  :returns (new-kind rustc-assoc-item-kindp)
  :short "The spans of the kind of an associated item."
  (rustc-assoc-item-kind-case
   kind
   :fn (rustc-assoc-item-kind-fn (fill-fn kind.a0 item-span ident tp))
   :const (rustc-assoc-item-kind-const (fill-const-item kind.a0 ident))
   :type (rustc-assoc-item-kind-type
          (fill-ty-alias kind.a0 item-span ident tp))
   :otherwise (rustc-assoc-item-kind-fix kind)))

(define fill-foreign-item-kind ((kind rustc-foreign-item-kindp)
                                (item-span rustc-spanp)
                                (ident rustc-identp)
                                (tp token-position-tablesp))
  :returns (new-kind rustc-foreign-item-kindp)
  :short "The spans of the kind of a foreign item."
  (rustc-foreign-item-kind-case
   kind
   :fn (rustc-foreign-item-kind-fn (fill-fn kind.a0 item-span ident tp))
   :static (rustc-foreign-item-kind-static (fill-static kind.a0 ident tp))
   :ty-alias (rustc-foreign-item-kind-ty-alias
              (fill-ty-alias kind.a0 item-span ident tp))
   :otherwise (rustc-foreign-item-kind-fix kind)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The crate.

(define fill-crate-spans ((spans rustc-mod-spansp)
                          (attrs rustc-attribute-listp)
                          (items rustc-item-listp)
                          (tp token-position-tablesp))
  :returns (new-spans rustc-mod-spansp)
  :short "The spans of the crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_mod') reads the crate from its first token,
     which is that of its first inner attribute,
     or that of its first item, with the outer attributes of the item.
     The span of the text goes from that token to the last one,
     which is that of the last item,
     or that of the last inner attribute if there is no item:
     rustc's parser gives the end of the text
     the span of the token before it (@('bump')).
     The span where expansion puts the prelude
     is the empty span at the first token after the inner attributes,
     which is that of the first item;
     if there is no item, that token is the end of the text,
     with the span of the last token."))
  (b* (((rustc-mod-spans spans) spans)
       (inner (rustc-last-inner-attribute-span attrs))
       (first-item (if (consp items)
                       (rustc-outer-start (rustc-item->attrs (car items))
                                          (rustc-item->span (car items)))
                     (rustc-span-none)))
       (first (if (consp attrs)
                  (rustc-attribute->span (car attrs))
                first-item))
       (last (if (consp items) (rustc-last-item-span items) inner))
       (post (cond ((consp items) first-item)
                   ((consp attrs) (rustc-last-token inner tp))
                   (t (rustc-span-none)))))
    (make-rustc-mod-spans
     :inner-span (rustc-span-fill spans.inner-span (rustc-span-join first last))
     :inject-use-span (rustc-span-fill spans.inject-use-span
                                       (rustc-span-start-point post)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Parameters.

(define self-param-p ((pat rustc-patp))
  :returns (yes/no booleanp)
  :short "Check if the pattern of a parameter is @('self')."
  (b* ((kind (rustc-pat->kind pat)))
    (and (rustc-pat-kind-case kind :ident)
         (equal (rustc-ident->name (rustc-pat-kind-ident->a1 kind))
                (string=>nats "self")))))

(define shorthand-self-ty-p ((ty rustc-typ))
  :returns (yes/no booleanp)
  :short "Check if the type of a @('self') parameter is implicit:
          @('ImplicitSelf') for @('self'),
          or a reference to it for @('&self')."
  (b* ((kind (rustc-ty->kind ty)))
    (or (rustc-ty-kind-case kind :implicit-self)
        (and (rustc-ty-kind-case kind :ref)
             (rustc-ty-kind-case
              (rustc-ty->kind (rustc-mut-ty->ty (rustc-ty-kind-ref->a1 kind)))
              :implicit-self)))))

(define fill-shorthand-self-ty ((ty rustc-typ)
                                (self-span rustc-spanp)
                                (span rustc-spanp))
  :returns (new-ty rustc-typ)
  :short "The spans of the implicit type of a @('self') parameter:
          @('ImplicitSelf') has the span of the keyword,
          and a reference to it has the span of the parameter."
  (b* (((rustc-ty ty) ty)
       (kind ty.kind))
    (rustc-ty-kind-case
     kind
     :implicit-self (change-rustc-ty ty :span (rustc-span-fill ty.span
                                                               self-span))
     :ref (b* (((rustc-mut-ty mt) kind.a1))
            (change-rustc-ty
             ty
             :kind (rustc-ty-kind-ref
                    kind.a0
                    (change-rustc-mut-ty
                     mt
                     :ty (change-rustc-ty
                          mt.ty
                          :span (rustc-span-fill (rustc-ty->span mt.ty)
                                                 self-span))))
             :span (rustc-span-fill ty.span span)))
     :otherwise (rustc-ty-fix ty))))

(define fill-self-param ((param rustc-paramp) (tp token-position-tablesp))
  :returns (new-param rustc-paramp)
  :short "The spans of a @('self') parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('Param::from_self') gives the parameter and its pattern
     the span from the start of the parameter
     to the end of the keyword @('self'),
     and the identifier the span of the keyword.
     For @('self: T'), the span ends at the keyword, without the type;
     the keyword is the token before the colon before the type."))
  (b* (((rustc-param param) param)
       ((unless (self-param-p param.pat)) (rustc-param-fix param))
       (shorthand (shorthand-self-ty-p param.ty))
       (self-span
        (if shorthand
            (rustc-token-before (rustc-span-end-point param.span) tp)
          (rustc-token-before (rustc-token-before (rustc-ty->span param.ty)
                                                  tp)
                              tp)))
       (span (rustc-span-join param.span self-span))
       ((rustc-pat pat) param.pat)
       (pat-kind pat.kind)
       (new-pat-kind
        (rustc-pat-kind-case
         pat-kind
         :ident (rustc-pat-kind-ident
                 pat-kind.a0
                 (change-rustc-ident
                  pat-kind.a1
                  :span (rustc-span-fill (rustc-ident->span pat-kind.a1)
                                         self-span))
                 pat-kind.a2)
         :otherwise (rustc-pat-kind-fix pat-kind))))
    (make-rustc-param :attrs param.attrs
                      :ty (if shorthand
                              (fill-shorthand-self-ty param.ty self-span span)
                            param.ty)
                      :pat (change-rustc-pat pat :kind new-pat-kind :span span)
                      :span span)))

(define fill-unnamed-param ((param rustc-paramp) (tp token-position-tablesp))
  :returns (new-param rustc-paramp)
  :short "The spans of the pattern of a parameter without a name."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_param_general') gives the identifier pattern
     with the empty name the span of the type,
     and its name the span of the last token of the type."))
  (b* (((rustc-param param) param)
       ((rustc-pat pat) param.pat)
       (kind pat.kind))
    (rustc-pat-kind-case
     kind
     :ident (b* (((rustc-ident ident) kind.a1)
                 ((unless (and (endp ident.name)
                               (rustc-span-nonep pat.span)))
                  (rustc-param-fix param))
                 (ty (rustc-ty->span param.ty)))
              (change-rustc-param
               param
               :pat (change-rustc-pat
                     pat
                     :kind (rustc-pat-kind-ident
                            kind.a0
                            (change-rustc-ident
                             ident
                             :span (rustc-span-fill
                                    ident.span
                                    (rustc-type-last-token ty tp)))
                            kind.a2)
                     :span ty)))
     :otherwise (rustc-param-fix param))))

(define fill-infer-param ((param rustc-paramp))
  :returns (new-param rustc-paramp)
  :short "The span of the inferred type of a parameter of a closure
          without a type: that of its pattern
          (rustc's @('parse_fn_block_param'))."
  (b* (((rustc-param param) param)
       ((rustc-ty ty) param.ty))
    (if (rustc-ty-kind-case ty.kind :infer)
        (change-rustc-param
         param
         :ty (change-rustc-ty ty :span (rustc-span-fill
                                        ty.span
                                        (rustc-pat->span param.pat))))
      (rustc-param-fix param))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions and paths.

(define fill-move ((capture rustc-capture-byp) (span rustc-spanp))
  :returns (new-capture rustc-capture-byp)
  :short "The span of the keyword @('move')
          (rustc's @('parse_capture_clause'))."
  (rustc-capture-by-case
   capture
   :value (rustc-capture-by-value (rustc-span-fill capture.move-kw span))
   :ref (rustc-capture-by-ref)))

(define fill-closure ((closure rustc-closurep)
                      (span rustc-spanp)
                      (tp token-position-tablesp))
  :returns (new-closure rustc-closurep)
  :short "The spans of a closure, from the span of its expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_expr_closure') reads @('async'), then @('move'),
     from the first token of the closure,
     then its parameters between @('|') and @('|'), or @('||')
     (@('parse_fn_block_decl')),
     and its return type, if any.
     The span of the parameters goes from the first @('|')
     to the last one, which is the token before @('->') if there is a type,
     else the token before its body, with the outer attributes of the body.
     The span of the declaration goes from the start of the closure
     to the end of the type, or to the last @('|').
     A return type that is not written
     has the empty span after the last @('|') (@('parse_ret_ty'))."))
  (b* (((rustc-closure closure) closure)
       (first (rustc-first-token span tp))
       (async closure.coroutine-kind)
       ((mv async next)
        (rustc-coroutine-kind-option-case
         async
         :some (b* ((async-span (rustc-coroutine-kind-async->span
                                 async.value)))
                 (mv (rustc-coroutine-kind-option-some
                      (rustc-coroutine-kind-async
                       (rustc-span-fill async-span first)))
                     (rustc-token-after first tp)))
         :none (mv (rustc-coroutine-kind-option-none) first)))
       (capture closure.capture-clause)
       ((mv capture next)
        (rustc-capture-by-case
         capture
         :value (mv (fill-move capture next) (rustc-token-after next tp))
         :ref (mv (rustc-capture-by-ref) next)))
       ((rustc-fn-decl decl) closure.fn-decl)
       ((rustc-expr body) closure.body)
       (output decl.output)
       (last (rustc-fn-ret-ty-case
              output
              :ty (rustc-token-before (rustc-token-before
                                       (rustc-ty->span output.a0) tp)
                                      tp)
              :default (rustc-token-before (rustc-outer-start body.attrs
                                                              body.span)
                                           tp)))
       (decl-end (rustc-fn-ret-ty-case output
                                       :ty (rustc-ty->span output.a0)
                                       :default last))
       (output (rustc-fn-ret-ty-case
                output
                :ty (rustc-fn-ret-ty-fix output)
                :default (rustc-fn-ret-ty-default
                          (rustc-span-fill output.a0
                                           (rustc-span-end-point last))))))
    (change-rustc-closure
     closure
     :coroutine-kind async
     :capture-clause capture
     :fn-decl (change-rustc-fn-decl decl :output output)
     :fn-decl-span (rustc-span-fill closure.fn-decl-span
                                    (rustc-span-join span decl-end))
     :fn-arg-span (rustc-span-fill closure.fn-arg-span
                                   (rustc-span-join next last)))))

(define rustc-let-span ((kind rustc-expr-kindp) (tp token-position-tablesp))
  :returns (span rustc-spanp)
  :short "The span of @('let') in a condition, from the kind of its expression,
          or @(':none') for another kind."
  :long
  (xdoc::topstring
   (xdoc::p
    "It goes from @('let'), which is the token before the pattern,
     to the end of the scrutinee (rustc's @('parse_expr_let'))."))
  (rustc-expr-kind-case
   kind
   :let (rustc-span-join (rustc-token-before (rustc-pat->span kind.a0) tp)
                         (rustc-expr->span kind.a1))
   :otherwise (rustc-span-none)))

(define fill-expr-kind ((kind rustc-expr-kindp)
                        (span rustc-spanp)
                        (tp token-position-tablesp))
  :returns (new-kind rustc-expr-kindp)
  :short "The spans of the kind of an expression,
          from the span of the expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of a method call goes from the name of the method
     to the end of the expression (rustc's @('parse_dot_suffix')).
     The span of a binary operator, or of an operator of assignment,
     is the token after its left operand.
     The span of a block of @('unsafe') is that of the expression,
     with the keyword (rustc's @('parse_block_common'),
     from the keyword).")
   (xdoc::p
    "The span of @('let') in a condition is that of the expression
     (rustc's @('parse_expr_let')),
     that of @('loop') is the token before the block,
     and that of @('await') is the last token of the expression.
     The span of the declaration of a block of @('async')
     goes from @('async') to @('move'), if any (rustc's @('parse_gen_block')).
     The span of a literal under @('-') in a pattern
     is the last token of the negation
     (rustc's @('parse_literal_maybe_minus'))."))
  (rustc-expr-kind-case
   kind
   :closure (rustc-expr-kind-closure (fill-closure kind.a0 span tp))
   :gen
   (b* ((async (rustc-first-token span tp))
        (capture kind.a0)
        (decl (rustc-capture-by-case
               capture
               :value (rustc-span-join async (rustc-token-after async tp))
               :ref async)))
     (rustc-expr-kind-gen (fill-move capture (rustc-token-after async tp))
                          kind.a1
                          kind.a2
                          (rustc-span-fill kind.a3 decl)))
   :let (rustc-expr-kind-let kind.a0 kind.a1 (rustc-span-fill kind.a2 span))
   :loop (rustc-expr-kind-loop
          kind.a0
          kind.a1
          (rustc-span-fill kind.a2
                           (rustc-token-before (rustc-block->span kind.a0)
                                               tp)))
   :await (rustc-expr-kind-await kind.a0
                                 (rustc-span-fill kind.a1
                                                  (rustc-last-token span tp)))
   :assign-op
   (b* (((rustc-bin-op op) kind.a0))
     (rustc-expr-kind-assign-op
      (change-rustc-bin-op
       op
       :span (rustc-span-fill op.span
                              (rustc-token-after
                               (rustc-expr->span kind.a1) tp)))
      kind.a1
      kind.a2))
   :unary
   (b* (((rustc-expr operand) kind.a1))
     (rustc-expr-kind-unary
      kind.a0
      (change-rustc-expr operand
                         :span (rustc-span-fill operand.span
                                                (rustc-last-token span tp)))))
   :method-call
   (b* (((rustc-method-call call) kind.a0))
     (rustc-expr-kind-method-call
      (change-rustc-method-call
       call
       :span (rustc-span-fill
              call.span
              (rustc-span-join (rustc-ident->span
                                (rustc-path-segment->ident call.seg))
                               span)))))
   :binary
   (b* (((rustc-bin-op op) kind.a0))
     (rustc-expr-kind-binary
      (change-rustc-bin-op
       op
       :span (rustc-span-fill op.span
                              (rustc-token-after
                               (rustc-expr->span kind.a1) tp)))
      kind.a1
      kind.a2))
   :block
   (b* (((rustc-block block) kind.a0))
     (if (rustc-block-check-mode-case block.rules :unsafe)
         (rustc-expr-kind-block (change-rustc-block block :span span)
                                kind.a1)
       (rustc-expr-kind-fix kind)))
   :assign
   (rustc-expr-kind-assign
    kind.a0
    kind.a1
    (rustc-span-fill kind.a2 (rustc-token-after (rustc-expr->span kind.a0)
                                                tp)))
   :index
   (rustc-expr-kind-index
    kind.a0
    kind.a1
    (rustc-span-fill kind.a2
                     (rustc-span-join (rustc-token-after
                                       (rustc-expr->span kind.a0) tp)
                                      span)))
   :otherwise (rustc-expr-kind-fix kind)))

(define fill-segment-args ((args rustc-generic-args-optionp)
                           (name rustc-spanp)
                           (tp token-position-tablesp))
  :returns (new-args rustc-generic-args-optionp)
  :short "The spans of parenthesized generic arguments."
  :long
  (xdoc::topstring
   (xdoc::p
    "Their span covers the name of the segment.
     The span of their inputs goes from @('(') to @(')'),
     which is the token before @('->') if there is a return type,
     else the last token of the arguments.
     A return type that is not written
     has the empty span after @(')')
     (rustc's @('parse_path_segment'))."))
  (rustc-generic-args-option-case
   args
   :some (b* ((value args.value))
           (rustc-generic-args-case
            value
            :parenthesized
            (b* (((rustc-parenthesized-args pargs) value.a0)
                 (output pargs.output)
                 (close (rustc-fn-ret-ty-case
                         output
                         :ty (rustc-token-before
                              (rustc-token-before (rustc-ty->span output.a0)
                                                  tp)
                              tp)
                         :default (rustc-last-token pargs.span tp)))
                 (output (rustc-fn-ret-ty-case
                          output
                          :ty (rustc-fn-ret-ty-fix output)
                          :default (rustc-fn-ret-ty-default
                                    (rustc-span-fill
                                     output.a0
                                     (rustc-span-end-point close))))))
              (rustc-generic-args-option-some
               (rustc-generic-args-parenthesized
                (change-rustc-parenthesized-args
                 pargs
                 :span (rustc-span-join name pargs.span)
                 :inputs-span (rustc-span-fill pargs.inputs-span
                                               (rustc-span-join pargs.span
                                                                close))
                 :output output))))
            :otherwise (rustc-generic-args-option-fix args)))
   :none (rustc-generic-args-option-none)))

(define fill-keyword-path ((path rustc-pathp) (keyword rustc-spanp))
  :returns (new-path rustc-pathp)
  :short "The spans of the path of one keyword: that of the keyword."
  (b* (((rustc-path path) path)
       (segments path.segments)
       ((unless (consp segments)) (rustc-path-fix path))
       ((rustc-path-segment segment) (car segments))
       ((rustc-ident ident) segment.ident))
    (change-rustc-path
     path
     :span (rustc-span-fill path.span keyword)
     :segments (cons (change-rustc-path-segment
                      segment
                      :ident (change-rustc-ident
                              ident
                              :span (rustc-span-fill ident.span keyword)))
                     (cdr segments)))))

(define fill-restricted-visibility ((kind rustc-visibility-kindp)
                                    (span rustc-spanp)
                                    (tp token-position-tablesp))
  :returns (new-kind rustc-visibility-kindp)
  :short "The spans of the path of @('pub(crate)'), @('pub(self)'),
          or @('pub(super)'): that of the keyword,
          which is the token before the last one of the visibility
          (rustc's @('parse_visibility'))."
  (rustc-visibility-kind-case
   kind
   :restricted (if kind.shorthand
                   (make-rustc-visibility-kind-restricted
                    :path (fill-keyword-path
                           kind.path
                           (rustc-token-before (rustc-last-token span tp) tp))
                    :shorthand t)
                 (rustc-visibility-kind-fix kind))
   :otherwise (rustc-visibility-kind-fix kind)))

(define fill-path-root ((path rustc-pathp) (tp token-position-tablesp))
  :returns (new-path rustc-pathp)
  :short "The span of the segment @('{{root}}') of a path
          that starts with @('::')."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the empty span where @('::') starts
     (rustc's @('parse_path_inner')).
     That @('::') is the token before the next segment, if any,
     else the path is only @('::'), in a @('use') tree,
     where it starts the path."))
  (b* (((rustc-path path) path)
       (segments path.segments)
       ((unless (consp segments)) (rustc-path-fix path))
       ((rustc-path-segment root) (car segments))
       ((rustc-ident ident) root.ident)
       ((unless (and (equal ident.name (string=>nats "{{root}}"))
                     (rustc-span-nonep ident.span)))
        (rustc-path-fix path))
       (colons (if (consp (cdr segments))
                   (rustc-token-before
                    (rustc-ident->span (rustc-path-segment->ident
                                        (cadr segments)))
                    tp)
                 path.span)))
    (change-rustc-path
     path
     :segments (cons (change-rustc-path-segment
                      root
                      :ident (change-rustc-ident
                              ident
                              :span (rustc-span-start-point colons)))
                     (cdr segments)))))

(define qself-close-span ((ty rustc-spanp) (tp token-position-tablesp))
  :returns (span rustc-spanp)
  :short "The span of the @('>') of a qualified self type without @('as')
          (rustc's @('parse_qpath'))."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the token after the type,
     or the second character of @('>>') if the type ends in that token,
     which rustc's parser splits."))
  (rustc-span-case
   ty
   :none (rustc-span-none)
   :offsets (b* ((after (token-after ty.hi tp)))
              (token+span-option-case
               after
               :some (rustc-span-of-character
                      (span->start (token+span->span after.val)))
               :none (rustc-span-of-character ty.hi)))))

(define fill-use-tree ((tree rustc-use-treep) (tp token-position-tablesp))
  :returns (new-tree rustc-use-treep)
  :short "The spans of a @('use') tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "A tree without a path before @('{'), @('*'), or @('::')
     has a prefix path with the empty span at its start,
     with the segment @('{{root}}') if it starts with @('::')
     (rustc's @('parse_use_tree')).
     The span of the trees in braces goes from @('{')
     to the end of the tree (rustc's @('parse_use_tree_glob_or_nested')):
     @('{') is the token after the @('::') after the prefix,
     if the prefix has segments, else the first token of the tree."))
  (b* (((rustc-use-tree tree) tree)
       ((rustc-path prefix) tree.prefix)
       (new-prefix (fill-path-root
                    (change-rustc-path
                     prefix
                     :span (rustc-span-fill prefix.span
                                            (rustc-span-start-point tree.span)))
                    tp))
       (kind tree.kind)
       (new-kind
        (rustc-use-tree-kind-case
         kind
         :nested (b* ((after-prefix (rustc-token-after
                                     (rustc-path->span new-prefix)
                                     tp))
                      (open (if (consp prefix.segments)
                                (rustc-token-after after-prefix tp)
                              (rustc-first-token tree.span tp))))
                   (make-rustc-use-tree-kind-nested
                    :items kind.items
                    :span (rustc-span-fill kind.span
                                           (rustc-span-join open tree.span))))
         :otherwise (rustc-use-tree-kind-fix kind))))
    (change-rustc-use-tree tree :prefix new-prefix :kind new-kind)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types and patterns.

(define fill-bare-fn ((bare-fn rustc-bare-fn-typ)
                      (span rustc-spanp)
                      (tp token-position-tablesp))
  :returns (new-bare-fn rustc-bare-fn-typ)
  :short "The spans of a function type, from the span of the type."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_ty_bare_fn') reads @('unsafe'),
     then @('extern') with its ABI, then @('fn'),
     after @('for<...>'), if any.
     The span of its declaration goes from the first of these
     to the end of the type.
     @('fn') is the token before @('('),
     which is the token before the first parameter, if any,
     else the token before @(')'),
     which is the token before @('->') if there is a return type,
     else the last token of the type.
     A return type that is not written has the empty span after @(')')."))
  (b* (((rustc-bare-fn-ty bare-fn) bare-fn)
       ((rustc-fn-decl decl) bare-fn.decl)
       (output decl.output)
       (close (rustc-fn-ret-ty-case
               output
               :ty (rustc-token-before
                    (rustc-token-before (rustc-ty->span output.a0) tp)
                    tp)
               :default (rustc-last-token span tp)))
       (open (if (consp decl.inputs)
                 (rustc-token-before (rustc-param->span (car decl.inputs)) tp)
               (rustc-token-before close tp)))
       ((mv ext safety & & first)
        (fill-keywords-before bare-fn.ext
                              bare-fn.safety
                              (rustc-coroutine-kind-option-none)
                              (rustc-const-no)
                              (rustc-token-before open tp)
                              tp))
       (output (rustc-fn-ret-ty-case
                output
                :ty (rustc-fn-ret-ty-fix output)
                :default (rustc-fn-ret-ty-default
                          (rustc-span-fill output.a0
                                           (rustc-span-end-point close))))))
    (change-rustc-bare-fn-ty
     bare-fn
     :ext ext
     :safety safety
     :decl (change-rustc-fn-decl decl :output output)
     :decl-span (rustc-span-fill bare-fn.decl-span
                                 (rustc-span-join first span)))))

(define fill-ty-kind ((kind rustc-ty-kindp)
                      (span rustc-spanp)
                      (tp token-position-tablesp))
  :returns (new-kind rustc-ty-kindp)
  :short "The spans of the kind of a type, from the span of the type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The inner reference of a type written with @('&&')
     starts at the second character
     (rustc's @('parse_ty_common'), with @('expect_and'))."))
  (rustc-ty-kind-case
   kind
   :ref (b* (((rustc-mut-ty mut-ty) kind.a1)
             ((rustc-ty inner) mut-ty.ty))
          (if (and (rustc-ty-kind-case inner.kind :ref)
                   (rustc-span-nonep inner.span))
              (rustc-ty-kind-ref
               kind.a0
               (change-rustc-mut-ty
                mut-ty
                :ty (change-rustc-ty inner
                                     :span (rustc-span-without-first span))))
            (rustc-ty-kind-fix kind)))
   :bare-fn (rustc-ty-kind-bare-fn (fill-bare-fn kind.a0 span tp))
   :otherwise (rustc-ty-kind-fix kind)))

(define fill-pat-kind ((kind rustc-pat-kindp)
                       (span rustc-spanp)
                       (tp token-position-tablesp))
  :returns (new-kind rustc-pat-kindp)
  :short "The spans of the kind of a pattern, from the span of the pattern."
  :long
  (xdoc::topstring
   (xdoc::p
    "The expression of a literal pattern has the span of the pattern
     (rustc's @('parse_pat_with_range_pat')).
     The span of the end of a range pattern
     is the token @('..'), @('..='), or @('...'),
     which is the token after the lower bound, if any,
     else the first token of the pattern (rustc's @('parse_range_end')).
     The inner reference of a pattern written with @('&&')
     starts at the second character (rustc's @('parse_pat_deref'))."))
  (rustc-pat-kind-case
   kind
   :expr (b* (((rustc-expr expr) kind.a0)
              (expr-span (rustc-span-fill expr.span span)))
           (rustc-pat-kind-expr
            (change-rustc-expr expr
                               :span expr-span
                               :kind (fill-expr-kind expr.kind expr-span tp))))
   :range (b* ((lower kind.a0)
               (op (rustc-expr-option-case
                    lower
                    :some (rustc-token-after (rustc-expr->span lower.value) tp)
                    :none (rustc-first-token span tp)))
               ((rustc-spanned-range-end end) kind.a2))
            (rustc-pat-kind-range
             kind.a0
             kind.a1
             (change-rustc-spanned-range-end
              end
              :span (rustc-span-fill end.span op))))
   :ref (b* (((rustc-pat inner) kind.a0))
          (if (and (rustc-pat-kind-case inner.kind :ref)
                   (rustc-span-nonep inner.span))
              (rustc-pat-kind-ref
               (change-rustc-pat inner :span (rustc-span-without-first span))
               kind.a1)
            (rustc-pat-kind-fix kind)))
   :otherwise (rustc-pat-kind-fix kind)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Generic parameters, bounds, statements, and attributes.

(define fill-generic-param ((param rustc-generic-paramp)
                            (tp token-position-tablesp))
  :returns (new-param rustc-generic-paramp)
  :short "The spans of a generic parameter."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @(':') before its bounds is the token after its name
     (rustc's @('parse_generic_params') and @('parse_ty_param')),
     and the @('const') of a constant parameter
     is the token before its name (rustc's @('parse_const_param'))."))
  (b* (((rustc-generic-param param) param)
       (name (rustc-ident->span param.ident))
       (colon param.colon-span)
       (colon (rustc-span-option-case
               colon
               :some (rustc-span-option-some
                      (rustc-span-fill colon.value (rustc-token-after name tp)))
               :none (rustc-span-option-none)))
       (kind param.kind)
       (kind (rustc-generic-param-kind-case
              kind
              :const (make-rustc-generic-param-kind-const
                      :ty kind.ty
                      :kw-span (rustc-span-fill kind.kw-span
                                                (rustc-token-before name tp))
                      :default kind.default)
              :otherwise (rustc-generic-param-kind-fix kind))))
    (change-rustc-generic-param param :colon-span colon :kind kind)))

(define fill-poly-trait-ref ((ref rustc-poly-trait-refp)
                             (tp token-position-tablesp))
  :returns (new-ref rustc-poly-trait-refp)
  :short "The span of the @('?') of a bound:
          the token before its path
          (rustc's @('parse_trait_bound_modifiers'))."
  (b* (((rustc-poly-trait-ref ref) ref)
       ((rustc-trait-bound-modifiers modifiers) ref.modifiers)
       (polarity modifiers.polarity))
    (rustc-bound-polarity-case
     polarity
     :maybe (change-rustc-poly-trait-ref
             ref
             :modifiers (change-rustc-trait-bound-modifiers
                         modifiers
                         :polarity (rustc-bound-polarity-maybe
                                    (rustc-span-fill
                                     polarity.a0
                                     (rustc-token-before
                                      (rustc-path->span
                                       (rustc-trait-ref->path ref.trait-ref))
                                      tp)))))
     :positive (rustc-poly-trait-ref-fix ref))))

(define fill-local-colon ((colon rustc-span-optionp)
                          (ty rustc-ty-optionp)
                          (tp token-position-tablesp))
  :returns (new-colon rustc-span-optionp)
  :short "The span of the @(':') of a @('let') statement:
          the token before its type (rustc's @('parse_local'))."
  (rustc-span-option-case
   colon
   :some (rustc-ty-option-case
          ty
          :some (rustc-span-option-some
                 (rustc-span-fill colon.value
                                  (rustc-token-before (rustc-ty->span ty.value)
                                                      tp)))
          :none (rustc-span-option-fix colon))
   :none (rustc-span-option-none)))

(define fill-attr-item ((item rustc-attr-itemp) (tp token-position-tablesp))
  :returns (new-item rustc-attr-itemp)
  :short "The spans of the keyword @('unsafe') and of @('=') of an attribute."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('unsafe') is the token before the @('(') before its path,
     and @('=') is the token after its path
     (rustc's @('parse_attr_item') and @('parse_attr_args'))."))
  (b* (((rustc-attr-item item) item)
       (path (rustc-path->span item.path))
       (args item.args)
       (args (rustc-attr-args-case
              args
              :eq (make-rustc-attr-args-eq
                   :eq-span (rustc-span-fill args.eq-span
                                             (rustc-token-after path tp))
                   :expr args.expr)
              :otherwise (rustc-attr-args-fix args))))
    (change-rustc-attr-item
     item
     :unsafety (fill-safety-at item.unsafety
                               (rustc-token-before (rustc-token-before path tp)
                                                   tp))
     :args args)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(make-event
 `(fty::deffold-map fill-spans
    :types ,*rustc-abstract-syntax-span-types*
    :extra-args ((tp token-position-tablesp))
    :override
    ((rustc-item
      (b* (((rustc-item x) rustc-item)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (vis (rustc-visibility-fill-spans x.vis tp))
           (ident (rustc-ident-fill-spans x.ident tp))
           (kind (rustc-item-kind-fill-spans x.kind tp)))
        (make-rustc-item :attrs attrs
                         :span x.span
                         :vis (fill-inherited-visibility vis x.span)
                         :ident ident
                         :kind (fill-item-kind kind x.span ident attrs tp)
                         :tokens x.tokens)))
     (rustc-assoc-item
      (b* (((rustc-assoc-item x) rustc-assoc-item)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (vis (rustc-visibility-fill-spans x.vis tp))
           (ident (rustc-ident-fill-spans x.ident tp))
           (kind (rustc-assoc-item-kind-fill-spans x.kind tp)))
        (make-rustc-assoc-item :attrs attrs
                               :span x.span
                               :vis (fill-inherited-visibility vis x.span)
                               :ident ident
                               :kind (fill-assoc-item-kind kind x.span ident tp)
                               :tokens x.tokens)))
     (rustc-foreign-item
      (b* (((rustc-foreign-item x) rustc-foreign-item)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (vis (rustc-visibility-fill-spans x.vis tp))
           (ident (rustc-ident-fill-spans x.ident tp))
           (kind (rustc-foreign-item-kind-fill-spans x.kind tp)))
        (make-rustc-foreign-item
         :attrs attrs
         :span x.span
         :vis (fill-inherited-visibility vis x.span)
         :ident ident
         :kind (fill-foreign-item-kind kind x.span ident tp)
         :tokens x.tokens)))
     (rustc-expr
      (b* (((rustc-expr x) rustc-expr)
           (kind (rustc-expr-kind-fill-spans x.kind tp))
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (span (rustc-span-fill x.span (rustc-let-span kind tp))))
        (make-rustc-expr :kind (fill-expr-kind kind span tp)
                         :span span
                         :attrs attrs
                         :tokens x.tokens)))
     (rustc-param
      (b* (((rustc-param x) rustc-param)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (ty (rustc-ty-fill-spans x.ty tp))
           (pat (rustc-pat-fill-spans x.pat tp)))
        (fill-unnamed-param
         (fill-infer-param
          (fill-self-param (make-rustc-param :attrs attrs
                                             :ty ty
                                             :pat pat
                                             :span x.span)
                           tp))
         tp)))
     (rustc-field-def
      (b* (((rustc-field-def x) rustc-field-def)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (vis (rustc-visibility-fill-spans x.vis tp))
           (safety (rustc-safety-fill-spans x.safety tp))
           (ident (rustc-ident-option-fill-spans x.ident tp))
           (ty (rustc-ty-fill-spans x.ty tp)))
        (make-rustc-field-def :attrs attrs
                              :span x.span
                              :vis (fill-inherited-visibility vis x.span)
                              :safety safety
                              :ident ident
                              :ty ty)))
     (rustc-variant
      (b* (((rustc-variant x) rustc-variant)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (vis (rustc-visibility-fill-spans x.vis tp))
           (ident (rustc-ident-fill-spans x.ident tp))
           (data (rustc-variant-data-fill-spans x.data tp))
           (disr-expr (rustc-anon-const-option-fill-spans x.disr-expr tp)))
        (make-rustc-variant :attrs attrs
                            :span x.span
                            :vis (fill-inherited-visibility vis x.span)
                            :ident ident
                            :data data
                            :disr-expr disr-expr)))
     (rustc-path-segment
      (b* (((rustc-path-segment x) rustc-path-segment)
           (ident (rustc-ident-fill-spans x.ident tp))
           (args (rustc-generic-args-option-fill-spans x.args tp)))
        (make-rustc-path-segment
         :ident ident
         :args (fill-segment-args args (rustc-ident->span ident) tp))))
     (rustc-path
      (b* (((rustc-path x) rustc-path)
           (segments (rustc-path-segment-list-fill-spans x.segments tp)))
        (fill-path-root (make-rustc-path :span x.span
                                         :segments segments
                                         :tokens x.tokens)
                        tp)))
     (rustc-visibility
      (b* (((rustc-visibility x) rustc-visibility)
           (kind (rustc-visibility-kind-fill-spans x.kind tp)))
        (make-rustc-visibility
         :kind (fill-restricted-visibility kind x.span tp)
         :span x.span
         :tokens x.tokens)))
     (rustc-q-self
      (b* (((rustc-q-self x) rustc-q-self)
           (ty (rustc-ty-fill-spans x.ty tp)))
        (make-rustc-q-self
         :ty ty
         :path-span (rustc-span-fill x.path-span
                                     (qself-close-span (rustc-ty->span ty) tp))
         :position x.position)))
     (rustc-use-tree
      (b* (((rustc-use-tree x) rustc-use-tree)
           (prefix (rustc-path-fill-spans x.prefix tp))
           (kind (rustc-use-tree-kind-fill-spans x.kind tp)))
        (fill-use-tree (make-rustc-use-tree :prefix prefix
                                            :kind kind
                                            :span x.span)
                       tp)))
     (rustc-ty
      (b* (((rustc-ty x) rustc-ty)
           (kind (rustc-ty-kind-fill-spans x.kind tp)))
        (make-rustc-ty :kind (fill-ty-kind kind x.span tp)
                       :span x.span
                       :tokens x.tokens)))
     (rustc-pat
      (b* (((rustc-pat x) rustc-pat)
           (kind (rustc-pat-kind-fill-spans x.kind tp)))
        (make-rustc-pat :kind (fill-pat-kind kind x.span tp)
                        :span x.span
                        :tokens x.tokens)))
     (rustc-pat-field
      ;; In the shorthand, the pattern is the field
      ;; (rustc's parse_pat_field, without box).
      (b* (((rustc-pat-field x) rustc-pat-field)
           (ident (rustc-ident-fill-spans x.ident tp))
           (pat (rustc-pat-fill-spans x.pat tp))
           (attrs (rustc-attribute-list-fill-spans x.attrs tp)))
        (make-rustc-pat-field
         :ident ident
         :pat (if x.is-shorthand
                  (change-rustc-pat pat :span (rustc-span-fill
                                               (rustc-pat->span pat)
                                               x.span))
                pat)
         :is-shorthand x.is-shorthand
         :attrs attrs
         :span x.span)))
     (rustc-generic-param
      (b* (((rustc-generic-param x) rustc-generic-param)
           (ident (rustc-ident-fill-spans x.ident tp))
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (bounds (rustc-generic-bound-list-fill-spans x.bounds tp))
           (kind (rustc-generic-param-kind-fill-spans x.kind tp))
           (colon-span (rustc-span-option-fill-spans x.colon-span tp)))
        (fill-generic-param (make-rustc-generic-param :ident ident
                                                      :attrs attrs
                                                      :bounds bounds
                                                      :kind kind
                                                      :colon-span colon-span)
                            tp)))
     (rustc-poly-trait-ref
      (b* (((rustc-poly-trait-ref x) rustc-poly-trait-ref)
           (params (rustc-generic-param-list-fill-spans x.bound-generic-params
                                                        tp))
           (modifiers (rustc-trait-bound-modifiers-fill-spans x.modifiers tp))
           (trait-ref (rustc-trait-ref-fill-spans x.trait-ref tp)))
        (fill-poly-trait-ref (make-rustc-poly-trait-ref
                              :bound-generic-params params
                              :modifiers modifiers
                              :trait-ref trait-ref
                              :span x.span)
                             tp)))
     (rustc-local
      (b* (((rustc-local x) rustc-local)
           (pat (rustc-pat-fill-spans x.pat tp))
           (ty (rustc-ty-option-fill-spans x.ty tp))
           (kind (rustc-local-kind-fill-spans x.kind tp))
           (attrs (rustc-attribute-list-fill-spans x.attrs tp)))
        (make-rustc-local :pat pat
                          :ty ty
                          :kind kind
                          :span x.span
                          :colon-sp (fill-local-colon x.colon-sp ty tp)
                          :attrs attrs
                          :tokens x.tokens)))
     (rustc-attr-item
      (b* (((rustc-attr-item x) rustc-attr-item)
           (unsafety (rustc-safety-fill-spans x.unsafety tp))
           (path (rustc-path-fill-spans x.path tp))
           (args (rustc-attr-args-fill-spans x.args tp)))
        (fill-attr-item (make-rustc-attr-item :unsafety unsafety
                                              :path path
                                              :args args
                                              :tokens x.tokens)
                        tp)))
     (rustc-crate
      (b* (((rustc-crate x) rustc-crate)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (items (rustc-item-list-fill-spans x.items tp)))
        (make-rustc-crate :attrs attrs
                          :items items
                          :spans (fill-crate-spans x.spans attrs items tp)))))
    :name rustc-abstract-syntax-span-filling
    :parents (rustc-abstract-syntax-spans)
    :short "The spans of rustc's syntax tree that are computed."))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-to-rustc-with-spans ((crate cratep) (unit source-unitp))
  :returns (mv erp (rustc-crate rustc-cratep))
  :short "Map a crate of a source unit to rustc's shape,
          with the spans that rustc's parser gives it."
  (b* (((reterr) (irr-rustc-crate))
       ((erp rustc-crate) (crate-to-rustc crate))
       (tp (source-unit-token-positions unit))
       (filled (rustc-crate-fill-spans rustc-crate tp)))
    (prog2$ (token-positions-free tp)
            (retok filled))))
