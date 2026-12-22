; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "rustc100-abstract-syntax-mapping")
(include-book "token-positions")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc100-abstract-syntax-spans
  :parents (syntax-for-tools)
  :short "The spans of rustc 1.100.0's syntax tree of a source unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "The mapping to the shape of rustc 1.100.0
     (see @(see rustc100-abstract-syntax-mapping))
     gives the span of each node of ours to the node of rustc
     that stands for it,
     and @(':none') to each span of rustc's tree
     that no node of ours stands for,
     such as the span of an operator.
     Here we compute those spans as rustc 1.100.0's parser does,
     from the spans of the nodes around them
     and from the positions of the tokens of the source unit
     (see @(see token-positions)),
     as @(see rustc-abstract-syntax-spans) does for rustc 1.87.0.
     We also change the spans where rustc's convention
     is not the span of the node of ours:
     the span of a block of @('unsafe') covers the keyword,
     the span of parenthesized generic arguments
     covers the name of the segment,
     and the spans of the kinds of a @('use') tree,
     which has no span of its own in rustc 1.100.0's tree,
     come from the span of our tree.")
   (xdoc::p
    "The spans that rustc 1.100.0's tree has and rustc 1.87.0's does not
     are computed too:
     the marker of @('async') on a function or a closure,
     the impl restriction of a trait,
     the where clause of a type alias after its type,
     the guard of a match arm from @('if'),
     the operator of a compound assignment,
     @('..') in a struct pattern,
     and the missing pattern of a parameter without a name.")
   (xdoc::p
    "The functions @('<type>-fill-spans') do this on a value of each fixtype
     of rustc's syntax tree that holds spans
     (see @(see rustc100-abstract-syntax-operations)).
     Each rule names the function of rustc's parser that it follows."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Spans and positions.

(define rustc100-span-start-point ((span rustc100-spanp))
  :returns (point rustc100-spanp)
  :short "The empty span at the start of a span, or @(':none')."
  (rustc100-span-case span
                      :none (rustc100-span-none)
                      :offsets (make-rustc100-span-offsets :lo span.lo :hi span.lo)))

(define rustc100-span-end-point ((span rustc100-spanp))
  :returns (point rustc100-spanp)
  :short "The empty span at the end of a span, or @(':none')."
  (rustc100-span-case span
                      :none (rustc100-span-none)
                      :offsets (make-rustc100-span-offsets :lo span.hi :hi span.hi)))

(define rustc100-span-nonep ((span rustc100-spanp))
  :returns (yes/no booleanp)
  :short "Check if a span is @(':none')."
  (rustc100-span-case span :none))

(define rustc100-span-fill ((span rustc100-spanp) (computed rustc100-spanp))
  :returns (new-span rustc100-spanp)
  :short "A span, or the computed one if the span is @(':none')."
  (if (rustc100-span-nonep span)
      (rustc100-span-fix computed)
    (rustc100-span-fix span)))

(define token-to-rustc100-span ((token token+span-optionp))
  :returns (span rustc100-spanp)
  :short "The span of a token, or @(':none') if there is no token."
  (token+span-option-case token
                          :some (span-to-rustc100 (token+span->span token.val))
                          :none (rustc100-span-none)))

(define rustc100-token-after ((span rustc100-spanp) (tp token-position-tablesp))
  :returns (token-span rustc100-spanp)
  :short "The span of the first token at the end of a span or after it."
  (rustc100-span-case span
                      :none (rustc100-span-none)
                      :offsets (token-to-rustc100-span (token-after span.hi tp))))

(define rustc100-token-before ((span rustc100-spanp) (tp token-position-tablesp))
  :returns (token-span rustc100-spanp)
  :short "The span of the last token at the start of a span or before it."
  (rustc100-span-case span
                      :none (rustc100-span-none)
                      :offsets (token-to-rustc100-span (token-before span.lo tp))))

(define rustc100-token-at-start ((span rustc100-spanp) (tp token-position-tablesp))
  :returns (token token+span-optionp)
  :short "The token that starts where a span starts, if any."
  (rustc100-span-case span
                      :none (token+span-option-none)
                      :offsets (token-starting-at span.lo tp)))

(define rustc100-first-token ((span rustc100-spanp) (tp token-position-tablesp))
  :returns (token-span rustc100-spanp)
  :short "The span of the first token of a span."
  (rustc100-token-after (rustc100-span-start-point span) tp))

(define rustc100-last-token ((span rustc100-spanp) (tp token-position-tablesp))
  :returns (token-span rustc100-spanp)
  :short "The span of the last token of a span."
  (rustc100-token-before (rustc100-span-end-point span) tp))

(define rustc100-span-without-first ((span rustc100-spanp))
  :returns (new-span rustc100-spanp)
  :short "A span without its first character, or @(':none')."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser splits the token @('&&') of a type or a pattern
     into two tokens @('&'), each of one character (@('break_and_eat')).
     The inner reference starts at the second one."))
  (rustc100-span-case span
                      :none (rustc100-span-none)
                      :offsets (make-rustc100-span-offsets :lo (1+ span.lo)
                                                           :hi span.hi)))

(define rustc100-span-of-character ((offset natp))
  :returns (span rustc100-spanp)
  :short "The span of the character at an offset."
  (make-rustc100-span-offsets :lo offset :hi (1+ (lnfix offset))))

(define rustc100-outer-start ((attrs rustc100-attribute-listp) (span rustc100-spanp))
  :returns (start rustc100-spanp)
  :short "The span of the first outer attribute of a node, if any,
          else the span of the node."
  :long
  (xdoc::topstring
   (xdoc::p
    "The outer attributes of a node come first among its attributes,
     before its inner attributes, if any."))
  (if (and (consp attrs)
           (rustc100-attr-style-case (rustc100-attribute->style (car attrs)) :outer))
      (rustc100-attribute->span (car attrs))
    (rustc100-span-fix span)))

(define rustc100-last-inner-attribute-span ((attrs rustc100-attribute-listp))
  :returns (span rustc100-spanp)
  :short "The span of the last attribute, if it is inner,
          else @(':none')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The inner attributes of a node come last among its attributes."))
  (cond ((endp attrs) (rustc100-span-none))
        ((endp (cdr attrs))
         (if (rustc100-attr-style-case (rustc100-attribute->style (car attrs))
                                       :inner)
             (rustc100-attribute->span (car attrs))
           (rustc100-span-none)))
        (t (rustc100-last-inner-attribute-span (cdr attrs)))))

(define rustc100-last-item-span ((items rustc100-item-listp))
  :returns (span rustc100-spanp)
  :short "The span of the last item, or @(':none') if there is none."
  (cond ((endp items) (rustc100-span-none))
        ((endp (cdr items)) (rustc100-item->span (car items)))
        (t (rustc100-last-item-span (cdr items)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Keywords.

(define rustc100-fill-safety-at ((safety rustc100-safetyp) (span rustc100-spanp))
  :returns (new-safety rustc100-safetyp)
  :short "The span of the keyword @('unsafe') or @('safe')
          (rustc's @('parse_safety'))."
  (rustc100-safety-case safety
                        :unsafe (rustc100-safety-unsafe
                                 (rustc100-span-fill safety.a0 span))
                        :safe (rustc100-safety-safe (rustc100-span-fill safety.a0 span))
                        :default (rustc100-safety-default)))

(define rustc100-fill-coroutine-marker
  ((marker rustc100-coroutine-marker-optionp) (span rustc100-spanp))
  :returns (new-marker rustc100-coroutine-marker-optionp)
  :short "The span of the keyword @('async') of a marker
          (rustc's @('parse_coroutine_marker'))."
  (rustc100-coroutine-marker-option-case
   marker
   :some (b* (((rustc100-coroutine-marker m) marker.value))
           (rustc100-coroutine-marker-option-some
            (change-rustc100-coroutine-marker
             m
             :span (rustc100-span-fill m.span span))))
   :none (rustc100-coroutine-marker-option-none)))

(define rustc100-fill-keywords-before
  ((ext rustc100-externp)
   (safety rustc100-safetyp)
   (coroutine-marker rustc100-coroutine-marker-optionp)
   (constness rustc100-constp)
   (next rustc100-spanp)
   (tp token-position-tablesp))
  :returns (mv (new-ext rustc100-externp)
               (new-safety rustc100-safetyp)
               (new-coroutine-marker rustc100-coroutine-marker-optionp)
               (new-constness rustc100-constp)
               (first rustc100-spanp))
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
        (rustc100-extern-case
         ext
         :none (mv (rustc100-extern-none) (rustc100-span-fix next))
         :implicit (b* ((keyword (rustc100-token-before next tp)))
                     (mv (rustc100-extern-implicit
                          (rustc100-span-fill ext.a0 keyword))
                         keyword))
         :explicit (b* ((abi (rustc100-token-before next tp))
                        (keyword (rustc100-token-before abi tp)))
                     (mv (rustc100-extern-explicit
                          ext.a0
                          (rustc100-span-fill ext.a1
                                              (rustc100-span-join keyword abi)))
                         keyword))))
       ((mv safety first)
        (if (rustc100-safety-case safety :default)
            (mv (rustc100-safety-default) first)
          (b* ((keyword (rustc100-token-before first tp)))
            (mv (rustc100-fill-safety-at safety keyword) keyword))))
       ((mv coroutine-marker first)
        (if (rustc100-coroutine-marker-option-case coroutine-marker :some)
            (b* ((keyword (rustc100-token-before first tp)))
              (mv (rustc100-fill-coroutine-marker coroutine-marker keyword)
                  keyword))
          (mv (rustc100-coroutine-marker-option-none) first)))
       ((mv constness first)
        (rustc100-const-case
         constness
         :yes (b* ((keyword (rustc100-token-before first tp)))
                (mv (rustc100-const-yes (rustc100-span-fill constness.a0 keyword))
                    keyword))
         :no (mv (rustc100-const-no) first))))
    (mv ext safety coroutine-marker constness first)))

(define rustc100-fill-fn-header ((header rustc100-fn-headerp)
                                 (fn-keyword rustc100-spanp)
                                 (tp token-position-tablesp))
  :returns (new-header rustc100-fn-headerp)
  :short "The spans of the qualifiers of a function,
          from the keyword @('fn')."
  (b* (((rustc100-fn-header header) header)
       ((mv ext safety coroutine-marker constness &)
        (rustc100-fill-keywords-before header.ext
                                       header.safety
                                       header.coroutine-marker
                                       header.constness
                                       fn-keyword
                                       tp)))
    (make-rustc100-fn-header :constness constness
                             :coroutine-marker coroutine-marker
                             :safety safety
                             :ext ext)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items.

(define rustc100-fill-inherited-visibility ((vis rustc100-visibilityp)
                                            (span rustc100-spanp))
  :returns (new-vis rustc100-visibilityp)
  :short "The span of an inherited visibility:
          the empty span where the node that has it starts
          (rustc's @('parse_visibility'))."
  (b* (((rustc100-visibility vis) vis))
    (if (rustc100-visibility-kind-case vis.kind :inherited)
        (change-rustc100-visibility
         vis :span (rustc100-span-fill vis.span (rustc100-span-start-point span)))
      (rustc100-visibility-fix vis))))

(define rustc100-fill-generics-after ((generics rustc100-genericsp)
                                      (prev rustc100-spanp))
  :returns (new-generics rustc100-genericsp)
  :short "The span of generic parameters that are not written:
          the empty span after the token before them
          (rustc's @('parse_generics'))."
  (b* (((rustc100-generics generics) generics))
    (change-rustc100-generics
     generics
     :span (rustc100-span-fill generics.span (rustc100-span-end-point prev)))))

(define rustc100-fill-where-after ((generics rustc100-genericsp)
                                   (prev rustc100-spanp))
  :returns (new-generics rustc100-genericsp)
  :short "The span of a where clause that is not written:
          the empty span after the token before it
          (rustc's @('parse_where_clause') and @('parse_generics'))."
  (b* (((rustc100-generics generics) generics)
       ((rustc100-where-clause where) generics.where-clause))
    (if where.has-where-token
        (rustc100-generics-fix generics)
      (change-rustc100-generics
       generics
       :where-clause (change-rustc100-where-clause
                      where
                      :span (rustc100-span-fill where.span
                                                (rustc100-span-end-point prev)))))))

(define rustc100-fill-fn ((fn rustc100-fnp)
                          (item-span rustc100-spanp)
                          (tp token-position-tablesp))
  :returns (new-fn rustc100-fnp)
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
  (b* (((rustc100-fn fn) fn)
       (ident fn.ident)
       ((rustc100-fn-sig sig) fn.sig)
       ((rustc100-fn-decl decl) sig.decl)
       (body fn.body)
       (sig-hi (rustc100-block-option-case
                body
                :some (rustc100-token-before (rustc100-block->span body.value) tp)
                :none item-span))
       (generics (rustc100-fill-generics-after fn.generics
                                               (rustc100-ident->span ident)))
       ((rustc100-generics generics) generics)
       ((rustc100-where-clause where) generics.where-clause)
       ;; The last token of the declaration, before where, the body, or ;
       ;; (rustc's parse_ret_ty and parse_where_clause).
       (anchor (cond (where.has-where-token where.span)
                     ((rustc100-block-option-case body :some)
                      (rustc100-block->span (rustc100-block-option-some->value body)))
                     (t (rustc100-token-before (rustc100-span-end-point item-span)
                                               tp))))
       (decl-end (rustc100-span-end-point (rustc100-token-before anchor tp)))
       (where (if where.has-where-token
                  where
                (change-rustc100-where-clause
                 where :span (rustc100-span-fill where.span decl-end))))
       (output decl.output)
       (output (rustc100-fn-ret-ty-case
                output
                :default (rustc100-fn-ret-ty-default
                          (rustc100-span-fill output.a0 decl-end))
                :ty (rustc100-fn-ret-ty-fix output))))
    (change-rustc100-fn
     fn
     :generics (change-rustc100-generics generics :where-clause where)
     :sig (change-rustc100-fn-sig
           sig
           :header (rustc100-fill-fn-header sig.header
                                            (rustc100-token-before (rustc100-ident->span ident)
                                                                   tp)
                                            tp)
           :decl (change-rustc100-fn-decl decl :output output)
           :span (rustc100-span-fill sig.span
                                     (rustc100-span-join item-span sig-hi))))))

(define rustc100-impl-keyword-span ((item-span rustc100-spanp) (tp token-position-tablesp))
  :returns (span rustc100-spanp)
  :short "The span of the keyword @('impl') of an implementation:
          the first token of the item, or the next if that is @('unsafe')."
  (b* ((first (rustc100-token-at-start item-span tp)))
    (token+span-option-case
     first
     :some (if (equal (token+span->token first.val) (token-keyword "unsafe"))
               (rustc100-token-after (token-to-rustc100-span first) tp)
             (token-to-rustc100-span first))
     :none (rustc100-span-none))))

(define rustc100-fill-impl ((impl rustc100-implp)
                            (item-span rustc100-spanp)
                            (tp token-position-tablesp))
  :returns (new-impl rustc100-implp)
  :short "The spans of an implementation."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after @('impl'),
     and its where clause, if not written,
     the empty span after its self type.
     In the header of an implementation of a trait,
     its @('unsafe') is the first token of its item,
     and its @('!') the token before its trait
     (rustc's @('parse_item_impl') and @('parse_polarity'))."))
  (b* (((rustc100-impl impl) impl)
       (of-trait impl.of-trait)
       (of-trait
        (rustc100-trait-impl-header-option-case
         of-trait
         :some
         (b* (((rustc100-trait-impl-header header) of-trait.value)
              (trait (rustc100-path->span
                      (rustc100-trait-ref->path header.trait-ref)))
              (polarity header.polarity)
              (polarity (rustc100-impl-polarity-case
                         polarity
                         :negative (rustc100-impl-polarity-negative
                                    (rustc100-span-fill
                                     polarity.a0
                                     (rustc100-token-before trait tp)))
                         :positive (rustc100-impl-polarity-positive))))
           (rustc100-trait-impl-header-option-some
            (change-rustc100-trait-impl-header
             header
             :safety (rustc100-fill-safety-at header.safety
                                              (rustc100-first-token item-span tp))
             :polarity polarity)))
         :none (rustc100-trait-impl-header-option-none))))
    (change-rustc100-impl
     impl
     :of-trait of-trait
     :generics (rustc100-fill-where-after
                (rustc100-fill-generics-after impl.generics
                                              (rustc100-impl-keyword-span item-span tp))
                (rustc100-ty->span impl.self-ty)))))

(define rustc100-generic-bound-span ((bound rustc100-generic-boundp))
  :returns (span rustc100-spanp)
  :short "The span of a bound."
  (rustc100-generic-bound-case
   bound
   :trait (rustc100-poly-trait-ref->span bound.a0)
   :outlives (rustc100-ident->span (rustc100-lifetime->ident bound.a0))
   :use bound.a1))

(define rustc100-last-bound-span ((bounds rustc100-generic-bound-listp))
  :returns (span rustc100-spanp)
  :short "The span of the last bound, or @(':none') if there is none."
  (cond ((endp bounds) (rustc100-span-none))
        ((endp (cdr bounds)) (rustc100-generic-bound-span (car bounds)))
        (t (rustc100-last-bound-span (cdr bounds)))))

(define rustc100-fill-trait ((trait rustc100-traitp)
                             (tp token-position-tablesp))
  :returns (new-trait rustc100-traitp)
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
     which is the token before its name.
     Its impl restriction, which in stable code is @(':unrestricted'),
     has the empty span at the start of the first token
     after the visibility of its item:
     its @('unsafe'), if it has one, else @('trait')
     (rustc's @('parse_item_trait') and @('parse_impl_restriction'))."))
  (b* (((rustc100-trait trait) trait)
       (name (rustc100-ident->span trait.ident))
       (keyword (rustc100-token-before name tp))
       (unsafe (rustc100-token-before keyword tp))
       (first (if (rustc100-safety-case trait.safety :default) keyword unsafe))
       ((rustc100-impl-restriction restriction) trait.impl-restriction)
       (generics (rustc100-fill-generics-after trait.generics name))
       (bounds (rustc100-last-bound-span trait.bounds))
       (prev (if (rustc100-span-nonep bounds)
                 (rustc100-generics->span generics)
               bounds)))
    (change-rustc100-trait
     trait
     :impl-restriction (change-rustc100-impl-restriction
                        restriction
                        :span (rustc100-span-fill
                               restriction.span
                               (rustc100-span-start-point first)))
     :safety (rustc100-fill-safety-at trait.safety unsafe)
     :generics (rustc100-fill-where-after generics prev))))

(define rustc100-fill-ty-alias ((alias rustc100-ty-aliasp)
                                (item-span rustc100-spanp)
                                (tp token-position-tablesp))
  :returns (new-alias rustc100-ty-aliasp)
  :short "The spans of a type alias."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after its name.
     It has a where clause before @('='), in its generics,
     and one after its type (rustc's @('parse_type_alias')).
     If not written, each has the empty span after the token before it:
     the first one after the token before @('='),
     and the second one after the token before the semicolon
     at the end of its item;
     without a type, both are after the token before the semicolon."))
  (b* (((rustc100-ty-alias alias) alias)
       (generics (rustc100-fill-generics-after alias.generics
                                               (rustc100-ident->span alias.ident)))
       (before-semi (rustc100-token-before (rustc100-last-token item-span tp) tp))
       (ty alias.ty)
       (before-eq (rustc100-ty-option-case
                   ty
                   :some (rustc100-token-before
                          (rustc100-token-before (rustc100-ty->span ty.value) tp)
                          tp)
                   :none before-semi))
       ((rustc100-where-clause after) alias.after-where-clause))
    (change-rustc100-ty-alias
     alias
     :generics (rustc100-fill-where-after generics before-eq)
     :after-where-clause
     (if after.has-where-token
         (rustc100-where-clause-fix after)
       (change-rustc100-where-clause
        after
        :span (rustc100-span-fill after.span
                                  (rustc100-span-end-point before-semi)))))))

(define rustc100-fill-const-item ((const rustc100-const-itemp))
  :returns (new-const rustc100-const-itemp)
  :short "The spans of a constant item."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its generic parameters, if not written,
     have the empty span after its name,
     and its where clause, if not written,
     the empty span after its type
     (rustc's @('parse_const_item'))."))
  (b* (((rustc100-const-item const) const)
       (generics (rustc100-fill-generics-after const.generics
                                               (rustc100-ident->span const.ident))))
    (change-rustc100-const-item
     const
     :generics (rustc100-fill-where-after generics (rustc100-ty->span const.ty)))))

(define rustc100-fill-static ((static rustc100-static-itemp)
                              (tp token-position-tablesp))
  :returns (new-static rustc100-static-itemp)
  :short "The span of the @('unsafe') or @('safe') of a static item:
          the token before @('static'),
          which is the token before its name, or before @('mut')
          (rustc's @('parse_global_static_front_matter'))."
  (b* (((rustc100-static-item static) static)
       (before-name (rustc100-token-before (rustc100-ident->span static.ident)
                                           tp))
       (keyword (if (rustc100-mutability-case static.mutability :mut)
                    (rustc100-token-before before-name tp)
                  before-name)))
    (change-rustc100-static-item
     static
     :safety (rustc100-fill-safety-at static.safety
                                      (rustc100-token-before keyword tp)))))

(define rustc100-fill-foreign-mod ((mod rustc100-foreign-modp)
                                   (item-span rustc100-spanp)
                                   (tp token-position-tablesp))
  :returns (new-mod rustc100-foreign-modp)
  :short "The spans of the keywords of a block of @('extern'):
          its @('unsafe') is the first token of its item,
          and its @('extern') the first token after any @('unsafe')
          (rustc's @('parse_item_foreign_mod'))."
  (b* (((rustc100-foreign-mod mod) mod)
       (first (rustc100-first-token item-span tp))
       (keyword (if (rustc100-safety-case mod.safety :default)
                    first
                  (rustc100-token-after first tp))))
    (change-rustc100-foreign-mod
     mod
     :extern-span (rustc100-span-fill mod.extern-span keyword)
     :safety (rustc100-fill-safety-at mod.safety first))))

(define rustc100-fill-mod-kind ((kind rustc100-mod-kindp)
                                (attrs rustc100-attribute-listp)
                                (ident rustc100-identp)
                                (item-span rustc100-spanp)
                                (tp token-position-tablesp))
  :returns (new-kind rustc100-mod-kindp)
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
  (rustc100-mod-kind-case
   kind
   :loaded (b* (((rustc100-mod-spans spans) kind.a2)
                (open (rustc100-token-after (rustc100-ident->span ident) tp))
                (first (rustc100-token-after open tp))
                (inner (rustc100-last-inner-attribute-span attrs))
                (post (if (rustc100-span-nonep inner)
                          first
                        (rustc100-token-after inner tp))))
             (rustc100-mod-kind-loaded
              kind.a0
              kind.a1
              (make-rustc100-mod-spans
               :inner-span (rustc100-span-fill spans.inner-span
                                               (rustc100-span-join first item-span))
               :inject-use-span (rustc100-span-fill spans.inject-use-span
                                                    (rustc100-span-start-point
                                                     post)))))
   :unloaded (rustc100-mod-kind-unloaded)))

(define rustc100-fill-item-kind ((kind rustc100-item-kindp)
                                 (item-span rustc100-spanp)
                                 (attrs rustc100-attribute-listp)
                                 (tp token-position-tablesp))
  :returns (new-kind rustc100-item-kindp)
  :short "The spans of the kind of an item, from those of the item."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name of the item, if it has one, is in its kind."))
  (rustc100-item-kind-case
   kind
   :fn (rustc100-item-kind-fn (rustc100-fill-fn kind.a0 item-span tp))
   :static (rustc100-item-kind-static (rustc100-fill-static kind.a0 tp))
   :const (rustc100-item-kind-const (rustc100-fill-const-item kind.a0))
   :mod (rustc100-item-kind-mod kind.a0
                                kind.a1
                                (rustc100-fill-mod-kind kind.a2
                                                        attrs
                                                        kind.a1
                                                        item-span
                                                        tp))
   :foreign-mod (rustc100-item-kind-foreign-mod
                 (rustc100-fill-foreign-mod kind.a0 item-span tp))
   :struct (b* ((generics (rustc100-fill-generics-after
                           kind.a1
                           (rustc100-ident->span kind.a0)))
                ;; A tuple struct has its where clause after its fields,
                ;; whose ) is the token before the ; at the end.
                (prev (if (rustc100-variant-data-case kind.a2 :tuple)
                          (rustc100-token-before
                           (rustc100-token-before
                            (rustc100-span-end-point item-span) tp)
                           tp)
                        (rustc100-generics->span generics))))
             (rustc100-item-kind-struct kind.a0
                                        (rustc100-fill-where-after generics prev)
                                        kind.a2))
   :enum (b* ((generics (rustc100-fill-generics-after
                         kind.a1
                         (rustc100-ident->span kind.a0))))
           (rustc100-item-kind-enum
            kind.a0
            (rustc100-fill-where-after generics (rustc100-generics->span generics))
            kind.a2))
   :union (b* ((generics (rustc100-fill-generics-after
                          kind.a1
                          (rustc100-ident->span kind.a0))))
            (rustc100-item-kind-union
             kind.a0
             (rustc100-fill-where-after generics (rustc100-generics->span generics))
             kind.a2))
   :trait (rustc100-item-kind-trait (rustc100-fill-trait kind.a0 tp))
   :ty-alias (rustc100-item-kind-ty-alias
              (rustc100-fill-ty-alias kind.a0 item-span tp))
   :impl (rustc100-item-kind-impl (rustc100-fill-impl kind.a0 item-span tp))
   :otherwise (rustc100-item-kind-fix kind)))

(define rustc100-fill-assoc-item-kind ((kind rustc100-assoc-item-kindp)
                                       (item-span rustc100-spanp)
                                       (tp token-position-tablesp))
  :returns (new-kind rustc100-assoc-item-kindp)
  :short "The spans of the kind of an associated item."
  (rustc100-assoc-item-kind-case
   kind
   :fn (rustc100-assoc-item-kind-fn (rustc100-fill-fn kind.a0 item-span tp))
   :const (rustc100-assoc-item-kind-const (rustc100-fill-const-item kind.a0))
   :type (rustc100-assoc-item-kind-type
          (rustc100-fill-ty-alias kind.a0 item-span tp))
   :otherwise (rustc100-assoc-item-kind-fix kind)))

(define rustc100-fill-foreign-item-kind ((kind rustc100-foreign-item-kindp)
                                         (item-span rustc100-spanp)
                                         (tp token-position-tablesp))
  :returns (new-kind rustc100-foreign-item-kindp)
  :short "The spans of the kind of a foreign item."
  (rustc100-foreign-item-kind-case
   kind
   :fn (rustc100-foreign-item-kind-fn (rustc100-fill-fn kind.a0 item-span tp))
   :static (rustc100-foreign-item-kind-static (rustc100-fill-static kind.a0 tp))
   :ty-alias (rustc100-foreign-item-kind-ty-alias
              (rustc100-fill-ty-alias kind.a0 item-span tp))
   :otherwise (rustc100-foreign-item-kind-fix kind)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The crate.

(define rustc100-fill-crate-spans ((spans rustc100-mod-spansp)
                                   (attrs rustc100-attribute-listp)
                                   (items rustc100-item-listp)
                                   (tp token-position-tablesp))
  :returns (new-spans rustc100-mod-spansp)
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
  (b* (((rustc100-mod-spans spans) spans)
       (inner (rustc100-last-inner-attribute-span attrs))
       (first-item (if (consp items)
                       (rustc100-outer-start (rustc100-item->attrs (car items))
                                             (rustc100-item->span (car items)))
                     (rustc100-span-none)))
       (first (if (consp attrs)
                  (rustc100-attribute->span (car attrs))
                first-item))
       (last (if (consp items) (rustc100-last-item-span items) inner))
       (post (cond ((consp items) first-item)
                   ((consp attrs) (rustc100-last-token inner tp))
                   (t (rustc100-span-none)))))
    (make-rustc100-mod-spans
     :inner-span (rustc100-span-fill spans.inner-span (rustc100-span-join first last))
     :inject-use-span (rustc100-span-fill spans.inject-use-span
                                          (rustc100-span-start-point post)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Parameters.

(define rustc100-self-param-p ((pat rustc100-patp))
  :returns (yes/no booleanp)
  :short "Check if the pattern of a parameter is @('self')."
  (b* ((kind (rustc100-pat->kind pat)))
    (and (rustc100-pat-kind-case kind :ident)
         (equal (rustc100-ident->name (rustc100-pat-kind-ident->a1 kind))
                (string=>nats "self")))))

(define rustc100-shorthand-self-ty-p ((ty rustc100-typ))
  :returns (yes/no booleanp)
  :short "Check if the type of a @('self') parameter is implicit:
          @('ImplicitSelf') for @('self'),
          or a reference to it for @('&self')."
  (b* ((kind (rustc100-ty->kind ty)))
    (or (rustc100-ty-kind-case kind :implicit-self)
        (and (rustc100-ty-kind-case kind :ref)
             (rustc100-ty-kind-case
              (rustc100-ty->kind (rustc100-mut-ty->ty (rustc100-ty-kind-ref->a1 kind)))
              :implicit-self)))))

(define rustc100-fill-shorthand-self-ty ((ty rustc100-typ)
                                         (self-span rustc100-spanp)
                                         (span rustc100-spanp))
  :returns (new-ty rustc100-typ)
  :short "The spans of the implicit type of a @('self') parameter:
          @('ImplicitSelf') has the span of the keyword,
          and a reference to it has the span of the parameter."
  (b* (((rustc100-ty ty) ty)
       (kind ty.kind))
    (rustc100-ty-kind-case
     kind
     :implicit-self (change-rustc100-ty ty :span (rustc100-span-fill ty.span
                                                                     self-span))
     :ref (b* (((rustc100-mut-ty mt) kind.a1))
            (change-rustc100-ty
             ty
             :kind (rustc100-ty-kind-ref
                    kind.a0
                    (change-rustc100-mut-ty
                     mt
                     :ty (change-rustc100-ty
                          mt.ty
                          :span (rustc100-span-fill (rustc100-ty->span mt.ty)
                                                    self-span))))
             :span (rustc100-span-fill ty.span span)))
     :otherwise (rustc100-ty-fix ty))))

(define rustc100-fill-self-param ((param rustc100-paramp) (tp token-position-tablesp))
  :returns (new-param rustc100-paramp)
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
  (b* (((rustc100-param param) param)
       ((unless (rustc100-self-param-p param.pat)) (rustc100-param-fix param))
       (shorthand (rustc100-shorthand-self-ty-p param.ty))
       (self-span
        (if shorthand
            (rustc100-token-before (rustc100-span-end-point param.span) tp)
          (rustc100-token-before (rustc100-token-before (rustc100-ty->span param.ty)
                                                        tp)
                                 tp)))
       (span (rustc100-span-join param.span self-span))
       ((rustc100-pat pat) param.pat)
       (pat-kind pat.kind)
       (new-pat-kind
        (rustc100-pat-kind-case
         pat-kind
         :ident (rustc100-pat-kind-ident
                 pat-kind.a0
                 (change-rustc100-ident
                  pat-kind.a1
                  :span (rustc100-span-fill (rustc100-ident->span pat-kind.a1)
                                            self-span))
                 pat-kind.a2)
         :otherwise (rustc100-pat-kind-fix pat-kind))))
    (make-rustc100-param :attrs param.attrs
                         :ty (if shorthand
                                 (rustc100-fill-shorthand-self-ty param.ty self-span span)
                               param.ty)
                         :pat (change-rustc100-pat pat :kind new-pat-kind :span span)
                         :span span)))

(define rustc100-fill-unnamed-param ((param rustc100-paramp))
  :returns (new-param rustc100-paramp)
  :short "The span of the missing pattern of a parameter without a name:
          the span of its type
          (rustc's @('parse_param_general'))."
  (b* (((rustc100-param param) param)
       ((rustc100-pat pat) param.pat))
    (if (rustc100-pat-kind-case pat.kind :missing)
        (change-rustc100-param
         param
         :pat (change-rustc100-pat
               pat
               :span (rustc100-span-fill pat.span
                                         (rustc100-ty->span param.ty))))
      (rustc100-param-fix param))))

(define rustc100-fill-infer-param ((param rustc100-paramp))
  :returns (new-param rustc100-paramp)
  :short "The span of the inferred type of a parameter of a closure
          without a type: that of its pattern
          (rustc's @('parse_fn_block_param'))."
  (b* (((rustc100-param param) param)
       ((rustc100-ty ty) param.ty))
    (if (rustc100-ty-kind-case ty.kind :infer)
        (change-rustc100-param
         param
         :ty (change-rustc100-ty ty :span (rustc100-span-fill
                                           ty.span
                                           (rustc100-pat->span param.pat))))
      (rustc100-param-fix param))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions and paths.

(define rustc100-fill-move ((capture rustc100-capture-byp) (span rustc100-spanp))
  :returns (new-capture rustc100-capture-byp)
  :short "The span of the keyword @('move')
          (rustc's @('parse_capture_clause'))."
  (rustc100-capture-by-case
   capture
   :value (rustc100-capture-by-value (rustc100-span-fill capture.move-kw span))
   :ref (rustc100-capture-by-ref)))

(define rustc100-fill-closure ((closure rustc100-closurep)
                               (span rustc100-spanp)
                               (tp token-position-tablesp))
  :returns (new-closure rustc100-closurep)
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
  (b* (((rustc100-closure closure) closure)
       (first (rustc100-first-token span tp))
       (async closure.coroutine-marker)
       ((mv async next)
        (if (rustc100-coroutine-marker-option-case async :some)
            (mv (rustc100-fill-coroutine-marker async first)
                (rustc100-token-after first tp))
          (mv (rustc100-coroutine-marker-option-none) first)))
       (capture closure.capture-clause)
       ((mv capture next)
        (rustc100-capture-by-case
         capture
         :value (mv (rustc100-fill-move capture next) (rustc100-token-after next tp))
         :ref (mv (rustc100-capture-by-ref) next)))
       ((rustc100-fn-decl decl) closure.fn-decl)
       ((rustc100-expr body) closure.body)
       (output decl.output)
       (last (rustc100-fn-ret-ty-case
              output
              :ty (rustc100-token-before (rustc100-token-before
                                          (rustc100-ty->span output.a0) tp)
                                         tp)
              :default (rustc100-token-before (rustc100-outer-start body.attrs
                                                                    body.span)
                                              tp)))
       (decl-end (rustc100-fn-ret-ty-case output
                                          :ty (rustc100-ty->span output.a0)
                                          :default last))
       (output (rustc100-fn-ret-ty-case
                output
                :ty (rustc100-fn-ret-ty-fix output)
                :default (rustc100-fn-ret-ty-default
                          (rustc100-span-fill output.a0
                                              (rustc100-span-end-point last))))))
    (change-rustc100-closure
     closure
     :coroutine-marker async
     :capture-clause capture
     :fn-decl (change-rustc100-fn-decl decl :output output)
     :fn-decl-span (rustc100-span-fill closure.fn-decl-span
                                       (rustc100-span-join span decl-end))
     :fn-arg-span (rustc100-span-fill closure.fn-arg-span
                                      (rustc100-span-join next last)))))

(define rustc100-fill-expr-kind ((kind rustc100-expr-kindp)
                                 (span rustc100-spanp)
                                 (tp token-position-tablesp))
  :returns (new-kind rustc100-expr-kindp)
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
    "The span of @('loop') is the token before the block,
     and that of @('await') is the last token of the expression.
     The span of the declaration of a block of @('async')
     goes from @('async') to @('move'), if any (rustc's @('parse_gen_block')).
     The span of a literal under @('-') in a pattern
     is the last token of the negation
     (rustc's @('parse_literal_maybe_minus'))."))
  (rustc100-expr-kind-case
   kind
   :closure (rustc100-expr-kind-closure (rustc100-fill-closure kind.a0 span tp))
   :gen
   (b* ((async (rustc100-first-token span tp))
        (capture kind.a0)
        (decl (rustc100-capture-by-case
               capture
               :value (rustc100-span-join async (rustc100-token-after async tp))
               :ref async)))
     (rustc100-expr-kind-gen (rustc100-fill-move capture (rustc100-token-after async tp))
                             kind.a1
                             kind.a2
                             (rustc100-span-fill kind.a3 decl)))
   :loop (rustc100-expr-kind-loop
          kind.a0
          kind.a1
          (rustc100-span-fill kind.a2
                              (rustc100-token-before (rustc100-block->span kind.a0)
                                                     tp)))
   :await (rustc100-expr-kind-await kind.a0
                                    (rustc100-span-fill kind.a1
                                                        (rustc100-last-token span tp)))
   :assign-op
   (b* (((rustc100-assign-op op) kind.a0))
     (rustc100-expr-kind-assign-op
      (change-rustc100-assign-op
       op
       :span (rustc100-span-fill op.span
                                 (rustc100-token-after
                                  (rustc100-expr->span kind.a1) tp)))
      kind.a1
      kind.a2))
   :unary
   (b* (((rustc100-expr operand) kind.a1))
     (rustc100-expr-kind-unary
      kind.a0
      (change-rustc100-expr operand
                            :span (rustc100-span-fill operand.span
                                                      (rustc100-last-token span tp)))))
   :method-call
   (b* (((rustc100-method-call call) kind.a0))
     (rustc100-expr-kind-method-call
      (change-rustc100-method-call
       call
       :span (rustc100-span-fill
              call.span
              (rustc100-span-join (rustc100-ident->span
                                   (rustc100-path-segment->ident call.seg))
                                  span)))))
   :binary
   (b* (((rustc100-bin-op op) kind.a0))
     (rustc100-expr-kind-binary
      (change-rustc100-bin-op
       op
       :span (rustc100-span-fill op.span
                                 (rustc100-token-after
                                  (rustc100-expr->span kind.a1) tp)))
      kind.a1
      kind.a2))
   :block
   (b* (((rustc100-block block) kind.a0))
     (if (rustc100-block-check-mode-case block.rules :unsafe)
         (rustc100-expr-kind-block (change-rustc100-block block :span span)
                                   kind.a1)
       (rustc100-expr-kind-fix kind)))
   :assign
   (rustc100-expr-kind-assign
    kind.a0
    kind.a1
    (rustc100-span-fill kind.a2 (rustc100-token-after (rustc100-expr->span kind.a0)
                                                      tp)))
   :index
   (rustc100-expr-kind-index
    kind.a0
    kind.a1
    (rustc100-span-fill kind.a2
                        (rustc100-span-join (rustc100-token-after
                                             (rustc100-expr->span kind.a0) tp)
                                            span)))
   :otherwise (rustc100-expr-kind-fix kind)))

(define rustc100-fill-segment-args ((args rustc100-generic-args-optionp)
                                    (name rustc100-spanp)
                                    (tp token-position-tablesp))
  :returns (new-args rustc100-generic-args-optionp)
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
  (rustc100-generic-args-option-case
   args
   :some (b* ((value args.value))
           (rustc100-generic-args-case
            value
            :parenthesized
            (b* (((rustc100-parenthesized-args pargs) value.a0)
                 (output pargs.output)
                 (close (rustc100-fn-ret-ty-case
                         output
                         :ty (rustc100-token-before
                              (rustc100-token-before (rustc100-ty->span output.a0)
                                                     tp)
                              tp)
                         :default (rustc100-last-token pargs.span tp)))
                 (output (rustc100-fn-ret-ty-case
                          output
                          :ty (rustc100-fn-ret-ty-fix output)
                          :default (rustc100-fn-ret-ty-default
                                    (rustc100-span-fill
                                     output.a0
                                     (rustc100-span-end-point close))))))
              (rustc100-generic-args-option-some
               (rustc100-generic-args-parenthesized
                (change-rustc100-parenthesized-args
                 pargs
                 :span (rustc100-span-join name pargs.span)
                 :inputs-span (rustc100-span-fill pargs.inputs-span
                                                  (rustc100-span-join pargs.span
                                                                      close))
                 :output output))))
            :otherwise (rustc100-generic-args-option-fix args)))
   :none (rustc100-generic-args-option-none)))

(define rustc100-fill-keyword-path ((path rustc100-pathp) (keyword rustc100-spanp))
  :returns (new-path rustc100-pathp)
  :short "The spans of the path of one keyword: that of the keyword."
  (b* (((rustc100-path path) path)
       (segments path.segments)
       ((unless (consp segments)) (rustc100-path-fix path))
       ((rustc100-path-segment segment) (car segments))
       ((rustc100-ident ident) segment.ident))
    (change-rustc100-path
     path
     :span (rustc100-span-fill path.span keyword)
     :segments (cons (change-rustc100-path-segment
                      segment
                      :ident (change-rustc100-ident
                              ident
                              :span (rustc100-span-fill ident.span keyword)))
                     (cdr segments)))))

(define rustc100-fill-restricted-visibility ((kind rustc100-visibility-kindp)
                                             (span rustc100-spanp)
                                             (tp token-position-tablesp))
  :returns (new-kind rustc100-visibility-kindp)
  :short "The spans of the path of @('pub(crate)'), @('pub(self)'),
          or @('pub(super)'): that of the keyword,
          which is the token before the last one of the visibility
          (rustc's @('parse_visibility'))."
  (rustc100-visibility-kind-case
   kind
   :restricted (if kind.shorthand
                   (make-rustc100-visibility-kind-restricted
                    :path (rustc100-fill-keyword-path
                           kind.path
                           (rustc100-token-before (rustc100-last-token span tp) tp))
                    :shorthand t)
                 (rustc100-visibility-kind-fix kind))
   :otherwise (rustc100-visibility-kind-fix kind)))

(define rustc100-fill-path-root ((path rustc100-pathp) (tp token-position-tablesp))
  :returns (new-path rustc100-pathp)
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
  (b* (((rustc100-path path) path)
       (segments path.segments)
       ((unless (consp segments)) (rustc100-path-fix path))
       ((rustc100-path-segment root) (car segments))
       ((rustc100-ident ident) root.ident)
       ((unless (and (equal ident.name (string=>nats "{{root}}"))
                     (rustc100-span-nonep ident.span)))
        (rustc100-path-fix path))
       (colons (if (consp (cdr segments))
                   (rustc100-token-before
                    (rustc100-ident->span (rustc100-path-segment->ident
                                           (cadr segments)))
                    tp)
                 path.span)))
    (change-rustc100-path
     path
     :segments (cons (change-rustc100-path-segment
                      root
                      :ident (change-rustc100-ident
                              ident
                              :span (rustc100-span-start-point colons)))
                     (cdr segments)))))

(define rustc100-qself-close-span ((ty rustc100-spanp) (tp token-position-tablesp))
  :returns (span rustc100-spanp)
  :short "The span of the @('>') of a qualified self type without @('as')
          (rustc's @('parse_qpath'))."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the token after the type,
     or the second character of @('>>') if the type ends in that token,
     which rustc's parser splits."))
  (rustc100-span-case
   ty
   :none (rustc100-span-none)
   :offsets (b* ((after (token-after ty.hi tp)))
              (token+span-option-case
               after
               :some (rustc100-span-of-character
                      (span->start (token+span->span after.val)))
               :none (rustc100-span-of-character ty.hi)))))

(define rustc100-fill-use-tree ((tree rustc100-use-treep) (tp token-position-tablesp))
  :returns (new-tree rustc100-use-treep)
  :short "The spans of a @('use') tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc 1.100.0's tree has no span of its own.
     The mapping gives the span of our tree
     to the kind of a glob or of nested trees
     (see @(tsee use-tree-to-rustc100)),
     and here that span becomes the span that rustc gives the kind.
     A tree without a path before @('{'), @('*'), or @('::')
     has a prefix path with the empty span at its start,
     with the segment @('{{root}}') if it starts with @('::')
     (rustc's @('parse_use_tree')).
     The span of a glob is that of @('*'), the last token of the tree,
     and the span of the trees in braces goes from @('{')
     to the end of the tree (rustc's @('parse_use_tree_glob_or_nested')):
     @('{') is the token after the @('::') after the prefix,
     if the prefix has segments, else the first token of the tree."))
  (b* (((rustc100-use-tree tree) tree)
       ((rustc100-path prefix) tree.prefix)
       (kind tree.kind)
       (tree-span (rustc100-use-tree-kind-case kind
                                               :glob kind.a0
                                               :nested kind.span
                                               :simple (rustc100-span-none)))
       (new-prefix (rustc100-fill-path-root
                    (change-rustc100-path
                     prefix
                     :span (rustc100-span-fill prefix.span
                                               (rustc100-span-start-point tree-span)))
                    tp))
       (new-kind
        (rustc100-use-tree-kind-case
         kind
         :glob (rustc100-use-tree-kind-glob (rustc100-last-token tree-span tp))
         :nested (b* ((after-prefix (rustc100-token-after
                                     (rustc100-path->span new-prefix)
                                     tp))
                      (open (if (consp prefix.segments)
                                (rustc100-token-after after-prefix tp)
                              (rustc100-first-token tree-span tp))))
                   (make-rustc100-use-tree-kind-nested
                    :items kind.items
                    :span (rustc100-span-join open tree-span)))
         :simple (rustc100-use-tree-kind-fix kind))))
    (change-rustc100-use-tree tree :prefix new-prefix :kind new-kind)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types and patterns.

(define rustc100-fill-fn-ptr ((fn-ptr rustc100-fn-ptr-typ)
                              (span rustc100-spanp)
                              (tp token-position-tablesp))
  :returns (new-fn-ptr rustc100-fn-ptr-typ)
  :short "The spans of a function pointer type, from the span of the type."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's @('parse_ty_fn_ptr') reads @('unsafe'),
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
  (b* (((rustc100-fn-ptr-ty fn-ptr) fn-ptr)
       ((rustc100-fn-decl decl) fn-ptr.decl)
       (output decl.output)
       (close (rustc100-fn-ret-ty-case
               output
               :ty (rustc100-token-before
                    (rustc100-token-before (rustc100-ty->span output.a0) tp)
                    tp)
               :default (rustc100-last-token span tp)))
       (open (if (consp decl.inputs)
                 (rustc100-token-before (rustc100-param->span (car decl.inputs)) tp)
               (rustc100-token-before close tp)))
       ((mv ext safety & & first)
        (rustc100-fill-keywords-before fn-ptr.ext
                                       fn-ptr.safety
                                       (rustc100-coroutine-marker-option-none)
                                       (rustc100-const-no)
                                       (rustc100-token-before open tp)
                                       tp))
       (output (rustc100-fn-ret-ty-case
                output
                :ty (rustc100-fn-ret-ty-fix output)
                :default (rustc100-fn-ret-ty-default
                          (rustc100-span-fill output.a0
                                              (rustc100-span-end-point close))))))
    (change-rustc100-fn-ptr-ty
     fn-ptr
     :ext ext
     :safety safety
     :decl (change-rustc100-fn-decl decl :output output)
     :decl-span (rustc100-span-fill fn-ptr.decl-span
                                    (rustc100-span-join first span)))))

(define rustc100-fill-ty-kind ((kind rustc100-ty-kindp)
                               (span rustc100-spanp)
                               (tp token-position-tablesp))
  :returns (new-kind rustc100-ty-kindp)
  :short "The spans of the kind of a type, from the span of the type."
  :long
  (xdoc::topstring
   (xdoc::p
    "The inner reference of a type written with @('&&')
     starts at the second character
     (rustc's @('parse_ty_common'), with @('expect_and'))."))
  (rustc100-ty-kind-case
   kind
   :ref (b* (((rustc100-mut-ty mut-ty) kind.a1)
             ((rustc100-ty inner) mut-ty.ty))
          (if (and (rustc100-ty-kind-case inner.kind :ref)
                   (rustc100-span-nonep inner.span))
              (rustc100-ty-kind-ref
               kind.a0
               (change-rustc100-mut-ty
                mut-ty
                :ty (change-rustc100-ty inner
                                        :span (rustc100-span-without-first span))))
            (rustc100-ty-kind-fix kind)))
   :fn-ptr (rustc100-ty-kind-fn-ptr (rustc100-fill-fn-ptr kind.a0 span tp))
   :otherwise (rustc100-ty-kind-fix kind)))

(define rustc100-fill-pat-kind ((kind rustc100-pat-kindp)
                                (span rustc100-spanp)
                                (tp token-position-tablesp))
  :returns (new-kind rustc100-pat-kindp)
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
     starts at the second character (rustc's @('parse_pat_deref')).
     The @('..') of a struct pattern, which comes last in its braces,
     without a comma after it,
     is the token before the closing brace (rustc's @('parse_pat_fields'))."))
  (rustc100-pat-kind-case
   kind
   :expr (b* (((rustc100-expr expr) kind.a0)
              (expr-span (rustc100-span-fill expr.span span)))
           (rustc100-pat-kind-expr
            (change-rustc100-expr expr
                                  :span expr-span
                                  :kind (rustc100-fill-expr-kind expr.kind expr-span tp))))
   :range (b* ((lower kind.a0)
               (op (rustc100-expr-option-case
                    lower
                    :some (rustc100-token-after (rustc100-expr->span lower.value) tp)
                    :none (rustc100-first-token span tp)))
               ((rustc100-spanned-range-end end) kind.a2))
            (rustc100-pat-kind-range
             kind.a0
             kind.a1
             (change-rustc100-spanned-range-end
              end
              :span (rustc100-span-fill end.span op))))
   :ref (b* (((rustc100-pat inner) kind.a0))
          (if (and (rustc100-pat-kind-case inner.kind :ref)
                   (rustc100-span-nonep inner.span))
              (rustc100-pat-kind-ref
               (change-rustc100-pat inner :span (rustc100-span-without-first span))
               kind.a1
               kind.a2)
            (rustc100-pat-kind-fix kind)))
   :struct (b* ((rest kind.a3))
             (rustc100-pat-kind-struct
              kind.a0
              kind.a1
              kind.a2
              (rustc100-pat-fields-rest-case
               rest
               :rest (rustc100-pat-fields-rest-rest
                      (rustc100-span-fill rest.a0
                                          (rustc100-token-before
                                           (rustc100-last-token span tp)
                                           tp)))
               :otherwise (rustc100-pat-fields-rest-fix rest))))
   :otherwise (rustc100-pat-kind-fix kind)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Generic parameters, bounds, statements, and attributes.

(define rustc100-fill-generic-param ((param rustc100-generic-paramp)
                                     (tp token-position-tablesp))
  :returns (new-param rustc100-generic-paramp)
  :short "The span of the @(':') before the bounds of a generic parameter:
          the token after its name
          (rustc's @('parse_generic_params') and @('parse_ty_param'))."
  :long
  (xdoc::topstring
   (xdoc::p
    "The kind of a constant parameter has the span of the parameter,
     which the mapping gives it."))
  (b* (((rustc100-generic-param param) param)
       (name (rustc100-ident->span param.ident))
       (colon param.colon-span)
       (colon (rustc100-span-option-case
               colon
               :some (rustc100-span-option-some
                      (rustc100-span-fill colon.value (rustc100-token-after name tp)))
               :none (rustc100-span-option-none))))
    (change-rustc100-generic-param param :colon-span colon)))

(define rustc100-fill-poly-trait-ref ((ref rustc100-poly-trait-refp)
                                      (tp token-position-tablesp))
  :returns (new-ref rustc100-poly-trait-refp)
  :short "The spans of a trait bound."
  :long
  (xdoc::topstring
   (xdoc::p
    "The @('?') of a bound is the token before its path
     (rustc's @('parse_trait_bound_modifiers')).
     The first bound of a trait object without @('dyn')
     that is written in parentheses and has @('?') or @('for')
     has the span of what is in the parentheses
     (see @(tsee rustc100-unparen-first-bound)):
     from @('for'), which is the token before the @('<')
     before its first parameter,
     or from @('?'), or from its path,
     to the end of its path."))
  (b* (((rustc100-poly-trait-ref ref) ref)
       ((rustc100-trait-bound-modifiers modifiers) ref.modifiers)
       (path (rustc100-path->span (rustc100-trait-ref->path ref.trait-ref)))
       (question (rustc100-token-before path tp))
       (maybe (rustc100-bound-polarity-case modifiers.polarity :maybe))
       (params ref.bound-generic-params)
       (start (cond ((consp params)
                     (rustc100-token-before
                      (rustc100-token-before
                       (rustc100-ident->span
                        (rustc100-generic-param->ident (car params)))
                       tp)
                      tp))
                    (maybe question)
                    (t path)))
       (polarity modifiers.polarity)
       (polarity (rustc100-bound-polarity-case
                  polarity
                  :maybe (rustc100-bound-polarity-maybe
                          (rustc100-span-fill polarity.a0 question))
                  :positive (rustc100-bound-polarity-positive))))
    (change-rustc100-poly-trait-ref
     ref
     :modifiers (change-rustc100-trait-bound-modifiers modifiers
                                                       :polarity polarity)
     :span (rustc100-span-fill ref.span (rustc100-span-join start path)))))

(define rustc100-fill-local-colon ((colon rustc100-span-optionp)
                                   (ty rustc100-ty-optionp)
                                   (tp token-position-tablesp))
  :returns (new-colon rustc100-span-optionp)
  :short "The span of the @(':') of a @('let') statement:
          the token before its type (rustc's @('parse_local'))."
  (rustc100-span-option-case
   colon
   :some (rustc100-ty-option-case
          ty
          :some (rustc100-span-option-some
                 (rustc100-span-fill colon.value
                                     (rustc100-token-before (rustc100-ty->span ty.value)
                                                            tp)))
          :none (rustc100-span-option-fix colon))
   :none (rustc100-span-option-none)))

(define rustc100-fill-attr-item ((item rustc100-attr-itemp) (tp token-position-tablesp))
  :returns (new-item rustc100-attr-itemp)
  :short "The spans of the keyword @('unsafe') and of @('=') of an attribute."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('unsafe') is the token before the @('(') before its path,
     and @('=') is the token after its path
     (rustc's @('parse_attr_item') and @('parse_attr_args'))."))
  (b* (((rustc100-attr-item item) item)
       (path (rustc100-path->span item.path))
       (args item.args)
       (args (rustc100-attr-args-case
              args
              :eq (make-rustc100-attr-args-eq
                   :eq-span (rustc100-span-fill args.eq-span
                                                (rustc100-token-after path tp))
                   :expr args.expr)
              :otherwise (rustc100-attr-args-fix args))))
    (change-rustc100-attr-item
     item
     :unsafety (rustc100-fill-safety-at item.unsafety
                                        (rustc100-token-before (rustc100-token-before path tp)
                                                               tp))
     :args args)))

(define rustc100-fill-guard ((guard rustc100-guard-optionp)
                             (pat rustc100-spanp)
                             (tp token-position-tablesp))
  :returns (new-guard rustc100-guard-optionp)
  :short "The span of the guard of a match arm, given the span of its pattern:
          from @('if'), the token after the pattern,
          to the end of the condition
          (rustc's @('expect_match_arm_guard_cond'))."
  (rustc100-guard-option-case
   guard
   :some (b* (((rustc100-guard g) guard.value))
           (rustc100-guard-option-some
            (change-rustc100-guard
             g
             :span-with-leading-if
             (rustc100-span-fill g.span-with-leading-if
                                 (rustc100-span-join
                                  (rustc100-token-after pat tp)
                                  (rustc100-expr->span g.cond))))))
   :none (rustc100-guard-option-none)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(make-event
 `(fty::deffold-map fill-spans
    :types ,*rustc100-abstract-syntax-span-types*
    :extra-args ((tp token-position-tablesp))
    :override
    ((rustc100-item
      (b* (((rustc100-item x) rustc100-item)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (vis (rustc100-visibility-fill-spans x.vis tp))
           (kind (rustc100-item-kind-fill-spans x.kind tp)))
        (make-rustc100-item :attrs attrs
                            :span x.span
                            :vis (rustc100-fill-inherited-visibility vis x.span)
                            :kind (rustc100-fill-item-kind kind x.span attrs tp)
                            :tokens x.tokens)))
     (rustc100-assoc-item
      (b* (((rustc100-assoc-item x) rustc100-assoc-item)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (vis (rustc100-visibility-fill-spans x.vis tp))
           (kind (rustc100-assoc-item-kind-fill-spans x.kind tp)))
        (make-rustc100-assoc-item
         :attrs attrs
         :span x.span
         :vis (rustc100-fill-inherited-visibility vis x.span)
         :kind (rustc100-fill-assoc-item-kind kind x.span tp)
         :tokens x.tokens)))
     (rustc100-foreign-item
      (b* (((rustc100-foreign-item x) rustc100-foreign-item)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (vis (rustc100-visibility-fill-spans x.vis tp))
           (kind (rustc100-foreign-item-kind-fill-spans x.kind tp)))
        (make-rustc100-foreign-item
         :attrs attrs
         :span x.span
         :vis (rustc100-fill-inherited-visibility vis x.span)
         :kind (rustc100-fill-foreign-item-kind kind x.span tp)
         :tokens x.tokens)))
     (rustc100-arm
      (b* (((rustc100-arm x) rustc100-arm)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (pat (rustc100-pat-fill-spans x.pat tp))
           (guard (rustc100-guard-option-fill-spans x.guard tp))
           (body (rustc100-expr-option-fill-spans x.body tp)))
        (make-rustc100-arm :attrs attrs
                           :pat pat
                           :guard (rustc100-fill-guard guard
                                                       (rustc100-pat->span pat)
                                                       tp)
                           :body body
                           :span x.span)))
     (rustc100-expr
      (b* (((rustc100-expr x) rustc100-expr)
           (kind (rustc100-expr-kind-fill-spans x.kind tp))
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp)))
        (make-rustc100-expr :kind (rustc100-fill-expr-kind kind x.span tp)
                            :span x.span
                            :attrs attrs
                            :tokens x.tokens)))
     (rustc100-param
      (b* (((rustc100-param x) rustc100-param)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (ty (rustc100-ty-fill-spans x.ty tp))
           (pat (rustc100-pat-fill-spans x.pat tp)))
        (rustc100-fill-unnamed-param
         (rustc100-fill-infer-param
          (rustc100-fill-self-param (make-rustc100-param :attrs attrs
                                                         :ty ty
                                                         :pat pat
                                                         :span x.span)
                                    tp)))))
     (rustc100-field-def
      (b* (((rustc100-field-def x) rustc100-field-def)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (vis (rustc100-visibility-fill-spans x.vis tp))
           (ident (rustc100-ident-option-fill-spans x.ident tp))
           (ty (rustc100-ty-fill-spans x.ty tp)))
        (make-rustc100-field-def :attrs attrs
                                 :span x.span
                                 :vis (rustc100-fill-inherited-visibility vis x.span)
                                 :ident ident
                                 :ty ty)))
     (rustc100-variant
      (b* (((rustc100-variant x) rustc100-variant)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (vis (rustc100-visibility-fill-spans x.vis tp))
           (ident (rustc100-ident-fill-spans x.ident tp))
           (data (rustc100-variant-data-fill-spans x.data tp))
           (disr-expr (rustc100-anon-const-option-fill-spans x.disr-expr tp)))
        (make-rustc100-variant :attrs attrs
                               :span x.span
                               :vis (rustc100-fill-inherited-visibility vis x.span)
                               :ident ident
                               :data data
                               :disr-expr disr-expr)))
     (rustc100-path-segment
      (b* (((rustc100-path-segment x) rustc100-path-segment)
           (ident (rustc100-ident-fill-spans x.ident tp))
           (args (rustc100-generic-args-option-fill-spans x.args tp)))
        (make-rustc100-path-segment
         :ident ident
         :args (rustc100-fill-segment-args args (rustc100-ident->span ident) tp))))
     (rustc100-path
      (b* (((rustc100-path x) rustc100-path)
           (segments (rustc100-path-segment-list-fill-spans x.segments tp)))
        (rustc100-fill-path-root (make-rustc100-path :span x.span
                                                     :segments segments)
                                 tp)))
     (rustc100-visibility
      (b* (((rustc100-visibility x) rustc100-visibility)
           (kind (rustc100-visibility-kind-fill-spans x.kind tp)))
        (make-rustc100-visibility
         :kind (rustc100-fill-restricted-visibility kind x.span tp)
         :span x.span)))
     (rustc100-q-self
      (b* (((rustc100-q-self x) rustc100-q-self)
           (ty (rustc100-ty-fill-spans x.ty tp)))
        (make-rustc100-q-self
         :ty ty
         :path-span (rustc100-span-fill x.path-span
                                        (rustc100-qself-close-span (rustc100-ty->span ty) tp))
         :position x.position)))
     (rustc100-use-tree
      (b* (((rustc100-use-tree x) rustc100-use-tree)
           (prefix (rustc100-path-fill-spans x.prefix tp))
           (kind (rustc100-use-tree-kind-fill-spans x.kind tp)))
        (rustc100-fill-use-tree (make-rustc100-use-tree :prefix prefix
                                                        :kind kind)
                                tp)))
     (rustc100-ty
      (b* (((rustc100-ty x) rustc100-ty)
           (kind (rustc100-ty-kind-fill-spans x.kind tp)))
        (make-rustc100-ty :kind (rustc100-fill-ty-kind kind x.span tp)
                          :span x.span)))
     (rustc100-pat
      (b* (((rustc100-pat x) rustc100-pat)
           (kind (rustc100-pat-kind-fill-spans x.kind tp)))
        (make-rustc100-pat :kind (rustc100-fill-pat-kind kind x.span tp)
                           :span x.span)))
     (rustc100-pat-field
      ;; In the shorthand, the pattern is the field
      ;; (rustc's parse_pat_field, without box).
      (b* (((rustc100-pat-field x) rustc100-pat-field)
           (ident (rustc100-ident-fill-spans x.ident tp))
           (pat (rustc100-pat-fill-spans x.pat tp))
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp)))
        (make-rustc100-pat-field
         :ident ident
         :pat (if x.is-shorthand
                  (change-rustc100-pat pat :span (rustc100-span-fill
                                                  (rustc100-pat->span pat)
                                                  x.span))
                pat)
         :is-shorthand x.is-shorthand
         :attrs attrs
         :span x.span)))
     (rustc100-generic-param
      (b* (((rustc100-generic-param x) rustc100-generic-param)
           (ident (rustc100-ident-fill-spans x.ident tp))
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (bounds (rustc100-generic-bound-list-fill-spans x.bounds tp))
           (kind (rustc100-generic-param-kind-fill-spans x.kind tp))
           (colon-span (rustc100-span-option-fill-spans x.colon-span tp)))
        (rustc100-fill-generic-param (make-rustc100-generic-param :ident ident
                                                                  :attrs attrs
                                                                  :bounds bounds
                                                                  :kind kind
                                                                  :colon-span colon-span)
                                     tp)))
     (rustc100-poly-trait-ref
      (b* (((rustc100-poly-trait-ref x) rustc100-poly-trait-ref)
           (params (rustc100-generic-param-list-fill-spans x.bound-generic-params
                                                           tp))
           (modifiers (rustc100-trait-bound-modifiers-fill-spans x.modifiers tp))
           (trait-ref (rustc100-trait-ref-fill-spans x.trait-ref tp)))
        (rustc100-fill-poly-trait-ref (make-rustc100-poly-trait-ref
                                       :bound-generic-params params
                                       :modifiers modifiers
                                       :trait-ref trait-ref
                                       :span x.span
                                       :parens x.parens)
                                      tp)))
     (rustc100-local
      (b* (((rustc100-local x) rustc100-local)
           (pat (rustc100-pat-fill-spans x.pat tp))
           (ty (rustc100-ty-option-fill-spans x.ty tp))
           (kind (rustc100-local-kind-fill-spans x.kind tp))
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp)))
        (make-rustc100-local :pat pat
                             :ty ty
                             :kind kind
                             :span x.span
                             :colon-sp (rustc100-fill-local-colon x.colon-sp ty tp)
                             :attrs attrs
                             :tokens x.tokens)))
     (rustc100-attr-item
      (b* (((rustc100-attr-item x) rustc100-attr-item)
           (unsafety (rustc100-safety-fill-spans x.unsafety tp))
           (path (rustc100-path-fill-spans x.path tp))
           (args (rustc100-attr-args-fill-spans x.args tp)))
        (rustc100-fill-attr-item (make-rustc100-attr-item :unsafety unsafety
                                                          :path path
                                                          :args args
                                                          :span x.span)
                                 tp)))
     (rustc100-crate
      (b* (((rustc100-crate x) rustc100-crate)
           (attrs (rustc100-attribute-list-fill-spans x.attrs tp))
           (items (rustc100-item-list-fill-spans x.items tp)))
        (make-rustc100-crate :attrs attrs
                             :items items
                             :spans (rustc100-fill-crate-spans x.spans attrs items tp)))))
    :name rustc100-abstract-syntax-span-filling
    :parents (rustc100-abstract-syntax-spans)
    :short "The spans of rustc 1.100.0's syntax tree that are computed."))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define crate-to-rustc100-with-spans ((crate cratep) (unit source-unitp))
  :returns (mv erp (rustc100-crate rustc100-cratep))
  :short "Map a crate of a source unit to the shape of rustc 1.100.0,
          with the spans that rustc 1.100.0's parser gives it."
  (b* (((reterr) (irr-rustc100-crate))
       ((erp rustc100-crate) (crate-to-rustc100 crate))
       (tp (source-unit-token-positions unit))
       (filled (rustc100-crate-fill-spans rustc100-crate tp)))
    (prog2$ (token-positions-free tp)
            (retok filled))))
