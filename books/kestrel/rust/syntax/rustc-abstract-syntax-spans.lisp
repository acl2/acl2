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

(define rustc-token-after ((span rustc-spanp) (tp token-positionsp))
  :returns (token-span rustc-spanp)
  :short "The span of the first token at the end of a span or after it."
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (token-to-rustc-span (token-after span.hi tp))))

(define rustc-token-before ((span rustc-spanp) (tp token-positionsp))
  :returns (token-span rustc-spanp)
  :short "The span of the last token at the start of a span or before it."
  (rustc-span-case span
                   :none (rustc-span-none)
                   :offsets (token-to-rustc-span (token-before span.lo tp))))

(define rustc-token-at-start ((span rustc-spanp) (tp token-positionsp))
  :returns (token token+span-optionp)
  :short "The token that starts where a span starts, if any."
  (rustc-span-case span
                   :none (token+span-option-none)
                   :offsets (token-starting-at span.lo tp)))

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

(define fill-fn ((fn rustc-fnp)
                 (item-span rustc-spanp)
                 (ident rustc-identp)
                 (tp token-positionsp))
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
     if it has no body (rustc's @('parse_fn') and @('parse_fn_body'))."))
  (b* (((rustc-fn fn) fn)
       ((rustc-fn-sig sig) fn.sig)
       (body fn.body)
       (sig-hi (rustc-block-option-case
                body
                :some (rustc-token-before (rustc-block->span body.value) tp)
                :none item-span)))
    (change-rustc-fn
     fn
     :generics (fill-generics-after fn.generics (rustc-ident->span ident))
     :sig (change-rustc-fn-sig
           sig
           :span (rustc-span-fill sig.span
                                  (rustc-span-join item-span sig-hi))))))

(define impl-keyword-span ((item-span rustc-spanp) (tp token-positionsp))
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

(define fill-item-kind ((kind rustc-item-kindp)
                        (item-span rustc-spanp)
                        (ident rustc-identp)
                        (tp token-positionsp))
  :returns (new-kind rustc-item-kindp)
  :short "The spans of the kind of an item, from those of the item."
  (b* ((name (rustc-ident->span ident)))
    (rustc-item-kind-case
     kind
     :fn (rustc-item-kind-fn (fill-fn kind.a0 item-span ident tp))
     :struct (rustc-item-kind-struct kind.a0
                                     (fill-generics-after kind.a1 name))
     :enum (rustc-item-kind-enum kind.a0 (fill-generics-after kind.a1 name))
     :union (rustc-item-kind-union kind.a0
                                   (fill-generics-after kind.a1 name))
     :trait (rustc-item-kind-trait
             (change-rustc-trait
              kind.a0
              :generics (fill-generics-after
                         (rustc-trait->generics kind.a0) name)))
     :ty-alias (rustc-item-kind-ty-alias
                (change-rustc-ty-alias
                 kind.a0
                 :generics (fill-generics-after
                            (rustc-ty-alias->generics kind.a0) name)))
     :const (rustc-item-kind-const
             (change-rustc-const-item
              kind.a0
              :generics (fill-generics-after
                         (rustc-const-item->generics kind.a0) name)))
     :impl (rustc-item-kind-impl
            (change-rustc-impl
             kind.a0
             :generics (fill-generics-after
                        (rustc-impl->generics kind.a0)
                        (impl-keyword-span item-span tp))))
     :otherwise (rustc-item-kind-fix kind))))

(define fill-assoc-item-kind ((kind rustc-assoc-item-kindp)
                              (item-span rustc-spanp)
                              (ident rustc-identp)
                              (tp token-positionsp))
  :returns (new-kind rustc-assoc-item-kindp)
  :short "The spans of the kind of an associated item."
  (b* ((name (rustc-ident->span ident)))
    (rustc-assoc-item-kind-case
     kind
     :fn (rustc-assoc-item-kind-fn (fill-fn kind.a0 item-span ident tp))
     :const (rustc-assoc-item-kind-const
             (change-rustc-const-item
              kind.a0
              :generics (fill-generics-after
                         (rustc-const-item->generics kind.a0) name)))
     :type (rustc-assoc-item-kind-type
            (change-rustc-ty-alias
             kind.a0
             :generics (fill-generics-after
                        (rustc-ty-alias->generics kind.a0) name)))
     :otherwise (rustc-assoc-item-kind-fix kind))))

(define fill-foreign-item-kind ((kind rustc-foreign-item-kindp)
                                (item-span rustc-spanp)
                                (ident rustc-identp)
                                (tp token-positionsp))
  :returns (new-kind rustc-foreign-item-kindp)
  :short "The spans of the kind of a foreign item."
  (b* ((name (rustc-ident->span ident)))
    (rustc-foreign-item-kind-case
     kind
     :fn (rustc-foreign-item-kind-fn (fill-fn kind.a0 item-span ident tp))
     :ty-alias (rustc-foreign-item-kind-ty-alias
                (change-rustc-ty-alias
                 kind.a0
                 :generics (fill-generics-after
                            (rustc-ty-alias->generics kind.a0) name)))
     :otherwise (rustc-foreign-item-kind-fix kind))))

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

(define fill-self-param ((param rustc-paramp) (tp token-positionsp))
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions and paths.

(define fill-expr-kind ((kind rustc-expr-kindp)
                        (span rustc-spanp)
                        (tp token-positionsp))
  :returns (new-kind rustc-expr-kindp)
  :short "The spans of the kind of an expression,
          from the span of the expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of a method call goes from the name of the method
     to the end of the expression (rustc's @('parse_dot_suffix')).
     The span of a binary operator is the token after its left operand.
     The span of a block of @('unsafe') is that of the expression,
     with the keyword (rustc's @('parse_block_common'),
     from the keyword)."))
  (rustc-expr-kind-case
   kind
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
   :otherwise (rustc-expr-kind-fix kind)))

(define fill-segment-args ((args rustc-generic-args-optionp)
                           (name rustc-spanp))
  :returns (new-args rustc-generic-args-optionp)
  :short "The span of parenthesized generic arguments,
          which covers the name of the segment
          (rustc's @('parse_path_segment'))."
  (rustc-generic-args-option-case
   args
   :some (b* ((value args.value))
           (rustc-generic-args-case
            value
            :parenthesized
            (b* (((rustc-parenthesized-args pargs) value.a0))
              (rustc-generic-args-option-some
               (rustc-generic-args-parenthesized
                (change-rustc-parenthesized-args
                 pargs :span (rustc-span-join name pargs.span)))))
            :otherwise (rustc-generic-args-option-fix args)))
   :none (rustc-generic-args-option-none)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(make-event
 `(fty::deffold-map fill-spans
    :types ,*rustc-abstract-syntax-span-types*
    :extra-args ((tp token-positionsp))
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
                         :kind (fill-item-kind kind x.span ident tp)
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
           (attrs (rustc-attribute-list-fill-spans x.attrs tp)))
        (make-rustc-expr :kind (fill-expr-kind kind x.span tp)
                         :span x.span
                         :attrs attrs
                         :tokens x.tokens)))
     (rustc-param
      (b* (((rustc-param x) rustc-param)
           (attrs (rustc-attribute-list-fill-spans x.attrs tp))
           (ty (rustc-ty-fill-spans x.ty tp))
           (pat (rustc-pat-fill-spans x.pat tp)))
        (fill-self-param (make-rustc-param :attrs attrs
                                           :ty ty
                                           :pat pat
                                           :span x.span)
                         tp)))
     (rustc-path-segment
      (b* (((rustc-path-segment x) rustc-path-segment)
           (ident (rustc-ident-fill-spans x.ident tp))
           (args (rustc-generic-args-option-fill-spans x.args tp)))
        (make-rustc-path-segment
         :ident ident
         :args (fill-segment-args args (rustc-ident->span ident))))))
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
