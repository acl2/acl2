; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc 1.87.0
; by the script tests/harness/gen_rustc_ast.py: it is not edited by hand.

(in-package "RUST$")

(include-book "rustc-abstract-syntax-trees")

(include-book "kestrel/fty/deffold-map" :dir :system)
(include-book "kestrel/fty/deffold-reduce" :dir :system)
(include-book "std/util/defirrelevant" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc-abstract-syntax-operations
  :parents (syntax-for-tools)
  :short "Operations on the fixtypes that mirror
          the syntax tree of rustc 1.87.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define a witness of each fixtype of the
     @(see rustc-abstract-syntax-trees) that is a product or a sum;
     the erasure of node information,
     modulo which a tree of ours, mapped to rustc's shape,
     is compared with the tree that rustc makes of the same text;
     and the spans of a tree in order,
     with which the spans of the two trees are compared."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc-abstract-syntax-witnesses
  :parents (rustc-abstract-syntax-operations)
  :short "Witnesses of the fixtypes that mirror rustc's syntax tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one for each fixtype that is a product or a sum.
     The witness of a list fixtype is @('nil'),
     and that of an option fixtype is its @(':none').
     See @(see rust::irr-edition) for the purpose of these witnesses."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-span
  :short "A witness of @(tsee rustc-span)."
  :type rustc-spanp
  :body (rustc-span-none))

(defirrelevant irr-rustc-ident
  :short "A witness of @(tsee rustc-ident)."
  :type rustc-identp
  :body (make-rustc-ident :name nil :span (rustc-span-none)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-safety
  :short "A witness of @(tsee rustc-safety)."
  :type rustc-safetyp
  :body (make-rustc-safety-unsafe :a0 (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-lifetime
  :short "A witness of @(tsee rustc-lifetime)."
  :type rustc-lifetimep
  :body (make-rustc-lifetime :ident (irr-rustc-ident)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-bin-op-kind
  :short "A witness of @(tsee rustc-bin-op-kind)."
  :type rustc-bin-op-kindp
  :body (make-rustc-bin-op-kind-add))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-bin-op
  :short "A witness of @(tsee rustc-bin-op)."
  :type rustc-bin-opp
  :body (make-rustc-bin-op :node (irr-rustc-bin-op-kind)
                           :span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-un-op
  :short "A witness of @(tsee rustc-un-op)."
  :type rustc-un-opp
  :body (make-rustc-un-op-deref))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-lit-kind
  :short "A witness of @(tsee rustc-lit-kind)."
  :type rustc-lit-kindp
  :body (make-rustc-lit-kind-bool))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-lit
  :short "A witness of @(tsee rustc-lit)."
  :type rustc-litp
  :body (make-rustc-lit :kind (irr-rustc-lit-kind)
                        :symbol nil
                        :suffix (rustc-symbol-option-none)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-mutability
  :short "A witness of @(tsee rustc-mutability)."
  :type rustc-mutabilityp
  :body (make-rustc-mutability-not))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-by-ref
  :short "A witness of @(tsee rustc-by-ref)."
  :type rustc-by-refp
  :body (make-rustc-by-ref-yes :a0 (irr-rustc-mutability)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-binding-mode
  :short "A witness of @(tsee rustc-binding-mode)."
  :type rustc-binding-modep
  :body (make-rustc-binding-mode :a0 (irr-rustc-by-ref)
                                 :a1 (irr-rustc-mutability)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-pat-fields-rest
  :short "A witness of @(tsee rustc-pat-fields-rest)."
  :type rustc-pat-fields-restp
  :body (make-rustc-pat-fields-rest-rest))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-range-syntax
  :short "A witness of @(tsee rustc-range-syntax)."
  :type rustc-range-syntaxp
  :body (make-rustc-range-syntax-dot-dot-dot))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-range-end
  :short "A witness of @(tsee rustc-range-end)."
  :type rustc-range-endp
  :body (make-rustc-range-end-included :a0 (irr-rustc-range-syntax)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-spanned-range-end
  :short "A witness of @(tsee rustc-spanned-range-end)."
  :type rustc-spanned-range-endp
  :body (make-rustc-spanned-range-end :node (irr-rustc-range-end)
                                      :span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-delim-span
  :short "A witness of @(tsee rustc-delim-span)."
  :type rustc-delim-spanp
  :body (make-rustc-delim-span :open (irr-rustc-span) :close (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-delimiter
  :short "A witness of @(tsee rustc-delimiter)."
  :type rustc-delimiterp
  :body (make-rustc-delimiter-parenthesis))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-ident-is-raw
  :short "A witness of @(tsee rustc-ident-is-raw)."
  :type rustc-ident-is-rawp
  :body (make-rustc-ident-is-raw-no))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-comment-kind
  :short "A witness of @(tsee rustc-comment-kind)."
  :type rustc-comment-kindp
  :body (make-rustc-comment-kind-line))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-attr-style
  :short "A witness of @(tsee rustc-attr-style)."
  :type rustc-attr-stylep
  :body (make-rustc-attr-style-outer))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-token-kind
  :short "A witness of @(tsee rustc-token-kind)."
  :type rustc-token-kindp
  :body (make-rustc-token-kind-eq))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-token
  :short "A witness of @(tsee rustc-token)."
  :type rustc-tokenp
  :body (make-rustc-token :kind (irr-rustc-token-kind) :span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-spacing
  :short "A witness of @(tsee rustc-spacing)."
  :type rustc-spacingp
  :body (make-rustc-spacing-alone))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-delim-spacing
  :short "A witness of @(tsee rustc-delim-spacing)."
  :type rustc-delim-spacingp
  :body (make-rustc-delim-spacing :open (irr-rustc-spacing)
                                  :close (irr-rustc-spacing)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-token-stream
  :short "A witness of @(tsee rustc-token-stream)."
  :type rustc-token-streamp
  :body (make-rustc-token-stream :a0 nil))

(defirrelevant irr-rustc-token-tree
  :short "A witness of @(tsee rustc-token-tree)."
  :type rustc-token-treep
  :body (make-rustc-token-tree-token :a0 (irr-rustc-token)
                                     :a1 (irr-rustc-spacing)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-delim-args
  :short "A witness of @(tsee rustc-delim-args)."
  :type rustc-delim-argsp
  :body (make-rustc-delim-args :dspan (irr-rustc-delim-span)
                               :delim (irr-rustc-delimiter)
                               :tokens (irr-rustc-token-stream)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-defaultness
  :short "A witness of @(tsee rustc-defaultness)."
  :type rustc-defaultnessp
  :body (make-rustc-defaultness-final))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-bound-constness
  :short "A witness of @(tsee rustc-bound-constness)."
  :type rustc-bound-constnessp
  :body (make-rustc-bound-constness-never))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-bound-asyncness
  :short "A witness of @(tsee rustc-bound-asyncness)."
  :type rustc-bound-asyncnessp
  :body (make-rustc-bound-asyncness-normal))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-bound-polarity
  :short "A witness of @(tsee rustc-bound-polarity)."
  :type rustc-bound-polarityp
  :body (make-rustc-bound-polarity-positive))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-trait-bound-modifiers
  :short "A witness of @(tsee rustc-trait-bound-modifiers)."
  :type rustc-trait-bound-modifiersp
  :body (make-rustc-trait-bound-modifiers
         :constness (irr-rustc-bound-constness)
         :asyncness (irr-rustc-bound-asyncness)
         :polarity (irr-rustc-bound-polarity)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-coroutine-kind
  :short "A witness of @(tsee rustc-coroutine-kind)."
  :type rustc-coroutine-kindp
  :body (make-rustc-coroutine-kind-async :span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-const
  :short "A witness of @(tsee rustc-const)."
  :type rustc-constp
  :body (make-rustc-const-yes :a0 (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-str-style
  :short "A witness of @(tsee rustc-str-style)."
  :type rustc-str-stylep
  :body (make-rustc-str-style-cooked))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-str-lit
  :short "A witness of @(tsee rustc-str-lit)."
  :type rustc-str-litp
  :body (make-rustc-str-lit :symbol nil
                            :suffix (rustc-symbol-option-none)
                            :symbol-unescaped nil
                            :style (irr-rustc-str-style)
                            :span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-extern
  :short "A witness of @(tsee rustc-extern)."
  :type rustc-externp
  :body (make-rustc-extern-none))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-fn-header
  :short "A witness of @(tsee rustc-fn-header)."
  :type rustc-fn-headerp
  :body (make-rustc-fn-header
         :safety (irr-rustc-safety)
         :coroutine-kind (rustc-coroutine-kind-option-none)
         :constness (irr-rustc-const)
         :ext (irr-rustc-extern)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-inline
  :short "A witness of @(tsee rustc-inline)."
  :type rustc-inlinep
  :body (make-rustc-inline-yes))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-mod-spans
  :short "A witness of @(tsee rustc-mod-spans)."
  :type rustc-mod-spansp
  :body (make-rustc-mod-spans :inner-span (irr-rustc-span)
                              :inject-use-span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-ty-alias-where-clause
  :short "A witness of @(tsee rustc-ty-alias-where-clause)."
  :type rustc-ty-alias-where-clausep
  :body (make-rustc-ty-alias-where-clause :has-where-token nil
                                          :span (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-ty-alias-where-clauses
  :short "A witness of @(tsee rustc-ty-alias-where-clauses)."
  :type rustc-ty-alias-where-clausesp
  :body (make-rustc-ty-alias-where-clauses
         :before (irr-rustc-ty-alias-where-clause)
         :after (irr-rustc-ty-alias-where-clause)
         :split 0))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-is-auto
  :short "A witness of @(tsee rustc-is-auto)."
  :type rustc-is-autop
  :body (make-rustc-is-auto-no))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-impl-polarity
  :short "A witness of @(tsee rustc-impl-polarity)."
  :type rustc-impl-polarityp
  :body (make-rustc-impl-polarity-positive))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-macro-def
  :short "A witness of @(tsee rustc-macro-def)."
  :type rustc-macro-defp
  :body (make-rustc-macro-def :body (irr-rustc-delim-args) :macro-rules nil))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-mac-stmt-style
  :short "A witness of @(tsee rustc-mac-stmt-style)."
  :type rustc-mac-stmt-stylep
  :body (make-rustc-mac-stmt-style-semicolon))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-unsafe-source
  :short "A witness of @(tsee rustc-unsafe-source)."
  :type rustc-unsafe-sourcep
  :body (make-rustc-unsafe-source-user-provided))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-block-check-mode
  :short "A witness of @(tsee rustc-block-check-mode)."
  :type rustc-block-check-modep
  :body (make-rustc-block-check-mode-default))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-label
  :short "A witness of @(tsee rustc-label)."
  :type rustc-labelp
  :body (make-rustc-label :ident (irr-rustc-ident)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-for-loop-kind
  :short "A witness of @(tsee rustc-for-loop-kind)."
  :type rustc-for-loop-kindp
  :body (make-rustc-for-loop-kind-for))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-match-kind
  :short "A witness of @(tsee rustc-match-kind)."
  :type rustc-match-kindp
  :body (make-rustc-match-kind-prefix))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-closure-binder
  :short "A witness of @(tsee rustc-closure-binder)."
  :type rustc-closure-binderp
  :body (make-rustc-closure-binder-not-present))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-capture-by
  :short "A witness of @(tsee rustc-capture-by)."
  :type rustc-capture-byp
  :body (make-rustc-capture-by-value :move-kw (irr-rustc-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-movability
  :short "A witness of @(tsee rustc-movability)."
  :type rustc-movabilityp
  :body (make-rustc-movability-movable))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-gen-block-kind
  :short "A witness of @(tsee rustc-gen-block-kind)."
  :type rustc-gen-block-kindp
  :body (make-rustc-gen-block-kind-async))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-range-limits
  :short "A witness of @(tsee rustc-range-limits)."
  :type rustc-range-limitsp
  :body (make-rustc-range-limits-half-open))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-borrow-kind
  :short "A witness of @(tsee rustc-borrow-kind)."
  :type rustc-borrow-kindp
  :body (make-rustc-borrow-kind-ref))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-trait-object-syntax
  :short "A witness of @(tsee rustc-trait-object-syntax)."
  :type rustc-trait-object-syntaxp
  :body (make-rustc-trait-object-syntax-dyn))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-attr-kind
  :short "A witness of @(tsee rustc-attr-kind)."
  :type rustc-attr-kindp
  :body (make-rustc-attr-kind-doc-comment :a0 (irr-rustc-comment-kind)
                                          :a1 nil))

(defirrelevant irr-rustc-angle-bracketed-args
  :short "A witness of @(tsee rustc-angle-bracketed-args)."
  :type rustc-angle-bracketed-argsp
  :body (make-rustc-angle-bracketed-args :span (irr-rustc-span) :args nil))

(defirrelevant irr-rustc-generic-arg
  :short "A witness of @(tsee rustc-generic-arg)."
  :type rustc-generic-argp
  :body (make-rustc-generic-arg-lifetime :a0 (irr-rustc-lifetime)))

(defirrelevant irr-rustc-ty-kind
  :short "A witness of @(tsee rustc-ty-kind)."
  :type rustc-ty-kindp
  :body (make-rustc-ty-kind-never))

(defirrelevant irr-rustc-expr-kind
  :short "A witness of @(tsee rustc-expr-kind)."
  :type rustc-expr-kindp
  :body (make-rustc-expr-kind-lit :a0 (irr-rustc-lit)))

(defirrelevant irr-rustc-pat-kind
  :short "A witness of @(tsee rustc-pat-kind)."
  :type rustc-pat-kindp
  :body (make-rustc-pat-kind-wild))

(defirrelevant irr-rustc-attr-token-stream
  :short "A witness of @(tsee rustc-attr-token-stream)."
  :type rustc-attr-token-streamp
  :body (make-rustc-attr-token-stream :a0 nil))

(defirrelevant irr-rustc-attr-token-tree
  :short "A witness of @(tsee rustc-attr-token-tree)."
  :type rustc-attr-token-treep
  :body (make-rustc-attr-token-tree-token :a0 (irr-rustc-token)
                                          :a1 (irr-rustc-spacing)))

(defirrelevant irr-rustc-stmt-kind
  :short "A witness of @(tsee rustc-stmt-kind)."
  :type rustc-stmt-kindp
  :body (make-rustc-stmt-kind-empty))

(defirrelevant irr-rustc-local-kind
  :short "A witness of @(tsee rustc-local-kind)."
  :type rustc-local-kindp
  :body (make-rustc-local-kind-decl))

(defirrelevant irr-rustc-item-kind
  :short "A witness of @(tsee rustc-item-kind)."
  :type rustc-item-kindp
  :body (make-rustc-item-kind-extern-crate :a0 (rustc-symbol-option-none)))

(defirrelevant irr-rustc-use-tree-kind
  :short "A witness of @(tsee rustc-use-tree-kind)."
  :type rustc-use-tree-kindp
  :body (make-rustc-use-tree-kind-simple :a0 (rustc-ident-option-none)))

(defirrelevant irr-rustc-generic-bound
  :short "A witness of @(tsee rustc-generic-bound)."
  :type rustc-generic-boundp
  :body (make-rustc-generic-bound-outlives :a0 (irr-rustc-lifetime)))

(defirrelevant irr-rustc-precise-capturing-arg
  :short "A witness of @(tsee rustc-precise-capturing-arg)."
  :type rustc-precise-capturing-argp
  :body (make-rustc-precise-capturing-arg-lifetime :a0 (irr-rustc-lifetime)))

(defirrelevant irr-rustc-generic-param-kind
  :short "A witness of @(tsee rustc-generic-param-kind)."
  :type rustc-generic-param-kindp
  :body (make-rustc-generic-param-kind-lifetime))

(defirrelevant irr-rustc-where-clause
  :short "A witness of @(tsee rustc-where-clause)."
  :type rustc-where-clausep
  :body (make-rustc-where-clause :has-where-token nil
                                 :predicates nil
                                 :span (irr-rustc-span)))

(defirrelevant irr-rustc-where-region-predicate
  :short "A witness of @(tsee rustc-where-region-predicate)."
  :type rustc-where-region-predicatep
  :body (make-rustc-where-region-predicate :lifetime (irr-rustc-lifetime)
                                           :bounds nil))

(defirrelevant irr-rustc-fn-ret-ty
  :short "A witness of @(tsee rustc-fn-ret-ty)."
  :type rustc-fn-ret-typ
  :body (make-rustc-fn-ret-ty-default :a0 (irr-rustc-span)))

(defirrelevant irr-rustc-mod-kind
  :short "A witness of @(tsee rustc-mod-kind)."
  :type rustc-mod-kindp
  :body (make-rustc-mod-kind-unloaded))

(defirrelevant irr-rustc-visibility-kind
  :short "A witness of @(tsee rustc-visibility-kind)."
  :type rustc-visibility-kindp
  :body (make-rustc-visibility-kind-public))

(defirrelevant irr-rustc-foreign-mod
  :short "A witness of @(tsee rustc-foreign-mod)."
  :type rustc-foreign-modp
  :body (make-rustc-foreign-mod :extern-span (irr-rustc-span)
                                :safety (irr-rustc-safety)
                                :abi (rustc-str-lit-option-none)
                                :items nil))

(defirrelevant irr-rustc-enum-def
  :short "A witness of @(tsee rustc-enum-def)."
  :type rustc-enum-defp
  :body (make-rustc-enum-def :variants nil))

(defirrelevant irr-rustc-variant-data
  :short "A witness of @(tsee rustc-variant-data)."
  :type rustc-variant-datap
  :body (make-rustc-variant-data-unit))

(defirrelevant irr-rustc-struct-rest
  :short "A witness of @(tsee rustc-struct-rest)."
  :type rustc-struct-restp
  :body (make-rustc-struct-rest-rest :a0 (irr-rustc-span)))

(defirrelevant irr-rustc-assoc-item-constraint-kind
  :short "A witness of @(tsee rustc-assoc-item-constraint-kind)."
  :type rustc-assoc-item-constraint-kindp
  :body (make-rustc-assoc-item-constraint-kind-bound :bounds nil))

(defirrelevant irr-rustc-attr-args
  :short "A witness of @(tsee rustc-attr-args)."
  :type rustc-attr-argsp
  :body (make-rustc-attr-args-empty))

(defirrelevant irr-rustc-attribute
  :short "A witness of @(tsee rustc-attribute)."
  :type rustc-attributep
  :body (make-rustc-attribute :kind (irr-rustc-attr-kind)
                              :id 0
                              :style (irr-rustc-attr-style)
                              :span (irr-rustc-span)))

(defirrelevant irr-rustc-path
  :short "A witness of @(tsee rustc-path)."
  :type rustc-pathp
  :body (make-rustc-path :span (irr-rustc-span)
                         :segments nil
                         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-path-segment
  :short "A witness of @(tsee rustc-path-segment)."
  :type rustc-path-segmentp
  :body (make-rustc-path-segment :ident (irr-rustc-ident)
                                 :args (rustc-generic-args-option-none)))

(defirrelevant irr-rustc-generic-args
  :short "A witness of @(tsee rustc-generic-args)."
  :type rustc-generic-argsp
  :body (make-rustc-generic-args-angle-bracketed
         :a0 (irr-rustc-angle-bracketed-args)))

(defirrelevant irr-rustc-angle-bracketed-arg
  :short "A witness of @(tsee rustc-angle-bracketed-arg)."
  :type rustc-angle-bracketed-argp
  :body (make-rustc-angle-bracketed-arg-arg :a0 (irr-rustc-generic-arg)))

(defirrelevant irr-rustc-ty
  :short "A witness of @(tsee rustc-ty)."
  :type rustc-typ
  :body (make-rustc-ty :kind (irr-rustc-ty-kind)
                       :span (irr-rustc-span)
                       :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-expr
  :short "A witness of @(tsee rustc-expr)."
  :type rustc-exprp
  :body (make-rustc-expr :kind (irr-rustc-expr-kind)
                         :span (irr-rustc-span)
                         :attrs nil
                         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-pat
  :short "A witness of @(tsee rustc-pat)."
  :type rustc-patp
  :body (make-rustc-pat :kind (irr-rustc-pat-kind)
                        :span (irr-rustc-span)
                        :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-lazy-attr-token-stream
  :short "A witness of @(tsee rustc-lazy-attr-token-stream)."
  :type rustc-lazy-attr-token-streamp
  :body (make-rustc-lazy-attr-token-stream :a0 (irr-rustc-attr-token-stream)))

(defirrelevant irr-rustc-block
  :short "A witness of @(tsee rustc-block)."
  :type rustc-blockp
  :body (make-rustc-block :stmts nil
                          :rules (irr-rustc-block-check-mode)
                          :span (irr-rustc-span)
                          :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-stmt
  :short "A witness of @(tsee rustc-stmt)."
  :type rustc-stmtp
  :body (make-rustc-stmt :kind (irr-rustc-stmt-kind) :span (irr-rustc-span)))

(defirrelevant irr-rustc-generics
  :short "A witness of @(tsee rustc-generics)."
  :type rustc-genericsp
  :body (make-rustc-generics :params nil
                             :where-clause (irr-rustc-where-clause)
                             :span (irr-rustc-span)))

(defirrelevant irr-rustc-generic-param
  :short "A witness of @(tsee rustc-generic-param)."
  :type rustc-generic-paramp
  :body (make-rustc-generic-param :ident (irr-rustc-ident)
                                  :attrs nil
                                  :bounds nil
                                  :kind (irr-rustc-generic-param-kind)
                                  :colon-span (rustc-span-option-none)))

(defirrelevant irr-rustc-fn-decl
  :short "A witness of @(tsee rustc-fn-decl)."
  :type rustc-fn-declp
  :body (make-rustc-fn-decl :inputs nil :output (irr-rustc-fn-ret-ty)))

(defirrelevant irr-rustc-visibility
  :short "A witness of @(tsee rustc-visibility)."
  :type rustc-visibilityp
  :body (make-rustc-visibility
         :kind (irr-rustc-visibility-kind)
         :span (irr-rustc-span)
         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-assoc-item-constraint
  :short "A witness of @(tsee rustc-assoc-item-constraint)."
  :type rustc-assoc-item-constraintp
  :body (make-rustc-assoc-item-constraint
         :ident (irr-rustc-ident)
         :gen-args (rustc-generic-args-option-none)
         :kind (irr-rustc-assoc-item-constraint-kind)
         :span (irr-rustc-span)))

(defirrelevant irr-rustc-parenthesized-args
  :short "A witness of @(tsee rustc-parenthesized-args)."
  :type rustc-parenthesized-argsp
  :body (make-rustc-parenthesized-args :span (irr-rustc-span)
                                       :inputs nil
                                       :inputs-span (irr-rustc-span)
                                       :output (irr-rustc-fn-ret-ty)))

(defirrelevant irr-rustc-attr-item
  :short "A witness of @(tsee rustc-attr-item)."
  :type rustc-attr-itemp
  :body (make-rustc-attr-item
         :unsafety (irr-rustc-safety)
         :path (irr-rustc-path)
         :args (irr-rustc-attr-args)
         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-anon-const
  :short "A witness of @(tsee rustc-anon-const)."
  :type rustc-anon-constp
  :body (make-rustc-anon-const :value (irr-rustc-expr)))

(defirrelevant irr-rustc-method-call
  :short "A witness of @(tsee rustc-method-call)."
  :type rustc-method-callp
  :body (make-rustc-method-call :seg (irr-rustc-path-segment)
                                :receiver (irr-rustc-expr)
                                :args nil
                                :span (irr-rustc-span)))

(defirrelevant irr-rustc-q-self
  :short "A witness of @(tsee rustc-q-self)."
  :type rustc-q-selfp
  :body (make-rustc-q-self :ty (irr-rustc-ty)
                           :path-span (irr-rustc-span)
                           :position 0))

(defirrelevant irr-rustc-pat-field
  :short "A witness of @(tsee rustc-pat-field)."
  :type rustc-pat-fieldp
  :body (make-rustc-pat-field :ident (irr-rustc-ident)
                              :pat (irr-rustc-pat)
                              :is-shorthand nil
                              :attrs nil
                              :span (irr-rustc-span)))

(defirrelevant irr-rustc-mac-call
  :short "A witness of @(tsee rustc-mac-call)."
  :type rustc-mac-callp
  :body (make-rustc-mac-call :path (irr-rustc-path)
                             :args (irr-rustc-delim-args)))

(defirrelevant irr-rustc-attrs-target
  :short "A witness of @(tsee rustc-attrs-target)."
  :type rustc-attrs-targetp
  :body (make-rustc-attrs-target :attrs nil
                                 :tokens (irr-rustc-lazy-attr-token-stream)))

(defirrelevant irr-rustc-local
  :short "A witness of @(tsee rustc-local)."
  :type rustc-localp
  :body (make-rustc-local :pat (irr-rustc-pat)
                          :ty (rustc-ty-option-none)
                          :kind (irr-rustc-local-kind)
                          :span (irr-rustc-span)
                          :colon-sp (rustc-span-option-none)
                          :attrs nil
                          :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-use-tree
  :short "A witness of @(tsee rustc-use-tree)."
  :type rustc-use-treep
  :body (make-rustc-use-tree :prefix (irr-rustc-path)
                             :kind (irr-rustc-use-tree-kind)
                             :span (irr-rustc-span)))

(defirrelevant irr-rustc-static-item
  :short "A witness of @(tsee rustc-static-item)."
  :type rustc-static-itemp
  :body (make-rustc-static-item :ty (irr-rustc-ty)
                                :safety (irr-rustc-safety)
                                :mutability (irr-rustc-mutability)
                                :expr (rustc-expr-option-none)))

(defirrelevant irr-rustc-const-item
  :short "A witness of @(tsee rustc-const-item)."
  :type rustc-const-itemp
  :body (make-rustc-const-item :defaultness (irr-rustc-defaultness)
                               :generics (irr-rustc-generics)
                               :ty (irr-rustc-ty)
                               :expr (rustc-expr-option-none)))

(defirrelevant irr-rustc-trait-ref
  :short "A witness of @(tsee rustc-trait-ref)."
  :type rustc-trait-refp
  :body (make-rustc-trait-ref :path (irr-rustc-path)))

(defirrelevant irr-rustc-where-bound-predicate
  :short "A witness of @(tsee rustc-where-bound-predicate)."
  :type rustc-where-bound-predicatep
  :body (make-rustc-where-bound-predicate :bound-generic-params nil
                                          :bounded-ty (irr-rustc-ty)
                                          :bounds nil))

(defirrelevant irr-rustc-where-eq-predicate
  :short "A witness of @(tsee rustc-where-eq-predicate)."
  :type rustc-where-eq-predicatep
  :body (make-rustc-where-eq-predicate :lhs-ty (irr-rustc-ty)
                                       :rhs-ty (irr-rustc-ty)))

(defirrelevant irr-rustc-fn-sig
  :short "A witness of @(tsee rustc-fn-sig)."
  :type rustc-fn-sigp
  :body (make-rustc-fn-sig :header (irr-rustc-fn-header)
                           :decl (irr-rustc-fn-decl)
                           :span (irr-rustc-span)))

(defirrelevant irr-rustc-param
  :short "A witness of @(tsee rustc-param)."
  :type rustc-paramp
  :body (make-rustc-param :attrs nil
                          :ty (irr-rustc-ty)
                          :pat (irr-rustc-pat)
                          :span (irr-rustc-span)))

(defirrelevant irr-rustc-item
  :short "A witness of @(tsee rustc-item)."
  :type rustc-itemp
  :body (make-rustc-item :attrs nil
                         :span (irr-rustc-span)
                         :vis (irr-rustc-visibility)
                         :ident (irr-rustc-ident)
                         :kind (irr-rustc-item-kind)
                         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-ty-alias
  :short "A witness of @(tsee rustc-ty-alias)."
  :type rustc-ty-aliasp
  :body (make-rustc-ty-alias :defaultness (irr-rustc-defaultness)
                             :generics (irr-rustc-generics)
                             :where-clauses (irr-rustc-ty-alias-where-clauses)
                             :bounds nil
                             :ty (rustc-ty-option-none)))

(defirrelevant irr-rustc-variant
  :short "A witness of @(tsee rustc-variant)."
  :type rustc-variantp
  :body (make-rustc-variant :attrs nil
                            :span (irr-rustc-span)
                            :vis (irr-rustc-visibility)
                            :ident (irr-rustc-ident)
                            :data (irr-rustc-variant-data)
                            :disr-expr (rustc-anon-const-option-none)))

(defirrelevant irr-rustc-field-def
  :short "A witness of @(tsee rustc-field-def)."
  :type rustc-field-defp
  :body (make-rustc-field-def :attrs nil
                              :span (irr-rustc-span)
                              :vis (irr-rustc-visibility)
                              :safety (irr-rustc-safety)
                              :ident (rustc-ident-option-none)
                              :ty (irr-rustc-ty)))

(defirrelevant irr-rustc-trait
  :short "A witness of @(tsee rustc-trait)."
  :type rustc-traitp
  :body (make-rustc-trait :safety (irr-rustc-safety)
                          :is-auto (irr-rustc-is-auto)
                          :generics (irr-rustc-generics)
                          :bounds nil
                          :items nil))

(defirrelevant irr-rustc-impl
  :short "A witness of @(tsee rustc-impl)."
  :type rustc-implp
  :body (make-rustc-impl :defaultness (irr-rustc-defaultness)
                         :safety (irr-rustc-safety)
                         :generics (irr-rustc-generics)
                         :constness (irr-rustc-const)
                         :polarity (irr-rustc-impl-polarity)
                         :of-trait (rustc-trait-ref-option-none)
                         :self-ty (irr-rustc-ty)
                         :items nil))

(defirrelevant irr-rustc-arm
  :short "A witness of @(tsee rustc-arm)."
  :type rustc-armp
  :body (make-rustc-arm :attrs nil
                        :pat (irr-rustc-pat)
                        :guard (rustc-expr-option-none)
                        :body (rustc-expr-option-none)
                        :span (irr-rustc-span)))

(defirrelevant irr-rustc-closure
  :short "A witness of @(tsee rustc-closure)."
  :type rustc-closurep
  :body (make-rustc-closure :binder (irr-rustc-closure-binder)
                            :capture-clause (irr-rustc-capture-by)
                            :constness (irr-rustc-const)
                            :coroutine-kind (rustc-coroutine-kind-option-none)
                            :movability (irr-rustc-movability)
                            :fn-decl (irr-rustc-fn-decl)
                            :body (irr-rustc-expr)
                            :fn-decl-span (irr-rustc-span)
                            :fn-arg-span (irr-rustc-span)))

(defirrelevant irr-rustc-struct-expr
  :short "A witness of @(tsee rustc-struct-expr)."
  :type rustc-struct-exprp
  :body (make-rustc-struct-expr :qself (rustc-q-self-option-none)
                                :path (irr-rustc-path)
                                :fields nil
                                :rest (irr-rustc-struct-rest)))

(defirrelevant irr-rustc-expr-field
  :short "A witness of @(tsee rustc-expr-field)."
  :type rustc-expr-fieldp
  :body (make-rustc-expr-field :attrs nil
                               :span (irr-rustc-span)
                               :ident (irr-rustc-ident)
                               :expr (irr-rustc-expr)
                               :is-shorthand nil))

(defirrelevant irr-rustc-mut-ty
  :short "A witness of @(tsee rustc-mut-ty)."
  :type rustc-mut-typ
  :body (make-rustc-mut-ty :ty (irr-rustc-ty) :mutbl (irr-rustc-mutability)))

(defirrelevant irr-rustc-bare-fn-ty
  :short "A witness of @(tsee rustc-bare-fn-ty)."
  :type rustc-bare-fn-typ
  :body (make-rustc-bare-fn-ty :safety (irr-rustc-safety)
                               :ext (irr-rustc-extern)
                               :generic-params nil
                               :decl (irr-rustc-fn-decl)
                               :decl-span (irr-rustc-span)))

(defirrelevant irr-rustc-term
  :short "A witness of @(tsee rustc-term)."
  :type rustc-termp
  :body (make-rustc-term-ty :a0 (irr-rustc-ty)))

(defirrelevant irr-rustc-normal-attr
  :short "A witness of @(tsee rustc-normal-attr)."
  :type rustc-normal-attrp
  :body (make-rustc-normal-attr
         :item (irr-rustc-attr-item)
         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-poly-trait-ref
  :short "A witness of @(tsee rustc-poly-trait-ref)."
  :type rustc-poly-trait-refp
  :body (make-rustc-poly-trait-ref :bound-generic-params nil
                                   :modifiers (irr-rustc-trait-bound-modifiers)
                                   :trait-ref (irr-rustc-trait-ref)
                                   :span (irr-rustc-span)))

(defirrelevant irr-rustc-where-predicate-kind
  :short "A witness of @(tsee rustc-where-predicate-kind)."
  :type rustc-where-predicate-kindp
  :body (make-rustc-where-predicate-kind-bound-predicate
         :a0 (irr-rustc-where-bound-predicate)))

(defirrelevant irr-rustc-fn
  :short "A witness of @(tsee rustc-fn)."
  :type rustc-fnp
  :body (make-rustc-fn :defaultness (irr-rustc-defaultness)
                       :generics (irr-rustc-generics)
                       :sig (irr-rustc-fn-sig)
                       :body (rustc-block-option-none)))

(defirrelevant irr-rustc-foreign-item-kind
  :short "A witness of @(tsee rustc-foreign-item-kind)."
  :type rustc-foreign-item-kindp
  :body (make-rustc-foreign-item-kind-static :a0 (irr-rustc-static-item)))

(defirrelevant irr-rustc-assoc-item-kind
  :short "A witness of @(tsee rustc-assoc-item-kind)."
  :type rustc-assoc-item-kindp
  :body (make-rustc-assoc-item-kind-const :a0 (irr-rustc-const-item)))

(defirrelevant irr-rustc-mac-call-stmt
  :short "A witness of @(tsee rustc-mac-call-stmt)."
  :type rustc-mac-call-stmtp
  :body (make-rustc-mac-call-stmt
         :mac (irr-rustc-mac-call)
         :style (irr-rustc-mac-stmt-style)
         :attrs nil
         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-where-predicate
  :short "A witness of @(tsee rustc-where-predicate)."
  :type rustc-where-predicatep
  :body (make-rustc-where-predicate :attrs nil
                                    :kind (irr-rustc-where-predicate-kind)
                                    :span (irr-rustc-span)))

(defirrelevant irr-rustc-foreign-item
  :short "A witness of @(tsee rustc-foreign-item)."
  :type rustc-foreign-itemp
  :body (make-rustc-foreign-item
         :attrs nil
         :span (irr-rustc-span)
         :vis (irr-rustc-visibility)
         :ident (irr-rustc-ident)
         :kind (irr-rustc-foreign-item-kind)
         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc-assoc-item
  :short "A witness of @(tsee rustc-assoc-item)."
  :type rustc-assoc-itemp
  :body (make-rustc-assoc-item
         :attrs nil
         :span (irr-rustc-span)
         :vis (irr-rustc-visibility)
         :ident (irr-rustc-ident)
         :kind (irr-rustc-assoc-item-kind)
         :tokens (rustc-lazy-attr-token-stream-option-none)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc-crate
  :short "A witness of @(tsee rustc-crate)."
  :type rustc-cratep
  :body (make-rustc-crate :attrs nil :items nil :spans (irr-rustc-mod-spans)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-map erase-info
  :types (rustc-span
          rustc-ident
          rustc-safety
          rustc-lifetime
          rustc-bin-op-kind
          rustc-bin-op
          rustc-un-op
          rustc-lit-kind
          rustc-symbol-option
          rustc-lit
          rustc-mutability
          rustc-by-ref
          rustc-binding-mode
          rustc-pat-fields-rest
          rustc-range-syntax
          rustc-range-end
          rustc-spanned-range-end
          rustc-delim-span
          rustc-delimiter
          rustc-ident-is-raw
          rustc-comment-kind
          rustc-attr-style
          rustc-token-kind
          rustc-token
          rustc-spacing
          rustc-delim-spacing
          rustc-token-trees
          rustc-delim-args
          rustc-span-option
          rustc-ident-option
          rustc-defaultness
          rustc-bound-constness
          rustc-bound-asyncness
          rustc-bound-polarity
          rustc-trait-bound-modifiers
          rustc-coroutine-kind
          rustc-coroutine-kind-option
          rustc-const
          rustc-str-style
          rustc-str-lit
          rustc-extern
          rustc-fn-header
          rustc-inline
          rustc-mod-spans
          rustc-str-lit-option
          rustc-ty-alias-where-clause
          rustc-ty-alias-where-clauses
          rustc-is-auto
          rustc-impl-polarity
          rustc-macro-def
          rustc-mac-stmt-style
          rustc-unsafe-source
          rustc-block-check-mode
          rustc-label
          rustc-label-option
          rustc-for-loop-kind
          rustc-match-kind
          rustc-closure-binder
          rustc-capture-by
          rustc-movability
          rustc-gen-block-kind
          rustc-range-limits
          rustc-borrow-kind
          rustc-lifetime-option
          rustc-trait-object-syntax
          rustc-syntax-trees
          rustc-crate)
  :override ((rustc-span (rustc-span-none))
             (rustc-lazy-attr-token-stream-option
              (rustc-lazy-attr-token-stream-option-none))
             (rustc-attribute
              (change-rustc-attribute
               rustc-attribute
               :kind (rustc-attr-kind-erase-info
                      (rustc-attribute->kind rustc-attribute))
               :id 0
               :span (rustc-span-none))))
  :name rustc-abstract-syntax-erasure
  :parents (rustc-abstract-syntax-operations)
  :short "Erasure of node information."
  :long
  (xdoc::topstring
   (xdoc::p
    "These functions replace every span by @(':none'),
     the tokens that a node keeps by @(':none'),
     and the id of every attribute by 0,
     leaving the rest unchanged.
     Two values of these fixtypes are equal modulo node information
     when their erasures are equal.")
   (xdoc::p
    "The spans say where the nodes come from,
     as the node information of our abstract syntax does.
     The tokens that a node keeps (its field @('tokens'))
     are the tokens of its text, each with its span and its spacing,
     which rustc's parser keeps for expansion:
     for every attribute that is not a doc comment,
     and for the nodes that such an attribute is on
     when expansion needs their tokens.
     Like the spans, they say how the node is written:
     the spacing of the last one depends on the text after the node.
     The tokens of the argument of a macro or of an attribute,
     which are the argument itself, are not erased.
     The id of an attribute numbers it in the order in which
     rustc's parser makes the attributes of a file,
     so it depends on what comes before the attribute.
     A tree of ours, mapped to rustc's shape,
     is compared with the tree that rustc makes of the same text
     modulo all three.")
   (xdoc::p
    "There is a function @('<type>-erase-info') for each fixtype;
     the function for @(tsee rustc-span) returns @(':none'),
     and so does the function for
     @(tsee rustc-lazy-attr-token-stream-option).")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes, and the cliques of fixtypes, that hold spans,
; in their fields or in their parts:
; the folds over the spans of a tree cover these.

(defconst *rustc-abstract-syntax-span-types*
  '(rustc-span
    rustc-ident
    rustc-safety
    rustc-lifetime
    rustc-bin-op
    rustc-spanned-range-end
    rustc-delim-span
    rustc-token
    rustc-token-trees
    rustc-delim-args
    rustc-span-option
    rustc-ident-option
    rustc-bound-polarity
    rustc-trait-bound-modifiers
    rustc-coroutine-kind
    rustc-coroutine-kind-option
    rustc-const
    rustc-str-lit
    rustc-extern
    rustc-fn-header
    rustc-mod-spans
    rustc-str-lit-option
    rustc-ty-alias-where-clause
    rustc-ty-alias-where-clauses
    rustc-impl-polarity
    rustc-macro-def
    rustc-label
    rustc-label-option
    rustc-capture-by
    rustc-lifetime-option
    rustc-syntax-trees
    rustc-crate))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist rustc-span-list
  :short "Fixtype of lists of spans of rustc's syntax tree."
  :elt-type rustc-span
  :true-listp t
  :elementp-of-nil nil
  :pred rustc-span-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce collect-spans
  :types (rustc-span
          rustc-ident
          rustc-safety
          rustc-lifetime
          rustc-bin-op
          rustc-spanned-range-end
          rustc-delim-span
          rustc-token
          rustc-token-trees
          rustc-delim-args
          rustc-span-option
          rustc-ident-option
          rustc-bound-polarity
          rustc-trait-bound-modifiers
          rustc-coroutine-kind
          rustc-coroutine-kind-option
          rustc-const
          rustc-str-lit
          rustc-extern
          rustc-fn-header
          rustc-mod-spans
          rustc-str-lit-option
          rustc-ty-alias-where-clause
          rustc-ty-alias-where-clauses
          rustc-impl-polarity
          rustc-macro-def
          rustc-label
          rustc-label-option
          rustc-capture-by
          rustc-lifetime-option
          rustc-syntax-trees
          rustc-crate)
  :result rustc-span-listp
  :default nil
  :combine append
  :override ((rustc-span (list (rustc-span-fix rustc-span)))
             (rustc-lazy-attr-token-stream nil))
  :name rustc-abstract-syntax-span-collection
  :parents (rustc-abstract-syntax-operations)
  :short "The spans of a value, in order."
  :long
  (xdoc::topstring
   (xdoc::p
    "These functions list the spans of a value,
     in the order of its fields and of its lists,
     but for the spans in the tokens that a node keeps
     (its field @('tokens')), which are left out,
     as the erasure of node information erases them
     (see @(see rustc-abstract-syntax-erasure)).
     Two values that are equal modulo node information
     have spans in the same places,
     so their lists of spans can be compared one by one.")))
