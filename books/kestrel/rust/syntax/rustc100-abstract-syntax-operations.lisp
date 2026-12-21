; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc 1.100.0
; by the script tests/harness/gen_rustc_ast.py: it is not edited by hand.

(in-package "RUST$")

(include-book "rustc100-abstract-syntax-trees")

(include-book "kestrel/fty/deffold-map" :dir :system)
(include-book "kestrel/fty/deffold-reduce" :dir :system)
(include-book "std/util/defirrelevant" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc100-abstract-syntax-operations
  :parents (syntax-for-tools)
  :short "Operations on the fixtypes that mirror
          the syntax tree of rustc 1.100.0."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define a witness of each fixtype of the
     @(see rustc100-abstract-syntax-trees) that is a product or a sum;
     the erasure of node information,
     modulo which a tree of ours, mapped to rustc's shape,
     is compared with the tree that rustc makes of the same text;
     and the spans of a tree in order,
     with which the spans of the two trees are compared."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ rustc100-abstract-syntax-witnesses
  :parents (rustc100-abstract-syntax-operations)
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

(defirrelevant irr-rustc100-span
  :short "A witness of @(tsee rustc100-span)."
  :type rustc100-spanp
  :body (rustc100-span-none))

(defirrelevant irr-rustc100-ident
  :short "A witness of @(tsee rustc100-ident)."
  :type rustc100-identp
  :body (make-rustc100-ident :name nil :span (rustc100-span-none)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-safety
  :short "A witness of @(tsee rustc100-safety)."
  :type rustc100-safetyp
  :body (make-rustc100-safety-unsafe :a0 (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-lifetime
  :short "A witness of @(tsee rustc100-lifetime)."
  :type rustc100-lifetimep
  :body (make-rustc100-lifetime :ident (irr-rustc100-ident)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-bin-op-kind
  :short "A witness of @(tsee rustc100-bin-op-kind)."
  :type rustc100-bin-op-kindp
  :body (make-rustc100-bin-op-kind-add))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-bin-op
  :short "A witness of @(tsee rustc100-bin-op)."
  :type rustc100-bin-opp
  :body (make-rustc100-bin-op :node (irr-rustc100-bin-op-kind)
                              :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-un-op
  :short "A witness of @(tsee rustc100-un-op)."
  :type rustc100-un-opp
  :body (make-rustc100-un-op-deref))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-lit-kind
  :short "A witness of @(tsee rustc100-lit-kind)."
  :type rustc100-lit-kindp
  :body (make-rustc100-lit-kind-bool))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-lit
  :short "A witness of @(tsee rustc100-lit)."
  :type rustc100-litp
  :body (make-rustc100-lit :kind (irr-rustc100-lit-kind)
                           :symbol nil
                           :suffix (rustc100-symbol-option-none)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-pinnedness
  :short "A witness of @(tsee rustc100-pinnedness)."
  :type rustc100-pinnednessp
  :body (make-rustc100-pinnedness-not))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-mutability
  :short "A witness of @(tsee rustc100-mutability)."
  :type rustc100-mutabilityp
  :body (make-rustc100-mutability-not))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-by-ref
  :short "A witness of @(tsee rustc100-by-ref)."
  :type rustc100-by-refp
  :body (make-rustc100-by-ref-yes :a0 (irr-rustc100-pinnedness)
                                  :a1 (irr-rustc100-mutability)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-binding-mode
  :short "A witness of @(tsee rustc100-binding-mode)."
  :type rustc100-binding-modep
  :body (make-rustc100-binding-mode :a0 (irr-rustc100-by-ref)
                                    :a1 (irr-rustc100-mutability)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-pat-fields-rest
  :short "A witness of @(tsee rustc100-pat-fields-rest)."
  :type rustc100-pat-fields-restp
  :body (make-rustc100-pat-fields-rest-rest :a0 (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-range-syntax
  :short "A witness of @(tsee rustc100-range-syntax)."
  :type rustc100-range-syntaxp
  :body (make-rustc100-range-syntax-dot-dot-dot))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-range-end
  :short "A witness of @(tsee rustc100-range-end)."
  :type rustc100-range-endp
  :body (make-rustc100-range-end-included :a0 (irr-rustc100-range-syntax)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-spanned-range-end
  :short "A witness of @(tsee rustc100-spanned-range-end)."
  :type rustc100-spanned-range-endp
  :body (make-rustc100-spanned-range-end :node (irr-rustc100-range-end)
                                         :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-delim-span
  :short "A witness of @(tsee rustc100-delim-span)."
  :type rustc100-delim-spanp
  :body (make-rustc100-delim-span :open (irr-rustc100-span)
                                  :close (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-delimiter
  :short "A witness of @(tsee rustc100-delimiter)."
  :type rustc100-delimiterp
  :body (make-rustc100-delimiter-parenthesis))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-ident-kind
  :short "A witness of @(tsee rustc100-ident-kind)."
  :type rustc100-ident-kindp
  :body (make-rustc100-ident-kind-normal))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-comment-kind
  :short "A witness of @(tsee rustc100-comment-kind)."
  :type rustc100-comment-kindp
  :body (make-rustc100-comment-kind-line))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-attr-style
  :short "A witness of @(tsee rustc100-attr-style)."
  :type rustc100-attr-stylep
  :body (make-rustc100-attr-style-outer))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-token-kind
  :short "A witness of @(tsee rustc100-token-kind)."
  :type rustc100-token-kindp
  :body (make-rustc100-token-kind-eq))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-token
  :short "A witness of @(tsee rustc100-token)."
  :type rustc100-tokenp
  :body (make-rustc100-token :kind (irr-rustc100-token-kind)
                             :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-spacing
  :short "A witness of @(tsee rustc100-spacing)."
  :type rustc100-spacingp
  :body (make-rustc100-spacing-alone))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-delim-spacing
  :short "A witness of @(tsee rustc100-delim-spacing)."
  :type rustc100-delim-spacingp
  :body (make-rustc100-delim-spacing :open (irr-rustc100-spacing)
                                     :close (irr-rustc100-spacing)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-token-stream
  :short "A witness of @(tsee rustc100-token-stream)."
  :type rustc100-token-streamp
  :body (make-rustc100-token-stream :a0 nil))

(defirrelevant irr-rustc100-token-tree
  :short "A witness of @(tsee rustc100-token-tree)."
  :type rustc100-token-treep
  :body (make-rustc100-token-tree-token :a0 (irr-rustc100-token)
                                        :a1 (irr-rustc100-spacing)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-delim-args
  :short "A witness of @(tsee rustc100-delim-args)."
  :type rustc100-delim-argsp
  :body (make-rustc100-delim-args :dspan (irr-rustc100-delim-span)
                                  :delim (irr-rustc100-delimiter)
                                  :tokens (irr-rustc100-token-stream)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-defaultness
  :short "A witness of @(tsee rustc100-defaultness)."
  :type rustc100-defaultnessp
  :body (make-rustc100-defaultness-implicit))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-bound-constness
  :short "A witness of @(tsee rustc100-bound-constness)."
  :type rustc100-bound-constnessp
  :body (make-rustc100-bound-constness-never))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-bound-asyncness
  :short "A witness of @(tsee rustc100-bound-asyncness)."
  :type rustc100-bound-asyncnessp
  :body (make-rustc100-bound-asyncness-normal))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-bound-polarity
  :short "A witness of @(tsee rustc100-bound-polarity)."
  :type rustc100-bound-polarityp
  :body (make-rustc100-bound-polarity-positive))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-trait-bound-modifiers
  :short "A witness of @(tsee rustc100-trait-bound-modifiers)."
  :type rustc100-trait-bound-modifiersp
  :body (make-rustc100-trait-bound-modifiers
         :constness (irr-rustc100-bound-constness)
         :asyncness (irr-rustc100-bound-asyncness)
         :polarity (irr-rustc100-bound-polarity)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-parens
  :short "A witness of @(tsee rustc100-parens)."
  :type rustc100-parensp
  :body (make-rustc100-parens-yes))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-const
  :short "A witness of @(tsee rustc100-const)."
  :type rustc100-constp
  :body (make-rustc100-const-yes :a0 (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-coroutine-kind
  :short "A witness of @(tsee rustc100-coroutine-kind)."
  :type rustc100-coroutine-kindp
  :body (make-rustc100-coroutine-kind-async))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-coroutine-marker
  :short "A witness of @(tsee rustc100-coroutine-marker)."
  :type rustc100-coroutine-markerp
  :body (make-rustc100-coroutine-marker :kind (irr-rustc100-coroutine-kind)
                                        :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-str-style
  :short "A witness of @(tsee rustc100-str-style)."
  :type rustc100-str-stylep
  :body (make-rustc100-str-style-cooked))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-str-lit
  :short "A witness of @(tsee rustc100-str-lit)."
  :type rustc100-str-litp
  :body (make-rustc100-str-lit :symbol nil
                               :suffix (rustc100-symbol-option-none)
                               :symbol-unescaped nil
                               :style (irr-rustc100-str-style)
                               :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-extern
  :short "A witness of @(tsee rustc100-extern)."
  :type rustc100-externp
  :body (make-rustc100-extern-none))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-fn-header
  :short "A witness of @(tsee rustc100-fn-header)."
  :type rustc100-fn-headerp
  :body (make-rustc100-fn-header
         :constness (irr-rustc100-const)
         :coroutine-marker (rustc100-coroutine-marker-option-none)
         :safety (irr-rustc100-safety)
         :ext (irr-rustc100-extern)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-inline
  :short "A witness of @(tsee rustc100-inline)."
  :type rustc100-inlinep
  :body (make-rustc100-inline-yes))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-mod-spans
  :short "A witness of @(tsee rustc100-mod-spans)."
  :type rustc100-mod-spansp
  :body (make-rustc100-mod-spans :inner-span (irr-rustc100-span)
                                 :inject-use-span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-restriction-kind
  :short "A witness of @(tsee rustc100-restriction-kind)."
  :type rustc100-restriction-kindp
  :body (make-rustc100-restriction-kind-unrestricted))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-impl-restriction
  :short "A witness of @(tsee rustc100-impl-restriction)."
  :type rustc100-impl-restrictionp
  :body (make-rustc100-impl-restriction :kind (irr-rustc100-restriction-kind)
                                        :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-is-auto
  :short "A witness of @(tsee rustc100-is-auto)."
  :type rustc100-is-autop
  :body (make-rustc100-is-auto-no))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-impl-polarity
  :short "A witness of @(tsee rustc100-impl-polarity)."
  :type rustc100-impl-polarityp
  :body (make-rustc100-impl-polarity-positive))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-macro-def
  :short "A witness of @(tsee rustc100-macro-def)."
  :type rustc100-macro-defp
  :body (make-rustc100-macro-def :body (irr-rustc100-delim-args)
                                 :macro-rules nil))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-mac-stmt-style
  :short "A witness of @(tsee rustc100-mac-stmt-style)."
  :type rustc100-mac-stmt-stylep
  :body (make-rustc100-mac-stmt-style-semicolon))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-unsafe-source
  :short "A witness of @(tsee rustc100-unsafe-source)."
  :type rustc100-unsafe-sourcep
  :body (make-rustc100-unsafe-source-user-provided))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-block-check-mode
  :short "A witness of @(tsee rustc100-block-check-mode)."
  :type rustc100-block-check-modep
  :body (make-rustc100-block-check-mode-default))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-label
  :short "A witness of @(tsee rustc100-label)."
  :type rustc100-labelp
  :body (make-rustc100-label :ident (irr-rustc100-ident)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-for-loop-kind
  :short "A witness of @(tsee rustc100-for-loop-kind)."
  :type rustc100-for-loop-kindp
  :body (make-rustc100-for-loop-kind-for))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-match-kind
  :short "A witness of @(tsee rustc100-match-kind)."
  :type rustc100-match-kindp
  :body (make-rustc100-match-kind-prefix))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-closure-binder
  :short "A witness of @(tsee rustc100-closure-binder)."
  :type rustc100-closure-binderp
  :body (make-rustc100-closure-binder-not-present))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-capture-by
  :short "A witness of @(tsee rustc100-capture-by)."
  :type rustc100-capture-byp
  :body (make-rustc100-capture-by-value :move-kw (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-movability
  :short "A witness of @(tsee rustc100-movability)."
  :type rustc100-movabilityp
  :body (make-rustc100-movability-movable))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-assign-op-kind
  :short "A witness of @(tsee rustc100-assign-op-kind)."
  :type rustc100-assign-op-kindp
  :body (make-rustc100-assign-op-kind-add-assign))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-assign-op
  :short "A witness of @(tsee rustc100-assign-op)."
  :type rustc100-assign-opp
  :body (make-rustc100-assign-op :node (irr-rustc100-assign-op-kind)
                                 :span (irr-rustc100-span)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-range-limits
  :short "A witness of @(tsee rustc100-range-limits)."
  :type rustc100-range-limitsp
  :body (make-rustc100-range-limits-half-open))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-borrow-kind
  :short "A witness of @(tsee rustc100-borrow-kind)."
  :type rustc100-borrow-kindp
  :body (make-rustc100-borrow-kind-ref))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-trait-object-syntax
  :short "A witness of @(tsee rustc100-trait-object-syntax)."
  :type rustc100-trait-object-syntaxp
  :body (make-rustc100-trait-object-syntax-dyn))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-attr-kind
  :short "A witness of @(tsee rustc100-attr-kind)."
  :type rustc100-attr-kindp
  :body (make-rustc100-attr-kind-doc-comment :a0 (irr-rustc100-comment-kind)
                                             :a1 nil))

(defirrelevant irr-rustc100-path
  :short "A witness of @(tsee rustc100-path)."
  :type rustc100-pathp
  :body (make-rustc100-path :span (irr-rustc100-span) :segments nil))

(defirrelevant irr-rustc100-angle-bracketed-args
  :short "A witness of @(tsee rustc100-angle-bracketed-args)."
  :type rustc100-angle-bracketed-argsp
  :body (make-rustc100-angle-bracketed-args :span (irr-rustc100-span)
                                            :args nil))

(defirrelevant irr-rustc100-generic-arg
  :short "A witness of @(tsee rustc100-generic-arg)."
  :type rustc100-generic-argp
  :body (make-rustc100-generic-arg-lifetime :a0 (irr-rustc100-lifetime)))

(defirrelevant irr-rustc100-ty-kind
  :short "A witness of @(tsee rustc100-ty-kind)."
  :type rustc100-ty-kindp
  :body (make-rustc100-ty-kind-never))

(defirrelevant irr-rustc100-expr-kind
  :short "A witness of @(tsee rustc100-expr-kind)."
  :type rustc100-expr-kindp
  :body (make-rustc100-expr-kind-lit :a0 (irr-rustc100-lit)))

(defirrelevant irr-rustc100-pat-kind
  :short "A witness of @(tsee rustc100-pat-kind)."
  :type rustc100-pat-kindp
  :body (make-rustc100-pat-kind-missing))

(defirrelevant irr-rustc100-block
  :short "A witness of @(tsee rustc100-block)."
  :type rustc100-blockp
  :body (make-rustc100-block :stmts nil
                             :rules (irr-rustc100-block-check-mode)
                             :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-stmt-kind
  :short "A witness of @(tsee rustc100-stmt-kind)."
  :type rustc100-stmt-kindp
  :body (make-rustc100-stmt-kind-empty))

(defirrelevant irr-rustc100-local-kind
  :short "A witness of @(tsee rustc100-local-kind)."
  :type rustc100-local-kindp
  :body (make-rustc100-local-kind-decl))

(defirrelevant irr-rustc100-attr-token-stream
  :short "A witness of @(tsee rustc100-attr-token-stream)."
  :type rustc100-attr-token-streamp
  :body (make-rustc100-attr-token-stream :a0 nil))

(defirrelevant irr-rustc100-attr-token-tree
  :short "A witness of @(tsee rustc100-attr-token-tree)."
  :type rustc100-attr-token-treep
  :body (make-rustc100-attr-token-tree-token :a0 (irr-rustc100-token)
                                             :a1 (irr-rustc100-spacing)))

(defirrelevant irr-rustc100-item-kind
  :short "A witness of @(tsee rustc100-item-kind)."
  :type rustc100-item-kindp
  :body (make-rustc100-item-kind-extern-crate :a0 (rustc100-symbol-option-none)
                                              :a1 (irr-rustc100-ident)))

(defirrelevant irr-rustc100-use-tree-kind
  :short "A witness of @(tsee rustc100-use-tree-kind)."
  :type rustc100-use-tree-kindp
  :body (make-rustc100-use-tree-kind-simple :a0 (rustc100-ident-option-none)))

(defirrelevant irr-rustc100-generic-bound
  :short "A witness of @(tsee rustc100-generic-bound)."
  :type rustc100-generic-boundp
  :body (make-rustc100-generic-bound-outlives :a0 (irr-rustc100-lifetime)))

(defirrelevant irr-rustc100-precise-capturing-arg
  :short "A witness of @(tsee rustc100-precise-capturing-arg)."
  :type rustc100-precise-capturing-argp
  :body (make-rustc100-precise-capturing-arg-lifetime
         :a0 (irr-rustc100-lifetime)))

(defirrelevant irr-rustc100-generic-param-kind
  :short "A witness of @(tsee rustc100-generic-param-kind)."
  :type rustc100-generic-param-kindp
  :body (make-rustc100-generic-param-kind-lifetime))

(defirrelevant irr-rustc100-where-clause
  :short "A witness of @(tsee rustc100-where-clause)."
  :type rustc100-where-clausep
  :body (make-rustc100-where-clause :has-where-token nil
                                    :predicates nil
                                    :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-where-region-predicate
  :short "A witness of @(tsee rustc100-where-region-predicate)."
  :type rustc100-where-region-predicatep
  :body (make-rustc100-where-region-predicate :lifetime (irr-rustc100-lifetime)
                                              :bounds nil))

(defirrelevant irr-rustc100-fn-ret-ty
  :short "A witness of @(tsee rustc100-fn-ret-ty)."
  :type rustc100-fn-ret-typ
  :body (make-rustc100-fn-ret-ty-default :a0 (irr-rustc100-span)))

(defirrelevant irr-rustc100-mod-kind
  :short "A witness of @(tsee rustc100-mod-kind)."
  :type rustc100-mod-kindp
  :body (make-rustc100-mod-kind-unloaded))

(defirrelevant irr-rustc100-visibility-kind
  :short "A witness of @(tsee rustc100-visibility-kind)."
  :type rustc100-visibility-kindp
  :body (make-rustc100-visibility-kind-public))

(defirrelevant irr-rustc100-foreign-mod
  :short "A witness of @(tsee rustc100-foreign-mod)."
  :type rustc100-foreign-modp
  :body (make-rustc100-foreign-mod :extern-span (irr-rustc100-span)
                                   :safety (irr-rustc100-safety)
                                   :abi (rustc100-str-lit-option-none)
                                   :items nil))

(defirrelevant irr-rustc100-enum-def
  :short "A witness of @(tsee rustc100-enum-def)."
  :type rustc100-enum-defp
  :body (make-rustc100-enum-def :variants nil))

(defirrelevant irr-rustc100-variant-data
  :short "A witness of @(tsee rustc100-variant-data)."
  :type rustc100-variant-datap
  :body (make-rustc100-variant-data-unit))

(defirrelevant irr-rustc100-struct-rest
  :short "A witness of @(tsee rustc100-struct-rest)."
  :type rustc100-struct-restp
  :body (make-rustc100-struct-rest-rest :a0 (irr-rustc100-span)))

(defirrelevant irr-rustc100-assoc-item-constraint-kind
  :short "A witness of @(tsee rustc100-assoc-item-constraint-kind)."
  :type rustc100-assoc-item-constraint-kindp
  :body (make-rustc100-assoc-item-constraint-kind-bound :bounds nil))

(defirrelevant irr-rustc100-attr-args
  :short "A witness of @(tsee rustc100-attr-args)."
  :type rustc100-attr-argsp
  :body (make-rustc100-attr-args-empty))

(defirrelevant irr-rustc100-attribute
  :short "A witness of @(tsee rustc100-attribute)."
  :type rustc100-attributep
  :body (make-rustc100-attribute :kind (irr-rustc100-attr-kind)
                                 :id 0
                                 :style (irr-rustc100-attr-style)
                                 :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-attr-item
  :short "A witness of @(tsee rustc100-attr-item)."
  :type rustc100-attr-itemp
  :body (make-rustc100-attr-item :unsafety (irr-rustc100-safety)
                                 :path (irr-rustc100-path)
                                 :args (irr-rustc100-attr-args)
                                 :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-path-segment
  :short "A witness of @(tsee rustc100-path-segment)."
  :type rustc100-path-segmentp
  :body (make-rustc100-path-segment :ident (irr-rustc100-ident)
                                    :args (rustc100-generic-args-option-none)))

(defirrelevant irr-rustc100-generic-args
  :short "A witness of @(tsee rustc100-generic-args)."
  :type rustc100-generic-argsp
  :body (make-rustc100-generic-args-angle-bracketed
         :a0 (irr-rustc100-angle-bracketed-args)))

(defirrelevant irr-rustc100-angle-bracketed-arg
  :short "A witness of @(tsee rustc100-angle-bracketed-arg)."
  :type rustc100-angle-bracketed-argp
  :body (make-rustc100-angle-bracketed-arg-arg :a0 (irr-rustc100-generic-arg)))

(defirrelevant irr-rustc100-ty
  :short "A witness of @(tsee rustc100-ty)."
  :type rustc100-typ
  :body (make-rustc100-ty :kind (irr-rustc100-ty-kind)
                          :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-expr
  :short "A witness of @(tsee rustc100-expr)."
  :type rustc100-exprp
  :body (make-rustc100-expr
         :kind (irr-rustc100-expr-kind)
         :span (irr-rustc100-span)
         :attrs nil
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc100-pat
  :short "A witness of @(tsee rustc100-pat)."
  :type rustc100-patp
  :body (make-rustc100-pat :kind (irr-rustc100-pat-kind)
                           :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-mac-call
  :short "A witness of @(tsee rustc100-mac-call)."
  :type rustc100-mac-callp
  :body (make-rustc100-mac-call :path (irr-rustc100-path)
                                :args (irr-rustc100-delim-args)))

(defirrelevant irr-rustc100-stmt
  :short "A witness of @(tsee rustc100-stmt)."
  :type rustc100-stmtp
  :body (make-rustc100-stmt :kind (irr-rustc100-stmt-kind)
                            :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-lazy-attr-token-stream
  :short "A witness of @(tsee rustc100-lazy-attr-token-stream)."
  :type rustc100-lazy-attr-token-streamp
  :body (make-rustc100-lazy-attr-token-stream
         :a0 (irr-rustc100-attr-token-stream)))

(defirrelevant irr-rustc100-use-tree
  :short "A witness of @(tsee rustc100-use-tree)."
  :type rustc100-use-treep
  :body (make-rustc100-use-tree :prefix (irr-rustc100-path)
                                :kind (irr-rustc100-use-tree-kind)))

(defirrelevant irr-rustc100-generics
  :short "A witness of @(tsee rustc100-generics)."
  :type rustc100-genericsp
  :body (make-rustc100-generics :params nil
                                :where-clause (irr-rustc100-where-clause)
                                :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-generic-param
  :short "A witness of @(tsee rustc100-generic-param)."
  :type rustc100-generic-paramp
  :body (make-rustc100-generic-param :ident (irr-rustc100-ident)
                                     :attrs nil
                                     :bounds nil
                                     :kind (irr-rustc100-generic-param-kind)
                                     :colon-span (rustc100-span-option-none)))

(defirrelevant irr-rustc100-trait-ref
  :short "A witness of @(tsee rustc100-trait-ref)."
  :type rustc100-trait-refp
  :body (make-rustc100-trait-ref :path (irr-rustc100-path)))

(defirrelevant irr-rustc100-fn-decl
  :short "A witness of @(tsee rustc100-fn-decl)."
  :type rustc100-fn-declp
  :body (make-rustc100-fn-decl :inputs nil :output (irr-rustc100-fn-ret-ty)))

(defirrelevant irr-rustc100-visibility
  :short "A witness of @(tsee rustc100-visibility)."
  :type rustc100-visibilityp
  :body (make-rustc100-visibility :kind (irr-rustc100-visibility-kind)
                                  :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-struct-expr
  :short "A witness of @(tsee rustc100-struct-expr)."
  :type rustc100-struct-exprp
  :body (make-rustc100-struct-expr :qself (rustc100-q-self-option-none)
                                   :path (irr-rustc100-path)
                                   :fields nil
                                   :rest (irr-rustc100-struct-rest)))

(defirrelevant irr-rustc100-assoc-item-constraint
  :short "A witness of @(tsee rustc100-assoc-item-constraint)."
  :type rustc100-assoc-item-constraintp
  :body (make-rustc100-assoc-item-constraint
         :ident (irr-rustc100-ident)
         :gen-args (rustc100-generic-args-option-none)
         :kind (irr-rustc100-assoc-item-constraint-kind)
         :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-parenthesized-args
  :short "A witness of @(tsee rustc100-parenthesized-args)."
  :type rustc100-parenthesized-argsp
  :body (make-rustc100-parenthesized-args :span (irr-rustc100-span)
                                          :inputs nil
                                          :inputs-span (irr-rustc100-span)
                                          :output (irr-rustc100-fn-ret-ty)))

(defirrelevant irr-rustc100-normal-attr
  :short "A witness of @(tsee rustc100-normal-attr)."
  :type rustc100-normal-attrp
  :body (make-rustc100-normal-attr
         :item (irr-rustc100-attr-item)
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc100-anon-const
  :short "A witness of @(tsee rustc100-anon-const)."
  :type rustc100-anon-constp
  :body (make-rustc100-anon-const :value (irr-rustc100-expr)))

(defirrelevant irr-rustc100-method-call
  :short "A witness of @(tsee rustc100-method-call)."
  :type rustc100-method-callp
  :body (make-rustc100-method-call :seg (irr-rustc100-path-segment)
                                   :receiver (irr-rustc100-expr)
                                   :args nil
                                   :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-q-self
  :short "A witness of @(tsee rustc100-q-self)."
  :type rustc100-q-selfp
  :body (make-rustc100-q-self :ty (irr-rustc100-ty)
                              :path-span (irr-rustc100-span)
                              :position 0))

(defirrelevant irr-rustc100-pat-field
  :short "A witness of @(tsee rustc100-pat-field)."
  :type rustc100-pat-fieldp
  :body (make-rustc100-pat-field :ident (irr-rustc100-ident)
                                 :pat (irr-rustc100-pat)
                                 :is-shorthand nil
                                 :attrs nil
                                 :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-local
  :short "A witness of @(tsee rustc100-local)."
  :type rustc100-localp
  :body (make-rustc100-local
         :pat (irr-rustc100-pat)
         :ty (rustc100-ty-option-none)
         :kind (irr-rustc100-local-kind)
         :span (irr-rustc100-span)
         :colon-sp (rustc100-span-option-none)
         :attrs nil
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc100-attrs-target
  :short "A witness of @(tsee rustc100-attrs-target)."
  :type rustc100-attrs-targetp
  :body (make-rustc100-attrs-target
         :attrs nil
         :tokens (irr-rustc100-lazy-attr-token-stream)))

(defirrelevant irr-rustc100-use-tree-and-id
  :short "A witness of @(tsee rustc100-use-tree-and-id)."
  :type rustc100-use-tree-and-idp
  :body (make-rustc100-use-tree-and-id :inner (irr-rustc100-use-tree)))

(defirrelevant irr-rustc100-static-item
  :short "A witness of @(tsee rustc100-static-item)."
  :type rustc100-static-itemp
  :body (make-rustc100-static-item :ident (irr-rustc100-ident)
                                   :ty (irr-rustc100-ty)
                                   :safety (irr-rustc100-safety)
                                   :mutability (irr-rustc100-mutability)
                                   :expr (rustc100-expr-option-none)))

(defirrelevant irr-rustc100-const-item
  :short "A witness of @(tsee rustc100-const-item)."
  :type rustc100-const-itemp
  :body (make-rustc100-const-item :defaultness (irr-rustc100-defaultness)
                                  :ident (irr-rustc100-ident)
                                  :generics (irr-rustc100-generics)
                                  :ty (irr-rustc100-ty)
                                  :body (rustc100-expr-option-none)))

(defirrelevant irr-rustc100-poly-trait-ref
  :short "A witness of @(tsee rustc100-poly-trait-ref)."
  :type rustc100-poly-trait-refp
  :body (make-rustc100-poly-trait-ref
         :bound-generic-params nil
         :modifiers (irr-rustc100-trait-bound-modifiers)
         :trait-ref (irr-rustc100-trait-ref)
         :span (irr-rustc100-span)
         :parens (irr-rustc100-parens)))

(defirrelevant irr-rustc100-where-bound-predicate
  :short "A witness of @(tsee rustc100-where-bound-predicate)."
  :type rustc100-where-bound-predicatep
  :body (make-rustc100-where-bound-predicate :bound-generic-params nil
                                             :bounded-ty (irr-rustc100-ty)
                                             :bounds nil))

(defirrelevant irr-rustc100-fn-sig
  :short "A witness of @(tsee rustc100-fn-sig)."
  :type rustc100-fn-sigp
  :body (make-rustc100-fn-sig :header (irr-rustc100-fn-header)
                              :decl (irr-rustc100-fn-decl)
                              :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-param
  :short "A witness of @(tsee rustc100-param)."
  :type rustc100-paramp
  :body (make-rustc100-param :attrs nil
                             :ty (irr-rustc100-ty)
                             :pat (irr-rustc100-pat)
                             :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-item
  :short "A witness of @(tsee rustc100-item)."
  :type rustc100-itemp
  :body (make-rustc100-item
         :attrs nil
         :span (irr-rustc100-span)
         :vis (irr-rustc100-visibility)
         :kind (irr-rustc100-item-kind)
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc100-ty-alias
  :short "A witness of @(tsee rustc100-ty-alias)."
  :type rustc100-ty-aliasp
  :body (make-rustc100-ty-alias :defaultness (irr-rustc100-defaultness)
                                :ident (irr-rustc100-ident)
                                :generics (irr-rustc100-generics)
                                :after-where-clause (irr-rustc100-where-clause)
                                :bounds nil
                                :ty (rustc100-ty-option-none)))

(defirrelevant irr-rustc100-variant
  :short "A witness of @(tsee rustc100-variant)."
  :type rustc100-variantp
  :body (make-rustc100-variant :attrs nil
                               :span (irr-rustc100-span)
                               :vis (irr-rustc100-visibility)
                               :ident (irr-rustc100-ident)
                               :data (irr-rustc100-variant-data)
                               :disr-expr (rustc100-anon-const-option-none)))

(defirrelevant irr-rustc100-field-def
  :short "A witness of @(tsee rustc100-field-def)."
  :type rustc100-field-defp
  :body (make-rustc100-field-def :attrs nil
                                 :span (irr-rustc100-span)
                                 :vis (irr-rustc100-visibility)
                                 :ident (rustc100-ident-option-none)
                                 :ty (irr-rustc100-ty)))

(defirrelevant irr-rustc100-trait
  :short "A witness of @(tsee rustc100-trait)."
  :type rustc100-traitp
  :body (make-rustc100-trait :impl-restriction (irr-rustc100-impl-restriction)
                             :constness (irr-rustc100-const)
                             :safety (irr-rustc100-safety)
                             :is-auto (irr-rustc100-is-auto)
                             :ident (irr-rustc100-ident)
                             :generics (irr-rustc100-generics)
                             :bounds nil
                             :items nil))

(defirrelevant irr-rustc100-impl
  :short "A witness of @(tsee rustc100-impl)."
  :type rustc100-implp
  :body (make-rustc100-impl :generics (irr-rustc100-generics)
                            :constness (irr-rustc100-const)
                            :of-trait (rustc100-trait-impl-header-option-none)
                            :self-ty (irr-rustc100-ty)
                            :items nil))

(defirrelevant irr-rustc100-trait-impl-header
  :short "A witness of @(tsee rustc100-trait-impl-header)."
  :type rustc100-trait-impl-headerp
  :body (make-rustc100-trait-impl-header
         :defaultness (irr-rustc100-defaultness)
         :safety (irr-rustc100-safety)
         :polarity (irr-rustc100-impl-polarity)
         :trait-ref (irr-rustc100-trait-ref)))

(defirrelevant irr-rustc100-mac-call-stmt
  :short "A witness of @(tsee rustc100-mac-call-stmt)."
  :type rustc100-mac-call-stmtp
  :body (make-rustc100-mac-call-stmt
         :mac (irr-rustc100-mac-call)
         :style (irr-rustc100-mac-stmt-style)
         :attrs nil
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc100-for-loop
  :short "A witness of @(tsee rustc100-for-loop)."
  :type rustc100-for-loopp
  :body (make-rustc100-for-loop :pat (irr-rustc100-pat)
                                :iter (irr-rustc100-expr)
                                :body (irr-rustc100-block)
                                :label (rustc100-label-option-none)
                                :kind (irr-rustc100-for-loop-kind)))

(defirrelevant irr-rustc100-arm
  :short "A witness of @(tsee rustc100-arm)."
  :type rustc100-armp
  :body (make-rustc100-arm :attrs nil
                           :pat (irr-rustc100-pat)
                           :guard (rustc100-guard-option-none)
                           :body (rustc100-expr-option-none)
                           :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-guard
  :short "A witness of @(tsee rustc100-guard)."
  :type rustc100-guardp
  :body (make-rustc100-guard :cond (irr-rustc100-expr)
                             :span-with-leading-if (irr-rustc100-span)))

(defirrelevant irr-rustc100-closure
  :short "A witness of @(tsee rustc100-closure)."
  :type rustc100-closurep
  :body (make-rustc100-closure
         :binder (irr-rustc100-closure-binder)
         :capture-clause (irr-rustc100-capture-by)
         :constness (irr-rustc100-const)
         :coroutine-marker (rustc100-coroutine-marker-option-none)
         :movability (irr-rustc100-movability)
         :fn-decl (irr-rustc100-fn-decl)
         :body (irr-rustc100-expr)
         :fn-decl-span (irr-rustc100-span)
         :fn-arg-span (irr-rustc100-span)))

(defirrelevant irr-rustc100-expr-field
  :short "A witness of @(tsee rustc100-expr-field)."
  :type rustc100-expr-fieldp
  :body (make-rustc100-expr-field :attrs nil
                                  :span (irr-rustc100-span)
                                  :ident (irr-rustc100-ident)
                                  :expr (irr-rustc100-expr)
                                  :is-shorthand nil))

(defirrelevant irr-rustc100-mut-ty
  :short "A witness of @(tsee rustc100-mut-ty)."
  :type rustc100-mut-typ
  :body (make-rustc100-mut-ty :ty (irr-rustc100-ty)
                              :mutbl (irr-rustc100-mutability)))

(defirrelevant irr-rustc100-fn-ptr-ty
  :short "A witness of @(tsee rustc100-fn-ptr-ty)."
  :type rustc100-fn-ptr-typ
  :body (make-rustc100-fn-ptr-ty :safety (irr-rustc100-safety)
                                 :ext (irr-rustc100-extern)
                                 :generic-params nil
                                 :decl (irr-rustc100-fn-decl)
                                 :decl-span (irr-rustc100-span)))

(defirrelevant irr-rustc100-term
  :short "A witness of @(tsee rustc100-term)."
  :type rustc100-termp
  :body (make-rustc100-term-ty :a0 (irr-rustc100-ty)))

(defirrelevant irr-rustc100-where-predicate-kind
  :short "A witness of @(tsee rustc100-where-predicate-kind)."
  :type rustc100-where-predicate-kindp
  :body (make-rustc100-where-predicate-kind-bound-predicate
         :a0 (irr-rustc100-where-bound-predicate)))

(defirrelevant irr-rustc100-fn
  :short "A witness of @(tsee rustc100-fn)."
  :type rustc100-fnp
  :body (make-rustc100-fn :defaultness (irr-rustc100-defaultness)
                          :ident (irr-rustc100-ident)
                          :generics (irr-rustc100-generics)
                          :sig (irr-rustc100-fn-sig)
                          :body (rustc100-block-option-none)))

(defirrelevant irr-rustc100-foreign-item-kind
  :short "A witness of @(tsee rustc100-foreign-item-kind)."
  :type rustc100-foreign-item-kindp
  :body (make-rustc100-foreign-item-kind-static
         :a0 (irr-rustc100-static-item)))

(defirrelevant irr-rustc100-assoc-item-kind
  :short "A witness of @(tsee rustc100-assoc-item-kind)."
  :type rustc100-assoc-item-kindp
  :body (make-rustc100-assoc-item-kind-const :a0 (irr-rustc100-const-item)))

(defirrelevant irr-rustc100-where-predicate
  :short "A witness of @(tsee rustc100-where-predicate)."
  :type rustc100-where-predicatep
  :body (make-rustc100-where-predicate
         :attrs nil
         :kind (irr-rustc100-where-predicate-kind)
         :span (irr-rustc100-span)))

(defirrelevant irr-rustc100-foreign-item
  :short "A witness of @(tsee rustc100-foreign-item)."
  :type rustc100-foreign-itemp
  :body (make-rustc100-foreign-item
         :attrs nil
         :span (irr-rustc100-span)
         :vis (irr-rustc100-visibility)
         :kind (irr-rustc100-foreign-item-kind)
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

(defirrelevant irr-rustc100-assoc-item
  :short "A witness of @(tsee rustc100-assoc-item)."
  :type rustc100-assoc-itemp
  :body (make-rustc100-assoc-item
         :attrs nil
         :span (irr-rustc100-span)
         :vis (irr-rustc100-visibility)
         :kind (irr-rustc100-assoc-item-kind)
         :tokens (rustc100-lazy-attr-token-stream-option-none)))

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-rustc100-crate
  :short "A witness of @(tsee rustc100-crate)."
  :type rustc100-cratep
  :body (make-rustc100-crate :attrs nil
                             :items nil
                             :spans (irr-rustc100-mod-spans)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deffold-map erase-info
  :types (rustc100-span
          rustc100-ident
          rustc100-safety
          rustc100-lifetime
          rustc100-bin-op-kind
          rustc100-bin-op
          rustc100-un-op
          rustc100-lit-kind
          rustc100-symbol-option
          rustc100-lit
          rustc100-pinnedness
          rustc100-mutability
          rustc100-by-ref
          rustc100-binding-mode
          rustc100-pat-fields-rest
          rustc100-range-syntax
          rustc100-range-end
          rustc100-spanned-range-end
          rustc100-delim-span
          rustc100-delimiter
          rustc100-ident-kind
          rustc100-comment-kind
          rustc100-attr-style
          rustc100-token-kind
          rustc100-token
          rustc100-spacing
          rustc100-delim-spacing
          rustc100-token-trees
          rustc100-delim-args
          rustc100-span-option
          rustc100-ident-option
          rustc100-defaultness
          rustc100-bound-constness
          rustc100-bound-asyncness
          rustc100-bound-polarity
          rustc100-trait-bound-modifiers
          rustc100-parens
          rustc100-const
          rustc100-coroutine-kind
          rustc100-coroutine-marker
          rustc100-coroutine-marker-option
          rustc100-str-style
          rustc100-str-lit
          rustc100-extern
          rustc100-fn-header
          rustc100-inline
          rustc100-mod-spans
          rustc100-str-lit-option
          rustc100-restriction-kind
          rustc100-impl-restriction
          rustc100-is-auto
          rustc100-impl-polarity
          rustc100-macro-def
          rustc100-mac-stmt-style
          rustc100-unsafe-source
          rustc100-block-check-mode
          rustc100-label
          rustc100-label-option
          rustc100-for-loop-kind
          rustc100-match-kind
          rustc100-closure-binder
          rustc100-capture-by
          rustc100-movability
          rustc100-assign-op-kind
          rustc100-assign-op
          rustc100-range-limits
          rustc100-borrow-kind
          rustc100-lifetime-option
          rustc100-trait-object-syntax
          rustc100-syntax-trees
          rustc100-crate)
  :override ((rustc100-span (rustc100-span-none))
             (rustc100-lazy-attr-token-stream-option
              (rustc100-lazy-attr-token-stream-option-none))
             (rustc100-attribute
              (change-rustc100-attribute
               rustc100-attribute
               :kind (rustc100-attr-kind-erase-info
                      (rustc100-attribute->kind rustc100-attribute))
               :id 0
               :span (rustc100-span-none))))
  :name rustc100-abstract-syntax-erasure
  :parents (rustc100-abstract-syntax-operations)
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
     the function for @(tsee rustc100-span) returns @(':none'),
     and so does the function for
     @(tsee rustc100-lazy-attr-token-stream-option).")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes, and the cliques of fixtypes, that hold spans,
; in their fields or in their parts:
; the folds over the spans of a tree cover these.

(defconst *rustc100-abstract-syntax-span-types*
  '(rustc100-span
    rustc100-ident
    rustc100-safety
    rustc100-lifetime
    rustc100-bin-op
    rustc100-pat-fields-rest
    rustc100-spanned-range-end
    rustc100-delim-span
    rustc100-token
    rustc100-token-trees
    rustc100-delim-args
    rustc100-span-option
    rustc100-ident-option
    rustc100-bound-polarity
    rustc100-trait-bound-modifiers
    rustc100-const
    rustc100-coroutine-marker
    rustc100-coroutine-marker-option
    rustc100-str-lit
    rustc100-extern
    rustc100-fn-header
    rustc100-mod-spans
    rustc100-str-lit-option
    rustc100-impl-restriction
    rustc100-impl-polarity
    rustc100-macro-def
    rustc100-label
    rustc100-label-option
    rustc100-capture-by
    rustc100-assign-op
    rustc100-lifetime-option
    rustc100-syntax-trees
    rustc100-crate))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deflist rustc100-span-list
  :short "Fixtype of lists of spans of rustc's syntax tree."
  :elt-type rustc100-span
  :true-listp t
  :elementp-of-nil nil
  :pred rustc100-span-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce collect-spans
  :types (rustc100-span
          rustc100-ident
          rustc100-safety
          rustc100-lifetime
          rustc100-bin-op
          rustc100-pat-fields-rest
          rustc100-spanned-range-end
          rustc100-delim-span
          rustc100-token
          rustc100-token-trees
          rustc100-delim-args
          rustc100-span-option
          rustc100-ident-option
          rustc100-bound-polarity
          rustc100-trait-bound-modifiers
          rustc100-const
          rustc100-coroutine-marker
          rustc100-coroutine-marker-option
          rustc100-str-lit
          rustc100-extern
          rustc100-fn-header
          rustc100-mod-spans
          rustc100-str-lit-option
          rustc100-impl-restriction
          rustc100-impl-polarity
          rustc100-macro-def
          rustc100-label
          rustc100-label-option
          rustc100-capture-by
          rustc100-assign-op
          rustc100-lifetime-option
          rustc100-syntax-trees
          rustc100-crate)
  :result rustc100-span-listp
  :default nil
  :combine append
  :override ((rustc100-span (list (rustc100-span-fix rustc100-span)))
             (rustc100-lazy-attr-token-stream nil))
  :name rustc100-abstract-syntax-span-collection
  :parents (rustc100-abstract-syntax-operations)
  :short "The spans of a value, in order."
  :long
  (xdoc::topstring
   (xdoc::p
    "These functions list the spans of a value,
     in the order of its fields and of its lists,
     but for the spans in the tokens that a node keeps
     (its field @('tokens')), which are left out,
     as the erasure of node information erases them
     (see @(see rustc100-abstract-syntax-erasure)).
     Two values that are equal modulo node information
     have spans in the same places,
     so their lists of spans can be compared one by one.")))
