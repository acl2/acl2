; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc 1.100.0
; by the script gen_rustc_ast.py in this directory: it is not edited by hand.

(in-package "RUST$")

(include-book "rustc-tree")
(include-book "../../rustc100-abstract-syntax-operations")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

; The tree that rustc-ast-driver writes of a source file
; (rustc-export-tree, in rustc-tree.lisp), turned into a value
; of the fixtypes that mirror the syntax tree of the parser of rustc 1.100.0
; (rustc100-abstract-syntax-trees.lisp).
; For each fixtype there is a function from a tree to a value of it,
; such as rustc100-expr-from-export-tree for rustc100-expr.
; It returns nil and the value, or an error and an irrelevant value
; (a witness of rustc100-abstract-syntax-operations.lisp).
; An error is the places on the way to what is wrong, from the outside in
; (a field, as "Expr.kind", or a position in a list),
; then a keyword that says what is wrong:
; :not-a, with what the tree should be and what it is;
; :left-out-field-differs, for a field that the fixtypes leave out
; and that does not have the value that it always has
; (see *rustc100-dropped-fields*);
; or :left-out-variant, for a variant that the fixtypes leave out
; (see *rustc100-omitted-variants*).
; What does not depend on the version is in rustc-tree.lisp:
; the functions on the parts of a tree, and those of the leaves
; but for spans and identifiers, which are below.
;
; Want to have: a generator in kestrel/fty, the inverse of fty::defmake-self,
; that would define such functions from the fixtypes alone,
; for constructor forms such as (make-rustc100-expr :kind ... :span ...),
; with the theorem that fty::defmake-self inverts them
; (see the documentation of gen_rustc_ast.py).
;
; The functions are not in the manual (:parents nil):
; they are tools for testing, not part of the library.

(acl2::controlled-configuration :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The facts about the parts of a tree (see rustc-tree.lisp)
; on which the functions below rely:
; what a tree that has a shape is, and that a part of a tree is smaller.

(local
 (defthm rv-struct-shape-p-forward
   (implies (rv-struct-shape-p x name field-names)
            (equal (rustc-export-tree-kind x) :struct))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable rv-struct-shape-p)))))

(local
 (defthm rv-tuple-shape-p-forward
   (implies (rv-tuple-shape-p x name n)
            (equal (rustc-export-tree-kind x) :tuple))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable rv-tuple-shape-p)))))

(local
 (defthm rv-nth-field-value-count
   (<= (rustc-export-tree-count (rv-nth-field-value n fields))
       (rustc-export-field-list-count fields))
   :rule-classes :linear
   :hints (("Goal"
            :induct (rv-nth-field-value n fields)
            :in-theory (enable rv-nth-field-value)))))

(local
 (defthm rv-nth-tree-count
   (<= (rustc-export-tree-count (rv-nth-tree n trees))
       (rustc-export-tree-list-count trees))
   :rule-classes :linear
   :hints (("Goal"
            :induct (rv-nth-tree n trees)
            :in-theory (enable rv-nth-tree)))))

(local
 (defthm rv-field-count
   (implies (equal (rustc-export-tree-kind x) :struct)
            (< (rustc-export-tree-count (rv-field n x))
               (rustc-export-tree-count x)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable rv-field)))))

(local
 (defthm rv-arg-count
   (implies (equal (rustc-export-tree-kind x) :tuple)
            (< (rustc-export-tree-count (rv-arg n x))
               (rustc-export-tree-count x)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable rv-arg)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The leaves whose fixtypes are those of this version: spans and
; identifiers.  A span of the driver's tree is a value of rustc-span
; (see rustc-tree.lisp), which has the same form in every version.

(define rustc100-span-of-export-span ((span rustc-spanp))
  :returns (value rustc100-spanp)
  :parents nil
  (rustc-span-case span
    :none (rustc100-span-none)
    :offsets (make-rustc100-span-offsets :lo span.lo :hi span.hi)))

(define rustc100-span-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-spanp))
  :parents nil
  (if (rustc-export-tree-case x :span)
      (mv nil (rustc100-span-of-export-span (rustc-export-tree-span->span x)))
    (mv (list :not-a "Span" (rv-tree-summary x)) (rustc100-span-none))))

(define rustc100-ident-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-identp))
  :parents nil
  (if (rustc-export-tree-case x :ident)
      (mv nil (make-rustc100-ident
               :name (rustc-export-tree-ident->name x)
               :span (rustc100-span-of-export-span
                      (rustc-export-tree-ident->span x))))
    (mv (list :not-a "Ident" (rv-tree-summary x))
        (make-rustc100-ident :name nil :span (rustc100-span-none)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-safety-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-safetyp))
  :parents nil
  (b* ((irr (irr-rustc100-safety))
       (name (rv-tree-name x)))
    (cond ((equal name "Unsafe")
           (b* (((unless (rv-tuple-shape-p x "Unsafe" 1))
                 (mv (list :not-a "Safety::Unsafe" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Safety::Unsafe.a0" erp) irr)))
             (mv nil (make-rustc100-safety-unsafe :a0 a0))))
          ((equal name "Safe")
           (b* (((unless (rv-tuple-shape-p x "Safe" 1))
                 (mv (list :not-a "Safety::Safe" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Safety::Safe.a0" erp) irr)))
             (mv nil (make-rustc100-safety-safe :a0 a0))))
          ((equal name "Default")
           (if (rv-tuple-shape-p x "Default" 0)
               (mv nil (make-rustc100-safety-default))
             (mv (list :not-a "Safety::Default" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Safety" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-lifetime-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-lifetimep))
  :parents nil
  (b* ((irr (irr-rustc100-lifetime))
       ((unless (rv-struct-shape-p x "Lifetime" '("id" "ident")))
        (mv (list :not-a "Lifetime" (rv-tree-summary x)) irr))
       ((unless (rv-left-out-p (rv-field 0 x) :node-id))
        (mv (list "Lifetime.id"
                  :left-out-field-differs
                  :node-id
                  (rv-tree-summary (rv-field 0 x)))
            irr))
       ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Lifetime.ident" erp) irr)))
    (mv nil (make-rustc100-lifetime :ident ident))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-bin-op-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-bin-op-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-bin-op-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Add")
           (if (rv-tuple-shape-p x "Add" 0)
               (mv nil (make-rustc100-bin-op-kind-add))
             (mv (list :not-a "BinOpKind::Add" (rv-tree-summary x)) irr)))
          ((equal name "Sub")
           (if (rv-tuple-shape-p x "Sub" 0)
               (mv nil (make-rustc100-bin-op-kind-sub))
             (mv (list :not-a "BinOpKind::Sub" (rv-tree-summary x)) irr)))
          ((equal name "Mul")
           (if (rv-tuple-shape-p x "Mul" 0)
               (mv nil (make-rustc100-bin-op-kind-mul))
             (mv (list :not-a "BinOpKind::Mul" (rv-tree-summary x)) irr)))
          ((equal name "Div")
           (if (rv-tuple-shape-p x "Div" 0)
               (mv nil (make-rustc100-bin-op-kind-div))
             (mv (list :not-a "BinOpKind::Div" (rv-tree-summary x)) irr)))
          ((equal name "Rem")
           (if (rv-tuple-shape-p x "Rem" 0)
               (mv nil (make-rustc100-bin-op-kind-rem))
             (mv (list :not-a "BinOpKind::Rem" (rv-tree-summary x)) irr)))
          ((equal name "And")
           (if (rv-tuple-shape-p x "And" 0)
               (mv nil (make-rustc100-bin-op-kind-and))
             (mv (list :not-a "BinOpKind::And" (rv-tree-summary x)) irr)))
          ((equal name "Or")
           (if (rv-tuple-shape-p x "Or" 0)
               (mv nil (make-rustc100-bin-op-kind-or))
             (mv (list :not-a "BinOpKind::Or" (rv-tree-summary x)) irr)))
          ((equal name "BitXor")
           (if (rv-tuple-shape-p x "BitXor" 0)
               (mv nil (make-rustc100-bin-op-kind-bit-xor))
             (mv (list :not-a "BinOpKind::BitXor" (rv-tree-summary x)) irr)))
          ((equal name "BitAnd")
           (if (rv-tuple-shape-p x "BitAnd" 0)
               (mv nil (make-rustc100-bin-op-kind-bit-and))
             (mv (list :not-a "BinOpKind::BitAnd" (rv-tree-summary x)) irr)))
          ((equal name "BitOr")
           (if (rv-tuple-shape-p x "BitOr" 0)
               (mv nil (make-rustc100-bin-op-kind-bit-or))
             (mv (list :not-a "BinOpKind::BitOr" (rv-tree-summary x)) irr)))
          ((equal name "Shl")
           (if (rv-tuple-shape-p x "Shl" 0)
               (mv nil (make-rustc100-bin-op-kind-shl))
             (mv (list :not-a "BinOpKind::Shl" (rv-tree-summary x)) irr)))
          ((equal name "Shr")
           (if (rv-tuple-shape-p x "Shr" 0)
               (mv nil (make-rustc100-bin-op-kind-shr))
             (mv (list :not-a "BinOpKind::Shr" (rv-tree-summary x)) irr)))
          ((equal name "Eq")
           (if (rv-tuple-shape-p x "Eq" 0)
               (mv nil (make-rustc100-bin-op-kind-eq))
             (mv (list :not-a "BinOpKind::Eq" (rv-tree-summary x)) irr)))
          ((equal name "Lt")
           (if (rv-tuple-shape-p x "Lt" 0)
               (mv nil (make-rustc100-bin-op-kind-lt))
             (mv (list :not-a "BinOpKind::Lt" (rv-tree-summary x)) irr)))
          ((equal name "Le")
           (if (rv-tuple-shape-p x "Le" 0)
               (mv nil (make-rustc100-bin-op-kind-le))
             (mv (list :not-a "BinOpKind::Le" (rv-tree-summary x)) irr)))
          ((equal name "Ne")
           (if (rv-tuple-shape-p x "Ne" 0)
               (mv nil (make-rustc100-bin-op-kind-ne))
             (mv (list :not-a "BinOpKind::Ne" (rv-tree-summary x)) irr)))
          ((equal name "Ge")
           (if (rv-tuple-shape-p x "Ge" 0)
               (mv nil (make-rustc100-bin-op-kind-ge))
             (mv (list :not-a "BinOpKind::Ge" (rv-tree-summary x)) irr)))
          ((equal name "Gt")
           (if (rv-tuple-shape-p x "Gt" 0)
               (mv nil (make-rustc100-bin-op-kind-gt))
             (mv (list :not-a "BinOpKind::Gt" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "BinOpKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-bin-op-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-bin-opp))
  :parents nil
  (b* ((irr (irr-rustc100-bin-op))
       ((unless (rv-struct-shape-p x "Spanned" '("node" "span")))
        (mv (list :not-a "Spanned<BinOpKind>" (rv-tree-summary x)) irr))
       ((mv erp node) (rustc100-bin-op-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Spanned<BinOpKind>.node" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Spanned<BinOpKind>.span" erp) irr)))
    (mv nil (make-rustc100-bin-op :node node :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-un-op-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-un-opp))
  :parents nil
  (b* ((irr (irr-rustc100-un-op))
       (name (rv-tree-name x)))
    (cond ((equal name "Deref")
           (if (rv-tuple-shape-p x "Deref" 0)
               (mv nil (make-rustc100-un-op-deref))
             (mv (list :not-a "UnOp::Deref" (rv-tree-summary x)) irr)))
          ((equal name "Not")
           (if (rv-tuple-shape-p x "Not" 0)
               (mv nil (make-rustc100-un-op-not))
             (mv (list :not-a "UnOp::Not" (rv-tree-summary x)) irr)))
          ((equal name "Neg")
           (if (rv-tuple-shape-p x "Neg" 0)
               (mv nil (make-rustc100-un-op-neg))
             (mv (list :not-a "UnOp::Neg" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "UnOp" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-lit-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-lit-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-lit-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Bool")
           (if (rv-tuple-shape-p x "Bool" 0)
               (mv nil (make-rustc100-lit-kind-bool))
             (mv (list :not-a "LitKind::Bool" (rv-tree-summary x)) irr)))
          ((equal name "Byte")
           (if (rv-tuple-shape-p x "Byte" 0)
               (mv nil (make-rustc100-lit-kind-byte))
             (mv (list :not-a "LitKind::Byte" (rv-tree-summary x)) irr)))
          ((equal name "Char")
           (if (rv-tuple-shape-p x "Char" 0)
               (mv nil (make-rustc100-lit-kind-char))
             (mv (list :not-a "LitKind::Char" (rv-tree-summary x)) irr)))
          ((equal name "Integer")
           (if (rv-tuple-shape-p x "Integer" 0)
               (mv nil (make-rustc100-lit-kind-integer))
             (mv (list :not-a "LitKind::Integer" (rv-tree-summary x)) irr)))
          ((equal name "Float")
           (if (rv-tuple-shape-p x "Float" 0)
               (mv nil (make-rustc100-lit-kind-float))
             (mv (list :not-a "LitKind::Float" (rv-tree-summary x)) irr)))
          ((equal name "Str")
           (if (rv-tuple-shape-p x "Str" 0)
               (mv nil (make-rustc100-lit-kind-str))
             (mv (list :not-a "LitKind::Str" (rv-tree-summary x)) irr)))
          ((equal name "StrRaw")
           (b* (((unless (rv-tuple-shape-p x "StrRaw" 1))
                 (mv (list :not-a "LitKind::StrRaw" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "LitKind::StrRaw.a0" erp) irr)))
             (mv nil (make-rustc100-lit-kind-str-raw :a0 a0))))
          ((equal name "ByteStr")
           (if (rv-tuple-shape-p x "ByteStr" 0)
               (mv nil (make-rustc100-lit-kind-byte-str))
             (mv (list :not-a "LitKind::ByteStr" (rv-tree-summary x)) irr)))
          ((equal name "ByteStrRaw")
           (b* (((unless (rv-tuple-shape-p x "ByteStrRaw" 1))
                 (mv (list :not-a "LitKind::ByteStrRaw" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "LitKind::ByteStrRaw.a0" erp) irr)))
             (mv nil (make-rustc100-lit-kind-byte-str-raw :a0 a0))))
          ((equal name "CStr")
           (if (rv-tuple-shape-p x "CStr" 0)
               (mv nil (make-rustc100-lit-kind-c-str))
             (mv (list :not-a "LitKind::CStr" (rv-tree-summary x)) irr)))
          ((equal name "CStrRaw")
           (b* (((unless (rv-tuple-shape-p x "CStrRaw" 1))
                 (mv (list :not-a "LitKind::CStrRaw" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "LitKind::CStrRaw.a0" erp) irr)))
             (mv nil (make-rustc100-lit-kind-c-str-raw :a0 a0))))
          ((member-equal name '("Err"))
           (mv (list :left-out-variant "LitKind" name) irr))
          (t (mv (list :not-a "LitKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-symbol-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-symbol-optionp))
  :parents nil
  (b* ((irr (rustc100-symbol-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rv-symbol-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-symbol-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-lit-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-litp))
  :parents nil
  (b* ((irr (irr-rustc100-lit))
       ((unless (rv-struct-shape-p x "Lit" '("kind" "symbol" "suffix")))
        (mv (list :not-a "Lit" (rv-tree-summary x)) irr))
       ((mv erp kind) (rustc100-lit-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Lit.kind" erp) irr))
       ((mv erp symbol) (rv-symbol-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Lit.symbol" erp) irr))
       ((mv erp suffix)
        (rustc100-symbol-option-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "Lit.suffix" erp) irr)))
    (mv nil (make-rustc100-lit :kind kind :symbol symbol :suffix suffix))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-pinnedness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-pinnednessp))
  :parents nil
  (b* ((irr (irr-rustc100-pinnedness))
       (name (rv-tree-name x)))
    (cond ((equal name "Not")
           (if (rv-tuple-shape-p x "Not" 0)
               (mv nil (make-rustc100-pinnedness-not))
             (mv (list :not-a "Pinnedness::Not" (rv-tree-summary x)) irr)))
          ((equal name "Pinned")
           (if (rv-tuple-shape-p x "Pinned" 0)
               (mv nil (make-rustc100-pinnedness-pinned))
             (mv (list :not-a "Pinnedness::Pinned" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Pinnedness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-mutability-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-mutabilityp))
  :parents nil
  (b* ((irr (irr-rustc100-mutability))
       (name (rv-tree-name x)))
    (cond ((equal name "Not")
           (if (rv-tuple-shape-p x "Not" 0)
               (mv nil (make-rustc100-mutability-not))
             (mv (list :not-a "Mutability::Not" (rv-tree-summary x)) irr)))
          ((equal name "Mut")
           (if (rv-tuple-shape-p x "Mut" 0)
               (mv nil (make-rustc100-mutability-mut))
             (mv (list :not-a "Mutability::Mut" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Mutability" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-by-ref-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-by-refp))
  :parents nil
  (b* ((irr (irr-rustc100-by-ref))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (b* (((unless (rv-tuple-shape-p x "Yes" 2))
                 (mv (list :not-a "ByRef::Yes" (rv-tree-summary x)) irr))
                ((mv erp a0)
                 (rustc100-pinnedness-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "ByRef::Yes.a0" erp) irr))
                ((mv erp a1)
                 (rustc100-mutability-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "ByRef::Yes.a1" erp) irr)))
             (mv nil (make-rustc100-by-ref-yes :a0 a0 :a1 a1))))
          ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc100-by-ref-no))
             (mv (list :not-a "ByRef::No" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "ByRef" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-binding-mode-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-binding-modep))
  :parents nil
  (b* ((irr (irr-rustc100-binding-mode))
       ((unless (rv-tuple-shape-p x "BindingMode" 2))
        (mv (list :not-a "BindingMode" (rv-tree-summary x)) irr))
       ((mv erp a0) (rustc100-by-ref-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "BindingMode.a0" erp) irr))
       ((mv erp a1) (rustc100-mutability-from-export-tree (rv-arg 1 x)))
       ((when erp) (mv (cons "BindingMode.a1" erp) irr)))
    (mv nil (make-rustc100-binding-mode :a0 a0 :a1 a1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-pat-fields-rest-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-pat-fields-restp))
  :parents nil
  (b* ((irr (irr-rustc100-pat-fields-rest))
       (name (rv-tree-name x)))
    (cond ((equal name "Rest")
           (b* (((unless (rv-tuple-shape-p x "Rest" 1))
                 (mv (list :not-a "PatFieldsRest::Rest" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "PatFieldsRest::Rest.a0" erp) irr)))
             (mv nil (make-rustc100-pat-fields-rest-rest :a0 a0))))
          ((equal name "None")
           (if (rv-tuple-shape-p x "None" 0)
               (mv nil (make-rustc100-pat-fields-rest-none))
             (mv (list :not-a "PatFieldsRest::None" (rv-tree-summary x)) irr)))
          ((member-equal name '("Recovered"))
           (mv (list :left-out-variant "PatFieldsRest" name) irr))
          (t (mv (list :not-a "PatFieldsRest" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-range-syntax-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-range-syntaxp))
  :parents nil
  (b* ((irr (irr-rustc100-range-syntax))
       (name (rv-tree-name x)))
    (cond ((equal name "DotDotDot")
           (if (rv-tuple-shape-p x "DotDotDot" 0)
               (mv nil (make-rustc100-range-syntax-dot-dot-dot))
             (mv (list :not-a "RangeSyntax::DotDotDot" (rv-tree-summary x))
                 irr)))
          ((equal name "DotDotEq")
           (if (rv-tuple-shape-p x "DotDotEq" 0)
               (mv nil (make-rustc100-range-syntax-dot-dot-eq))
             (mv (list :not-a "RangeSyntax::DotDotEq" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "RangeSyntax" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-range-end-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-range-endp))
  :parents nil
  (b* ((irr (irr-rustc100-range-end))
       (name (rv-tree-name x)))
    (cond ((equal name "Included")
           (b* (((unless (rv-tuple-shape-p x "Included" 1))
                 (mv (list :not-a "RangeEnd::Included" (rv-tree-summary x))
                     irr))
                ((mv erp a0)
                 (rustc100-range-syntax-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "RangeEnd::Included.a0" erp) irr)))
             (mv nil (make-rustc100-range-end-included :a0 a0))))
          ((equal name "Excluded")
           (if (rv-tuple-shape-p x "Excluded" 0)
               (mv nil (make-rustc100-range-end-excluded))
             (mv (list :not-a "RangeEnd::Excluded" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "RangeEnd" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-spanned-range-end-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-spanned-range-endp))
  :parents nil
  (b* ((irr (irr-rustc100-spanned-range-end))
       ((unless (rv-struct-shape-p x "Spanned" '("node" "span")))
        (mv (list :not-a "Spanned<RangeEnd>" (rv-tree-summary x)) irr))
       ((mv erp node) (rustc100-range-end-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Spanned<RangeEnd>.node" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Spanned<RangeEnd>.span" erp) irr)))
    (mv nil (make-rustc100-spanned-range-end :node node :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-delim-span-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-delim-spanp))
  :parents nil
  (b* ((irr (irr-rustc100-delim-span))
       ((unless (rv-struct-shape-p x "DelimSpan" '("open" "close")))
        (mv (list :not-a "DelimSpan" (rv-tree-summary x)) irr))
       ((mv erp open) (rustc100-span-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "DelimSpan.open" erp) irr))
       ((mv erp close) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "DelimSpan.close" erp) irr)))
    (mv nil (make-rustc100-delim-span :open open :close close))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-delimiter-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-delimiterp))
  :parents nil
  (b* ((irr (irr-rustc100-delimiter))
       (name (rv-tree-name x)))
    (cond ((equal name "Parenthesis")
           (if (rv-tuple-shape-p x "Parenthesis" 0)
               (mv nil (make-rustc100-delimiter-parenthesis))
             (mv (list :not-a "Delimiter::Parenthesis" (rv-tree-summary x))
                 irr)))
          ((equal name "Brace")
           (if (rv-tuple-shape-p x "Brace" 0)
               (mv nil (make-rustc100-delimiter-brace))
             (mv (list :not-a "Delimiter::Brace" (rv-tree-summary x)) irr)))
          ((equal name "Bracket")
           (if (rv-tuple-shape-p x "Bracket" 0)
               (mv nil (make-rustc100-delimiter-bracket))
             (mv (list :not-a "Delimiter::Bracket" (rv-tree-summary x)) irr)))
          ((member-equal name '("Invisible"))
           (mv (list :left-out-variant "Delimiter" name) irr))
          (t (mv (list :not-a "Delimiter" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-ident-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-ident-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-ident-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Normal")
           (if (rv-tuple-shape-p x "Normal" 0)
               (mv nil (make-rustc100-ident-kind-normal))
             (mv (list :not-a "IdentKind::Normal" (rv-tree-summary x)) irr)))
          ((equal name "Raw")
           (if (rv-tuple-shape-p x "Raw" 0)
               (mv nil (make-rustc100-ident-kind-raw))
             (mv (list :not-a "IdentKind::Raw" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "IdentKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-comment-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-comment-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-comment-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Line")
           (if (rv-tuple-shape-p x "Line" 0)
               (mv nil (make-rustc100-comment-kind-line))
             (mv (list :not-a "CommentKind::Line" (rv-tree-summary x)) irr)))
          ((equal name "Block")
           (if (rv-tuple-shape-p x "Block" 0)
               (mv nil (make-rustc100-comment-kind-block))
             (mv (list :not-a "CommentKind::Block" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "CommentKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-attr-style-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-attr-stylep))
  :parents nil
  (b* ((irr (irr-rustc100-attr-style))
       (name (rv-tree-name x)))
    (cond ((equal name "Outer")
           (if (rv-tuple-shape-p x "Outer" 0)
               (mv nil (make-rustc100-attr-style-outer))
             (mv (list :not-a "AttrStyle::Outer" (rv-tree-summary x)) irr)))
          ((equal name "Inner")
           (if (rv-tuple-shape-p x "Inner" 0)
               (mv nil (make-rustc100-attr-style-inner))
             (mv (list :not-a "AttrStyle::Inner" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "AttrStyle" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-token-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-token-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-token-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Eq")
           (if (rv-tuple-shape-p x "Eq" 0)
               (mv nil (make-rustc100-token-kind-eq))
             (mv (list :not-a "TokenKind::Eq" (rv-tree-summary x)) irr)))
          ((equal name "Lt")
           (if (rv-tuple-shape-p x "Lt" 0)
               (mv nil (make-rustc100-token-kind-lt))
             (mv (list :not-a "TokenKind::Lt" (rv-tree-summary x)) irr)))
          ((equal name "Le")
           (if (rv-tuple-shape-p x "Le" 0)
               (mv nil (make-rustc100-token-kind-le))
             (mv (list :not-a "TokenKind::Le" (rv-tree-summary x)) irr)))
          ((equal name "EqEq")
           (if (rv-tuple-shape-p x "EqEq" 0)
               (mv nil (make-rustc100-token-kind-eq-eq))
             (mv (list :not-a "TokenKind::EqEq" (rv-tree-summary x)) irr)))
          ((equal name "Ne")
           (if (rv-tuple-shape-p x "Ne" 0)
               (mv nil (make-rustc100-token-kind-ne))
             (mv (list :not-a "TokenKind::Ne" (rv-tree-summary x)) irr)))
          ((equal name "Ge")
           (if (rv-tuple-shape-p x "Ge" 0)
               (mv nil (make-rustc100-token-kind-ge))
             (mv (list :not-a "TokenKind::Ge" (rv-tree-summary x)) irr)))
          ((equal name "Gt")
           (if (rv-tuple-shape-p x "Gt" 0)
               (mv nil (make-rustc100-token-kind-gt))
             (mv (list :not-a "TokenKind::Gt" (rv-tree-summary x)) irr)))
          ((equal name "AndAnd")
           (if (rv-tuple-shape-p x "AndAnd" 0)
               (mv nil (make-rustc100-token-kind-and-and))
             (mv (list :not-a "TokenKind::AndAnd" (rv-tree-summary x)) irr)))
          ((equal name "OrOr")
           (if (rv-tuple-shape-p x "OrOr" 0)
               (mv nil (make-rustc100-token-kind-or-or))
             (mv (list :not-a "TokenKind::OrOr" (rv-tree-summary x)) irr)))
          ((equal name "Bang")
           (if (rv-tuple-shape-p x "Bang" 0)
               (mv nil (make-rustc100-token-kind-bang))
             (mv (list :not-a "TokenKind::Bang" (rv-tree-summary x)) irr)))
          ((equal name "Tilde")
           (if (rv-tuple-shape-p x "Tilde" 0)
               (mv nil (make-rustc100-token-kind-tilde))
             (mv (list :not-a "TokenKind::Tilde" (rv-tree-summary x)) irr)))
          ((equal name "Plus")
           (if (rv-tuple-shape-p x "Plus" 0)
               (mv nil (make-rustc100-token-kind-plus))
             (mv (list :not-a "TokenKind::Plus" (rv-tree-summary x)) irr)))
          ((equal name "Minus")
           (if (rv-tuple-shape-p x "Minus" 0)
               (mv nil (make-rustc100-token-kind-minus))
             (mv (list :not-a "TokenKind::Minus" (rv-tree-summary x)) irr)))
          ((equal name "Star")
           (if (rv-tuple-shape-p x "Star" 0)
               (mv nil (make-rustc100-token-kind-star))
             (mv (list :not-a "TokenKind::Star" (rv-tree-summary x)) irr)))
          ((equal name "Slash")
           (if (rv-tuple-shape-p x "Slash" 0)
               (mv nil (make-rustc100-token-kind-slash))
             (mv (list :not-a "TokenKind::Slash" (rv-tree-summary x)) irr)))
          ((equal name "Percent")
           (if (rv-tuple-shape-p x "Percent" 0)
               (mv nil (make-rustc100-token-kind-percent))
             (mv (list :not-a "TokenKind::Percent" (rv-tree-summary x)) irr)))
          ((equal name "Caret")
           (if (rv-tuple-shape-p x "Caret" 0)
               (mv nil (make-rustc100-token-kind-caret))
             (mv (list :not-a "TokenKind::Caret" (rv-tree-summary x)) irr)))
          ((equal name "And")
           (if (rv-tuple-shape-p x "And" 0)
               (mv nil (make-rustc100-token-kind-and))
             (mv (list :not-a "TokenKind::And" (rv-tree-summary x)) irr)))
          ((equal name "Or")
           (if (rv-tuple-shape-p x "Or" 0)
               (mv nil (make-rustc100-token-kind-or))
             (mv (list :not-a "TokenKind::Or" (rv-tree-summary x)) irr)))
          ((equal name "Shl")
           (if (rv-tuple-shape-p x "Shl" 0)
               (mv nil (make-rustc100-token-kind-shl))
             (mv (list :not-a "TokenKind::Shl" (rv-tree-summary x)) irr)))
          ((equal name "Shr")
           (if (rv-tuple-shape-p x "Shr" 0)
               (mv nil (make-rustc100-token-kind-shr))
             (mv (list :not-a "TokenKind::Shr" (rv-tree-summary x)) irr)))
          ((equal name "PlusEq")
           (if (rv-tuple-shape-p x "PlusEq" 0)
               (mv nil (make-rustc100-token-kind-plus-eq))
             (mv (list :not-a "TokenKind::PlusEq" (rv-tree-summary x)) irr)))
          ((equal name "MinusEq")
           (if (rv-tuple-shape-p x "MinusEq" 0)
               (mv nil (make-rustc100-token-kind-minus-eq))
             (mv (list :not-a "TokenKind::MinusEq" (rv-tree-summary x)) irr)))
          ((equal name "StarEq")
           (if (rv-tuple-shape-p x "StarEq" 0)
               (mv nil (make-rustc100-token-kind-star-eq))
             (mv (list :not-a "TokenKind::StarEq" (rv-tree-summary x)) irr)))
          ((equal name "SlashEq")
           (if (rv-tuple-shape-p x "SlashEq" 0)
               (mv nil (make-rustc100-token-kind-slash-eq))
             (mv (list :not-a "TokenKind::SlashEq" (rv-tree-summary x)) irr)))
          ((equal name "PercentEq")
           (if (rv-tuple-shape-p x "PercentEq" 0)
               (mv nil (make-rustc100-token-kind-percent-eq))
             (mv (list :not-a "TokenKind::PercentEq" (rv-tree-summary x))
                 irr)))
          ((equal name "CaretEq")
           (if (rv-tuple-shape-p x "CaretEq" 0)
               (mv nil (make-rustc100-token-kind-caret-eq))
             (mv (list :not-a "TokenKind::CaretEq" (rv-tree-summary x)) irr)))
          ((equal name "AndEq")
           (if (rv-tuple-shape-p x "AndEq" 0)
               (mv nil (make-rustc100-token-kind-and-eq))
             (mv (list :not-a "TokenKind::AndEq" (rv-tree-summary x)) irr)))
          ((equal name "OrEq")
           (if (rv-tuple-shape-p x "OrEq" 0)
               (mv nil (make-rustc100-token-kind-or-eq))
             (mv (list :not-a "TokenKind::OrEq" (rv-tree-summary x)) irr)))
          ((equal name "ShlEq")
           (if (rv-tuple-shape-p x "ShlEq" 0)
               (mv nil (make-rustc100-token-kind-shl-eq))
             (mv (list :not-a "TokenKind::ShlEq" (rv-tree-summary x)) irr)))
          ((equal name "ShrEq")
           (if (rv-tuple-shape-p x "ShrEq" 0)
               (mv nil (make-rustc100-token-kind-shr-eq))
             (mv (list :not-a "TokenKind::ShrEq" (rv-tree-summary x)) irr)))
          ((equal name "At")
           (if (rv-tuple-shape-p x "At" 0)
               (mv nil (make-rustc100-token-kind-at))
             (mv (list :not-a "TokenKind::At" (rv-tree-summary x)) irr)))
          ((equal name "Dot")
           (if (rv-tuple-shape-p x "Dot" 0)
               (mv nil (make-rustc100-token-kind-dot))
             (mv (list :not-a "TokenKind::Dot" (rv-tree-summary x)) irr)))
          ((equal name "DotDot")
           (if (rv-tuple-shape-p x "DotDot" 0)
               (mv nil (make-rustc100-token-kind-dot-dot))
             (mv (list :not-a "TokenKind::DotDot" (rv-tree-summary x)) irr)))
          ((equal name "DotDotDot")
           (if (rv-tuple-shape-p x "DotDotDot" 0)
               (mv nil (make-rustc100-token-kind-dot-dot-dot))
             (mv (list :not-a "TokenKind::DotDotDot" (rv-tree-summary x))
                 irr)))
          ((equal name "DotDotEq")
           (if (rv-tuple-shape-p x "DotDotEq" 0)
               (mv nil (make-rustc100-token-kind-dot-dot-eq))
             (mv (list :not-a "TokenKind::DotDotEq" (rv-tree-summary x)) irr)))
          ((equal name "Comma")
           (if (rv-tuple-shape-p x "Comma" 0)
               (mv nil (make-rustc100-token-kind-comma))
             (mv (list :not-a "TokenKind::Comma" (rv-tree-summary x)) irr)))
          ((equal name "Semi")
           (if (rv-tuple-shape-p x "Semi" 0)
               (mv nil (make-rustc100-token-kind-semi))
             (mv (list :not-a "TokenKind::Semi" (rv-tree-summary x)) irr)))
          ((equal name "Colon")
           (if (rv-tuple-shape-p x "Colon" 0)
               (mv nil (make-rustc100-token-kind-colon))
             (mv (list :not-a "TokenKind::Colon" (rv-tree-summary x)) irr)))
          ((equal name "PathSep")
           (if (rv-tuple-shape-p x "PathSep" 0)
               (mv nil (make-rustc100-token-kind-path-sep))
             (mv (list :not-a "TokenKind::PathSep" (rv-tree-summary x)) irr)))
          ((equal name "RArrow")
           (if (rv-tuple-shape-p x "RArrow" 0)
               (mv nil (make-rustc100-token-kind-r-arrow))
             (mv (list :not-a "TokenKind::RArrow" (rv-tree-summary x)) irr)))
          ((equal name "LArrow")
           (if (rv-tuple-shape-p x "LArrow" 0)
               (mv nil (make-rustc100-token-kind-l-arrow))
             (mv (list :not-a "TokenKind::LArrow" (rv-tree-summary x)) irr)))
          ((equal name "FatArrow")
           (if (rv-tuple-shape-p x "FatArrow" 0)
               (mv nil (make-rustc100-token-kind-fat-arrow))
             (mv (list :not-a "TokenKind::FatArrow" (rv-tree-summary x)) irr)))
          ((equal name "Pound")
           (if (rv-tuple-shape-p x "Pound" 0)
               (mv nil (make-rustc100-token-kind-pound))
             (mv (list :not-a "TokenKind::Pound" (rv-tree-summary x)) irr)))
          ((equal name "Dollar")
           (if (rv-tuple-shape-p x "Dollar" 0)
               (mv nil (make-rustc100-token-kind-dollar))
             (mv (list :not-a "TokenKind::Dollar" (rv-tree-summary x)) irr)))
          ((equal name "Question")
           (if (rv-tuple-shape-p x "Question" 0)
               (mv nil (make-rustc100-token-kind-question))
             (mv (list :not-a "TokenKind::Question" (rv-tree-summary x)) irr)))
          ((equal name "SingleQuote")
           (if (rv-tuple-shape-p x "SingleQuote" 0)
               (mv nil (make-rustc100-token-kind-single-quote))
             (mv (list :not-a "TokenKind::SingleQuote" (rv-tree-summary x))
                 irr)))
          ((equal name "Literal")
           (b* (((unless (rv-tuple-shape-p x "Literal" 1))
                 (mv (list :not-a "TokenKind::Literal" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rustc100-lit-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::Literal.a0" erp) irr)))
             (mv nil (make-rustc100-token-kind-literal :a0 a0))))
          ((equal name "Ident")
           (b* (((unless (rv-tuple-shape-p x "Ident" 2))
                 (mv (list :not-a "TokenKind::Ident" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-symbol-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::Ident.a0" erp) irr))
                ((mv erp a1)
                 (rustc100-ident-kind-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "TokenKind::Ident.a1" erp) irr)))
             (mv nil (make-rustc100-token-kind-ident :a0 a0 :a1 a1))))
          ((equal name "Lifetime")
           (b* (((unless (rv-tuple-shape-p x "Lifetime" 2))
                 (mv (list :not-a "TokenKind::Lifetime" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rv-symbol-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::Lifetime.a0" erp) irr))
                ((mv erp a1)
                 (rustc100-ident-kind-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "TokenKind::Lifetime.a1" erp) irr)))
             (mv nil (make-rustc100-token-kind-lifetime :a0 a0 :a1 a1))))
          ((equal name "DocComment")
           (b* (((unless (rv-tuple-shape-p x "DocComment" 3))
                 (mv (list :not-a "TokenKind::DocComment" (rv-tree-summary x))
                     irr))
                ((mv erp a0)
                 (rustc100-comment-kind-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::DocComment.a0" erp) irr))
                ((mv erp a1)
                 (rustc100-attr-style-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "TokenKind::DocComment.a1" erp) irr))
                ((mv erp a2) (rv-symbol-from-export-tree (rv-arg 2 x)))
                ((when erp) (mv (cons "TokenKind::DocComment.a2" erp) irr)))
             (mv nil
                 (make-rustc100-token-kind-doc-comment :a0 a0 :a1 a1 :a2 a2))))
          ((member-equal name
                         '("OpenParen" "CloseParen" "OpenBrace" "CloseBrace"
                           "OpenBracket" "CloseBracket" "OpenInvisible"
                           "CloseInvisible" "NtIdent" "NtLifetime" "Eof"))
           (mv (list :left-out-variant "TokenKind" name) irr))
          (t (mv (list :not-a "TokenKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-token-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-tokenp))
  :parents nil
  (b* ((irr (irr-rustc100-token))
       ((unless (rv-struct-shape-p x "Token" '("kind" "span")))
        (mv (list :not-a "Token" (rv-tree-summary x)) irr))
       ((mv erp kind) (rustc100-token-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Token.kind" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Token.span" erp) irr)))
    (mv nil (make-rustc100-token :kind kind :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-spacing-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-spacingp))
  :parents nil
  (b* ((irr (irr-rustc100-spacing))
       (name (rv-tree-name x)))
    (cond ((equal name "Alone")
           (if (rv-tuple-shape-p x "Alone" 0)
               (mv nil (make-rustc100-spacing-alone))
             (mv (list :not-a "Spacing::Alone" (rv-tree-summary x)) irr)))
          ((equal name "Joint")
           (if (rv-tuple-shape-p x "Joint" 0)
               (mv nil (make-rustc100-spacing-joint))
             (mv (list :not-a "Spacing::Joint" (rv-tree-summary x)) irr)))
          ((equal name "JointHidden")
           (if (rv-tuple-shape-p x "JointHidden" 0)
               (mv nil (make-rustc100-spacing-joint-hidden))
             (mv (list :not-a "Spacing::JointHidden" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "Spacing" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-delim-spacing-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-delim-spacingp))
  :parents nil
  (b* ((irr (irr-rustc100-delim-spacing))
       ((unless (rv-struct-shape-p x "DelimSpacing" '("open" "close")))
        (mv (list :not-a "DelimSpacing" (rv-tree-summary x)) irr))
       ((mv erp open) (rustc100-spacing-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "DelimSpacing.open" erp) irr))
       ((mv erp close) (rustc100-spacing-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "DelimSpacing.close" erp) irr)))
    (mv nil (make-rustc100-delim-spacing :open open :close close))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines rustc100-token-trees-from-export-trees

  (define rustc100-token-stream-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-token-streamp))
    :parents nil
    (b* ((irr (irr-rustc100-token-stream))
         ((unless (rv-tuple-shape-p x "TokenStream" 1))
          (mv (list :not-a "TokenStream" (rv-tree-summary x)) irr))
         ((mv erp a0) (rustc100-token-tree-list-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "TokenStream.a0" erp) irr)))
      (mv nil (make-rustc100-token-stream :a0 a0)))
    :measure (rustc-export-tree-count x))

  (define rustc100-token-tree-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-token-treep))
    :parents nil
    (b* ((irr (irr-rustc100-token-tree))
         (name (rv-tree-name x)))
      (cond ((equal name "Token")
             (b* (((unless (rv-tuple-shape-p x "Token" 2))
                   (mv (list :not-a "TokenTree::Token" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-token-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TokenTree::Token.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TokenTree::Token.a1" erp) irr)))
               (mv nil (make-rustc100-token-tree-token :a0 a0 :a1 a1))))
            ((equal name "Delimited")
             (b* (((unless (rv-tuple-shape-p x "Delimited" 4))
                   (mv (list :not-a "TokenTree::Delimited" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-delim-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-delim-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-delimiter-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a2" erp) irr))
                  ((mv erp a3)
                   (rustc100-token-stream-from-export-tree (rv-arg 3 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a3" erp) irr)))
               (mv nil
                   (make-rustc100-token-tree-delimited :a0 a0
                                                       :a1 a1
                                                       :a2 a2
                                                       :a3 a3))))
            (t (mv (list :not-a "TokenTree" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-token-tree-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-token-tree-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-token-tree-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-token-tree-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-token-tree-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-token-tree-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-token-tree-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-delim-args-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-delim-argsp))
  :parents nil
  (b* ((irr (irr-rustc100-delim-args))
       ((unless (rv-struct-shape-p x "DelimArgs" '("dspan" "delim" "tokens")))
        (mv (list :not-a "DelimArgs" (rv-tree-summary x)) irr))
       ((mv erp dspan) (rustc100-delim-span-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "DelimArgs.dspan" erp) irr))
       ((mv erp delim) (rustc100-delimiter-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "DelimArgs.delim" erp) irr))
       ((mv erp tokens)
        (rustc100-token-stream-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "DelimArgs.tokens" erp) irr)))
    (mv nil
        (make-rustc100-delim-args :dspan dspan :delim delim :tokens tokens))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-span-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-span-optionp))
  :parents nil
  (b* ((irr (rustc100-span-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc100-span-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-span-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-ident-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-ident-optionp))
  :parents nil
  (b* ((irr (rustc100-ident-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc100-ident-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-ident-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-defaultness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-defaultnessp))
  :parents nil
  (b* ((irr (irr-rustc100-defaultness))
       (name (rv-tree-name x)))
    (cond ((equal name "Implicit")
           (if (rv-tuple-shape-p x "Implicit" 0)
               (mv nil (make-rustc100-defaultness-implicit))
             (mv (list :not-a "Defaultness::Implicit" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Default" "Final"))
           (mv (list :left-out-variant "Defaultness" name) irr))
          (t (mv (list :not-a "Defaultness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-bound-constness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-bound-constnessp))
  :parents nil
  (b* ((irr (irr-rustc100-bound-constness))
       (name (rv-tree-name x)))
    (cond ((equal name "Never")
           (if (rv-tuple-shape-p x "Never" 0)
               (mv nil (make-rustc100-bound-constness-never))
             (mv (list :not-a "BoundConstness::Never" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Always" "Maybe"))
           (mv (list :left-out-variant "BoundConstness" name) irr))
          (t (mv (list :not-a "BoundConstness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-bound-asyncness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-bound-asyncnessp))
  :parents nil
  (b* ((irr (irr-rustc100-bound-asyncness))
       (name (rv-tree-name x)))
    (cond ((equal name "Normal")
           (if (rv-tuple-shape-p x "Normal" 0)
               (mv nil (make-rustc100-bound-asyncness-normal))
             (mv (list :not-a "BoundAsyncness::Normal" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Async"))
           (mv (list :left-out-variant "BoundAsyncness" name) irr))
          (t (mv (list :not-a "BoundAsyncness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-bound-polarity-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-bound-polarityp))
  :parents nil
  (b* ((irr (irr-rustc100-bound-polarity))
       (name (rv-tree-name x)))
    (cond ((equal name "Positive")
           (if (rv-tuple-shape-p x "Positive" 0)
               (mv nil (make-rustc100-bound-polarity-positive))
             (mv (list :not-a "BoundPolarity::Positive" (rv-tree-summary x))
                 irr)))
          ((equal name "Maybe")
           (b* (((unless (rv-tuple-shape-p x "Maybe" 1))
                 (mv (list :not-a "BoundPolarity::Maybe" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "BoundPolarity::Maybe.a0" erp) irr)))
             (mv nil (make-rustc100-bound-polarity-maybe :a0 a0))))
          ((member-equal name '("Negative"))
           (mv (list :left-out-variant "BoundPolarity" name) irr))
          (t (mv (list :not-a "BoundPolarity" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-trait-bound-modifiers-from-export-tree
  ((x rustc-export-treep))
  :returns (mv erp (value rustc100-trait-bound-modifiersp))
  :parents nil
  (b* ((irr (irr-rustc100-trait-bound-modifiers))
       ((unless (rv-struct-shape-p x
                                   "TraitBoundModifiers"
                                   '("constness" "asyncness" "polarity")))
        (mv (list :not-a "TraitBoundModifiers" (rv-tree-summary x)) irr))
       ((mv erp constness)
        (rustc100-bound-constness-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "TraitBoundModifiers.constness" erp) irr))
       ((mv erp asyncness)
        (rustc100-bound-asyncness-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "TraitBoundModifiers.asyncness" erp) irr))
       ((mv erp polarity)
        (rustc100-bound-polarity-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "TraitBoundModifiers.polarity" erp) irr)))
    (mv nil
        (make-rustc100-trait-bound-modifiers :constness constness
                                             :asyncness asyncness
                                             :polarity polarity))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-parens-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-parensp))
  :parents nil
  (b* ((irr (irr-rustc100-parens))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (if (rv-tuple-shape-p x "Yes" 0)
               (mv nil (make-rustc100-parens-yes))
             (mv (list :not-a "Parens::Yes" (rv-tree-summary x)) irr)))
          ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc100-parens-no))
             (mv (list :not-a "Parens::No" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Parens" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-const-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-constp))
  :parents nil
  (b* ((irr (irr-rustc100-const))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (b* (((unless (rv-tuple-shape-p x "Yes" 1))
                 (mv (list :not-a "Const::Yes" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Const::Yes.a0" erp) irr)))
             (mv nil (make-rustc100-const-yes :a0 a0))))
          ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc100-const-no))
             (mv (list :not-a "Const::No" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Const" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-coroutine-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-coroutine-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-coroutine-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Async")
           (if (rv-tuple-shape-p x "Async" 0)
               (mv nil (make-rustc100-coroutine-kind-async))
             (mv (list :not-a "CoroutineKind::Async" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Gen" "AsyncGen"))
           (mv (list :left-out-variant "CoroutineKind" name) irr))
          (t (mv (list :not-a "CoroutineKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-coroutine-marker-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-coroutine-markerp))
  :parents nil
  (b* ((irr (irr-rustc100-coroutine-marker))
       ((unless (rv-struct-shape-p x
                                   "CoroutineMarker"
                                   '("kind" "span" "closure_id"
                                     "return_impl_trait_id")))
        (mv (list :not-a "CoroutineMarker" (rv-tree-summary x)) irr))
       ((mv erp kind)
        (rustc100-coroutine-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "CoroutineMarker.kind" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "CoroutineMarker.span" erp) irr))
       ((unless (rv-left-out-p (rv-field 2 x) :node-id))
        (mv (list "CoroutineMarker.closure_id"
                  :left-out-field-differs
                  :node-id
                  (rv-tree-summary (rv-field 2 x)))
            irr))
       ((unless (rv-left-out-p (rv-field 3 x) :node-id))
        (mv (list "CoroutineMarker.return_impl_trait_id"
                  :left-out-field-differs
                  :node-id
                  (rv-tree-summary (rv-field 3 x)))
            irr)))
    (mv nil (make-rustc100-coroutine-marker :kind kind :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-coroutine-marker-option-from-export-tree
  ((x rustc-export-treep))
  :returns (mv erp (value rustc100-coroutine-marker-optionp))
  :parents nil
  (b* ((irr (rustc100-coroutine-marker-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value)
        (rustc100-coroutine-marker-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-coroutine-marker-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-str-style-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-str-stylep))
  :parents nil
  (b* ((irr (irr-rustc100-str-style))
       (name (rv-tree-name x)))
    (cond ((equal name "Cooked")
           (if (rv-tuple-shape-p x "Cooked" 0)
               (mv nil (make-rustc100-str-style-cooked))
             (mv (list :not-a "StrStyle::Cooked" (rv-tree-summary x)) irr)))
          ((equal name "Raw")
           (b* (((unless (rv-tuple-shape-p x "Raw" 1))
                 (mv (list :not-a "StrStyle::Raw" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "StrStyle::Raw.a0" erp) irr)))
             (mv nil (make-rustc100-str-style-raw :a0 a0))))
          (t (mv (list :not-a "StrStyle" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-str-lit-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-str-litp))
  :parents nil
  (b* ((irr (irr-rustc100-str-lit))
       ((unless (rv-struct-shape-p x
                                   "StrLit"
                                   '("symbol" "suffix" "symbol_unescaped"
                                     "style" "span")))
        (mv (list :not-a "StrLit" (rv-tree-summary x)) irr))
       ((mv erp symbol) (rv-symbol-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "StrLit.symbol" erp) irr))
       ((mv erp suffix)
        (rustc100-symbol-option-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "StrLit.suffix" erp) irr))
       ((mv erp symbol-unescaped) (rv-symbol-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "StrLit.symbol_unescaped" erp) irr))
       ((mv erp style) (rustc100-str-style-from-export-tree (rv-field 3 x)))
       ((when erp) (mv (cons "StrLit.style" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 4 x)))
       ((when erp) (mv (cons "StrLit.span" erp) irr)))
    (mv nil
        (make-rustc100-str-lit :symbol symbol
                               :suffix suffix
                               :symbol-unescaped symbol-unescaped
                               :style style
                               :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-extern-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-externp))
  :parents nil
  (b* ((irr (irr-rustc100-extern))
       (name (rv-tree-name x)))
    (cond ((equal name "None")
           (if (rv-tuple-shape-p x "None" 0)
               (mv nil (make-rustc100-extern-none))
             (mv (list :not-a "Extern::None" (rv-tree-summary x)) irr)))
          ((equal name "Implicit")
           (b* (((unless (rv-tuple-shape-p x "Implicit" 1))
                 (mv (list :not-a "Extern::Implicit" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Extern::Implicit.a0" erp) irr)))
             (mv nil (make-rustc100-extern-implicit :a0 a0))))
          ((equal name "Explicit")
           (b* (((unless (rv-tuple-shape-p x "Explicit" 2))
                 (mv (list :not-a "Extern::Explicit" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc100-str-lit-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Extern::Explicit.a0" erp) irr))
                ((mv erp a1) (rustc100-span-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "Extern::Explicit.a1" erp) irr)))
             (mv nil (make-rustc100-extern-explicit :a0 a0 :a1 a1))))
          (t (mv (list :not-a "Extern" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-fn-header-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-fn-headerp))
  :parents nil
  (b* ((irr (irr-rustc100-fn-header))
       ((unless (rv-struct-shape-p x
                                   "FnHeader"
                                   '("constness" "coroutine_marker" "safety"
                                     "ext")))
        (mv (list :not-a "FnHeader" (rv-tree-summary x)) irr))
       ((mv erp constness) (rustc100-const-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "FnHeader.constness" erp) irr))
       ((mv erp coroutine-marker)
        (rustc100-coroutine-marker-option-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "FnHeader.coroutine_marker" erp) irr))
       ((mv erp safety) (rustc100-safety-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "FnHeader.safety" erp) irr))
       ((mv erp ext) (rustc100-extern-from-export-tree (rv-field 3 x)))
       ((when erp) (mv (cons "FnHeader.ext" erp) irr)))
    (mv nil
        (make-rustc100-fn-header :constness constness
                                 :coroutine-marker coroutine-marker
                                 :safety safety
                                 :ext ext))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-inline-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-inlinep))
  :parents nil
  (b* ((irr (irr-rustc100-inline))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (if (rv-tuple-shape-p x "Yes" 0)
               (mv nil (make-rustc100-inline-yes))
             (mv (list :not-a "Inline::Yes" (rv-tree-summary x)) irr)))
          ((equal name "No")
           (b* (((unless (rv-struct-shape-p x "No" '("had_parse_error")))
                 (mv (list :not-a "Inline::No" (rv-tree-summary x)) irr))
                ((unless (rv-left-out-p (rv-field 0 x) :ok))
                 (mv (list "Inline::No.had_parse_error"
                           :left-out-field-differs
                           :ok
                           (rv-tree-summary (rv-field 0 x)))
                     irr)))
             (mv nil (make-rustc100-inline-no))))
          (t (mv (list :not-a "Inline" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-mod-spans-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-mod-spansp))
  :parents nil
  (b* ((irr (irr-rustc100-mod-spans))
       ((unless (rv-struct-shape-p x
                                   "ModSpans"
                                   '("inner_span" "inject_use_span")))
        (mv (list :not-a "ModSpans" (rv-tree-summary x)) irr))
       ((mv erp inner-span) (rustc100-span-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "ModSpans.inner_span" erp) irr))
       ((mv erp inject-use-span)
        (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "ModSpans.inject_use_span" erp) irr)))
    (mv nil
        (make-rustc100-mod-spans :inner-span inner-span
                                 :inject-use-span inject-use-span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-str-lit-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-str-lit-optionp))
  :parents nil
  (b* ((irr (rustc100-str-lit-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc100-str-lit-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-str-lit-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-restriction-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-restriction-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-restriction-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Unrestricted")
           (if (rv-tuple-shape-p x "Unrestricted" 0)
               (mv nil (make-rustc100-restriction-kind-unrestricted))
             (mv (list :not-a
                       "RestrictionKind::Unrestricted"
                       (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Restricted"))
           (mv (list :left-out-variant "RestrictionKind" name) irr))
          (t (mv (list :not-a "RestrictionKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-impl-restriction-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-impl-restrictionp))
  :parents nil
  (b* ((irr (irr-rustc100-impl-restriction))
       ((unless (rv-struct-shape-p x "ImplRestriction" '("kind" "span")))
        (mv (list :not-a "ImplRestriction" (rv-tree-summary x)) irr))
       ((mv erp kind)
        (rustc100-restriction-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "ImplRestriction.kind" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "ImplRestriction.span" erp) irr)))
    (mv nil (make-rustc100-impl-restriction :kind kind :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-is-auto-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-is-autop))
  :parents nil
  (b* ((irr (irr-rustc100-is-auto))
       (name (rv-tree-name x)))
    (cond ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc100-is-auto-no))
             (mv (list :not-a "IsAuto::No" (rv-tree-summary x)) irr)))
          ((member-equal name '("Yes"))
           (mv (list :left-out-variant "IsAuto" name) irr))
          (t (mv (list :not-a "IsAuto" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-impl-polarity-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-impl-polarityp))
  :parents nil
  (b* ((irr (irr-rustc100-impl-polarity))
       (name (rv-tree-name x)))
    (cond ((equal name "Positive")
           (if (rv-tuple-shape-p x "Positive" 0)
               (mv nil (make-rustc100-impl-polarity-positive))
             (mv (list :not-a "ImplPolarity::Positive" (rv-tree-summary x))
                 irr)))
          ((equal name "Negative")
           (b* (((unless (rv-tuple-shape-p x "Negative" 1))
                 (mv (list :not-a "ImplPolarity::Negative" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "ImplPolarity::Negative.a0" erp) irr)))
             (mv nil (make-rustc100-impl-polarity-negative :a0 a0))))
          (t (mv (list :not-a "ImplPolarity" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-macro-def-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-macro-defp))
  :parents nil
  (b* ((irr (irr-rustc100-macro-def))
       ((unless (rv-struct-shape-p x
                                   "MacroDef"
                                   '("body" "macro_rules" "eii_declaration")))
        (mv (list :not-a "MacroDef" (rv-tree-summary x)) irr))
       ((mv erp body) (rustc100-delim-args-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "MacroDef.body" erp) irr))
       ((mv erp macro-rules) (rv-bool-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "MacroDef.macro_rules" erp) irr))
       ((unless (rv-left-out-p (rv-field 2 x) :none))
        (mv (list "MacroDef.eii_declaration"
                  :left-out-field-differs
                  :none
                  (rv-tree-summary (rv-field 2 x)))
            irr)))
    (mv nil (make-rustc100-macro-def :body body :macro-rules macro-rules))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-mac-stmt-style-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-mac-stmt-stylep))
  :parents nil
  (b* ((irr (irr-rustc100-mac-stmt-style))
       (name (rv-tree-name x)))
    (cond ((equal name "Semicolon")
           (if (rv-tuple-shape-p x "Semicolon" 0)
               (mv nil (make-rustc100-mac-stmt-style-semicolon))
             (mv (list :not-a "MacStmtStyle::Semicolon" (rv-tree-summary x))
                 irr)))
          ((equal name "Braces")
           (if (rv-tuple-shape-p x "Braces" 0)
               (mv nil (make-rustc100-mac-stmt-style-braces))
             (mv (list :not-a "MacStmtStyle::Braces" (rv-tree-summary x))
                 irr)))
          ((equal name "NoBraces")
           (if (rv-tuple-shape-p x "NoBraces" 0)
               (mv nil (make-rustc100-mac-stmt-style-no-braces))
             (mv (list :not-a "MacStmtStyle::NoBraces" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "MacStmtStyle" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-unsafe-source-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-unsafe-sourcep))
  :parents nil
  (b* ((irr (irr-rustc100-unsafe-source))
       (name (rv-tree-name x)))
    (cond ((equal name "UserProvided")
           (if (rv-tuple-shape-p x "UserProvided" 0)
               (mv nil (make-rustc100-unsafe-source-user-provided))
             (mv (list :not-a "UnsafeSource::UserProvided" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("CompilerGenerated"))
           (mv (list :left-out-variant "UnsafeSource" name) irr))
          (t (mv (list :not-a "UnsafeSource" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-block-check-mode-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-block-check-modep))
  :parents nil
  (b* ((irr (irr-rustc100-block-check-mode))
       (name (rv-tree-name x)))
    (cond ((equal name "Default")
           (if (rv-tuple-shape-p x "Default" 0)
               (mv nil (make-rustc100-block-check-mode-default))
             (mv (list :not-a "BlockCheckMode::Default" (rv-tree-summary x))
                 irr)))
          ((equal name "Unsafe")
           (b* (((unless (rv-tuple-shape-p x "Unsafe" 1))
                 (mv (list :not-a "BlockCheckMode::Unsafe" (rv-tree-summary x))
                     irr))
                ((mv erp a0)
                 (rustc100-unsafe-source-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "BlockCheckMode::Unsafe.a0" erp) irr)))
             (mv nil (make-rustc100-block-check-mode-unsafe :a0 a0))))
          (t (mv (list :not-a "BlockCheckMode" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-label-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-labelp))
  :parents nil
  (b* ((irr (irr-rustc100-label))
       ((unless (rv-struct-shape-p x "Label" '("ident")))
        (mv (list :not-a "Label" (rv-tree-summary x)) irr))
       ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Label.ident" erp) irr)))
    (mv nil (make-rustc100-label :ident ident))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-label-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-label-optionp))
  :parents nil
  (b* ((irr (rustc100-label-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc100-label-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-label-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-for-loop-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-for-loop-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-for-loop-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "For")
           (if (rv-tuple-shape-p x "For" 0)
               (mv nil (make-rustc100-for-loop-kind-for))
             (mv (list :not-a "ForLoopKind::For" (rv-tree-summary x)) irr)))
          ((member-equal name '("ForAwait"))
           (mv (list :left-out-variant "ForLoopKind" name) irr))
          (t (mv (list :not-a "ForLoopKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-match-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-match-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-match-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Prefix")
           (if (rv-tuple-shape-p x "Prefix" 0)
               (mv nil (make-rustc100-match-kind-prefix))
             (mv (list :not-a "MatchKind::Prefix" (rv-tree-summary x)) irr)))
          ((member-equal name '("Postfix"))
           (mv (list :left-out-variant "MatchKind" name) irr))
          (t (mv (list :not-a "MatchKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-closure-binder-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-closure-binderp))
  :parents nil
  (b* ((irr (irr-rustc100-closure-binder))
       (name (rv-tree-name x)))
    (cond ((equal name "NotPresent")
           (if (rv-tuple-shape-p x "NotPresent" 0)
               (mv nil (make-rustc100-closure-binder-not-present))
             (mv (list :not-a "ClosureBinder::NotPresent" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("For"))
           (mv (list :left-out-variant "ClosureBinder" name) irr))
          (t (mv (list :not-a "ClosureBinder" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-capture-by-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-capture-byp))
  :parents nil
  (b* ((irr (irr-rustc100-capture-by))
       (name (rv-tree-name x)))
    (cond ((equal name "Value")
           (b* (((unless (rv-struct-shape-p x "Value" '("move_kw")))
                 (mv (list :not-a "CaptureBy::Value" (rv-tree-summary x)) irr))
                ((mv erp move-kw)
                 (rustc100-span-from-export-tree (rv-field 0 x)))
                ((when erp) (mv (cons "CaptureBy::Value.move_kw" erp) irr)))
             (mv nil (make-rustc100-capture-by-value :move-kw move-kw))))
          ((equal name "Ref")
           (if (rv-tuple-shape-p x "Ref" 0)
               (mv nil (make-rustc100-capture-by-ref))
             (mv (list :not-a "CaptureBy::Ref" (rv-tree-summary x)) irr)))
          ((member-equal name '("Use"))
           (mv (list :left-out-variant "CaptureBy" name) irr))
          (t (mv (list :not-a "CaptureBy" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-movability-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-movabilityp))
  :parents nil
  (b* ((irr (irr-rustc100-movability))
       (name (rv-tree-name x)))
    (cond ((equal name "Movable")
           (if (rv-tuple-shape-p x "Movable" 0)
               (mv nil (make-rustc100-movability-movable))
             (mv (list :not-a "Movability::Movable" (rv-tree-summary x)) irr)))
          ((member-equal name '("Static"))
           (mv (list :left-out-variant "Movability" name) irr))
          (t (mv (list :not-a "Movability" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-assign-op-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-assign-op-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-assign-op-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "AddAssign")
           (if (rv-tuple-shape-p x "AddAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-add-assign))
             (mv (list :not-a "AssignOpKind::AddAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "SubAssign")
           (if (rv-tuple-shape-p x "SubAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-sub-assign))
             (mv (list :not-a "AssignOpKind::SubAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "MulAssign")
           (if (rv-tuple-shape-p x "MulAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-mul-assign))
             (mv (list :not-a "AssignOpKind::MulAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "DivAssign")
           (if (rv-tuple-shape-p x "DivAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-div-assign))
             (mv (list :not-a "AssignOpKind::DivAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "RemAssign")
           (if (rv-tuple-shape-p x "RemAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-rem-assign))
             (mv (list :not-a "AssignOpKind::RemAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "BitXorAssign")
           (if (rv-tuple-shape-p x "BitXorAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-bit-xor-assign))
             (mv (list :not-a "AssignOpKind::BitXorAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "BitAndAssign")
           (if (rv-tuple-shape-p x "BitAndAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-bit-and-assign))
             (mv (list :not-a "AssignOpKind::BitAndAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "BitOrAssign")
           (if (rv-tuple-shape-p x "BitOrAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-bit-or-assign))
             (mv (list :not-a "AssignOpKind::BitOrAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "ShlAssign")
           (if (rv-tuple-shape-p x "ShlAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-shl-assign))
             (mv (list :not-a "AssignOpKind::ShlAssign" (rv-tree-summary x))
                 irr)))
          ((equal name "ShrAssign")
           (if (rv-tuple-shape-p x "ShrAssign" 0)
               (mv nil (make-rustc100-assign-op-kind-shr-assign))
             (mv (list :not-a "AssignOpKind::ShrAssign" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "AssignOpKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-assign-op-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-assign-opp))
  :parents nil
  (b* ((irr (irr-rustc100-assign-op))
       ((unless (rv-struct-shape-p x "Spanned" '("node" "span")))
        (mv (list :not-a "Spanned<AssignOpKind>" (rv-tree-summary x)) irr))
       ((mv erp node)
        (rustc100-assign-op-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Spanned<AssignOpKind>.node" erp) irr))
       ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Spanned<AssignOpKind>.span" erp) irr)))
    (mv nil (make-rustc100-assign-op :node node :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-range-limits-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-range-limitsp))
  :parents nil
  (b* ((irr (irr-rustc100-range-limits))
       (name (rv-tree-name x)))
    (cond ((equal name "HalfOpen")
           (if (rv-tuple-shape-p x "HalfOpen" 0)
               (mv nil (make-rustc100-range-limits-half-open))
             (mv (list :not-a "RangeLimits::HalfOpen" (rv-tree-summary x))
                 irr)))
          ((equal name "Closed")
           (if (rv-tuple-shape-p x "Closed" 0)
               (mv nil (make-rustc100-range-limits-closed))
             (mv (list :not-a "RangeLimits::Closed" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "RangeLimits" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-borrow-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-borrow-kindp))
  :parents nil
  (b* ((irr (irr-rustc100-borrow-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Ref")
           (if (rv-tuple-shape-p x "Ref" 0)
               (mv nil (make-rustc100-borrow-kind-ref))
             (mv (list :not-a "BorrowKind::Ref" (rv-tree-summary x)) irr)))
          ((equal name "Raw")
           (if (rv-tuple-shape-p x "Raw" 0)
               (mv nil (make-rustc100-borrow-kind-raw))
             (mv (list :not-a "BorrowKind::Raw" (rv-tree-summary x)) irr)))
          ((member-equal name '("Pin"))
           (mv (list :left-out-variant "BorrowKind" name) irr))
          (t (mv (list :not-a "BorrowKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-lifetime-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-lifetime-optionp))
  :parents nil
  (b* ((irr (rustc100-lifetime-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc100-lifetime-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc100-lifetime-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-trait-object-syntax-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-trait-object-syntaxp))
  :parents nil
  (b* ((irr (irr-rustc100-trait-object-syntax))
       (name (rv-tree-name x)))
    (cond ((equal name "Dyn")
           (if (rv-tuple-shape-p x "Dyn" 0)
               (mv nil (make-rustc100-trait-object-syntax-dyn))
             (mv (list :not-a "TraitObjectSyntax::Dyn" (rv-tree-summary x))
                 irr)))
          ((equal name "None")
           (if (rv-tuple-shape-p x "None" 0)
               (mv nil (make-rustc100-trait-object-syntax-none))
             (mv (list :not-a "TraitObjectSyntax::None" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "TraitObjectSyntax" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines rustc100-syntax-trees-from-export-trees

  (define rustc100-attribute-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attributep))
    :parents nil
    (b* ((irr (irr-rustc100-attribute))
         ((unless (rv-struct-shape-p x
                                     "Attribute"
                                     '("kind" "id" "style" "span")))
          (mv (list :not-a "Attribute" (rv-tree-summary x)) irr))
         ((mv erp kind) (rustc100-attr-kind-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Attribute.kind" erp) irr))
         ((mv erp id) (rv-attr-id-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Attribute.id" erp) irr))
         ((mv erp style) (rustc100-attr-style-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Attribute.style" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Attribute.span" erp) irr)))
      (mv nil
          (make-rustc100-attribute :kind kind :id id :style style :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-attr-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attr-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-attr-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Normal")
             (b* (((unless (rv-tuple-shape-p x "Normal" 1))
                   (mv (list :not-a "AttrKind::Normal" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-normal-attr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrKind::Normal.a0" erp) irr)))
               (mv nil (make-rustc100-attr-kind-normal :a0 a0))))
            ((equal name "DocComment")
             (b* (((unless (rv-tuple-shape-p x "DocComment" 2))
                   (mv (list :not-a "AttrKind::DocComment" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-comment-kind-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrKind::DocComment.a0" erp) irr))
                  ((mv erp a1) (rv-symbol-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "AttrKind::DocComment.a1" erp) irr)))
               (mv nil (make-rustc100-attr-kind-doc-comment :a0 a0 :a1 a1))))
            ((member-equal name '("Synthetic"))
             (mv (list :left-out-variant "AttrKind" name) irr))
            (t (mv (list :not-a "AttrKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-normal-attr-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-normal-attrp))
    :parents nil
    (b* ((irr (irr-rustc100-normal-attr))
         ((unless (rv-struct-shape-p x "NormalAttr" '("item" "tokens")))
          (mv (list :not-a "NormalAttr" (rv-tree-summary x)) irr))
         ((mv erp item) (rustc100-attr-item-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "NormalAttr.item" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    1
                                                                    x)))
         ((when erp) (mv (cons "NormalAttr.tokens" erp) irr)))
      (mv nil (make-rustc100-normal-attr :item item :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-attr-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attr-itemp))
    :parents nil
    (b* ((irr (irr-rustc100-attr-item))
         ((unless (rv-struct-shape-p x
                                     "AttrItem"
                                     '("unsafety" "path" "args" "span")))
          (mv (list :not-a "AttrItem" (rv-tree-summary x)) irr))
         ((mv erp unsafety) (rustc100-safety-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "AttrItem.unsafety" erp) irr))
         ((mv erp path) (rustc100-path-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AttrItem.path" erp) irr))
         ((mv erp args) (rustc100-attr-args-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "AttrItem.args" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "AttrItem.span" erp) irr)))
      (mv nil
          (make-rustc100-attr-item :unsafety unsafety
                                   :path path
                                   :args args
                                   :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-path-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-pathp))
    :parents nil
    (b* ((irr (irr-rustc100-path))
         ((unless (rv-struct-shape-p x "Path" '("span" "segments")))
          (mv (list :not-a "Path" (rv-tree-summary x)) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Path.span" erp) irr))
         ((mv erp segments)
          (rustc100-path-segment-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Path.segments" erp) irr)))
      (mv nil (make-rustc100-path :span span :segments segments)))
    :measure (rustc-export-tree-count x))

  (define rustc100-path-segment-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-path-segmentp))
    :parents nil
    (b* ((irr (irr-rustc100-path-segment))
         ((unless (rv-struct-shape-p x "PathSegment" '("ident" "id" "args")))
          (mv (list :not-a "PathSegment" (rv-tree-summary x)) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "PathSegment.ident" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "PathSegment.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp args)
          (rustc100-generic-args-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "PathSegment.args" erp) irr)))
      (mv nil (make-rustc100-path-segment :ident ident :args args)))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-argsp))
    :parents nil
    (b* ((irr (irr-rustc100-generic-args))
         (name (rv-tree-name x)))
      (cond ((equal name "AngleBracketed")
             (b* (((unless (rv-tuple-shape-p x "AngleBracketed" 1))
                   (mv (list :not-a
                             "GenericArgs::AngleBracketed"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-angle-bracketed-args-from-export-tree (rv-arg 0
                                                                           x)))
                  ((when erp)
                   (mv (cons "GenericArgs::AngleBracketed.a0" erp) irr)))
               (mv nil (make-rustc100-generic-args-angle-bracketed :a0 a0))))
            ((equal name "Parenthesized")
             (b* (((unless (rv-tuple-shape-p x "Parenthesized" 1))
                   (mv (list :not-a
                             "GenericArgs::Parenthesized"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-parenthesized-args-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "GenericArgs::Parenthesized.a0" erp) irr)))
               (mv nil (make-rustc100-generic-args-parenthesized :a0 a0))))
            ((member-equal name '("ParenthesizedElided"))
             (mv (list :left-out-variant "GenericArgs" name) irr))
            (t (mv (list :not-a "GenericArgs" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-angle-bracketed-args-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-angle-bracketed-argsp))
    :parents nil
    (b* ((irr (irr-rustc100-angle-bracketed-args))
         ((unless (rv-struct-shape-p x "AngleBracketedArgs" '("span" "args")))
          (mv (list :not-a "AngleBracketedArgs" (rv-tree-summary x)) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "AngleBracketedArgs.span" erp) irr))
         ((mv erp args)
          (rustc100-angle-bracketed-arg-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AngleBracketedArgs.args" erp) irr)))
      (mv nil (make-rustc100-angle-bracketed-args :span span :args args)))
    :measure (rustc-export-tree-count x))

  (define rustc100-angle-bracketed-arg-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-angle-bracketed-argp))
    :parents nil
    (b* ((irr (irr-rustc100-angle-bracketed-arg))
         (name (rv-tree-name x)))
      (cond ((equal name "Arg")
             (b* (((unless (rv-tuple-shape-p x "Arg" 1))
                   (mv (list :not-a
                             "AngleBracketedArg::Arg"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-generic-arg-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AngleBracketedArg::Arg.a0" erp) irr)))
               (mv nil (make-rustc100-angle-bracketed-arg-arg :a0 a0))))
            ((equal name "Constraint")
             (b* (((unless (rv-tuple-shape-p x "Constraint" 1))
                   (mv (list :not-a
                             "AngleBracketedArg::Constraint"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-assoc-item-constraint-from-export-tree (rv-arg
                                                                     0
                                                                     x)))
                  ((when erp)
                   (mv (cons "AngleBracketedArg::Constraint.a0" erp) irr)))
               (mv nil (make-rustc100-angle-bracketed-arg-constraint :a0 a0))))
            (t
             (mv (list :not-a "AngleBracketedArg" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-arg-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-argp))
    :parents nil
    (b* ((irr (irr-rustc100-generic-arg))
         (name (rv-tree-name x)))
      (cond ((equal name "Lifetime")
             (b* (((unless (rv-tuple-shape-p x "Lifetime" 1))
                   (mv (list :not-a "GenericArg::Lifetime" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-lifetime-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericArg::Lifetime.a0" erp) irr)))
               (mv nil (make-rustc100-generic-arg-lifetime :a0 a0))))
            ((equal name "Type")
             (b* (((unless (rv-tuple-shape-p x "Type" 1))
                   (mv (list :not-a "GenericArg::Type" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericArg::Type.a0" erp) irr)))
               (mv nil (make-rustc100-generic-arg-type :a0 a0))))
            ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "GenericArg::Const" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericArg::Const.a0" erp) irr)))
               (mv nil (make-rustc100-generic-arg-const :a0 a0))))
            (t (mv (list :not-a "GenericArg" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-typ))
    :parents nil
    (b* ((irr (irr-rustc100-ty))
         ((unless (rv-struct-shape-p x "Ty" '("id" "kind" "span")))
          (mv (list :not-a "Ty" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Ty.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc100-ty-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Ty.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Ty.span" erp) irr)))
      (mv nil (make-rustc100-ty :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-ty-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-ty-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-ty-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Slice")
             (b* (((unless (rv-tuple-shape-p x "Slice" 1))
                   (mv (list :not-a "TyKind::Slice" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Slice.a0" erp) irr)))
               (mv nil (make-rustc100-ty-kind-slice :a0 a0))))
            ((equal name "Array")
             (b* (((unless (rv-tuple-shape-p x "Array" 2))
                   (mv (list :not-a "TyKind::Array" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Array.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-anon-const-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::Array.a1" erp) irr)))
               (mv nil (make-rustc100-ty-kind-array :a0 a0 :a1 a1))))
            ((equal name "Ptr")
             (b* (((unless (rv-tuple-shape-p x "Ptr" 1))
                   (mv (list :not-a "TyKind::Ptr" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-mut-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Ptr.a0" erp) irr)))
               (mv nil (make-rustc100-ty-kind-ptr :a0 a0))))
            ((equal name "Ref")
             (b* (((unless (rv-tuple-shape-p x "Ref" 2))
                   (mv (list :not-a "TyKind::Ref" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-lifetime-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Ref.a0" erp) irr))
                  ((mv erp a1) (rustc100-mut-ty-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::Ref.a1" erp) irr)))
               (mv nil (make-rustc100-ty-kind-ref :a0 a0 :a1 a1))))
            ((equal name "FnPtr")
             (b* (((unless (rv-tuple-shape-p x "FnPtr" 1))
                   (mv (list :not-a "TyKind::FnPtr" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-fn-ptr-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::FnPtr.a0" erp) irr)))
               (mv nil (make-rustc100-ty-kind-fn-ptr :a0 a0))))
            ((equal name "Never")
             (if (rv-tuple-shape-p x "Never" 0)
                 (mv nil (make-rustc100-ty-kind-never))
               (mv (list :not-a "TyKind::Never" (rv-tree-summary x)) irr)))
            ((equal name "Tup")
             (b* (((unless (rv-tuple-shape-p x "Tup" 1))
                   (mv (list :not-a "TyKind::Tup" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-ty-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Tup.a0" erp) irr)))
               (mv nil (make-rustc100-ty-kind-tup :a0 a0))))
            ((equal name "Path")
             (b* (((unless (rv-tuple-shape-p x "Path" 2))
                   (mv (list :not-a "TyKind::Path" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Path.a0" erp) irr))
                  ((mv erp a1) (rustc100-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::Path.a1" erp) irr)))
               (mv nil (make-rustc100-ty-kind-path :a0 a0 :a1 a1))))
            ((equal name "TraitObject")
             (b* (((unless (rv-tuple-shape-p x "TraitObject" 2))
                   (mv (list :not-a "TyKind::TraitObject" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-generic-bound-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::TraitObject.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-trait-object-syntax-from-export-tree (rv-arg 1
                                                                          x)))
                  ((when erp) (mv (cons "TyKind::TraitObject.a1" erp) irr)))
               (mv nil (make-rustc100-ty-kind-trait-object :a0 a0 :a1 a1))))
            ((equal name "ImplTrait")
             (b* (((unless (rv-tuple-shape-p x "ImplTrait" 2))
                   (mv (list :not-a "TyKind::ImplTrait" (rv-tree-summary x))
                       irr))
                  ((unless (rv-left-out-p (rv-arg 0 x) :node-id))
                   (mv (list "TyKind::ImplTrait.a0"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-arg 0 x)))
                       irr))
                  ((mv erp a1)
                   (rustc100-generic-bound-list-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::ImplTrait.a1" erp) irr)))
               (mv nil (make-rustc100-ty-kind-impl-trait :a1 a1))))
            ((equal name "Paren")
             (b* (((unless (rv-tuple-shape-p x "Paren" 1))
                   (mv (list :not-a "TyKind::Paren" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Paren.a0" erp) irr)))
               (mv nil (make-rustc100-ty-kind-paren :a0 a0))))
            ((equal name "Infer")
             (if (rv-tuple-shape-p x "Infer" 0)
                 (mv nil (make-rustc100-ty-kind-infer))
               (mv (list :not-a "TyKind::Infer" (rv-tree-summary x)) irr)))
            ((equal name "ImplicitSelf")
             (if (rv-tuple-shape-p x "ImplicitSelf" 0)
                 (mv nil (make-rustc100-ty-kind-implicit-self))
               (mv (list :not-a "TyKind::ImplicitSelf" (rv-tree-summary x))
                   irr)))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "TyKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-ty-kind-mac-call :a0 a0))))
            ((equal name "CVarArgs")
             (if (rv-tuple-shape-p x "CVarArgs" 0)
                 (mv nil (make-rustc100-ty-kind-c-var-args))
               (mv (list :not-a "TyKind::CVarArgs" (rv-tree-summary x)) irr)))
            ((equal name "Dummy")
             (if (rv-tuple-shape-p x "Dummy" 0)
                 (mv nil (make-rustc100-ty-kind-dummy))
               (mv (list :not-a "TyKind::Dummy" (rv-tree-summary x)) irr)))
            ((member-equal name
                           '("PinnedRef" "UnsafeBinder" "Pat" "FieldOf" "View"
                             "GcaMacro" "Err"))
             (mv (list :left-out-variant "TyKind" name) irr))
            (t (mv (list :not-a "TyKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-anon-const-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-anon-constp))
    :parents nil
    (b* ((irr (irr-rustc100-anon-const))
         ((unless (rv-struct-shape-p x "AnonConst" '("id" "value")))
          (mv (list :not-a "AnonConst" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "AnonConst.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp value) (rustc100-expr-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AnonConst.value" erp) irr)))
      (mv nil (make-rustc100-anon-const :value value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-expr-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-exprp))
    :parents nil
    (b* ((irr (irr-rustc100-expr))
         ((unless (rv-struct-shape-p x
                                     "Expr"
                                     '("id" "kind" "span" "attrs" "tokens")))
          (mv (list :not-a "Expr" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Expr.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc100-expr-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Expr.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Expr.span" erp) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Expr.attrs" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    4
                                                                    x)))
         ((when erp) (mv (cons "Expr.tokens" erp) irr)))
      (mv nil
          (make-rustc100-expr :kind kind
                              :span span
                              :attrs attrs
                              :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-expr-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-expr-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-expr-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Array")
             (b* (((unless (rv-tuple-shape-p x "Array" 1))
                   (mv (list :not-a "ExprKind::Array" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-expr-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Array.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-array :a0 a0))))
            ((equal name "ConstBlock")
             (b* (((unless (rv-tuple-shape-p x "ConstBlock" 1))
                   (mv (list :not-a "ExprKind::ConstBlock" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::ConstBlock.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-const-block :a0 a0))))
            ((equal name "Call")
             (b* (((unless (rv-tuple-shape-p x "Call" 2))
                   (mv (list :not-a "ExprKind::Call" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Call.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-expr-list-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Call.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-call :a0 a0 :a1 a1))))
            ((equal name "MethodCall")
             (b* (((unless (rv-tuple-shape-p x "MethodCall" 1))
                   (mv (list :not-a "ExprKind::MethodCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-method-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::MethodCall.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-method-call :a0 a0))))
            ((equal name "Tup")
             (b* (((unless (rv-tuple-shape-p x "Tup" 1))
                   (mv (list :not-a "ExprKind::Tup" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-expr-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Tup.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-tup :a0 a0))))
            ((equal name "Binary")
             (b* (((unless (rv-tuple-shape-p x "Binary" 3))
                   (mv (list :not-a "ExprKind::Binary" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-bin-op-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Binary.a0" erp) irr))
                  ((mv erp a1) (rustc100-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Binary.a1" erp) irr))
                  ((mv erp a2) (rustc100-expr-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Binary.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-binary :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Unary")
             (b* (((unless (rv-tuple-shape-p x "Unary" 2))
                   (mv (list :not-a "ExprKind::Unary" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-un-op-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Unary.a0" erp) irr))
                  ((mv erp a1) (rustc100-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Unary.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-unary :a0 a0 :a1 a1))))
            ((equal name "Lit")
             (b* (((unless (rv-tuple-shape-p x "Lit" 1))
                   (mv (list :not-a "ExprKind::Lit" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-lit-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Lit.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-lit :a0 a0))))
            ((equal name "Cast")
             (b* (((unless (rv-tuple-shape-p x "Cast" 2))
                   (mv (list :not-a "ExprKind::Cast" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Cast.a0" erp) irr))
                  ((mv erp a1) (rustc100-ty-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Cast.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-cast :a0 a0 :a1 a1))))
            ((equal name "Let")
             (b* (((unless (rv-tuple-shape-p x "Let" 4))
                   (mv (list :not-a "ExprKind::Let" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-pat-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Let.a0" erp) irr))
                  ((mv erp a1) (rustc100-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Let.a1" erp) irr))
                  ((mv erp a2) (rustc100-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Let.a2" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 3 x) :no))
                   (mv (list "ExprKind::Let.a3"
                             :left-out-field-differs
                             :no
                             (rv-tree-summary (rv-arg 3 x)))
                       irr)))
               (mv nil (make-rustc100-expr-kind-let :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "If")
             (b* (((unless (rv-tuple-shape-p x "If" 3))
                   (mv (list :not-a "ExprKind::If" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::If.a0" erp) irr))
                  ((mv erp a1) (rustc100-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::If.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-expr-option-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::If.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-if :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "While")
             (b* (((unless (rv-tuple-shape-p x "While" 3))
                   (mv (list :not-a "ExprKind::While" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::While.a0" erp) irr))
                  ((mv erp a1) (rustc100-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::While.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-label-option-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::While.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-while :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "ForLoop")
             (b* (((unless (rv-tuple-shape-p x "ForLoop" 1))
                   (mv (list :not-a "ExprKind::ForLoop" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-for-loop-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::ForLoop.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-for-loop :a0 a0))))
            ((equal name "Loop")
             (b* (((unless (rv-tuple-shape-p x "Loop" 3))
                   (mv (list :not-a "ExprKind::Loop" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-block-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Loop.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-label-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Loop.a1" erp) irr))
                  ((mv erp a2) (rustc100-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Loop.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-loop :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Match")
             (b* (((unless (rv-tuple-shape-p x "Match" 3))
                   (mv (list :not-a "ExprKind::Match" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Match.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-arm-list-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Match.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-match-kind-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Match.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-match :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Closure")
             (b* (((unless (rv-tuple-shape-p x "Closure" 1))
                   (mv (list :not-a "ExprKind::Closure" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-closure-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Closure.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-closure :a0 a0))))
            ((equal name "Block")
             (b* (((unless (rv-tuple-shape-p x "Block" 2))
                   (mv (list :not-a "ExprKind::Block" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-block-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Block.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-label-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Block.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-block :a0 a0 :a1 a1))))
            ((equal name "Gen")
             (b* (((unless (rv-tuple-shape-p x "Gen" 4))
                   (mv (list :not-a "ExprKind::Gen" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-capture-by-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a0" erp) irr))
                  ((mv erp a1) (rustc100-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-coroutine-kind-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a2" erp) irr))
                  ((mv erp a3) (rustc100-span-from-export-tree (rv-arg 3 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a3" erp) irr)))
               (mv nil
                   (make-rustc100-expr-kind-gen :a0 a0 :a1 a1 :a2 a2 :a3 a3))))
            ((equal name "Await")
             (b* (((unless (rv-tuple-shape-p x "Await" 2))
                   (mv (list :not-a "ExprKind::Await" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Await.a0" erp) irr))
                  ((mv erp a1) (rustc100-span-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Await.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-await :a0 a0 :a1 a1))))
            ((equal name "Assign")
             (b* (((unless (rv-tuple-shape-p x "Assign" 3))
                   (mv (list :not-a "ExprKind::Assign" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Assign.a0" erp) irr))
                  ((mv erp a1) (rustc100-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Assign.a1" erp) irr))
                  ((mv erp a2) (rustc100-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Assign.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-assign :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "AssignOp")
             (b* (((unless (rv-tuple-shape-p x "AssignOp" 3))
                   (mv (list :not-a "ExprKind::AssignOp" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-assign-op-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::AssignOp.a0" erp) irr))
                  ((mv erp a1) (rustc100-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::AssignOp.a1" erp) irr))
                  ((mv erp a2) (rustc100-expr-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::AssignOp.a2" erp) irr)))
               (mv nil
                   (make-rustc100-expr-kind-assign-op :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Field")
             (b* (((unless (rv-tuple-shape-p x "Field" 2))
                   (mv (list :not-a "ExprKind::Field" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Field.a0" erp) irr))
                  ((mv erp a1) (rustc100-ident-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Field.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-field :a0 a0 :a1 a1))))
            ((equal name "Index")
             (b* (((unless (rv-tuple-shape-p x "Index" 3))
                   (mv (list :not-a "ExprKind::Index" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Index.a0" erp) irr))
                  ((mv erp a1) (rustc100-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Index.a1" erp) irr))
                  ((mv erp a2) (rustc100-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Index.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-index :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Range")
             (b* (((unless (rv-tuple-shape-p x "Range" 3))
                   (mv (list :not-a "ExprKind::Range" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-expr-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Range.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-expr-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Range.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-range-limits-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Range.a2" erp) irr)))
               (mv nil (make-rustc100-expr-kind-range :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Underscore")
             (if (rv-tuple-shape-p x "Underscore" 0)
                 (mv nil (make-rustc100-expr-kind-underscore))
               (mv (list :not-a "ExprKind::Underscore" (rv-tree-summary x))
                   irr)))
            ((equal name "Path")
             (b* (((unless (rv-tuple-shape-p x "Path" 2))
                   (mv (list :not-a "ExprKind::Path" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Path.a0" erp) irr))
                  ((mv erp a1) (rustc100-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Path.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-path :a0 a0 :a1 a1))))
            ((equal name "AddrOf")
             (b* (((unless (rv-tuple-shape-p x "AddrOf" 3))
                   (mv (list :not-a "ExprKind::AddrOf" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-borrow-kind-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::AddrOf.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-mutability-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::AddrOf.a1" erp) irr))
                  ((mv erp a2) (rustc100-expr-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::AddrOf.a2" erp) irr)))
               (mv nil
                   (make-rustc100-expr-kind-addr-of :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Break")
             (b* (((unless (rv-tuple-shape-p x "Break" 2))
                   (mv (list :not-a "ExprKind::Break" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-label-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Break.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-expr-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Break.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-break :a0 a0 :a1 a1))))
            ((equal name "Continue")
             (b* (((unless (rv-tuple-shape-p x "Continue" 1))
                   (mv (list :not-a "ExprKind::Continue" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-label-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Continue.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-continue :a0 a0))))
            ((equal name "Ret")
             (b* (((unless (rv-tuple-shape-p x "Ret" 1))
                   (mv (list :not-a "ExprKind::Ret" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-expr-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Ret.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-ret :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "ExprKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-mac-call :a0 a0))))
            ((equal name "Struct")
             (b* (((unless (rv-tuple-shape-p x "Struct" 1))
                   (mv (list :not-a "ExprKind::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-struct-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Struct.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-struct :a0 a0))))
            ((equal name "Repeat")
             (b* (((unless (rv-tuple-shape-p x "Repeat" 2))
                   (mv (list :not-a "ExprKind::Repeat" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Repeat.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-anon-const-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Repeat.a1" erp) irr)))
               (mv nil (make-rustc100-expr-kind-repeat :a0 a0 :a1 a1))))
            ((equal name "Paren")
             (b* (((unless (rv-tuple-shape-p x "Paren" 1))
                   (mv (list :not-a "ExprKind::Paren" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Paren.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-paren :a0 a0))))
            ((equal name "Try")
             (b* (((unless (rv-tuple-shape-p x "Try" 1))
                   (mv (list :not-a "ExprKind::Try" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Try.a0" erp) irr)))
               (mv nil (make-rustc100-expr-kind-try :a0 a0))))
            ((member-equal name
                           '("Move" "Type" "Use" "TryBlock" "InlineAsm"
                             "OffsetOf" "Yield" "Yeet" "Become" "IncludedBytes"
                             "FormatArgs" "UnsafeBinderCast" "GcaMacro" "Err"
                             "Dummy"))
             (mv (list :left-out-variant "ExprKind" name) irr))
            (t (mv (list :not-a "ExprKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-method-call-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-method-callp))
    :parents nil
    (b* ((irr (irr-rustc100-method-call))
         ((unless (rv-struct-shape-p x
                                     "MethodCall"
                                     '("seg" "receiver" "args" "span")))
          (mv (list :not-a "MethodCall" (rv-tree-summary x)) irr))
         ((mv erp seg) (rustc100-path-segment-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MethodCall.seg" erp) irr))
         ((mv erp receiver) (rustc100-expr-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MethodCall.receiver" erp) irr))
         ((mv erp args) (rustc100-expr-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "MethodCall.args" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "MethodCall.span" erp) irr)))
      (mv nil
          (make-rustc100-method-call :seg seg
                                     :receiver receiver
                                     :args args
                                     :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-pat-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-patp))
    :parents nil
    (b* ((irr (irr-rustc100-pat))
         ((unless (rv-struct-shape-p x "Pat" '("id" "kind" "span")))
          (mv (list :not-a "Pat" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Pat.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc100-pat-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Pat.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Pat.span" erp) irr)))
      (mv nil (make-rustc100-pat :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-pat-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-pat-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-pat-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Missing")
             (if (rv-tuple-shape-p x "Missing" 0)
                 (mv nil (make-rustc100-pat-kind-missing))
               (mv (list :not-a "PatKind::Missing" (rv-tree-summary x)) irr)))
            ((equal name "Wild")
             (if (rv-tuple-shape-p x "Wild" 0)
                 (mv nil (make-rustc100-pat-kind-wild))
               (mv (list :not-a "PatKind::Wild" (rv-tree-summary x)) irr)))
            ((equal name "Ident")
             (b* (((unless (rv-tuple-shape-p x "Ident" 3))
                   (mv (list :not-a "PatKind::Ident" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-binding-mode-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Ident.a0" erp) irr))
                  ((mv erp a1) (rustc100-ident-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Ident.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-pat-option-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Ident.a2" erp) irr)))
               (mv nil (make-rustc100-pat-kind-ident :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Struct")
             (b* (((unless (rv-tuple-shape-p x "Struct" 4))
                   (mv (list :not-a "PatKind::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a0" erp) irr))
                  ((mv erp a1) (rustc100-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-pat-field-list-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a2" erp) irr))
                  ((mv erp a3)
                   (rustc100-pat-fields-rest-from-export-tree (rv-arg 3 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a3" erp) irr)))
               (mv nil
                   (make-rustc100-pat-kind-struct :a0 a0
                                                  :a1 a1
                                                  :a2 a2
                                                  :a3 a3))))
            ((equal name "TupleStruct")
             (b* (((unless (rv-tuple-shape-p x "TupleStruct" 3))
                   (mv (list :not-a "PatKind::TupleStruct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::TupleStruct.a0" erp) irr))
                  ((mv erp a1) (rustc100-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::TupleStruct.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-pat-list-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::TupleStruct.a2" erp) irr)))
               (mv nil
                   (make-rustc100-pat-kind-tuple-struct :a0 a0
                                                        :a1 a1
                                                        :a2 a2))))
            ((equal name "Or")
             (b* (((unless (rv-tuple-shape-p x "Or" 1))
                   (mv (list :not-a "PatKind::Or" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-pat-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Or.a0" erp) irr)))
               (mv nil (make-rustc100-pat-kind-or :a0 a0))))
            ((equal name "Path")
             (b* (((unless (rv-tuple-shape-p x "Path" 2))
                   (mv (list :not-a "PatKind::Path" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Path.a0" erp) irr))
                  ((mv erp a1) (rustc100-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Path.a1" erp) irr)))
               (mv nil (make-rustc100-pat-kind-path :a0 a0 :a1 a1))))
            ((equal name "Tuple")
             (b* (((unless (rv-tuple-shape-p x "Tuple" 1))
                   (mv (list :not-a "PatKind::Tuple" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-pat-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Tuple.a0" erp) irr)))
               (mv nil (make-rustc100-pat-kind-tuple :a0 a0))))
            ((equal name "Ref")
             (b* (((unless (rv-tuple-shape-p x "Ref" 3))
                   (mv (list :not-a "PatKind::Ref" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-pat-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Ref.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-pinnedness-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Ref.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-mutability-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Ref.a2" erp) irr)))
               (mv nil (make-rustc100-pat-kind-ref :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Expr")
             (b* (((unless (rv-tuple-shape-p x "Expr" 1))
                   (mv (list :not-a "PatKind::Expr" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Expr.a0" erp) irr)))
               (mv nil (make-rustc100-pat-kind-expr :a0 a0))))
            ((equal name "Range")
             (b* (((unless (rv-tuple-shape-p x "Range" 3))
                   (mv (list :not-a "PatKind::Range" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-expr-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Range.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-expr-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Range.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-spanned-range-end-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Range.a2" erp) irr)))
               (mv nil (make-rustc100-pat-kind-range :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Slice")
             (b* (((unless (rv-tuple-shape-p x "Slice" 1))
                   (mv (list :not-a "PatKind::Slice" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-pat-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Slice.a0" erp) irr)))
               (mv nil (make-rustc100-pat-kind-slice :a0 a0))))
            ((equal name "Rest")
             (if (rv-tuple-shape-p x "Rest" 0)
                 (mv nil (make-rustc100-pat-kind-rest))
               (mv (list :not-a "PatKind::Rest" (rv-tree-summary x)) irr)))
            ((equal name "Paren")
             (b* (((unless (rv-tuple-shape-p x "Paren" 1))
                   (mv (list :not-a "PatKind::Paren" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-pat-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Paren.a0" erp) irr)))
               (mv nil (make-rustc100-pat-kind-paren :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "PatKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-pat-kind-mac-call :a0 a0))))
            ((member-equal name '("Deref" "Never" "Guard" "Err"))
             (mv (list :left-out-variant "PatKind" name) irr))
            (t (mv (list :not-a "PatKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-q-self-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-q-selfp))
    :parents nil
    (b* ((irr (irr-rustc100-q-self))
         ((unless (rv-struct-shape-p x "QSelf" '("ty" "path_span" "position")))
          (mv (list :not-a "QSelf" (rv-tree-summary x)) irr))
         ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "QSelf.ty" erp) irr))
         ((mv erp path-span) (rustc100-span-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "QSelf.path_span" erp) irr))
         ((mv erp position) (rv-int-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "QSelf.position" erp) irr)))
      (mv nil
          (make-rustc100-q-self :ty ty
                                :path-span path-span
                                :position position)))
    :measure (rustc-export-tree-count x))

  (define rustc100-pat-field-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-pat-fieldp))
    :parents nil
    (b* ((irr (irr-rustc100-pat-field))
         ((unless (rv-struct-shape-p x
                                     "PatField"
                                     '("ident" "pat" "is_shorthand" "attrs"
                                       "id" "span" "is_placeholder")))
          (mv (list :not-a "PatField" (rv-tree-summary x)) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "PatField.ident" erp) irr))
         ((mv erp pat) (rustc100-pat-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "PatField.pat" erp) irr))
         ((mv erp is-shorthand) (rv-bool-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "PatField.is_shorthand" erp) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "PatField.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :node-id))
          (mv (list "PatField.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "PatField.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 6 x) :false))
          (mv (list "PatField.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 6 x)))
              irr)))
      (mv nil
          (make-rustc100-pat-field :ident ident
                                   :pat pat
                                   :is-shorthand is-shorthand
                                   :attrs attrs
                                   :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-mac-call-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-mac-callp))
    :parents nil
    (b* ((irr (irr-rustc100-mac-call))
         ((unless (rv-struct-shape-p x "MacCall" '("path" "args")))
          (mv (list :not-a "MacCall" (rv-tree-summary x)) irr))
         ((mv erp path) (rustc100-path-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MacCall.path" erp) irr))
         ((mv erp args) (rustc100-delim-args-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MacCall.args" erp) irr)))
      (mv nil (make-rustc100-mac-call :path path :args args)))
    :measure (rustc-export-tree-count x))

  (define rustc100-block-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-blockp))
    :parents nil
    (b* ((irr (irr-rustc100-block))
         ((unless (rv-struct-shape-p x "Block" '("stmts" "id" "rules" "span")))
          (mv (list :not-a "Block" (rv-tree-summary x)) irr))
         ((mv erp stmts) (rustc100-stmt-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Block.stmts" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Block.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp rules)
          (rustc100-block-check-mode-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Block.rules" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Block.span" erp) irr)))
      (mv nil (make-rustc100-block :stmts stmts :rules rules :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-stmt-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-stmtp))
    :parents nil
    (b* ((irr (irr-rustc100-stmt))
         ((unless (rv-struct-shape-p x "Stmt" '("id" "kind" "span")))
          (mv (list :not-a "Stmt" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Stmt.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc100-stmt-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Stmt.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Stmt.span" erp) irr)))
      (mv nil (make-rustc100-stmt :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-stmt-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-stmt-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-stmt-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Let")
             (b* (((unless (rv-tuple-shape-p x "Let" 1))
                   (mv (list :not-a "StmtKind::Let" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-local-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Let.a0" erp) irr)))
               (mv nil (make-rustc100-stmt-kind-let :a0 a0))))
            ((equal name "Item")
             (b* (((unless (rv-tuple-shape-p x "Item" 1))
                   (mv (list :not-a "StmtKind::Item" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Item.a0" erp) irr)))
               (mv nil (make-rustc100-stmt-kind-item :a0 a0))))
            ((equal name "Expr")
             (b* (((unless (rv-tuple-shape-p x "Expr" 1))
                   (mv (list :not-a "StmtKind::Expr" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Expr.a0" erp) irr)))
               (mv nil (make-rustc100-stmt-kind-expr :a0 a0))))
            ((equal name "Semi")
             (b* (((unless (rv-tuple-shape-p x "Semi" 1))
                   (mv (list :not-a "StmtKind::Semi" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Semi.a0" erp) irr)))
               (mv nil (make-rustc100-stmt-kind-semi :a0 a0))))
            ((equal name "Empty")
             (if (rv-tuple-shape-p x "Empty" 0)
                 (mv nil (make-rustc100-stmt-kind-empty))
               (mv (list :not-a "StmtKind::Empty" (rv-tree-summary x)) irr)))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "StmtKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-stmt-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-stmt-kind-mac-call :a0 a0))))
            (t (mv (list :not-a "StmtKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-local-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-localp))
    :parents nil
    (b* ((irr (irr-rustc100-local))
         ((unless (rv-struct-shape-p x
                                     "Local"
                                     '("id" "super_" "pat" "ty" "kind" "span"
                                       "colon_sp" "attrs" "tokens")))
          (mv (list :not-a "Local" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Local.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((unless (rv-left-out-p (rv-field 1 x) :none))
          (mv (list "Local.super_"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp pat) (rustc100-pat-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Local.pat" erp) irr))
         ((mv erp ty) (rustc100-ty-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Local.ty" erp) irr))
         ((mv erp kind) (rustc100-local-kind-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Local.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Local.span" erp) irr))
         ((mv erp colon-sp)
          (rustc100-span-option-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Local.colon_sp" erp) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 7 x)))
         ((when erp) (mv (cons "Local.attrs" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    8
                                                                    x)))
         ((when erp) (mv (cons "Local.tokens" erp) irr)))
      (mv nil
          (make-rustc100-local :pat pat
                               :ty ty
                               :kind kind
                               :span span
                               :colon-sp colon-sp
                               :attrs attrs
                               :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-local-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-local-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-local-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Decl")
             (if (rv-tuple-shape-p x "Decl" 0)
                 (mv nil (make-rustc100-local-kind-decl))
               (mv (list :not-a "LocalKind::Decl" (rv-tree-summary x)) irr)))
            ((equal name "Init")
             (b* (((unless (rv-tuple-shape-p x "Init" 1))
                   (mv (list :not-a "LocalKind::Init" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "LocalKind::Init.a0" erp) irr)))
               (mv nil (make-rustc100-local-kind-init :a0 a0))))
            ((equal name "InitElse")
             (b* (((unless (rv-tuple-shape-p x "InitElse" 2))
                   (mv (list :not-a "LocalKind::InitElse" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "LocalKind::InitElse.a0" erp) irr))
                  ((mv erp a1) (rustc100-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "LocalKind::InitElse.a1" erp) irr)))
               (mv nil (make-rustc100-local-kind-init-else :a0 a0 :a1 a1))))
            (t (mv (list :not-a "LocalKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-lazy-attr-token-stream-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-lazy-attr-token-streamp))
    :parents nil
    (b* ((irr (irr-rustc100-lazy-attr-token-stream))
         ((unless (rv-tuple-shape-p x "LazyAttrTokenStream" 1))
          (mv (list :not-a "LazyAttrTokenStream" (rv-tree-summary x)) irr))
         ((mv erp a0)
          (rustc100-attr-token-stream-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "LazyAttrTokenStream.a0" erp) irr)))
      (mv nil (make-rustc100-lazy-attr-token-stream :a0 a0)))
    :measure (rustc-export-tree-count x))

  (define rustc100-attr-token-stream-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attr-token-streamp))
    :parents nil
    (b* ((irr (irr-rustc100-attr-token-stream))
         ((unless (rv-tuple-shape-p x "AttrTokenStream" 1))
          (mv (list :not-a "AttrTokenStream" (rv-tree-summary x)) irr))
         ((mv erp a0)
          (rustc100-attr-token-tree-list-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "AttrTokenStream.a0" erp) irr)))
      (mv nil (make-rustc100-attr-token-stream :a0 a0)))
    :measure (rustc-export-tree-count x))

  (define rustc100-attr-token-tree-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attr-token-treep))
    :parents nil
    (b* ((irr (irr-rustc100-attr-token-tree))
         (name (rv-tree-name x)))
      (cond ((equal name "Token")
             (b* (((unless (rv-tuple-shape-p x "Token" 2))
                   (mv (list :not-a "AttrTokenTree::Token" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-token-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrTokenTree::Token.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "AttrTokenTree::Token.a1" erp) irr)))
               (mv nil (make-rustc100-attr-token-tree-token :a0 a0 :a1 a1))))
            ((equal name "Delimited")
             (b* (((unless (rv-tuple-shape-p x "Delimited" 4))
                   (mv (list :not-a
                             "AttrTokenTree::Delimited"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-delim-span-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-delim-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-delimiter-from-export-tree (rv-arg 2 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a2" erp) irr))
                  ((mv erp a3)
                   (rustc100-attr-token-stream-from-export-tree (rv-arg 3 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a3" erp) irr)))
               (mv nil
                   (make-rustc100-attr-token-tree-delimited :a0 a0
                                                            :a1 a1
                                                            :a2 a2
                                                            :a3 a3))))
            ((equal name "AttrsTarget")
             (b* (((unless (rv-tuple-shape-p x "AttrsTarget" 1))
                   (mv (list :not-a
                             "AttrTokenTree::AttrsTarget"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-attrs-target-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::AttrsTarget.a0" erp) irr)))
               (mv nil (make-rustc100-attr-token-tree-attrs-target :a0 a0))))
            (t (mv (list :not-a "AttrTokenTree" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-attrs-target-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attrs-targetp))
    :parents nil
    (b* ((irr (irr-rustc100-attrs-target))
         ((unless (rv-struct-shape-p x "AttrsTarget" '("attrs" "tokens")))
          (mv (list :not-a "AttrsTarget" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "AttrsTarget.attrs" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AttrsTarget.tokens" erp) irr)))
      (mv nil (make-rustc100-attrs-target :attrs attrs :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-item-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-item-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-item-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "ExternCrate")
             (b* (((unless (rv-tuple-shape-p x "ExternCrate" 2))
                   (mv (list :not-a
                             "ItemKind::ExternCrate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-symbol-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::ExternCrate.a0" erp) irr))
                  ((mv erp a1) (rustc100-ident-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::ExternCrate.a1" erp) irr)))
               (mv nil (make-rustc100-item-kind-extern-crate :a0 a0 :a1 a1))))
            ((equal name "Use")
             (b* (((unless (rv-tuple-shape-p x "Use" 1))
                   (mv (list :not-a "ItemKind::Use" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-use-tree-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Use.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-use :a0 a0))))
            ((equal name "Static")
             (b* (((unless (rv-tuple-shape-p x "Static" 1))
                   (mv (list :not-a "ItemKind::Static" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-static-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Static.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-static :a0 a0))))
            ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "ItemKind::Const" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-const-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Const.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-const :a0 a0))))
            ((equal name "Fn")
             (b* (((unless (rv-tuple-shape-p x "Fn" 1))
                   (mv (list :not-a "ItemKind::Fn" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-fn-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Fn.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-fn :a0 a0))))
            ((equal name "Mod")
             (b* (((unless (rv-tuple-shape-p x "Mod" 3))
                   (mv (list :not-a "ItemKind::Mod" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-safety-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Mod.a0" erp) irr))
                  ((mv erp a1) (rustc100-ident-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Mod.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-mod-kind-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ItemKind::Mod.a2" erp) irr)))
               (mv nil (make-rustc100-item-kind-mod :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "ForeignMod")
             (b* (((unless (rv-tuple-shape-p x "ForeignMod" 1))
                   (mv (list :not-a "ItemKind::ForeignMod" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-foreign-mod-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::ForeignMod.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-foreign-mod :a0 a0))))
            ((equal name "TyAlias")
             (b* (((unless (rv-tuple-shape-p x "TyAlias" 1))
                   (mv (list :not-a "ItemKind::TyAlias" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-ty-alias-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::TyAlias.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-ty-alias :a0 a0))))
            ((equal name "Enum")
             (b* (((unless (rv-tuple-shape-p x "Enum" 3))
                   (mv (list :not-a "ItemKind::Enum" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-ident-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Enum.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-generics-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Enum.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-enum-def-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ItemKind::Enum.a2" erp) irr)))
               (mv nil (make-rustc100-item-kind-enum :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Struct")
             (b* (((unless (rv-tuple-shape-p x "Struct" 3))
                   (mv (list :not-a "ItemKind::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-ident-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Struct.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-generics-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Struct.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-variant-data-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ItemKind::Struct.a2" erp) irr)))
               (mv nil (make-rustc100-item-kind-struct :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Union")
             (b* (((unless (rv-tuple-shape-p x "Union" 3))
                   (mv (list :not-a "ItemKind::Union" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-ident-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Union.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-generics-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Union.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-variant-data-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ItemKind::Union.a2" erp) irr)))
               (mv nil (make-rustc100-item-kind-union :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Trait")
             (b* (((unless (rv-tuple-shape-p x "Trait" 1))
                   (mv (list :not-a "ItemKind::Trait" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-trait-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Trait.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-trait :a0 a0))))
            ((equal name "Impl")
             (b* (((unless (rv-tuple-shape-p x "Impl" 1))
                   (mv (list :not-a "ItemKind::Impl" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-impl-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Impl.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-impl :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "ItemKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-item-kind-mac-call :a0 a0))))
            ((equal name "MacroDef")
             (b* (((unless (rv-tuple-shape-p x "MacroDef" 2))
                   (mv (list :not-a "ItemKind::MacroDef" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-ident-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::MacroDef.a0" erp) irr))
                  ((mv erp a1)
                   (rustc100-macro-def-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::MacroDef.a1" erp) irr)))
               (mv nil (make-rustc100-item-kind-macro-def :a0 a0 :a1 a1))))
            ((member-equal name
                           '("ConstBlock" "GlobalAsm" "TraitAlias" "Delegation"
                             "DelegationMac" "TestBinderConstraints"))
             (mv (list :left-out-variant "ItemKind" name) irr))
            (t (mv (list :not-a "ItemKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-use-tree-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-use-treep))
    :parents nil
    (b* ((irr (irr-rustc100-use-tree))
         ((unless (rv-struct-shape-p x "UseTree" '("prefix" "kind")))
          (mv (list :not-a "UseTree" (rv-tree-summary x)) irr))
         ((mv erp prefix) (rustc100-path-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "UseTree.prefix" erp) irr))
         ((mv erp kind)
          (rustc100-use-tree-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "UseTree.kind" erp) irr)))
      (mv nil (make-rustc100-use-tree :prefix prefix :kind kind)))
    :measure (rustc-export-tree-count x))

  (define rustc100-use-tree-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-use-tree-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-use-tree-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Simple")
             (b* (((unless (rv-tuple-shape-p x "Simple" 1))
                   (mv (list :not-a "UseTreeKind::Simple" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-ident-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "UseTreeKind::Simple.a0" erp) irr)))
               (mv nil (make-rustc100-use-tree-kind-simple :a0 a0))))
            ((equal name "Nested")
             (b* (((unless (rv-struct-shape-p x "Nested" '("items" "span")))
                   (mv (list :not-a "UseTreeKind::Nested" (rv-tree-summary x))
                       irr))
                  ((mv erp items)
                   (rustc100-use-tree-and-id-list-from-export-tree (rv-field
                                                                    0
                                                                    x)))
                  ((when erp) (mv (cons "UseTreeKind::Nested.items" erp) irr))
                  ((mv erp span)
                   (rustc100-span-from-export-tree (rv-field 1 x)))
                  ((when erp) (mv (cons "UseTreeKind::Nested.span" erp) irr)))
               (mv nil
                   (make-rustc100-use-tree-kind-nested :items items
                                                       :span span))))
            ((equal name "Glob")
             (b* (((unless (rv-tuple-shape-p x "Glob" 1))
                   (mv (list :not-a "UseTreeKind::Glob" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "UseTreeKind::Glob.a0" erp) irr)))
               (mv nil (make-rustc100-use-tree-kind-glob :a0 a0))))
            (t (mv (list :not-a "UseTreeKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-use-tree-and-id-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-use-tree-and-idp))
    :parents nil
    (b* ((irr (irr-rustc100-use-tree-and-id))
         ((unless (rv-struct-shape-p x "UseTreeAndId" '("inner" "id")))
          (mv (list :not-a "UseTreeAndId" (rv-tree-summary x)) irr))
         ((mv erp inner) (rustc100-use-tree-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "UseTreeAndId.inner" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "UseTreeAndId.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr)))
      (mv nil (make-rustc100-use-tree-and-id :inner inner)))
    :measure (rustc-export-tree-count x))

  (define rustc100-static-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-static-itemp))
    :parents nil
    (b* ((irr (irr-rustc100-static-item))
         ((unless (rv-struct-shape-p x
                                     "StaticItem"
                                     '("ident" "ty" "safety" "mutability"
                                       "expr" "define_opaque" "eii_impl")))
          (mv (list :not-a "StaticItem" (rv-tree-summary x)) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "StaticItem.ident" erp) irr))
         ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "StaticItem.ty" erp) irr))
         ((mv erp safety) (rustc100-safety-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "StaticItem.safety" erp) irr))
         ((mv erp mutability)
          (rustc100-mutability-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "StaticItem.mutability" erp) irr))
         ((mv erp expr) (rustc100-expr-option-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "StaticItem.expr" erp) irr))
         ((unless (rv-left-out-p (rv-field 5 x) :none))
          (mv (list "StaticItem.define_opaque"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 5 x)))
              irr))
         ((unless (rv-left-out-p (rv-field 6 x) :none))
          (mv (list "StaticItem.eii_impl"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 6 x)))
              irr)))
      (mv nil
          (make-rustc100-static-item :ident ident
                                     :ty ty
                                     :safety safety
                                     :mutability mutability
                                     :expr expr)))
    :measure (rustc-export-tree-count x))

  (define rustc100-const-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-const-itemp))
    :parents nil
    (b* ((irr (irr-rustc100-const-item))
         ((unless (rv-struct-shape-p x
                                     "ConstItem"
                                     '("defaultness" "ident" "generics" "ty"
                                       "body" "define_opaque")))
          (mv (list :not-a "ConstItem" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc100-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ConstItem.defaultness" erp) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ConstItem.ident" erp) irr))
         ((mv erp generics)
          (rustc100-generics-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ConstItem.generics" erp) irr))
         ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ConstItem.ty" erp) irr))
         ((mv erp body) (rustc100-expr-option-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "ConstItem.body" erp) irr))
         ((unless (rv-left-out-p (rv-field 5 x) :none))
          (mv (list "ConstItem.define_opaque"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 5 x)))
              irr)))
      (mv nil
          (make-rustc100-const-item :defaultness defaultness
                                    :ident ident
                                    :generics generics
                                    :ty ty
                                    :body body)))
    :measure (rustc-export-tree-count x))

  (define rustc100-generics-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-genericsp))
    :parents nil
    (b* ((irr (irr-rustc100-generics))
         ((unless (rv-struct-shape-p x
                                     "Generics"
                                     '("params" "where_clause" "span")))
          (mv (list :not-a "Generics" (rv-tree-summary x)) irr))
         ((mv erp params)
          (rustc100-generic-param-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Generics.params" erp) irr))
         ((mv erp where-clause)
          (rustc100-where-clause-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Generics.where_clause" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Generics.span" erp) irr)))
      (mv nil
          (make-rustc100-generics :params params
                                  :where-clause where-clause
                                  :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-param-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-paramp))
    :parents nil
    (b* ((irr (irr-rustc100-generic-param))
         ((unless (rv-struct-shape-p x
                                     "GenericParam"
                                     '("id" "ident" "attrs" "bounds"
                                       "is_placeholder" "kind" "colon_span")))
          (mv (list :not-a "GenericParam" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "GenericParam.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "GenericParam.ident" erp) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "GenericParam.attrs" erp) irr))
         ((mv erp bounds)
          (rustc100-generic-bound-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "GenericParam.bounds" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :false))
          (mv (list "GenericParam.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((mv erp kind)
          (rustc100-generic-param-kind-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "GenericParam.kind" erp) irr))
         ((mv erp colon-span)
          (rustc100-span-option-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "GenericParam.colon_span" erp) irr)))
      (mv nil
          (make-rustc100-generic-param :ident ident
                                       :attrs attrs
                                       :bounds bounds
                                       :kind kind
                                       :colon-span colon-span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-bound-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-boundp))
    :parents nil
    (b* ((irr (irr-rustc100-generic-bound))
         (name (rv-tree-name x)))
      (cond ((equal name "Trait")
             (b* (((unless (rv-tuple-shape-p x "Trait" 1))
                   (mv (list :not-a "GenericBound::Trait" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-poly-trait-ref-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericBound::Trait.a0" erp) irr)))
               (mv nil (make-rustc100-generic-bound-trait :a0 a0))))
            ((equal name "Outlives")
             (b* (((unless (rv-tuple-shape-p x "Outlives" 1))
                   (mv (list :not-a
                             "GenericBound::Outlives"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-lifetime-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericBound::Outlives.a0" erp) irr)))
               (mv nil (make-rustc100-generic-bound-outlives :a0 a0))))
            ((equal name "Use")
             (b* (((unless (rv-tuple-shape-p x "Use" 2))
                   (mv (list :not-a "GenericBound::Use" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-precise-capturing-arg-list-from-export-tree
                    (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericBound::Use.a0" erp) irr))
                  ((mv erp a1) (rustc100-span-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "GenericBound::Use.a1" erp) irr)))
               (mv nil (make-rustc100-generic-bound-use :a0 a0 :a1 a1))))
            (t (mv (list :not-a "GenericBound" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-poly-trait-ref-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-poly-trait-refp))
    :parents nil
    (b* ((irr (irr-rustc100-poly-trait-ref))
         ((unless (rv-struct-shape-p x
                                     "PolyTraitRef"
                                     '("bound_generic_params" "modifiers"
                                       "trait_ref" "span" "parens")))
          (mv (list :not-a "PolyTraitRef" (rv-tree-summary x)) irr))
         ((mv erp bound-generic-params)
          (rustc100-generic-param-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "PolyTraitRef.bound_generic_params" erp) irr))
         ((mv erp modifiers)
          (rustc100-trait-bound-modifiers-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "PolyTraitRef.modifiers" erp) irr))
         ((mv erp trait-ref)
          (rustc100-trait-ref-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "PolyTraitRef.trait_ref" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "PolyTraitRef.span" erp) irr))
         ((mv erp parens) (rustc100-parens-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "PolyTraitRef.parens" erp) irr)))
      (mv nil
          (make-rustc100-poly-trait-ref
           :bound-generic-params bound-generic-params
           :modifiers modifiers
           :trait-ref trait-ref
           :span span
           :parens parens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-trait-ref-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-trait-refp))
    :parents nil
    (b* ((irr (irr-rustc100-trait-ref))
         ((unless (rv-struct-shape-p x "TraitRef" '("path" "ref_id")))
          (mv (list :not-a "TraitRef" (rv-tree-summary x)) irr))
         ((mv erp path) (rustc100-path-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "TraitRef.path" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "TraitRef.ref_id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr)))
      (mv nil (make-rustc100-trait-ref :path path)))
    :measure (rustc-export-tree-count x))

  (define rustc100-precise-capturing-arg-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-precise-capturing-argp))
    :parents nil
    (b* ((irr (irr-rustc100-precise-capturing-arg))
         (name (rv-tree-name x)))
      (cond ((equal name "Lifetime")
             (b* (((unless (rv-tuple-shape-p x "Lifetime" 1))
                   (mv (list :not-a
                             "PreciseCapturingArg::Lifetime"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-lifetime-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "PreciseCapturingArg::Lifetime.a0" erp) irr)))
               (mv nil (make-rustc100-precise-capturing-arg-lifetime :a0 a0))))
            ((equal name "Arg")
             (b* (((unless (rv-tuple-shape-p x "Arg" 2))
                   (mv (list :not-a
                             "PreciseCapturingArg::Arg"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-path-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "PreciseCapturingArg::Arg.a0" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 1 x) :node-id))
                   (mv (list "PreciseCapturingArg::Arg.a1"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-arg 1 x)))
                       irr)))
               (mv nil (make-rustc100-precise-capturing-arg-arg :a0 a0))))
            (t
             (mv (list :not-a "PreciseCapturingArg" (rv-tree-summary x))
                 irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-param-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-param-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-generic-param-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Lifetime")
             (if (rv-tuple-shape-p x "Lifetime" 0)
                 (mv nil (make-rustc100-generic-param-kind-lifetime))
               (mv (list :not-a
                         "GenericParamKind::Lifetime"
                         (rv-tree-summary x))
                   irr)))
            ((equal name "Type")
             (b* (((unless (rv-struct-shape-p x "Type" '("default")))
                   (mv (list :not-a
                             "GenericParamKind::Type"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp default)
                   (rustc100-ty-option-from-export-tree (rv-field 0 x)))
                  ((when erp)
                   (mv (cons "GenericParamKind::Type.default" erp) irr)))
               (mv nil
                   (make-rustc100-generic-param-kind-type :default default))))
            ((equal name "Const")
             (b* (((unless (rv-struct-shape-p x
                                              "Const"
                                              '("ty" "span" "default")))
                   (mv (list :not-a
                             "GenericParamKind::Const"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "GenericParamKind::Const.ty" erp) irr))
                  ((mv erp span)
                   (rustc100-span-from-export-tree (rv-field 1 x)))
                  ((when erp)
                   (mv (cons "GenericParamKind::Const.span" erp) irr))
                  ((mv erp default)
                   (rustc100-anon-const-option-from-export-tree (rv-field 2
                                                                          x)))
                  ((when erp)
                   (mv (cons "GenericParamKind::Const.default" erp) irr)))
               (mv nil
                   (make-rustc100-generic-param-kind-const :ty ty
                                                           :span span
                                                           :default default))))
            (t (mv (list :not-a "GenericParamKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-where-clause-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-where-clausep))
    :parents nil
    (b* ((irr (irr-rustc100-where-clause))
         ((unless (rv-struct-shape-p x
                                     "WhereClause"
                                     '("has_where_token" "predicates" "span")))
          (mv (list :not-a "WhereClause" (rv-tree-summary x)) irr))
         ((mv erp has-where-token) (rv-bool-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WhereClause.has_where_token" erp) irr))
         ((mv erp predicates)
          (rustc100-where-predicate-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereClause.predicates" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "WhereClause.span" erp) irr)))
      (mv nil
          (make-rustc100-where-clause :has-where-token has-where-token
                                      :predicates predicates
                                      :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-where-predicate-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-where-predicatep))
    :parents nil
    (b* ((irr (irr-rustc100-where-predicate))
         ((unless (rv-struct-shape-p x
                                     "WherePredicate"
                                     '("attrs" "kind" "id" "span"
                                       "is_placeholder")))
          (mv (list :not-a "WherePredicate" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WherePredicate.attrs" erp) irr))
         ((mv erp kind)
          (rustc100-where-predicate-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WherePredicate.kind" erp) irr))
         ((unless (rv-left-out-p (rv-field 2 x) :node-id))
          (mv (list "WherePredicate.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 2 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "WherePredicate.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :false))
          (mv (list "WherePredicate.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 4 x)))
              irr)))
      (mv nil
          (make-rustc100-where-predicate :attrs attrs :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-where-predicate-kind-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-where-predicate-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-where-predicate-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "BoundPredicate")
             (b* (((unless (rv-tuple-shape-p x "BoundPredicate" 1))
                   (mv (list :not-a
                             "WherePredicateKind::BoundPredicate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-where-bound-predicate-from-export-tree (rv-arg
                                                                     0
                                                                     x)))
                  ((when erp)
                   (mv (cons "WherePredicateKind::BoundPredicate.a0" erp)
                       irr)))
               (mv nil
                   (make-rustc100-where-predicate-kind-bound-predicate
                    :a0 a0))))
            ((equal name "RegionPredicate")
             (b* (((unless (rv-tuple-shape-p x "RegionPredicate" 1))
                   (mv (list :not-a
                             "WherePredicateKind::RegionPredicate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-where-region-predicate-from-export-tree (rv-arg
                                                                      0
                                                                      x)))
                  ((when erp)
                   (mv (cons "WherePredicateKind::RegionPredicate.a0" erp)
                       irr)))
               (mv nil
                   (make-rustc100-where-predicate-kind-region-predicate
                    :a0 a0))))
            (t
             (mv (list :not-a "WherePredicateKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-where-bound-predicate-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-where-bound-predicatep))
    :parents nil
    (b* ((irr (irr-rustc100-where-bound-predicate))
         ((unless (rv-struct-shape-p x
                                     "WhereBoundPredicate"
                                     '("bound_generic_params" "bounded_ty"
                                       "bounds")))
          (mv (list :not-a "WhereBoundPredicate" (rv-tree-summary x)) irr))
         ((mv erp bound-generic-params)
          (rustc100-generic-param-list-from-export-tree (rv-field 0 x)))
         ((when erp)
          (mv (cons "WhereBoundPredicate.bound_generic_params" erp) irr))
         ((mv erp bounded-ty) (rustc100-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereBoundPredicate.bounded_ty" erp) irr))
         ((mv erp bounds)
          (rustc100-generic-bound-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "WhereBoundPredicate.bounds" erp) irr)))
      (mv nil
          (make-rustc100-where-bound-predicate
           :bound-generic-params bound-generic-params
           :bounded-ty bounded-ty
           :bounds bounds)))
    :measure (rustc-export-tree-count x))

  (define rustc100-where-region-predicate-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-where-region-predicatep))
    :parents nil
    (b* ((irr (irr-rustc100-where-region-predicate))
         ((unless (rv-struct-shape-p x
                                     "WhereRegionPredicate"
                                     '("lifetime" "bounds")))
          (mv (list :not-a "WhereRegionPredicate" (rv-tree-summary x)) irr))
         ((mv erp lifetime)
          (rustc100-lifetime-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WhereRegionPredicate.lifetime" erp) irr))
         ((mv erp bounds)
          (rustc100-generic-bound-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereRegionPredicate.bounds" erp) irr)))
      (mv nil
          (make-rustc100-where-region-predicate :lifetime lifetime
                                                :bounds bounds)))
    :measure (rustc-export-tree-count x))

  (define rustc100-fn-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-fnp))
    :parents nil
    (b* ((irr (irr-rustc100-fn))
         ((unless (rv-struct-shape-p x
                                     "Fn"
                                     '("defaultness" "ident" "generics" "sig"
                                       "contract" "define_opaque" "body"
                                       "eii_impl")))
          (mv (list :not-a "Fn" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc100-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Fn.defaultness" erp) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Fn.ident" erp) irr))
         ((mv erp generics)
          (rustc100-generics-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Fn.generics" erp) irr))
         ((mv erp sig) (rustc100-fn-sig-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Fn.sig" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :none))
          (mv (list "Fn.contract"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((unless (rv-left-out-p (rv-field 5 x) :none))
          (mv (list "Fn.define_opaque"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 5 x)))
              irr))
         ((mv erp body)
          (rustc100-block-option-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Fn.body" erp) irr))
         ((unless (rv-left-out-p (rv-field 7 x) :none))
          (mv (list "Fn.eii_impl"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 7 x)))
              irr)))
      (mv nil
          (make-rustc100-fn :defaultness defaultness
                            :ident ident
                            :generics generics
                            :sig sig
                            :body body)))
    :measure (rustc-export-tree-count x))

  (define rustc100-fn-sig-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-fn-sigp))
    :parents nil
    (b* ((irr (irr-rustc100-fn-sig))
         ((unless (rv-struct-shape-p x "FnSig" '("header" "decl" "span")))
          (mv (list :not-a "FnSig" (rv-tree-summary x)) irr))
         ((mv erp header) (rustc100-fn-header-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FnSig.header" erp) irr))
         ((mv erp decl) (rustc100-fn-decl-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "FnSig.decl" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "FnSig.span" erp) irr)))
      (mv nil (make-rustc100-fn-sig :header header :decl decl :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-fn-decl-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-fn-declp))
    :parents nil
    (b* ((irr (irr-rustc100-fn-decl))
         ((unless (rv-struct-shape-p x "FnDecl" '("inputs" "output")))
          (mv (list :not-a "FnDecl" (rv-tree-summary x)) irr))
         ((mv erp inputs)
          (rustc100-param-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FnDecl.inputs" erp) irr))
         ((mv erp output) (rustc100-fn-ret-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "FnDecl.output" erp) irr)))
      (mv nil (make-rustc100-fn-decl :inputs inputs :output output)))
    :measure (rustc-export-tree-count x))

  (define rustc100-param-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-paramp))
    :parents nil
    (b* ((irr (irr-rustc100-param))
         ((unless (rv-struct-shape-p x
                                     "Param"
                                     '("attrs" "ty" "pat" "id" "span"
                                       "is_placeholder")))
          (mv (list :not-a "Param" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Param.attrs" erp) irr))
         ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Param.ty" erp) irr))
         ((mv erp pat) (rustc100-pat-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Param.pat" erp) irr))
         ((unless (rv-left-out-p (rv-field 3 x) :node-id))
          (mv (list "Param.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 3 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Param.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 5 x) :false))
          (mv (list "Param.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 5 x)))
              irr)))
      (mv nil (make-rustc100-param :attrs attrs :ty ty :pat pat :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-fn-ret-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-fn-ret-typ))
    :parents nil
    (b* ((irr (irr-rustc100-fn-ret-ty))
         (name (rv-tree-name x)))
      (cond ((equal name "Default")
             (b* (((unless (rv-tuple-shape-p x "Default" 1))
                   (mv (list :not-a "FnRetTy::Default" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "FnRetTy::Default.a0" erp) irr)))
               (mv nil (make-rustc100-fn-ret-ty-default :a0 a0))))
            ((equal name "Ty")
             (b* (((unless (rv-tuple-shape-p x "Ty" 1))
                   (mv (list :not-a "FnRetTy::Ty" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "FnRetTy::Ty.a0" erp) irr)))
               (mv nil (make-rustc100-fn-ret-ty-ty :a0 a0))))
            (t (mv (list :not-a "FnRetTy" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-mod-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-mod-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-mod-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Loaded")
             (b* (((unless (rv-tuple-shape-p x "Loaded" 3))
                   (mv (list :not-a "ModKind::Loaded" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-item-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ModKind::Loaded.a0" erp) irr))
                  ((mv erp a1) (rustc100-inline-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ModKind::Loaded.a1" erp) irr))
                  ((mv erp a2)
                   (rustc100-mod-spans-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ModKind::Loaded.a2" erp) irr)))
               (mv nil (make-rustc100-mod-kind-loaded :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Unloaded")
             (if (rv-tuple-shape-p x "Unloaded" 0)
                 (mv nil (make-rustc100-mod-kind-unloaded))
               (mv (list :not-a "ModKind::Unloaded" (rv-tree-summary x)) irr)))
            (t (mv (list :not-a "ModKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-itemp))
    :parents nil
    (b* ((irr (irr-rustc100-item))
         ((unless (rv-struct-shape-p x
                                     "Item"
                                     '("attrs" "id" "span" "vis" "kind"
                                       "tokens")))
          (mv (list :not-a "Item<ItemKind>" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Item<ItemKind>.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Item<ItemKind>.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Item<ItemKind>.span" erp) irr))
         ((mv erp vis) (rustc100-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Item<ItemKind>.vis" erp) irr))
         ((mv erp kind) (rustc100-item-kind-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Item<ItemKind>.kind" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    5
                                                                    x)))
         ((when erp) (mv (cons "Item<ItemKind>.tokens" erp) irr)))
      (mv nil
          (make-rustc100-item :attrs attrs
                              :span span
                              :vis vis
                              :kind kind
                              :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-visibility-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-visibilityp))
    :parents nil
    (b* ((irr (irr-rustc100-visibility))
         ((unless (rv-struct-shape-p x "Visibility" '("kind" "span")))
          (mv (list :not-a "Visibility" (rv-tree-summary x)) irr))
         ((mv erp kind)
          (rustc100-visibility-kind-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Visibility.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Visibility.span" erp) irr)))
      (mv nil (make-rustc100-visibility :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-visibility-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-visibility-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-visibility-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Public")
             (if (rv-tuple-shape-p x "Public" 0)
                 (mv nil (make-rustc100-visibility-kind-public))
               (mv (list :not-a "VisibilityKind::Public" (rv-tree-summary x))
                   irr)))
            ((equal name "Restricted")
             (b* (((unless (rv-struct-shape-p x
                                              "Restricted"
                                              '("path" "id" "shorthand")))
                   (mv (list :not-a
                             "VisibilityKind::Restricted"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp path)
                   (rustc100-path-from-export-tree (rv-field 0 x)))
                  ((when erp)
                   (mv (cons "VisibilityKind::Restricted.path" erp) irr))
                  ((unless (rv-left-out-p (rv-field 1 x) :node-id))
                   (mv (list "VisibilityKind::Restricted.id"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-field 1 x)))
                       irr))
                  ((mv erp shorthand)
                   (rv-bool-from-export-tree (rv-field 2 x)))
                  ((when erp)
                   (mv (cons "VisibilityKind::Restricted.shorthand" erp) irr)))
               (mv nil
                   (make-rustc100-visibility-kind-restricted
                    :path path
                    :shorthand shorthand))))
            ((equal name "Inherited")
             (if (rv-tuple-shape-p x "Inherited" 0)
                 (mv nil (make-rustc100-visibility-kind-inherited))
               (mv (list :not-a
                         "VisibilityKind::Inherited"
                         (rv-tree-summary x))
                   irr)))
            (t (mv (list :not-a "VisibilityKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-foreign-mod-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-foreign-modp))
    :parents nil
    (b* ((irr (irr-rustc100-foreign-mod))
         ((unless (rv-struct-shape-p x
                                     "ForeignMod"
                                     '("extern_span" "safety" "abi" "items")))
          (mv (list :not-a "ForeignMod" (rv-tree-summary x)) irr))
         ((mv erp extern-span) (rustc100-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ForeignMod.extern_span" erp) irr))
         ((mv erp safety) (rustc100-safety-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ForeignMod.safety" erp) irr))
         ((mv erp abi)
          (rustc100-str-lit-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ForeignMod.abi" erp) irr))
         ((mv erp items)
          (rustc100-foreign-item-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ForeignMod.items" erp) irr)))
      (mv nil
          (make-rustc100-foreign-mod :extern-span extern-span
                                     :safety safety
                                     :abi abi
                                     :items items)))
    :measure (rustc-export-tree-count x))

  (define rustc100-foreign-item-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-foreign-item-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-foreign-item-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Static")
             (b* (((unless (rv-tuple-shape-p x "Static" 1))
                   (mv (list :not-a
                             "ForeignItemKind::Static"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-static-item-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "ForeignItemKind::Static.a0" erp) irr)))
               (mv nil (make-rustc100-foreign-item-kind-static :a0 a0))))
            ((equal name "Fn")
             (b* (((unless (rv-tuple-shape-p x "Fn" 1))
                   (mv (list :not-a "ForeignItemKind::Fn" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-fn-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ForeignItemKind::Fn.a0" erp) irr)))
               (mv nil (make-rustc100-foreign-item-kind-fn :a0 a0))))
            ((equal name "TyAlias")
             (b* (((unless (rv-tuple-shape-p x "TyAlias" 1))
                   (mv (list :not-a
                             "ForeignItemKind::TyAlias"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-ty-alias-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "ForeignItemKind::TyAlias.a0" erp) irr)))
               (mv nil (make-rustc100-foreign-item-kind-ty-alias :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a
                             "ForeignItemKind::MacCall"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "ForeignItemKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-foreign-item-kind-mac-call :a0 a0))))
            (t (mv (list :not-a "ForeignItemKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-ty-alias-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-ty-aliasp))
    :parents nil
    (b* ((irr (irr-rustc100-ty-alias))
         ((unless (rv-struct-shape-p x
                                     "TyAlias"
                                     '("defaultness" "ident" "generics"
                                       "after_where_clause" "bounds" "ty")))
          (mv (list :not-a "TyAlias" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc100-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "TyAlias.defaultness" erp) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "TyAlias.ident" erp) irr))
         ((mv erp generics)
          (rustc100-generics-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "TyAlias.generics" erp) irr))
         ((mv erp after-where-clause)
          (rustc100-where-clause-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "TyAlias.after_where_clause" erp) irr))
         ((mv erp bounds)
          (rustc100-generic-bound-list-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "TyAlias.bounds" erp) irr))
         ((mv erp ty) (rustc100-ty-option-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "TyAlias.ty" erp) irr)))
      (mv nil
          (make-rustc100-ty-alias :defaultness defaultness
                                  :ident ident
                                  :generics generics
                                  :after-where-clause after-where-clause
                                  :bounds bounds
                                  :ty ty)))
    :measure (rustc-export-tree-count x))

  (define rustc100-foreign-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-foreign-itemp))
    :parents nil
    (b* ((irr (irr-rustc100-foreign-item))
         ((unless (rv-struct-shape-p x
                                     "Item"
                                     '("attrs" "id" "span" "vis" "kind"
                                       "tokens")))
          (mv (list :not-a "Item<ForeignItemKind>" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Item<ForeignItemKind>.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.span" erp) irr))
         ((mv erp vis) (rustc100-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.vis" erp) irr))
         ((mv erp kind)
          (rustc100-foreign-item-kind-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.kind" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    5
                                                                    x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.tokens" erp) irr)))
      (mv nil
          (make-rustc100-foreign-item :attrs attrs
                                      :span span
                                      :vis vis
                                      :kind kind
                                      :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-enum-def-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-enum-defp))
    :parents nil
    (b* ((irr (irr-rustc100-enum-def))
         ((unless (rv-struct-shape-p x "EnumDef" '("variants")))
          (mv (list :not-a "EnumDef" (rv-tree-summary x)) irr))
         ((mv erp variants)
          (rustc100-variant-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "EnumDef.variants" erp) irr)))
      (mv nil (make-rustc100-enum-def :variants variants)))
    :measure (rustc-export-tree-count x))

  (define rustc100-variant-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-variantp))
    :parents nil
    (b* ((irr (irr-rustc100-variant))
         ((unless (rv-struct-shape-p x
                                     "Variant"
                                     '("attrs" "id" "span" "vis" "ident" "data"
                                       "disr_expr" "is_placeholder")))
          (mv (list :not-a "Variant" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Variant.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Variant.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Variant.span" erp) irr))
         ((mv erp vis) (rustc100-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Variant.vis" erp) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Variant.ident" erp) irr))
         ((mv erp data)
          (rustc100-variant-data-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Variant.data" erp) irr))
         ((mv erp disr-expr)
          (rustc100-anon-const-option-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Variant.disr_expr" erp) irr))
         ((unless (rv-left-out-p (rv-field 7 x) :false))
          (mv (list "Variant.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 7 x)))
              irr)))
      (mv nil
          (make-rustc100-variant :attrs attrs
                                 :span span
                                 :vis vis
                                 :ident ident
                                 :data data
                                 :disr-expr disr-expr)))
    :measure (rustc-export-tree-count x))

  (define rustc100-variant-data-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-variant-datap))
    :parents nil
    (b* ((irr (irr-rustc100-variant-data))
         (name (rv-tree-name x)))
      (cond ((equal name "Struct")
             (b* (((unless (rv-struct-shape-p x
                                              "Struct"
                                              '("fields" "recovered")))
                   (mv (list :not-a "VariantData::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp fields)
                   (rustc100-field-def-list-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "VariantData::Struct.fields" erp) irr))
                  ((unless (rv-left-out-p (rv-field 1 x) :no))
                   (mv (list "VariantData::Struct.recovered"
                             :left-out-field-differs
                             :no
                             (rv-tree-summary (rv-field 1 x)))
                       irr)))
               (mv nil (make-rustc100-variant-data-struct :fields fields))))
            ((equal name "Tuple")
             (b* (((unless (rv-tuple-shape-p x "Tuple" 2))
                   (mv (list :not-a "VariantData::Tuple" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-field-def-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "VariantData::Tuple.a0" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 1 x) :node-id))
                   (mv (list "VariantData::Tuple.a1"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-arg 1 x)))
                       irr)))
               (mv nil (make-rustc100-variant-data-tuple :a0 a0))))
            ((equal name "Unit")
             (b* (((unless (rv-tuple-shape-p x "Unit" 1))
                   (mv (list :not-a "VariantData::Unit" (rv-tree-summary x))
                       irr))
                  ((unless (rv-left-out-p (rv-arg 0 x) :node-id))
                   (mv (list "VariantData::Unit.a0"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-arg 0 x)))
                       irr)))
               (mv nil (make-rustc100-variant-data-unit))))
            (t (mv (list :not-a "VariantData" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-field-def-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-field-defp))
    :parents nil
    (b* ((irr (irr-rustc100-field-def))
         ((unless (rv-struct-shape-p x
                                     "FieldDef"
                                     '("attrs" "id" "span" "vis" "extras"
                                       "ident" "ty" "is_placeholder")))
          (mv (list :not-a "FieldDef" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FieldDef.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "FieldDef.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "FieldDef.span" erp) irr))
         ((mv erp vis) (rustc100-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "FieldDef.vis" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :none))
          (mv (list "FieldDef.extras"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((mv erp ident)
          (rustc100-ident-option-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "FieldDef.ident" erp) irr))
         ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "FieldDef.ty" erp) irr))
         ((unless (rv-left-out-p (rv-field 7 x) :false))
          (mv (list "FieldDef.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 7 x)))
              irr)))
      (mv nil
          (make-rustc100-field-def :attrs attrs
                                   :span span
                                   :vis vis
                                   :ident ident
                                   :ty ty)))
    :measure (rustc-export-tree-count x))

  (define rustc100-trait-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-traitp))
    :parents nil
    (b* ((irr (irr-rustc100-trait))
         ((unless (rv-struct-shape-p x
                                     "Trait"
                                     '("impl_restriction" "constness" "safety"
                                       "is_auto" "ident" "generics" "bounds"
                                       "items")))
          (mv (list :not-a "Trait" (rv-tree-summary x)) irr))
         ((mv erp impl-restriction)
          (rustc100-impl-restriction-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Trait.impl_restriction" erp) irr))
         ((mv erp constness) (rustc100-const-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Trait.constness" erp) irr))
         ((mv erp safety) (rustc100-safety-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Trait.safety" erp) irr))
         ((mv erp is-auto) (rustc100-is-auto-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Trait.is_auto" erp) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Trait.ident" erp) irr))
         ((mv erp generics)
          (rustc100-generics-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Trait.generics" erp) irr))
         ((mv erp bounds)
          (rustc100-generic-bound-list-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Trait.bounds" erp) irr))
         ((mv erp items)
          (rustc100-assoc-item-list-from-export-tree (rv-field 7 x)))
         ((when erp) (mv (cons "Trait.items" erp) irr)))
      (mv nil
          (make-rustc100-trait :impl-restriction impl-restriction
                               :constness constness
                               :safety safety
                               :is-auto is-auto
                               :ident ident
                               :generics generics
                               :bounds bounds
                               :items items)))
    :measure (rustc-export-tree-count x))

  (define rustc100-assoc-item-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-assoc-item-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-assoc-item-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "AssocItemKind::Const" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-const-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::Const.a0" erp) irr)))
               (mv nil (make-rustc100-assoc-item-kind-const :a0 a0))))
            ((equal name "Fn")
             (b* (((unless (rv-tuple-shape-p x "Fn" 1))
                   (mv (list :not-a "AssocItemKind::Fn" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-fn-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::Fn.a0" erp) irr)))
               (mv nil (make-rustc100-assoc-item-kind-fn :a0 a0))))
            ((equal name "Type")
             (b* (((unless (rv-tuple-shape-p x "Type" 1))
                   (mv (list :not-a "AssocItemKind::Type" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-ty-alias-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::Type.a0" erp) irr)))
               (mv nil (make-rustc100-assoc-item-kind-type :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a
                             "AssocItemKind::MacCall"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc100-assoc-item-kind-mac-call :a0 a0))))
            ((member-equal name '("Delegation" "DelegationMac"))
             (mv (list :left-out-variant "AssocItemKind" name) irr))
            (t (mv (list :not-a "AssocItemKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-assoc-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-assoc-itemp))
    :parents nil
    (b* ((irr (irr-rustc100-assoc-item))
         ((unless (rv-struct-shape-p x
                                     "Item"
                                     '("attrs" "id" "span" "vis" "kind"
                                       "tokens")))
          (mv (list :not-a "Item<AssocItemKind>" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Item<AssocItemKind>.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.span" erp) irr))
         ((mv erp vis) (rustc100-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.vis" erp) irr))
         ((mv erp kind)
          (rustc100-assoc-item-kind-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.kind" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    5
                                                                    x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.tokens" erp) irr)))
      (mv nil
          (make-rustc100-assoc-item :attrs attrs
                                    :span span
                                    :vis vis
                                    :kind kind
                                    :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-impl-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-implp))
    :parents nil
    (b* ((irr (irr-rustc100-impl))
         ((unless (rv-struct-shape-p x
                                     "Impl"
                                     '("generics" "constness" "of_trait"
                                       "self_ty" "items")))
          (mv (list :not-a "Impl" (rv-tree-summary x)) irr))
         ((mv erp generics)
          (rustc100-generics-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Impl.generics" erp) irr))
         ((mv erp constness) (rustc100-const-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Impl.constness" erp) irr))
         ((mv erp of-trait)
          (rustc100-trait-impl-header-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Impl.of_trait" erp) irr))
         ((mv erp self-ty) (rustc100-ty-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Impl.self_ty" erp) irr))
         ((mv erp items)
          (rustc100-assoc-item-list-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Impl.items" erp) irr)))
      (mv nil
          (make-rustc100-impl :generics generics
                              :constness constness
                              :of-trait of-trait
                              :self-ty self-ty
                              :items items)))
    :measure (rustc-export-tree-count x))

  (define rustc100-trait-impl-header-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-trait-impl-headerp))
    :parents nil
    (b* ((irr (irr-rustc100-trait-impl-header))
         ((unless (rv-struct-shape-p x
                                     "TraitImplHeader"
                                     '("defaultness" "safety" "polarity"
                                       "trait_ref")))
          (mv (list :not-a "TraitImplHeader" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc100-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "TraitImplHeader.defaultness" erp) irr))
         ((mv erp safety) (rustc100-safety-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "TraitImplHeader.safety" erp) irr))
         ((mv erp polarity)
          (rustc100-impl-polarity-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "TraitImplHeader.polarity" erp) irr))
         ((mv erp trait-ref)
          (rustc100-trait-ref-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "TraitImplHeader.trait_ref" erp) irr)))
      (mv nil
          (make-rustc100-trait-impl-header :defaultness defaultness
                                           :safety safety
                                           :polarity polarity
                                           :trait-ref trait-ref)))
    :measure (rustc-export-tree-count x))

  (define rustc100-mac-call-stmt-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-mac-call-stmtp))
    :parents nil
    (b* ((irr (irr-rustc100-mac-call-stmt))
         ((unless (rv-struct-shape-p x
                                     "MacCallStmt"
                                     '("mac" "style" "attrs" "tokens")))
          (mv (list :not-a "MacCallStmt" (rv-tree-summary x)) irr))
         ((mv erp mac) (rustc100-mac-call-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MacCallStmt.mac" erp) irr))
         ((mv erp style)
          (rustc100-mac-stmt-style-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MacCallStmt.style" erp) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "MacCallStmt.attrs" erp) irr))
         ((mv erp tokens)
          (rustc100-lazy-attr-token-stream-option-from-export-tree (rv-field
                                                                    3
                                                                    x)))
         ((when erp) (mv (cons "MacCallStmt.tokens" erp) irr)))
      (mv nil
          (make-rustc100-mac-call-stmt :mac mac
                                       :style style
                                       :attrs attrs
                                       :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc100-for-loop-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-for-loopp))
    :parents nil
    (b* ((irr (irr-rustc100-for-loop))
         ((unless (rv-struct-shape-p x
                                     "ForLoop"
                                     '("pat" "iter" "body" "label" "kind")))
          (mv (list :not-a "ForLoop" (rv-tree-summary x)) irr))
         ((mv erp pat) (rustc100-pat-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ForLoop.pat" erp) irr))
         ((mv erp iter) (rustc100-expr-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ForLoop.iter" erp) irr))
         ((mv erp body) (rustc100-block-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ForLoop.body" erp) irr))
         ((mv erp label)
          (rustc100-label-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ForLoop.label" erp) irr))
         ((mv erp kind)
          (rustc100-for-loop-kind-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "ForLoop.kind" erp) irr)))
      (mv nil
          (make-rustc100-for-loop :pat pat
                                  :iter iter
                                  :body body
                                  :label label
                                  :kind kind)))
    :measure (rustc-export-tree-count x))

  (define rustc100-arm-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-armp))
    :parents nil
    (b* ((irr (irr-rustc100-arm))
         ((unless (rv-struct-shape-p x
                                     "Arm"
                                     '("attrs" "pat" "guard" "body" "span" "id"
                                       "is_placeholder")))
          (mv (list :not-a "Arm" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Arm.attrs" erp) irr))
         ((mv erp pat) (rustc100-pat-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Arm.pat" erp) irr))
         ((mv erp guard)
          (rustc100-guard-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Arm.guard" erp) irr))
         ((mv erp body) (rustc100-expr-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Arm.body" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Arm.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 5 x) :node-id))
          (mv (list "Arm.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 5 x)))
              irr))
         ((unless (rv-left-out-p (rv-field 6 x) :false))
          (mv (list "Arm.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 6 x)))
              irr)))
      (mv nil
          (make-rustc100-arm :attrs attrs
                             :pat pat
                             :guard guard
                             :body body
                             :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-guard-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-guardp))
    :parents nil
    (b* ((irr (irr-rustc100-guard))
         ((unless (rv-struct-shape-p x
                                     "Guard"
                                     '("cond" "span_with_leading_if")))
          (mv (list :not-a "Guard" (rv-tree-summary x)) irr))
         ((mv erp cond) (rustc100-expr-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Guard.cond" erp) irr))
         ((mv erp span-with-leading-if)
          (rustc100-span-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Guard.span_with_leading_if" erp) irr)))
      (mv nil
          (make-rustc100-guard :cond cond
                               :span-with-leading-if span-with-leading-if)))
    :measure (rustc-export-tree-count x))

  (define rustc100-closure-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-closurep))
    :parents nil
    (b* ((irr (irr-rustc100-closure))
         ((unless (rv-struct-shape-p x
                                     "Closure"
                                     '("binder" "capture_clause" "constness"
                                       "coroutine_marker" "movability"
                                       "fn_decl" "body" "fn_decl_span"
                                       "fn_arg_span")))
          (mv (list :not-a "Closure" (rv-tree-summary x)) irr))
         ((mv erp binder)
          (rustc100-closure-binder-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Closure.binder" erp) irr))
         ((mv erp capture-clause)
          (rustc100-capture-by-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Closure.capture_clause" erp) irr))
         ((mv erp constness) (rustc100-const-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Closure.constness" erp) irr))
         ((mv erp coroutine-marker)
          (rustc100-coroutine-marker-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Closure.coroutine_marker" erp) irr))
         ((mv erp movability)
          (rustc100-movability-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Closure.movability" erp) irr))
         ((mv erp fn-decl) (rustc100-fn-decl-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Closure.fn_decl" erp) irr))
         ((mv erp body) (rustc100-expr-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Closure.body" erp) irr))
         ((mv erp fn-decl-span)
          (rustc100-span-from-export-tree (rv-field 7 x)))
         ((when erp) (mv (cons "Closure.fn_decl_span" erp) irr))
         ((mv erp fn-arg-span) (rustc100-span-from-export-tree (rv-field 8 x)))
         ((when erp) (mv (cons "Closure.fn_arg_span" erp) irr)))
      (mv nil
          (make-rustc100-closure :binder binder
                                 :capture-clause capture-clause
                                 :constness constness
                                 :coroutine-marker coroutine-marker
                                 :movability movability
                                 :fn-decl fn-decl
                                 :body body
                                 :fn-decl-span fn-decl-span
                                 :fn-arg-span fn-arg-span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-struct-expr-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-struct-exprp))
    :parents nil
    (b* ((irr (irr-rustc100-struct-expr))
         ((unless (rv-struct-shape-p x
                                     "StructExpr"
                                     '("qself" "path" "fields" "rest")))
          (mv (list :not-a "StructExpr" (rv-tree-summary x)) irr))
         ((mv erp qself)
          (rustc100-q-self-option-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "StructExpr.qself" erp) irr))
         ((mv erp path) (rustc100-path-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "StructExpr.path" erp) irr))
         ((mv erp fields)
          (rustc100-expr-field-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "StructExpr.fields" erp) irr))
         ((mv erp rest) (rustc100-struct-rest-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "StructExpr.rest" erp) irr)))
      (mv nil
          (make-rustc100-struct-expr :qself qself
                                     :path path
                                     :fields fields
                                     :rest rest)))
    :measure (rustc-export-tree-count x))

  (define rustc100-expr-field-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-expr-fieldp))
    :parents nil
    (b* ((irr (irr-rustc100-expr-field))
         ((unless (rv-struct-shape-p x
                                     "ExprField"
                                     '("attrs" "id" "span" "ident" "expr"
                                       "is_shorthand" "is_placeholder")))
          (mv (list :not-a "ExprField" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc100-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ExprField.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "ExprField.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ExprField.span" erp) irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ExprField.ident" erp) irr))
         ((mv erp expr) (rustc100-expr-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "ExprField.expr" erp) irr))
         ((mv erp is-shorthand) (rv-bool-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "ExprField.is_shorthand" erp) irr))
         ((unless (rv-left-out-p (rv-field 6 x) :false))
          (mv (list "ExprField.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 6 x)))
              irr)))
      (mv nil
          (make-rustc100-expr-field :attrs attrs
                                    :span span
                                    :ident ident
                                    :expr expr
                                    :is-shorthand is-shorthand)))
    :measure (rustc-export-tree-count x))

  (define rustc100-struct-rest-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-struct-restp))
    :parents nil
    (b* ((irr (irr-rustc100-struct-rest))
         (name (rv-tree-name x)))
      (cond ((equal name "Base")
             (b* (((unless (rv-tuple-shape-p x "Base" 1))
                   (mv (list :not-a "StructRest::Base" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StructRest::Base.a0" erp) irr)))
               (mv nil (make-rustc100-struct-rest-base :a0 a0))))
            ((equal name "Rest")
             (b* (((unless (rv-tuple-shape-p x "Rest" 1))
                   (mv (list :not-a "StructRest::Rest" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc100-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StructRest::Rest.a0" erp) irr)))
               (mv nil (make-rustc100-struct-rest-rest :a0 a0))))
            ((equal name "None")
             (if (rv-tuple-shape-p x "None" 0)
                 (mv nil (make-rustc100-struct-rest-none))
               (mv (list :not-a "StructRest::None" (rv-tree-summary x)) irr)))
            ((member-equal name '("NoneWithError"))
             (mv (list :left-out-variant "StructRest" name) irr))
            (t (mv (list :not-a "StructRest" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-mut-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-mut-typ))
    :parents nil
    (b* ((irr (irr-rustc100-mut-ty))
         ((unless (rv-struct-shape-p x "MutTy" '("ty" "mutbl")))
          (mv (list :not-a "MutTy" (rv-tree-summary x)) irr))
         ((mv erp ty) (rustc100-ty-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MutTy.ty" erp) irr))
         ((mv erp mutbl) (rustc100-mutability-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MutTy.mutbl" erp) irr)))
      (mv nil (make-rustc100-mut-ty :ty ty :mutbl mutbl)))
    :measure (rustc-export-tree-count x))

  (define rustc100-fn-ptr-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-fn-ptr-typ))
    :parents nil
    (b* ((irr (irr-rustc100-fn-ptr-ty))
         ((unless (rv-struct-shape-p x
                                     "FnPtrTy"
                                     '("safety" "ext" "generic_params" "decl"
                                       "decl_span")))
          (mv (list :not-a "FnPtrTy" (rv-tree-summary x)) irr))
         ((mv erp safety) (rustc100-safety-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FnPtrTy.safety" erp) irr))
         ((mv erp ext) (rustc100-extern-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "FnPtrTy.ext" erp) irr))
         ((mv erp generic-params)
          (rustc100-generic-param-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "FnPtrTy.generic_params" erp) irr))
         ((mv erp decl) (rustc100-fn-decl-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "FnPtrTy.decl" erp) irr))
         ((mv erp decl-span) (rustc100-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "FnPtrTy.decl_span" erp) irr)))
      (mv nil
          (make-rustc100-fn-ptr-ty :safety safety
                                   :ext ext
                                   :generic-params generic-params
                                   :decl decl
                                   :decl-span decl-span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-assoc-item-constraint-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-assoc-item-constraintp))
    :parents nil
    (b* ((irr (irr-rustc100-assoc-item-constraint))
         ((unless (rv-struct-shape-p x
                                     "AssocItemConstraint"
                                     '("id" "ident" "gen_args" "kind" "span")))
          (mv (list :not-a "AssocItemConstraint" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "AssocItemConstraint.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp ident) (rustc100-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AssocItemConstraint.ident" erp) irr))
         ((mv erp gen-args)
          (rustc100-generic-args-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "AssocItemConstraint.gen_args" erp) irr))
         ((mv erp kind)
          (rustc100-assoc-item-constraint-kind-from-export-tree (rv-field 3
                                                                          x)))
         ((when erp) (mv (cons "AssocItemConstraint.kind" erp) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "AssocItemConstraint.span" erp) irr)))
      (mv nil
          (make-rustc100-assoc-item-constraint :ident ident
                                               :gen-args gen-args
                                               :kind kind
                                               :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc100-assoc-item-constraint-kind-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-assoc-item-constraint-kindp))
    :parents nil
    (b* ((irr (irr-rustc100-assoc-item-constraint-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Equality")
             (b* (((unless (rv-struct-shape-p x "Equality" '("term")))
                   (mv (list :not-a
                             "AssocItemConstraintKind::Equality"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp term)
                   (rustc100-term-from-export-tree (rv-field 0 x)))
                  ((when erp)
                   (mv (cons "AssocItemConstraintKind::Equality.term" erp)
                       irr)))
               (mv nil
                   (make-rustc100-assoc-item-constraint-kind-equality
                    :term term))))
            ((equal name "Bound")
             (b* (((unless (rv-struct-shape-p x "Bound" '("bounds")))
                   (mv (list :not-a
                             "AssocItemConstraintKind::Bound"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp bounds)
                   (rustc100-generic-bound-list-from-export-tree (rv-field 0
                                                                           x)))
                  ((when erp)
                   (mv (cons "AssocItemConstraintKind::Bound.bounds" erp)
                       irr)))
               (mv nil
                   (make-rustc100-assoc-item-constraint-kind-bound
                    :bounds bounds))))
            (t
             (mv (list :not-a "AssocItemConstraintKind" (rv-tree-summary x))
                 irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-term-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-termp))
    :parents nil
    (b* ((irr (irr-rustc100-term))
         (name (rv-tree-name x)))
      (cond ((equal name "Ty")
             (b* (((unless (rv-tuple-shape-p x "Ty" 1))
                   (mv (list :not-a "Term::Ty" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc100-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "Term::Ty.a0" erp) irr)))
               (mv nil (make-rustc100-term-ty :a0 a0))))
            ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "Term::Const" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc100-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "Term::Const.a0" erp) irr)))
               (mv nil (make-rustc100-term-const :a0 a0))))
            (t (mv (list :not-a "Term" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-parenthesized-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-parenthesized-argsp))
    :parents nil
    (b* ((irr (irr-rustc100-parenthesized-args))
         ((unless (rv-struct-shape-p x
                                     "ParenthesizedArgs"
                                     '("span" "inputs" "inputs_span"
                                       "output")))
          (mv (list :not-a "ParenthesizedArgs" (rv-tree-summary x)) irr))
         ((mv erp span) (rustc100-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.span" erp) irr))
         ((mv erp inputs)
          (rustc100-param-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.inputs" erp) irr))
         ((mv erp inputs-span) (rustc100-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.inputs_span" erp) irr))
         ((mv erp output) (rustc100-fn-ret-ty-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.output" erp) irr)))
      (mv nil
          (make-rustc100-parenthesized-args :span span
                                            :inputs inputs
                                            :inputs-span inputs-span
                                            :output output)))
    :measure (rustc-export-tree-count x))

  (define rustc100-attr-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attr-argsp))
    :parents nil
    (b* ((irr (irr-rustc100-attr-args))
         (name (rv-tree-name x)))
      (cond ((equal name "Empty")
             (if (rv-tuple-shape-p x "Empty" 0)
                 (mv nil (make-rustc100-attr-args-empty))
               (mv (list :not-a "AttrArgs::Empty" (rv-tree-summary x)) irr)))
            ((equal name "Delimited")
             (b* (((unless (rv-tuple-shape-p x "Delimited" 1))
                   (mv (list :not-a "AttrArgs::Delimited" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc100-delim-args-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrArgs::Delimited.a0" erp) irr)))
               (mv nil (make-rustc100-attr-args-delimited :a0 a0))))
            ((equal name "Eq")
             (b* (((unless (rv-struct-shape-p x "Eq" '("eq_span" "expr")))
                   (mv (list :not-a "AttrArgs::Eq" (rv-tree-summary x)) irr))
                  ((mv erp eq-span)
                   (rustc100-span-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "AttrArgs::Eq.eq_span" erp) irr))
                  ((mv erp expr)
                   (rustc100-expr-from-export-tree (rv-field 1 x)))
                  ((when erp) (mv (cons "AttrArgs::Eq.expr" erp) irr)))
               (mv nil
                   (make-rustc100-attr-args-eq :eq-span eq-span :expr expr))))
            (t (mv (list :not-a "AttrArgs" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc100-attribute-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-attribute-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-attribute-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-attribute-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-attribute-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attribute-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-attribute-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-item-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-item-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-item-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-item-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-item-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-item-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-item-list-from-export-trees (rustc-export-tree-seq->elements
                                               x)
                                              0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-lazy-attr-token-stream-option-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-lazy-attr-token-stream-optionp))
    :parents nil
    (b* ((irr (rustc100-lazy-attr-token-stream-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value)
          (rustc100-lazy-attr-token-stream-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-lazy-attr-token-stream-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-path-segment-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-path-segment-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-path-segment-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-path-segment-list-from-export-trees (cdr xs)
                                                        (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-path-segment-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-path-segment-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-path-segment-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-args-option-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-args-optionp))
    :parents nil
    (b* ((irr (rustc100-generic-args-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-generic-args-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-generic-args-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-angle-bracketed-arg-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-angle-bracketed-arg-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem)
          (rustc100-angle-bracketed-arg-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-angle-bracketed-arg-list-from-export-trees (cdr xs)
                                                               (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-angle-bracketed-arg-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-angle-bracketed-arg-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-angle-bracketed-arg-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-ty-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-ty-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-ty-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-ty-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-ty-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-ty-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-ty-list-from-export-trees (rustc-export-tree-seq->elements x)
                                            0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-q-self-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-q-self-optionp))
    :parents nil
    (b* ((irr (rustc100-q-self-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-q-self-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-q-self-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-bound-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-generic-bound-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-generic-bound-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-generic-bound-list-from-export-trees (cdr xs)
                                                         (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-generic-bound-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-bound-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-generic-bound-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-expr-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-expr-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-expr-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-expr-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-expr-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-expr-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-expr-list-from-export-trees (rustc-export-tree-seq->elements
                                               x)
                                              0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-expr-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-expr-optionp))
    :parents nil
    (b* ((irr (rustc100-expr-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-expr-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-expr-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-arm-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-arm-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-arm-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-arm-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-arm-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-arm-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-arm-list-from-export-trees (rustc-export-tree-seq->elements
                                              x)
                                             0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-pat-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-pat-optionp))
    :parents nil
    (b* ((irr (rustc100-pat-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-pat-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-pat-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-pat-field-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-pat-field-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-pat-field-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-pat-field-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-pat-field-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-pat-field-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-pat-field-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-pat-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-pat-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-pat-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-pat-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-pat-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-pat-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-pat-list-from-export-trees (rustc-export-tree-seq->elements
                                              x)
                                             0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-stmt-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-stmt-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-stmt-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-stmt-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-stmt-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-stmt-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-stmt-list-from-export-trees (rustc-export-tree-seq->elements
                                               x)
                                              0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-ty-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-ty-optionp))
    :parents nil
    (b* ((irr (rustc100-ty-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-ty-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-ty-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-attr-token-tree-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-attr-token-tree-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-attr-token-tree-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-attr-token-tree-list-from-export-trees (cdr xs)
                                                           (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-attr-token-tree-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-attr-token-tree-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-attr-token-tree-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-use-tree-and-id-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-use-tree-and-id-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-use-tree-and-id-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-use-tree-and-id-list-from-export-trees (cdr xs)
                                                           (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-use-tree-and-id-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-use-tree-and-id-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-use-tree-and-id-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-generic-param-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-generic-param-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-generic-param-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-generic-param-list-from-export-trees (cdr xs)
                                                         (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-generic-param-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-generic-param-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-generic-param-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-precise-capturing-arg-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-precise-capturing-arg-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem)
          (rustc100-precise-capturing-arg-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-precise-capturing-arg-list-from-export-trees (cdr xs)
                                                                 (1+ (lnfix
                                                                      i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-precise-capturing-arg-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-precise-capturing-arg-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-precise-capturing-arg-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-anon-const-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-anon-const-optionp))
    :parents nil
    (b* ((irr (rustc100-anon-const-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-anon-const-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-anon-const-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-where-predicate-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-where-predicate-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-where-predicate-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-where-predicate-list-from-export-trees (cdr xs)
                                                           (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-where-predicate-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-where-predicate-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-where-predicate-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-block-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-block-optionp))
    :parents nil
    (b* ((irr (rustc100-block-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-block-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-block-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-param-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-param-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-param-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-param-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-param-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-param-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-param-list-from-export-trees (rustc-export-tree-seq->elements
                                                x)
                                               0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-foreign-item-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-foreign-item-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-foreign-item-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-foreign-item-list-from-export-trees (cdr xs)
                                                        (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-foreign-item-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-foreign-item-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-foreign-item-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-variant-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-variant-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-variant-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-variant-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-variant-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-variant-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-variant-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-field-def-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-field-def-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-field-def-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-field-def-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-field-def-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-field-def-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-field-def-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-assoc-item-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-assoc-item-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-assoc-item-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-assoc-item-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-assoc-item-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-assoc-item-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-assoc-item-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc100-trait-impl-header-option-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc100-trait-impl-header-optionp))
    :parents nil
    (b* ((irr (rustc100-trait-impl-header-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value)
          (rustc100-trait-impl-header-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-trait-impl-header-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-guard-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-guard-optionp))
    :parents nil
    (b* ((irr (rustc100-guard-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc100-guard-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc100-guard-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc100-expr-field-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc100-expr-field-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc100-expr-field-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc100-expr-field-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc100-expr-field-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc100-expr-field-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc100-expr-field-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc100-crate-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc100-cratep))
  :parents nil
  (b* ((irr (irr-rustc100-crate))
       ((unless (rv-struct-shape-p x
                                   "Crate"
                                   '("id" "attrs" "items" "spans"
                                     "is_placeholder")))
        (mv (list :not-a "Crate" (rv-tree-summary x)) irr))
       ((unless (rv-left-out-p (rv-field 0 x) :node-id))
        (mv (list "Crate.id"
                  :left-out-field-differs
                  :node-id
                  (rv-tree-summary (rv-field 0 x)))
            irr))
       ((mv erp attrs)
        (rustc100-attribute-list-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Crate.attrs" erp) irr))
       ((mv erp items) (rustc100-item-list-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "Crate.items" erp) irr))
       ((mv erp spans) (rustc100-mod-spans-from-export-tree (rv-field 3 x)))
       ((when erp) (mv (cons "Crate.spans" erp) irr))
       ((unless (rv-left-out-p (rv-field 4 x) :false))
        (mv (list "Crate.is_placeholder"
                  :left-out-field-differs
                  :false
                  (rv-tree-summary (rv-field 4 x)))
            irr)))
    (mv nil (make-rustc100-crate :attrs attrs :items items :spans spans))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Checks on small trees, written as rustc-ast-driver writes them:
; the error of the conversion, or nil
; (see rv-conversion-error in rustc-tree.lisp).

; The path segment f of x.f(1).
(assert-event
 (null (rv-conversion-error
        rustc100-path-segment-from-export-tree
        (:s "PathSegment"
         ("ident" (:ident "f" (:span 11 12)))
         ("id" (:node-id 4294967040))
         ("args" (:t "None"))))))

; A node id other than the one that the parser gives every node.
(assert-event
 (equal (rv-conversion-error
         rustc100-path-segment-from-export-tree
         (:s "PathSegment"
          ("ident" (:ident "f" (:span 11 12)))
          ("id" (:node-id 5))
          ("args" (:t "None"))))
        (list "PathSegment.id" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 5))))

; The fields in another order.
(assert-event
 (equal (rv-conversion-error
         rustc100-path-segment-from-export-tree
         (:s "PathSegment"
          ("id" (:node-id 4294967040))
          ("ident" (:ident "f" (:span 11 12)))
          ("args" (:t "None"))))
        '(:not-a "PathSegment"
                 (:struct "PathSegment" ("id" "ident" "args")))))

; A variant that rustc does not have, and one that the fixtypes leave out.
(assert-event
 (equal (rv-conversion-error rustc100-expr-kind-from-export-tree (:t "Foo"))
        '(:not-a "ExprKind" (:tuple "Foo" 0))))

(assert-event
 (equal (rv-conversion-error
         rustc100-expr-kind-from-export-tree
         (:t "TryBlock" (:int 0)))
        '(:left-out-variant "ExprKind" "TryBlock")))

; An option without its value, and a variant without arguments.
(assert-event
 (equal (rv-conversion-error
         rustc100-generic-args-option-from-export-tree
         (:t "Some"))
        '(:not-a "Option" (:tuple "Some" 0))))

(assert-event
 (null (rv-conversion-error rustc100-spacing-from-export-tree (:t "Alone"))))

; Two nested items of a use declaration, each a use tree (a glob) with a
; node id; the second has another node id, which the error places
; in the second element of the list.
(assert-event
 (equal (rv-conversion-error
         rustc100-use-tree-and-id-list-from-export-tree
         (:l (:s "UseTreeAndId"
              ("inner" (:s "UseTree"
                        ("prefix" (:s "Path"
                                   ("span" (:span 4 4))
                                   ("segments" (:l))))
                        ("kind" (:t "Glob" (:span 4 5)))))
              ("id" (:node-id 4294967040)))
             (:s "UseTreeAndId"
              ("inner" (:s "UseTree"
                        ("prefix" (:s "Path"
                                   ("span" (:span 7 7))
                                   ("segments" (:l))))
                        ("kind" (:t "Glob" (:span 7 8)))))
              ("id" (:node-id 7)))))
        (list 1 "UseTreeAndId.id" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 7))))
