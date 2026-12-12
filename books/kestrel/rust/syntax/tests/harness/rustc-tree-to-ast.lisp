; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc 1.87.0
; by the script gen_rustc_ast.py in this directory: it is not edited by hand.

(in-package "RUST$")

(include-book "rustc-tree")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

; The tree that rustc-ast-driver writes of a source file
; (rustc-export-tree, in rustc-tree.lisp), turned into a value
; of the fixtypes that mirror the syntax tree of rustc's parser
; (rustc-abstract-syntax-trees.lisp).
; For each fixtype there is a function from a tree to a value of it,
; such as rustc-expr-from-export-tree for rustc-expr.
; It returns nil and the value, or an error and an irrelevant value.
; An error is the places on the way to what is wrong, from the outside in
; (a field, as "Expr.kind", or a position in a list),
; then a keyword that says what is wrong:
; :not-a, with what the tree should be and what it is;
; :left-out-field-differs, for a field that the fixtypes leave out
; and that does not have the value that it always has
; (see *rustc-dropped-fields*);
; or :left-out-variant, for a variant that the fixtypes leave out
; (see *rustc-omitted-variants*).
;
; Want to have: a generator in kestrel/fty, the inverse of fty::defmake-self,
; that would define such functions from the fixtypes alone,
; for constructor forms such as (make-rustc-expr :kind ... :span ...),
; with the theorem that fty::defmake-self inverts them
; (see the documentation of gen_rustc_ast.py).
;
; The functions are not in the manual (:parents nil):
; they are tools for testing, not part of the library.

(acl2::controlled-configuration :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The shape of a tree: a struct with a name and fields of these names,
; in this order, or a tuple with a name and this many arguments.

(define rv-tree-name ((x rustc-export-treep))
  :returns (name stringp)
  :parents nil
  (rustc-export-tree-case x
    :struct x.name
    :tuple x.name
    :otherwise ""))

(define rv-field-names-p ((fields rustc-export-field-listp) names)
  :returns (yes/no booleanp)
  :parents nil
  (if (endp fields)
      (atom names)
    (and (consp names)
         (equal (rustc-export-field->name (car fields)) (car names))
         (rv-field-names-p (cdr fields) (cdr names))))
  :measure (rustc-export-field-list-count fields))

(define rv-struct-shape-p ((x rustc-export-treep) (name stringp) field-names)
  :returns (yes/no booleanp)
  :parents nil
  (and (rustc-export-tree-case x :struct)
       (equal (rustc-export-tree-struct->name x) name)
       (rv-field-names-p (rustc-export-tree-struct->fields x) field-names)))

(define rv-tuple-shape-p ((x rustc-export-treep) (name stringp) (n natp))
  :returns (yes/no booleanp)
  :parents nil
  (and (rustc-export-tree-case x :tuple)
       (equal (rustc-export-tree-tuple->name x) name)
       (equal (len (rustc-export-tree-tuple->args x)) n)))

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

; What a tree is, for the errors: a struct by its name and the names of its
; fields, a tuple by its name and its number of arguments,
; a list by its length, a leaf as it is.

(define rv-field-names ((fields rustc-export-field-listp))
  :parents nil
  (if (endp fields)
      nil
    (cons (rustc-export-field->name (car fields))
          (rv-field-names (cdr fields))))
  :measure (rustc-export-field-list-count fields))

(define rv-tree-summary ((x rustc-export-treep))
  :parents nil
  (rustc-export-tree-case x
    :struct (list :struct x.name (rv-field-names x.fields))
    :tuple (list :tuple x.name (len x.args))
    :seq (list :seq (len x.elements))
    :otherwise (rustc-export-tree-fix x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The parts of a tree: the value of a field of a struct,
; and an argument of a tuple, by their positions (from 0).
; Where the tree has no such part, these return a leaf,
; so that a part of a struct or of a tuple is smaller than it,
; which the functions of the conversion recur on.

(define rv-nth-field-value ((n natp) (fields rustc-export-field-listp))
  :returns (value rustc-export-treep)
  :parents nil
  (cond ((endp fields) (rustc-export-tree-bool nil))
        ((zp n) (rustc-export-field->value (car fields)))
        (t (rv-nth-field-value (1- n) (cdr fields))))
  :measure (rustc-export-field-list-count fields))

(define rv-nth-tree ((n natp) (trees rustc-export-tree-listp))
  :returns (tree rustc-export-treep)
  :parents nil
  (cond ((endp trees) (rustc-export-tree-bool nil))
        ((zp n) (rustc-export-tree-fix (car trees)))
        (t (rv-nth-tree (1- n) (cdr trees))))
  :measure (rustc-export-tree-list-count trees))

(define rv-field ((n natp) (x rustc-export-treep))
  :returns (value rustc-export-treep)
  :parents nil
  (if (rustc-export-tree-case x :struct)
      (rv-nth-field-value n (rustc-export-tree-struct->fields x))
    (rustc-export-tree-bool nil)))

(define rv-arg ((n natp) (x rustc-export-treep))
  :returns (value rustc-export-treep)
  :parents nil
  (if (rustc-export-tree-case x :tuple)
      (rv-nth-tree n (rustc-export-tree-tuple->args x))
    (rustc-export-tree-bool nil)))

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

; A field that the fixtypes leave out has the value that it always has
; (see *rustc-dropped-fields*): the node id that the parser gives
; every node, false, None, Ok(()), or Recovered::No.

(define rv-left-out-p ((x rustc-export-treep) check)
  :returns (yes/no booleanp)
  :parents nil
  (case check
    (:node-id (and (rustc-export-tree-case x :node-id)
                   (equal (rustc-export-tree-node-id->id x) 4294967040)))
    (:false (and (rustc-export-tree-case x :bool)
                 (not (rustc-export-tree-bool->value x))))
    (:none (rv-tuple-shape-p x "None" 0))
    (:ok (and (rv-tuple-shape-p x "Ok" 1)
              (rv-tuple-shape-p (rv-arg 0 x) "" 0)))
    (:no (rv-tuple-shape-p x "No" 0))
    (otherwise nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The leaves.

(define rv-span-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-spanp))
  :parents nil
  (if (rustc-export-tree-case x :span)
      (mv nil (rustc-export-tree-span->span x))
    (mv (list :not-a "Span" (rv-tree-summary x)) (rustc-span-none))))

(define rv-ident-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-identp))
  :parents nil
  (if (rustc-export-tree-case x :ident)
      (mv nil (make-rustc-ident :name (rustc-export-tree-ident->name x)
                                :span (rustc-export-tree-ident->span x)))
    (mv (list :not-a "Ident" (rv-tree-summary x))
        (make-rustc-ident :name nil :span (rustc-span-none)))))

(define rv-symbol-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value nat-listp))
  :parents nil
  (if (rustc-export-tree-case x :sym)
      (mv nil (rustc-export-tree-sym->text x))
    (mv (list :not-a "Symbol" (rv-tree-summary x)) nil)))

(define rv-bool-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value booleanp))
  :parents nil
  (if (rustc-export-tree-case x :bool)
      (mv nil (rustc-export-tree-bool->value x))
    (mv (list :not-a "bool" (rv-tree-summary x)) nil)))

(define rv-int-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value natp))
  :parents nil
  (if (rustc-export-tree-case x :int)
      (mv nil (rustc-export-tree-int->value x))
    (mv (list :not-a "integer" (rv-tree-summary x)) 0)))

(define rv-char-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value natp))
  :parents nil
  (if (rustc-export-tree-case x :char)
      (mv nil (rustc-export-tree-char->code x))
    (mv (list :not-a "char" (rv-tree-summary x)) 0)))

(define rv-attr-id-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value natp))
  :parents nil
  (if (rustc-export-tree-case x :attr-id)
      (mv nil (rustc-export-tree-attr-id->id x))
    (mv (list :not-a "AttrId" (rv-tree-summary x)) 0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-safety ()
  :returns (value rustc-safetyp)
  :parents nil
  (make-rustc-safety-unsafe :a0 (rustc-span-none)))

(define rustc-safety-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-safetyp))
  :parents nil
  (b* ((irr (irr-rustc-safety))
       (name (rv-tree-name x)))
    (cond ((equal name "Unsafe")
           (b* (((unless (rv-tuple-shape-p x "Unsafe" 1))
                 (mv (list :not-a "Safety::Unsafe" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Safety::Unsafe.a0" erp) irr)))
             (mv nil (make-rustc-safety-unsafe :a0 a0))))
          ((equal name "Safe")
           (b* (((unless (rv-tuple-shape-p x "Safe" 1))
                 (mv (list :not-a "Safety::Safe" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Safety::Safe.a0" erp) irr)))
             (mv nil (make-rustc-safety-safe :a0 a0))))
          ((equal name "Default")
           (if (rv-tuple-shape-p x "Default" 0)
               (mv nil (make-rustc-safety-default))
             (mv (list :not-a "Safety::Default" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Safety" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-lifetime ()
  :returns (value rustc-lifetimep)
  :parents nil
  (make-rustc-lifetime :ident (make-rustc-ident :name nil
                                                :span (rustc-span-none))))

(define rustc-lifetime-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-lifetimep))
  :parents nil
  (b* ((irr (irr-rustc-lifetime))
       ((unless (rv-struct-shape-p x "Lifetime" '("id" "ident")))
        (mv (list :not-a "Lifetime" (rv-tree-summary x)) irr))
       ((unless (rv-left-out-p (rv-field 0 x) :node-id))
        (mv (list "Lifetime.id"
                  :left-out-field-differs
                  :node-id
                  (rv-tree-summary (rv-field 0 x)))
            irr))
       ((mv erp ident) (rv-ident-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Lifetime.ident" erp) irr)))
    (mv nil (make-rustc-lifetime :ident ident))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-bin-op-kind ()
  :returns (value rustc-bin-op-kindp)
  :parents nil
  (make-rustc-bin-op-kind-add))

(define rustc-bin-op-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-bin-op-kindp))
  :parents nil
  (b* ((irr (irr-rustc-bin-op-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Add")
           (if (rv-tuple-shape-p x "Add" 0)
               (mv nil (make-rustc-bin-op-kind-add))
             (mv (list :not-a "BinOpKind::Add" (rv-tree-summary x)) irr)))
          ((equal name "Sub")
           (if (rv-tuple-shape-p x "Sub" 0)
               (mv nil (make-rustc-bin-op-kind-sub))
             (mv (list :not-a "BinOpKind::Sub" (rv-tree-summary x)) irr)))
          ((equal name "Mul")
           (if (rv-tuple-shape-p x "Mul" 0)
               (mv nil (make-rustc-bin-op-kind-mul))
             (mv (list :not-a "BinOpKind::Mul" (rv-tree-summary x)) irr)))
          ((equal name "Div")
           (if (rv-tuple-shape-p x "Div" 0)
               (mv nil (make-rustc-bin-op-kind-div))
             (mv (list :not-a "BinOpKind::Div" (rv-tree-summary x)) irr)))
          ((equal name "Rem")
           (if (rv-tuple-shape-p x "Rem" 0)
               (mv nil (make-rustc-bin-op-kind-rem))
             (mv (list :not-a "BinOpKind::Rem" (rv-tree-summary x)) irr)))
          ((equal name "And")
           (if (rv-tuple-shape-p x "And" 0)
               (mv nil (make-rustc-bin-op-kind-and))
             (mv (list :not-a "BinOpKind::And" (rv-tree-summary x)) irr)))
          ((equal name "Or")
           (if (rv-tuple-shape-p x "Or" 0)
               (mv nil (make-rustc-bin-op-kind-or))
             (mv (list :not-a "BinOpKind::Or" (rv-tree-summary x)) irr)))
          ((equal name "BitXor")
           (if (rv-tuple-shape-p x "BitXor" 0)
               (mv nil (make-rustc-bin-op-kind-bit-xor))
             (mv (list :not-a "BinOpKind::BitXor" (rv-tree-summary x)) irr)))
          ((equal name "BitAnd")
           (if (rv-tuple-shape-p x "BitAnd" 0)
               (mv nil (make-rustc-bin-op-kind-bit-and))
             (mv (list :not-a "BinOpKind::BitAnd" (rv-tree-summary x)) irr)))
          ((equal name "BitOr")
           (if (rv-tuple-shape-p x "BitOr" 0)
               (mv nil (make-rustc-bin-op-kind-bit-or))
             (mv (list :not-a "BinOpKind::BitOr" (rv-tree-summary x)) irr)))
          ((equal name "Shl")
           (if (rv-tuple-shape-p x "Shl" 0)
               (mv nil (make-rustc-bin-op-kind-shl))
             (mv (list :not-a "BinOpKind::Shl" (rv-tree-summary x)) irr)))
          ((equal name "Shr")
           (if (rv-tuple-shape-p x "Shr" 0)
               (mv nil (make-rustc-bin-op-kind-shr))
             (mv (list :not-a "BinOpKind::Shr" (rv-tree-summary x)) irr)))
          ((equal name "Eq")
           (if (rv-tuple-shape-p x "Eq" 0)
               (mv nil (make-rustc-bin-op-kind-eq))
             (mv (list :not-a "BinOpKind::Eq" (rv-tree-summary x)) irr)))
          ((equal name "Lt")
           (if (rv-tuple-shape-p x "Lt" 0)
               (mv nil (make-rustc-bin-op-kind-lt))
             (mv (list :not-a "BinOpKind::Lt" (rv-tree-summary x)) irr)))
          ((equal name "Le")
           (if (rv-tuple-shape-p x "Le" 0)
               (mv nil (make-rustc-bin-op-kind-le))
             (mv (list :not-a "BinOpKind::Le" (rv-tree-summary x)) irr)))
          ((equal name "Ne")
           (if (rv-tuple-shape-p x "Ne" 0)
               (mv nil (make-rustc-bin-op-kind-ne))
             (mv (list :not-a "BinOpKind::Ne" (rv-tree-summary x)) irr)))
          ((equal name "Ge")
           (if (rv-tuple-shape-p x "Ge" 0)
               (mv nil (make-rustc-bin-op-kind-ge))
             (mv (list :not-a "BinOpKind::Ge" (rv-tree-summary x)) irr)))
          ((equal name "Gt")
           (if (rv-tuple-shape-p x "Gt" 0)
               (mv nil (make-rustc-bin-op-kind-gt))
             (mv (list :not-a "BinOpKind::Gt" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "BinOpKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-bin-op ()
  :returns (value rustc-bin-opp)
  :parents nil
  (make-rustc-bin-op :node (irr-rustc-bin-op-kind) :span (rustc-span-none)))

(define rustc-bin-op-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-bin-opp))
  :parents nil
  (b* ((irr (irr-rustc-bin-op))
       ((unless (rv-struct-shape-p x "Spanned" '("node" "span")))
        (mv (list :not-a "Spanned<BinOpKind>" (rv-tree-summary x)) irr))
       ((mv erp node) (rustc-bin-op-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Spanned<BinOpKind>.node" erp) irr))
       ((mv erp span) (rv-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Spanned<BinOpKind>.span" erp) irr)))
    (mv nil (make-rustc-bin-op :node node :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-un-op ()
  :returns (value rustc-un-opp)
  :parents nil
  (make-rustc-un-op-deref))

(define rustc-un-op-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-un-opp))
  :parents nil
  (b* ((irr (irr-rustc-un-op))
       (name (rv-tree-name x)))
    (cond ((equal name "Deref")
           (if (rv-tuple-shape-p x "Deref" 0)
               (mv nil (make-rustc-un-op-deref))
             (mv (list :not-a "UnOp::Deref" (rv-tree-summary x)) irr)))
          ((equal name "Not")
           (if (rv-tuple-shape-p x "Not" 0)
               (mv nil (make-rustc-un-op-not))
             (mv (list :not-a "UnOp::Not" (rv-tree-summary x)) irr)))
          ((equal name "Neg")
           (if (rv-tuple-shape-p x "Neg" 0)
               (mv nil (make-rustc-un-op-neg))
             (mv (list :not-a "UnOp::Neg" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "UnOp" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-lit-kind ()
  :returns (value rustc-lit-kindp)
  :parents nil
  (make-rustc-lit-kind-bool))

(define rustc-lit-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-lit-kindp))
  :parents nil
  (b* ((irr (irr-rustc-lit-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Bool")
           (if (rv-tuple-shape-p x "Bool" 0)
               (mv nil (make-rustc-lit-kind-bool))
             (mv (list :not-a "LitKind::Bool" (rv-tree-summary x)) irr)))
          ((equal name "Byte")
           (if (rv-tuple-shape-p x "Byte" 0)
               (mv nil (make-rustc-lit-kind-byte))
             (mv (list :not-a "LitKind::Byte" (rv-tree-summary x)) irr)))
          ((equal name "Char")
           (if (rv-tuple-shape-p x "Char" 0)
               (mv nil (make-rustc-lit-kind-char))
             (mv (list :not-a "LitKind::Char" (rv-tree-summary x)) irr)))
          ((equal name "Integer")
           (if (rv-tuple-shape-p x "Integer" 0)
               (mv nil (make-rustc-lit-kind-integer))
             (mv (list :not-a "LitKind::Integer" (rv-tree-summary x)) irr)))
          ((equal name "Float")
           (if (rv-tuple-shape-p x "Float" 0)
               (mv nil (make-rustc-lit-kind-float))
             (mv (list :not-a "LitKind::Float" (rv-tree-summary x)) irr)))
          ((equal name "Str")
           (if (rv-tuple-shape-p x "Str" 0)
               (mv nil (make-rustc-lit-kind-str))
             (mv (list :not-a "LitKind::Str" (rv-tree-summary x)) irr)))
          ((equal name "StrRaw")
           (b* (((unless (rv-tuple-shape-p x "StrRaw" 1))
                 (mv (list :not-a "LitKind::StrRaw" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "LitKind::StrRaw.a0" erp) irr)))
             (mv nil (make-rustc-lit-kind-str-raw :a0 a0))))
          ((equal name "ByteStr")
           (if (rv-tuple-shape-p x "ByteStr" 0)
               (mv nil (make-rustc-lit-kind-byte-str))
             (mv (list :not-a "LitKind::ByteStr" (rv-tree-summary x)) irr)))
          ((equal name "ByteStrRaw")
           (b* (((unless (rv-tuple-shape-p x "ByteStrRaw" 1))
                 (mv (list :not-a "LitKind::ByteStrRaw" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "LitKind::ByteStrRaw.a0" erp) irr)))
             (mv nil (make-rustc-lit-kind-byte-str-raw :a0 a0))))
          ((equal name "CStr")
           (if (rv-tuple-shape-p x "CStr" 0)
               (mv nil (make-rustc-lit-kind-c-str))
             (mv (list :not-a "LitKind::CStr" (rv-tree-summary x)) irr)))
          ((equal name "CStrRaw")
           (b* (((unless (rv-tuple-shape-p x "CStrRaw" 1))
                 (mv (list :not-a "LitKind::CStrRaw" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "LitKind::CStrRaw.a0" erp) irr)))
             (mv nil (make-rustc-lit-kind-c-str-raw :a0 a0))))
          ((member-equal name '("Err"))
           (mv (list :left-out-variant "LitKind" name) irr))
          (t (mv (list :not-a "LitKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-symbol-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-symbol-optionp))
  :parents nil
  (b* ((irr (rustc-symbol-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rv-symbol-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-symbol-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-lit ()
  :returns (value rustc-litp)
  :parents nil
  (make-rustc-lit :kind (irr-rustc-lit-kind)
                  :symbol nil
                  :suffix (rustc-symbol-option-none)))

(define rustc-lit-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-litp))
  :parents nil
  (b* ((irr (irr-rustc-lit))
       ((unless (rv-struct-shape-p x "Lit" '("kind" "symbol" "suffix")))
        (mv (list :not-a "Lit" (rv-tree-summary x)) irr))
       ((mv erp kind) (rustc-lit-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Lit.kind" erp) irr))
       ((mv erp symbol) (rv-symbol-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Lit.symbol" erp) irr))
       ((mv erp suffix) (rustc-symbol-option-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "Lit.suffix" erp) irr)))
    (mv nil (make-rustc-lit :kind kind :symbol symbol :suffix suffix))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-mutability ()
  :returns (value rustc-mutabilityp)
  :parents nil
  (make-rustc-mutability-not))

(define rustc-mutability-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-mutabilityp))
  :parents nil
  (b* ((irr (irr-rustc-mutability))
       (name (rv-tree-name x)))
    (cond ((equal name "Not")
           (if (rv-tuple-shape-p x "Not" 0)
               (mv nil (make-rustc-mutability-not))
             (mv (list :not-a "Mutability::Not" (rv-tree-summary x)) irr)))
          ((equal name "Mut")
           (if (rv-tuple-shape-p x "Mut" 0)
               (mv nil (make-rustc-mutability-mut))
             (mv (list :not-a "Mutability::Mut" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Mutability" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-by-ref ()
  :returns (value rustc-by-refp)
  :parents nil
  (make-rustc-by-ref-yes :a0 (irr-rustc-mutability)))

(define rustc-by-ref-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-by-refp))
  :parents nil
  (b* ((irr (irr-rustc-by-ref))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (b* (((unless (rv-tuple-shape-p x "Yes" 1))
                 (mv (list :not-a "ByRef::Yes" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc-mutability-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "ByRef::Yes.a0" erp) irr)))
             (mv nil (make-rustc-by-ref-yes :a0 a0))))
          ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc-by-ref-no))
             (mv (list :not-a "ByRef::No" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "ByRef" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-binding-mode ()
  :returns (value rustc-binding-modep)
  :parents nil
  (make-rustc-binding-mode :a0 (irr-rustc-by-ref) :a1 (irr-rustc-mutability)))

(define rustc-binding-mode-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-binding-modep))
  :parents nil
  (b* ((irr (irr-rustc-binding-mode))
       ((unless (rv-tuple-shape-p x "BindingMode" 2))
        (mv (list :not-a "BindingMode" (rv-tree-summary x)) irr))
       ((mv erp a0) (rustc-by-ref-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "BindingMode.a0" erp) irr))
       ((mv erp a1) (rustc-mutability-from-export-tree (rv-arg 1 x)))
       ((when erp) (mv (cons "BindingMode.a1" erp) irr)))
    (mv nil (make-rustc-binding-mode :a0 a0 :a1 a1))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-pat-fields-rest ()
  :returns (value rustc-pat-fields-restp)
  :parents nil
  (make-rustc-pat-fields-rest-rest))

(define rustc-pat-fields-rest-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-pat-fields-restp))
  :parents nil
  (b* ((irr (irr-rustc-pat-fields-rest))
       (name (rv-tree-name x)))
    (cond ((equal name "Rest")
           (if (rv-tuple-shape-p x "Rest" 0)
               (mv nil (make-rustc-pat-fields-rest-rest))
             (mv (list :not-a "PatFieldsRest::Rest" (rv-tree-summary x)) irr)))
          ((equal name "None")
           (if (rv-tuple-shape-p x "None" 0)
               (mv nil (make-rustc-pat-fields-rest-none))
             (mv (list :not-a "PatFieldsRest::None" (rv-tree-summary x)) irr)))
          ((member-equal name '("Recovered"))
           (mv (list :left-out-variant "PatFieldsRest" name) irr))
          (t (mv (list :not-a "PatFieldsRest" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-range-syntax ()
  :returns (value rustc-range-syntaxp)
  :parents nil
  (make-rustc-range-syntax-dot-dot-dot))

(define rustc-range-syntax-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-range-syntaxp))
  :parents nil
  (b* ((irr (irr-rustc-range-syntax))
       (name (rv-tree-name x)))
    (cond ((equal name "DotDotDot")
           (if (rv-tuple-shape-p x "DotDotDot" 0)
               (mv nil (make-rustc-range-syntax-dot-dot-dot))
             (mv (list :not-a "RangeSyntax::DotDotDot" (rv-tree-summary x))
                 irr)))
          ((equal name "DotDotEq")
           (if (rv-tuple-shape-p x "DotDotEq" 0)
               (mv nil (make-rustc-range-syntax-dot-dot-eq))
             (mv (list :not-a "RangeSyntax::DotDotEq" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "RangeSyntax" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-range-end ()
  :returns (value rustc-range-endp)
  :parents nil
  (make-rustc-range-end-included :a0 (irr-rustc-range-syntax)))

(define rustc-range-end-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-range-endp))
  :parents nil
  (b* ((irr (irr-rustc-range-end))
       (name (rv-tree-name x)))
    (cond ((equal name "Included")
           (b* (((unless (rv-tuple-shape-p x "Included" 1))
                 (mv (list :not-a "RangeEnd::Included" (rv-tree-summary x))
                     irr))
                ((mv erp a0)
                 (rustc-range-syntax-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "RangeEnd::Included.a0" erp) irr)))
             (mv nil (make-rustc-range-end-included :a0 a0))))
          ((equal name "Excluded")
           (if (rv-tuple-shape-p x "Excluded" 0)
               (mv nil (make-rustc-range-end-excluded))
             (mv (list :not-a "RangeEnd::Excluded" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "RangeEnd" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-spanned-range-end ()
  :returns (value rustc-spanned-range-endp)
  :parents nil
  (make-rustc-spanned-range-end :node (irr-rustc-range-end)
                                :span (rustc-span-none)))

(define rustc-spanned-range-end-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-spanned-range-endp))
  :parents nil
  (b* ((irr (irr-rustc-spanned-range-end))
       ((unless (rv-struct-shape-p x "Spanned" '("node" "span")))
        (mv (list :not-a "Spanned<RangeEnd>" (rv-tree-summary x)) irr))
       ((mv erp node) (rustc-range-end-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Spanned<RangeEnd>.node" erp) irr))
       ((mv erp span) (rv-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Spanned<RangeEnd>.span" erp) irr)))
    (mv nil (make-rustc-spanned-range-end :node node :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-delim-span ()
  :returns (value rustc-delim-spanp)
  :parents nil
  (make-rustc-delim-span :open (rustc-span-none) :close (rustc-span-none)))

(define rustc-delim-span-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-delim-spanp))
  :parents nil
  (b* ((irr (irr-rustc-delim-span))
       ((unless (rv-struct-shape-p x "DelimSpan" '("open" "close")))
        (mv (list :not-a "DelimSpan" (rv-tree-summary x)) irr))
       ((mv erp open) (rv-span-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "DelimSpan.open" erp) irr))
       ((mv erp close) (rv-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "DelimSpan.close" erp) irr)))
    (mv nil (make-rustc-delim-span :open open :close close))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-delimiter ()
  :returns (value rustc-delimiterp)
  :parents nil
  (make-rustc-delimiter-parenthesis))

(define rustc-delimiter-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-delimiterp))
  :parents nil
  (b* ((irr (irr-rustc-delimiter))
       (name (rv-tree-name x)))
    (cond ((equal name "Parenthesis")
           (if (rv-tuple-shape-p x "Parenthesis" 0)
               (mv nil (make-rustc-delimiter-parenthesis))
             (mv (list :not-a "Delimiter::Parenthesis" (rv-tree-summary x))
                 irr)))
          ((equal name "Brace")
           (if (rv-tuple-shape-p x "Brace" 0)
               (mv nil (make-rustc-delimiter-brace))
             (mv (list :not-a "Delimiter::Brace" (rv-tree-summary x)) irr)))
          ((equal name "Bracket")
           (if (rv-tuple-shape-p x "Bracket" 0)
               (mv nil (make-rustc-delimiter-bracket))
             (mv (list :not-a "Delimiter::Bracket" (rv-tree-summary x)) irr)))
          ((member-equal name '("Invisible"))
           (mv (list :left-out-variant "Delimiter" name) irr))
          (t (mv (list :not-a "Delimiter" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-ident-is-raw ()
  :returns (value rustc-ident-is-rawp)
  :parents nil
  (make-rustc-ident-is-raw-no))

(define rustc-ident-is-raw-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-ident-is-rawp))
  :parents nil
  (b* ((irr (irr-rustc-ident-is-raw))
       (name (rv-tree-name x)))
    (cond ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc-ident-is-raw-no))
             (mv (list :not-a "IdentIsRaw::No" (rv-tree-summary x)) irr)))
          ((equal name "Yes")
           (if (rv-tuple-shape-p x "Yes" 0)
               (mv nil (make-rustc-ident-is-raw-yes))
             (mv (list :not-a "IdentIsRaw::Yes" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "IdentIsRaw" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-comment-kind ()
  :returns (value rustc-comment-kindp)
  :parents nil
  (make-rustc-comment-kind-line))

(define rustc-comment-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-comment-kindp))
  :parents nil
  (b* ((irr (irr-rustc-comment-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Line")
           (if (rv-tuple-shape-p x "Line" 0)
               (mv nil (make-rustc-comment-kind-line))
             (mv (list :not-a "CommentKind::Line" (rv-tree-summary x)) irr)))
          ((equal name "Block")
           (if (rv-tuple-shape-p x "Block" 0)
               (mv nil (make-rustc-comment-kind-block))
             (mv (list :not-a "CommentKind::Block" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "CommentKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-attr-style ()
  :returns (value rustc-attr-stylep)
  :parents nil
  (make-rustc-attr-style-outer))

(define rustc-attr-style-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-attr-stylep))
  :parents nil
  (b* ((irr (irr-rustc-attr-style))
       (name (rv-tree-name x)))
    (cond ((equal name "Outer")
           (if (rv-tuple-shape-p x "Outer" 0)
               (mv nil (make-rustc-attr-style-outer))
             (mv (list :not-a "AttrStyle::Outer" (rv-tree-summary x)) irr)))
          ((equal name "Inner")
           (if (rv-tuple-shape-p x "Inner" 0)
               (mv nil (make-rustc-attr-style-inner))
             (mv (list :not-a "AttrStyle::Inner" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "AttrStyle" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-token-kind ()
  :returns (value rustc-token-kindp)
  :parents nil
  (make-rustc-token-kind-eq))

(define rustc-token-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-token-kindp))
  :parents nil
  (b* ((irr (irr-rustc-token-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Eq")
           (if (rv-tuple-shape-p x "Eq" 0)
               (mv nil (make-rustc-token-kind-eq))
             (mv (list :not-a "TokenKind::Eq" (rv-tree-summary x)) irr)))
          ((equal name "Lt")
           (if (rv-tuple-shape-p x "Lt" 0)
               (mv nil (make-rustc-token-kind-lt))
             (mv (list :not-a "TokenKind::Lt" (rv-tree-summary x)) irr)))
          ((equal name "Le")
           (if (rv-tuple-shape-p x "Le" 0)
               (mv nil (make-rustc-token-kind-le))
             (mv (list :not-a "TokenKind::Le" (rv-tree-summary x)) irr)))
          ((equal name "EqEq")
           (if (rv-tuple-shape-p x "EqEq" 0)
               (mv nil (make-rustc-token-kind-eq-eq))
             (mv (list :not-a "TokenKind::EqEq" (rv-tree-summary x)) irr)))
          ((equal name "Ne")
           (if (rv-tuple-shape-p x "Ne" 0)
               (mv nil (make-rustc-token-kind-ne))
             (mv (list :not-a "TokenKind::Ne" (rv-tree-summary x)) irr)))
          ((equal name "Ge")
           (if (rv-tuple-shape-p x "Ge" 0)
               (mv nil (make-rustc-token-kind-ge))
             (mv (list :not-a "TokenKind::Ge" (rv-tree-summary x)) irr)))
          ((equal name "Gt")
           (if (rv-tuple-shape-p x "Gt" 0)
               (mv nil (make-rustc-token-kind-gt))
             (mv (list :not-a "TokenKind::Gt" (rv-tree-summary x)) irr)))
          ((equal name "AndAnd")
           (if (rv-tuple-shape-p x "AndAnd" 0)
               (mv nil (make-rustc-token-kind-and-and))
             (mv (list :not-a "TokenKind::AndAnd" (rv-tree-summary x)) irr)))
          ((equal name "OrOr")
           (if (rv-tuple-shape-p x "OrOr" 0)
               (mv nil (make-rustc-token-kind-or-or))
             (mv (list :not-a "TokenKind::OrOr" (rv-tree-summary x)) irr)))
          ((equal name "Bang")
           (if (rv-tuple-shape-p x "Bang" 0)
               (mv nil (make-rustc-token-kind-bang))
             (mv (list :not-a "TokenKind::Bang" (rv-tree-summary x)) irr)))
          ((equal name "Tilde")
           (if (rv-tuple-shape-p x "Tilde" 0)
               (mv nil (make-rustc-token-kind-tilde))
             (mv (list :not-a "TokenKind::Tilde" (rv-tree-summary x)) irr)))
          ((equal name "Plus")
           (if (rv-tuple-shape-p x "Plus" 0)
               (mv nil (make-rustc-token-kind-plus))
             (mv (list :not-a "TokenKind::Plus" (rv-tree-summary x)) irr)))
          ((equal name "Minus")
           (if (rv-tuple-shape-p x "Minus" 0)
               (mv nil (make-rustc-token-kind-minus))
             (mv (list :not-a "TokenKind::Minus" (rv-tree-summary x)) irr)))
          ((equal name "Star")
           (if (rv-tuple-shape-p x "Star" 0)
               (mv nil (make-rustc-token-kind-star))
             (mv (list :not-a "TokenKind::Star" (rv-tree-summary x)) irr)))
          ((equal name "Slash")
           (if (rv-tuple-shape-p x "Slash" 0)
               (mv nil (make-rustc-token-kind-slash))
             (mv (list :not-a "TokenKind::Slash" (rv-tree-summary x)) irr)))
          ((equal name "Percent")
           (if (rv-tuple-shape-p x "Percent" 0)
               (mv nil (make-rustc-token-kind-percent))
             (mv (list :not-a "TokenKind::Percent" (rv-tree-summary x)) irr)))
          ((equal name "Caret")
           (if (rv-tuple-shape-p x "Caret" 0)
               (mv nil (make-rustc-token-kind-caret))
             (mv (list :not-a "TokenKind::Caret" (rv-tree-summary x)) irr)))
          ((equal name "And")
           (if (rv-tuple-shape-p x "And" 0)
               (mv nil (make-rustc-token-kind-and))
             (mv (list :not-a "TokenKind::And" (rv-tree-summary x)) irr)))
          ((equal name "Or")
           (if (rv-tuple-shape-p x "Or" 0)
               (mv nil (make-rustc-token-kind-or))
             (mv (list :not-a "TokenKind::Or" (rv-tree-summary x)) irr)))
          ((equal name "Shl")
           (if (rv-tuple-shape-p x "Shl" 0)
               (mv nil (make-rustc-token-kind-shl))
             (mv (list :not-a "TokenKind::Shl" (rv-tree-summary x)) irr)))
          ((equal name "Shr")
           (if (rv-tuple-shape-p x "Shr" 0)
               (mv nil (make-rustc-token-kind-shr))
             (mv (list :not-a "TokenKind::Shr" (rv-tree-summary x)) irr)))
          ((equal name "PlusEq")
           (if (rv-tuple-shape-p x "PlusEq" 0)
               (mv nil (make-rustc-token-kind-plus-eq))
             (mv (list :not-a "TokenKind::PlusEq" (rv-tree-summary x)) irr)))
          ((equal name "MinusEq")
           (if (rv-tuple-shape-p x "MinusEq" 0)
               (mv nil (make-rustc-token-kind-minus-eq))
             (mv (list :not-a "TokenKind::MinusEq" (rv-tree-summary x)) irr)))
          ((equal name "StarEq")
           (if (rv-tuple-shape-p x "StarEq" 0)
               (mv nil (make-rustc-token-kind-star-eq))
             (mv (list :not-a "TokenKind::StarEq" (rv-tree-summary x)) irr)))
          ((equal name "SlashEq")
           (if (rv-tuple-shape-p x "SlashEq" 0)
               (mv nil (make-rustc-token-kind-slash-eq))
             (mv (list :not-a "TokenKind::SlashEq" (rv-tree-summary x)) irr)))
          ((equal name "PercentEq")
           (if (rv-tuple-shape-p x "PercentEq" 0)
               (mv nil (make-rustc-token-kind-percent-eq))
             (mv (list :not-a "TokenKind::PercentEq" (rv-tree-summary x))
                 irr)))
          ((equal name "CaretEq")
           (if (rv-tuple-shape-p x "CaretEq" 0)
               (mv nil (make-rustc-token-kind-caret-eq))
             (mv (list :not-a "TokenKind::CaretEq" (rv-tree-summary x)) irr)))
          ((equal name "AndEq")
           (if (rv-tuple-shape-p x "AndEq" 0)
               (mv nil (make-rustc-token-kind-and-eq))
             (mv (list :not-a "TokenKind::AndEq" (rv-tree-summary x)) irr)))
          ((equal name "OrEq")
           (if (rv-tuple-shape-p x "OrEq" 0)
               (mv nil (make-rustc-token-kind-or-eq))
             (mv (list :not-a "TokenKind::OrEq" (rv-tree-summary x)) irr)))
          ((equal name "ShlEq")
           (if (rv-tuple-shape-p x "ShlEq" 0)
               (mv nil (make-rustc-token-kind-shl-eq))
             (mv (list :not-a "TokenKind::ShlEq" (rv-tree-summary x)) irr)))
          ((equal name "ShrEq")
           (if (rv-tuple-shape-p x "ShrEq" 0)
               (mv nil (make-rustc-token-kind-shr-eq))
             (mv (list :not-a "TokenKind::ShrEq" (rv-tree-summary x)) irr)))
          ((equal name "At")
           (if (rv-tuple-shape-p x "At" 0)
               (mv nil (make-rustc-token-kind-at))
             (mv (list :not-a "TokenKind::At" (rv-tree-summary x)) irr)))
          ((equal name "Dot")
           (if (rv-tuple-shape-p x "Dot" 0)
               (mv nil (make-rustc-token-kind-dot))
             (mv (list :not-a "TokenKind::Dot" (rv-tree-summary x)) irr)))
          ((equal name "DotDot")
           (if (rv-tuple-shape-p x "DotDot" 0)
               (mv nil (make-rustc-token-kind-dot-dot))
             (mv (list :not-a "TokenKind::DotDot" (rv-tree-summary x)) irr)))
          ((equal name "DotDotDot")
           (if (rv-tuple-shape-p x "DotDotDot" 0)
               (mv nil (make-rustc-token-kind-dot-dot-dot))
             (mv (list :not-a "TokenKind::DotDotDot" (rv-tree-summary x))
                 irr)))
          ((equal name "DotDotEq")
           (if (rv-tuple-shape-p x "DotDotEq" 0)
               (mv nil (make-rustc-token-kind-dot-dot-eq))
             (mv (list :not-a "TokenKind::DotDotEq" (rv-tree-summary x)) irr)))
          ((equal name "Comma")
           (if (rv-tuple-shape-p x "Comma" 0)
               (mv nil (make-rustc-token-kind-comma))
             (mv (list :not-a "TokenKind::Comma" (rv-tree-summary x)) irr)))
          ((equal name "Semi")
           (if (rv-tuple-shape-p x "Semi" 0)
               (mv nil (make-rustc-token-kind-semi))
             (mv (list :not-a "TokenKind::Semi" (rv-tree-summary x)) irr)))
          ((equal name "Colon")
           (if (rv-tuple-shape-p x "Colon" 0)
               (mv nil (make-rustc-token-kind-colon))
             (mv (list :not-a "TokenKind::Colon" (rv-tree-summary x)) irr)))
          ((equal name "PathSep")
           (if (rv-tuple-shape-p x "PathSep" 0)
               (mv nil (make-rustc-token-kind-path-sep))
             (mv (list :not-a "TokenKind::PathSep" (rv-tree-summary x)) irr)))
          ((equal name "RArrow")
           (if (rv-tuple-shape-p x "RArrow" 0)
               (mv nil (make-rustc-token-kind-r-arrow))
             (mv (list :not-a "TokenKind::RArrow" (rv-tree-summary x)) irr)))
          ((equal name "LArrow")
           (if (rv-tuple-shape-p x "LArrow" 0)
               (mv nil (make-rustc-token-kind-l-arrow))
             (mv (list :not-a "TokenKind::LArrow" (rv-tree-summary x)) irr)))
          ((equal name "FatArrow")
           (if (rv-tuple-shape-p x "FatArrow" 0)
               (mv nil (make-rustc-token-kind-fat-arrow))
             (mv (list :not-a "TokenKind::FatArrow" (rv-tree-summary x)) irr)))
          ((equal name "Pound")
           (if (rv-tuple-shape-p x "Pound" 0)
               (mv nil (make-rustc-token-kind-pound))
             (mv (list :not-a "TokenKind::Pound" (rv-tree-summary x)) irr)))
          ((equal name "Dollar")
           (if (rv-tuple-shape-p x "Dollar" 0)
               (mv nil (make-rustc-token-kind-dollar))
             (mv (list :not-a "TokenKind::Dollar" (rv-tree-summary x)) irr)))
          ((equal name "Question")
           (if (rv-tuple-shape-p x "Question" 0)
               (mv nil (make-rustc-token-kind-question))
             (mv (list :not-a "TokenKind::Question" (rv-tree-summary x)) irr)))
          ((equal name "SingleQuote")
           (if (rv-tuple-shape-p x "SingleQuote" 0)
               (mv nil (make-rustc-token-kind-single-quote))
             (mv (list :not-a "TokenKind::SingleQuote" (rv-tree-summary x))
                 irr)))
          ((equal name "Literal")
           (b* (((unless (rv-tuple-shape-p x "Literal" 1))
                 (mv (list :not-a "TokenKind::Literal" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rustc-lit-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::Literal.a0" erp) irr)))
             (mv nil (make-rustc-token-kind-literal :a0 a0))))
          ((equal name "Ident")
           (b* (((unless (rv-tuple-shape-p x "Ident" 2))
                 (mv (list :not-a "TokenKind::Ident" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-symbol-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::Ident.a0" erp) irr))
                ((mv erp a1)
                 (rustc-ident-is-raw-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "TokenKind::Ident.a1" erp) irr)))
             (mv nil (make-rustc-token-kind-ident :a0 a0 :a1 a1))))
          ((equal name "Lifetime")
           (b* (((unless (rv-tuple-shape-p x "Lifetime" 2))
                 (mv (list :not-a "TokenKind::Lifetime" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rv-symbol-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::Lifetime.a0" erp) irr))
                ((mv erp a1)
                 (rustc-ident-is-raw-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "TokenKind::Lifetime.a1" erp) irr)))
             (mv nil (make-rustc-token-kind-lifetime :a0 a0 :a1 a1))))
          ((equal name "DocComment")
           (b* (((unless (rv-tuple-shape-p x "DocComment" 3))
                 (mv (list :not-a "TokenKind::DocComment" (rv-tree-summary x))
                     irr))
                ((mv erp a0)
                 (rustc-comment-kind-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "TokenKind::DocComment.a0" erp) irr))
                ((mv erp a1) (rustc-attr-style-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "TokenKind::DocComment.a1" erp) irr))
                ((mv erp a2) (rv-symbol-from-export-tree (rv-arg 2 x)))
                ((when erp) (mv (cons "TokenKind::DocComment.a2" erp) irr)))
             (mv nil
                 (make-rustc-token-kind-doc-comment :a0 a0 :a1 a1 :a2 a2))))
          ((member-equal name
                         '("OpenDelim" "CloseDelim" "NtIdent" "NtLifetime"
                           "Interpolated" "Eof"))
           (mv (list :left-out-variant "TokenKind" name) irr))
          (t (mv (list :not-a "TokenKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-token ()
  :returns (value rustc-tokenp)
  :parents nil
  (make-rustc-token :kind (irr-rustc-token-kind) :span (rustc-span-none)))

(define rustc-token-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-tokenp))
  :parents nil
  (b* ((irr (irr-rustc-token))
       ((unless (rv-struct-shape-p x "Token" '("kind" "span")))
        (mv (list :not-a "Token" (rv-tree-summary x)) irr))
       ((mv erp kind) (rustc-token-kind-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Token.kind" erp) irr))
       ((mv erp span) (rv-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Token.span" erp) irr)))
    (mv nil (make-rustc-token :kind kind :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-spacing ()
  :returns (value rustc-spacingp)
  :parents nil
  (make-rustc-spacing-alone))

(define rustc-spacing-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-spacingp))
  :parents nil
  (b* ((irr (irr-rustc-spacing))
       (name (rv-tree-name x)))
    (cond ((equal name "Alone")
           (if (rv-tuple-shape-p x "Alone" 0)
               (mv nil (make-rustc-spacing-alone))
             (mv (list :not-a "Spacing::Alone" (rv-tree-summary x)) irr)))
          ((equal name "Joint")
           (if (rv-tuple-shape-p x "Joint" 0)
               (mv nil (make-rustc-spacing-joint))
             (mv (list :not-a "Spacing::Joint" (rv-tree-summary x)) irr)))
          ((equal name "JointHidden")
           (if (rv-tuple-shape-p x "JointHidden" 0)
               (mv nil (make-rustc-spacing-joint-hidden))
             (mv (list :not-a "Spacing::JointHidden" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "Spacing" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-delim-spacing ()
  :returns (value rustc-delim-spacingp)
  :parents nil
  (make-rustc-delim-spacing :open (irr-rustc-spacing)
                            :close (irr-rustc-spacing)))

(define rustc-delim-spacing-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-delim-spacingp))
  :parents nil
  (b* ((irr (irr-rustc-delim-spacing))
       ((unless (rv-struct-shape-p x "DelimSpacing" '("open" "close")))
        (mv (list :not-a "DelimSpacing" (rv-tree-summary x)) irr))
       ((mv erp open) (rustc-spacing-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "DelimSpacing.open" erp) irr))
       ((mv erp close) (rustc-spacing-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "DelimSpacing.close" erp) irr)))
    (mv nil (make-rustc-delim-spacing :open open :close close))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-token-stream ()
  :returns (value rustc-token-streamp)
  :parents nil
  (make-rustc-token-stream :a0 nil))

(define irr-rustc-token-tree ()
  :returns (value rustc-token-treep)
  :parents nil
  (make-rustc-token-tree-token :a0 (irr-rustc-token) :a1 (irr-rustc-spacing)))

(defines rustc-token-trees-from-export-trees

  (define rustc-token-stream-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-token-streamp))
    :parents nil
    (b* ((irr (irr-rustc-token-stream))
         ((unless (rv-tuple-shape-p x "TokenStream" 1))
          (mv (list :not-a "TokenStream" (rv-tree-summary x)) irr))
         ((mv erp a0) (rustc-token-tree-list-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "TokenStream.a0" erp) irr)))
      (mv nil (make-rustc-token-stream :a0 a0)))
    :measure (rustc-export-tree-count x))

  (define rustc-token-tree-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-token-treep))
    :parents nil
    (b* ((irr (irr-rustc-token-tree))
         (name (rv-tree-name x)))
      (cond ((equal name "Token")
             (b* (((unless (rv-tuple-shape-p x "Token" 2))
                   (mv (list :not-a "TokenTree::Token" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-token-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TokenTree::Token.a0" erp) irr))
                  ((mv erp a1) (rustc-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TokenTree::Token.a1" erp) irr)))
               (mv nil (make-rustc-token-tree-token :a0 a0 :a1 a1))))
            ((equal name "Delimited")
             (b* (((unless (rv-tuple-shape-p x "Delimited" 4))
                   (mv (list :not-a "TokenTree::Delimited" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-delim-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-delim-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a1" erp) irr))
                  ((mv erp a2) (rustc-delimiter-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a2" erp) irr))
                  ((mv erp a3)
                   (rustc-token-stream-from-export-tree (rv-arg 3 x)))
                  ((when erp) (mv (cons "TokenTree::Delimited.a3" erp) irr)))
               (mv nil
                   (make-rustc-token-tree-delimited :a0 a0
                                                    :a1 a1
                                                    :a2 a2
                                                    :a3 a3))))
            (t (mv (list :not-a "TokenTree" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-token-tree-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-token-tree-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-token-tree-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-token-tree-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-token-tree-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-token-tree-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-token-tree-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-delim-args ()
  :returns (value rustc-delim-argsp)
  :parents nil
  (make-rustc-delim-args :dspan (irr-rustc-delim-span)
                         :delim (irr-rustc-delimiter)
                         :tokens (irr-rustc-token-stream)))

(define rustc-delim-args-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-delim-argsp))
  :parents nil
  (b* ((irr (irr-rustc-delim-args))
       ((unless (rv-struct-shape-p x "DelimArgs" '("dspan" "delim" "tokens")))
        (mv (list :not-a "DelimArgs" (rv-tree-summary x)) irr))
       ((mv erp dspan) (rustc-delim-span-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "DelimArgs.dspan" erp) irr))
       ((mv erp delim) (rustc-delimiter-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "DelimArgs.delim" erp) irr))
       ((mv erp tokens) (rustc-token-stream-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "DelimArgs.tokens" erp) irr)))
    (mv nil (make-rustc-delim-args :dspan dspan :delim delim :tokens tokens))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-span-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-span-optionp))
  :parents nil
  (b* ((irr (rustc-span-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rv-span-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-span-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-ident-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-ident-optionp))
  :parents nil
  (b* ((irr (rustc-ident-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rv-ident-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-ident-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-defaultness ()
  :returns (value rustc-defaultnessp)
  :parents nil
  (make-rustc-defaultness-final))

(define rustc-defaultness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-defaultnessp))
  :parents nil
  (b* ((irr (irr-rustc-defaultness))
       (name (rv-tree-name x)))
    (cond ((equal name "Final")
           (if (rv-tuple-shape-p x "Final" 0)
               (mv nil (make-rustc-defaultness-final))
             (mv (list :not-a "Defaultness::Final" (rv-tree-summary x)) irr)))
          ((member-equal name '("Default"))
           (mv (list :left-out-variant "Defaultness" name) irr))
          (t (mv (list :not-a "Defaultness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-bound-constness ()
  :returns (value rustc-bound-constnessp)
  :parents nil
  (make-rustc-bound-constness-never))

(define rustc-bound-constness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-bound-constnessp))
  :parents nil
  (b* ((irr (irr-rustc-bound-constness))
       (name (rv-tree-name x)))
    (cond ((equal name "Never")
           (if (rv-tuple-shape-p x "Never" 0)
               (mv nil (make-rustc-bound-constness-never))
             (mv (list :not-a "BoundConstness::Never" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Always" "Maybe"))
           (mv (list :left-out-variant "BoundConstness" name) irr))
          (t (mv (list :not-a "BoundConstness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-bound-asyncness ()
  :returns (value rustc-bound-asyncnessp)
  :parents nil
  (make-rustc-bound-asyncness-normal))

(define rustc-bound-asyncness-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-bound-asyncnessp))
  :parents nil
  (b* ((irr (irr-rustc-bound-asyncness))
       (name (rv-tree-name x)))
    (cond ((equal name "Normal")
           (if (rv-tuple-shape-p x "Normal" 0)
               (mv nil (make-rustc-bound-asyncness-normal))
             (mv (list :not-a "BoundAsyncness::Normal" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("Async"))
           (mv (list :left-out-variant "BoundAsyncness" name) irr))
          (t (mv (list :not-a "BoundAsyncness" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-bound-polarity ()
  :returns (value rustc-bound-polarityp)
  :parents nil
  (make-rustc-bound-polarity-positive))

(define rustc-bound-polarity-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-bound-polarityp))
  :parents nil
  (b* ((irr (irr-rustc-bound-polarity))
       (name (rv-tree-name x)))
    (cond ((equal name "Positive")
           (if (rv-tuple-shape-p x "Positive" 0)
               (mv nil (make-rustc-bound-polarity-positive))
             (mv (list :not-a "BoundPolarity::Positive" (rv-tree-summary x))
                 irr)))
          ((equal name "Maybe")
           (b* (((unless (rv-tuple-shape-p x "Maybe" 1))
                 (mv (list :not-a "BoundPolarity::Maybe" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "BoundPolarity::Maybe.a0" erp) irr)))
             (mv nil (make-rustc-bound-polarity-maybe :a0 a0))))
          ((member-equal name '("Negative"))
           (mv (list :left-out-variant "BoundPolarity" name) irr))
          (t (mv (list :not-a "BoundPolarity" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-trait-bound-modifiers ()
  :returns (value rustc-trait-bound-modifiersp)
  :parents nil
  (make-rustc-trait-bound-modifiers :constness (irr-rustc-bound-constness)
                                    :asyncness (irr-rustc-bound-asyncness)
                                    :polarity (irr-rustc-bound-polarity)))

(define rustc-trait-bound-modifiers-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-trait-bound-modifiersp))
  :parents nil
  (b* ((irr (irr-rustc-trait-bound-modifiers))
       ((unless (rv-struct-shape-p x
                                   "TraitBoundModifiers"
                                   '("constness" "asyncness" "polarity")))
        (mv (list :not-a "TraitBoundModifiers" (rv-tree-summary x)) irr))
       ((mv erp constness)
        (rustc-bound-constness-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "TraitBoundModifiers.constness" erp) irr))
       ((mv erp asyncness)
        (rustc-bound-asyncness-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "TraitBoundModifiers.asyncness" erp) irr))
       ((mv erp polarity)
        (rustc-bound-polarity-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "TraitBoundModifiers.polarity" erp) irr)))
    (mv nil
        (make-rustc-trait-bound-modifiers :constness constness
                                          :asyncness asyncness
                                          :polarity polarity))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-coroutine-kind ()
  :returns (value rustc-coroutine-kindp)
  :parents nil
  (make-rustc-coroutine-kind-async :span (rustc-span-none)))

(define rustc-coroutine-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-coroutine-kindp))
  :parents nil
  (b* ((irr (irr-rustc-coroutine-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Async")
           (b* (((unless (rv-struct-shape-p x
                                            "Async"
                                            '("span" "closure_id"
                                              "return_impl_trait_id")))
                 (mv (list :not-a "CoroutineKind::Async" (rv-tree-summary x))
                     irr))
                ((mv erp span) (rv-span-from-export-tree (rv-field 0 x)))
                ((when erp) (mv (cons "CoroutineKind::Async.span" erp) irr))
                ((unless (rv-left-out-p (rv-field 1 x) :node-id))
                 (mv (list "CoroutineKind::Async.closure_id"
                           :left-out-field-differs
                           :node-id
                           (rv-tree-summary (rv-field 1 x)))
                     irr))
                ((unless (rv-left-out-p (rv-field 2 x) :node-id))
                 (mv (list "CoroutineKind::Async.return_impl_trait_id"
                           :left-out-field-differs
                           :node-id
                           (rv-tree-summary (rv-field 2 x)))
                     irr)))
             (mv nil (make-rustc-coroutine-kind-async :span span))))
          ((member-equal name '("Gen" "AsyncGen"))
           (mv (list :left-out-variant "CoroutineKind" name) irr))
          (t (mv (list :not-a "CoroutineKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-coroutine-kind-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-coroutine-kind-optionp))
  :parents nil
  (b* ((irr (rustc-coroutine-kind-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc-coroutine-kind-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-coroutine-kind-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-const ()
  :returns (value rustc-constp)
  :parents nil
  (make-rustc-const-yes :a0 (rustc-span-none)))

(define rustc-const-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-constp))
  :parents nil
  (b* ((irr (irr-rustc-const))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (b* (((unless (rv-tuple-shape-p x "Yes" 1))
                 (mv (list :not-a "Const::Yes" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Const::Yes.a0" erp) irr)))
             (mv nil (make-rustc-const-yes :a0 a0))))
          ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc-const-no))
             (mv (list :not-a "Const::No" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Const" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-str-style ()
  :returns (value rustc-str-stylep)
  :parents nil
  (make-rustc-str-style-cooked))

(define rustc-str-style-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-str-stylep))
  :parents nil
  (b* ((irr (irr-rustc-str-style))
       (name (rv-tree-name x)))
    (cond ((equal name "Cooked")
           (if (rv-tuple-shape-p x "Cooked" 0)
               (mv nil (make-rustc-str-style-cooked))
             (mv (list :not-a "StrStyle::Cooked" (rv-tree-summary x)) irr)))
          ((equal name "Raw")
           (b* (((unless (rv-tuple-shape-p x "Raw" 1))
                 (mv (list :not-a "StrStyle::Raw" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-int-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "StrStyle::Raw.a0" erp) irr)))
             (mv nil (make-rustc-str-style-raw :a0 a0))))
          (t (mv (list :not-a "StrStyle" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-str-lit ()
  :returns (value rustc-str-litp)
  :parents nil
  (make-rustc-str-lit :symbol nil
                      :suffix (rustc-symbol-option-none)
                      :symbol-unescaped nil
                      :style (irr-rustc-str-style)
                      :span (rustc-span-none)))

(define rustc-str-lit-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-str-litp))
  :parents nil
  (b* ((irr (irr-rustc-str-lit))
       ((unless (rv-struct-shape-p x
                                   "StrLit"
                                   '("symbol" "suffix" "symbol_unescaped"
                                     "style" "span")))
        (mv (list :not-a "StrLit" (rv-tree-summary x)) irr))
       ((mv erp symbol) (rv-symbol-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "StrLit.symbol" erp) irr))
       ((mv erp suffix) (rustc-symbol-option-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "StrLit.suffix" erp) irr))
       ((mv erp symbol-unescaped) (rv-symbol-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "StrLit.symbol_unescaped" erp) irr))
       ((mv erp style) (rustc-str-style-from-export-tree (rv-field 3 x)))
       ((when erp) (mv (cons "StrLit.style" erp) irr))
       ((mv erp span) (rv-span-from-export-tree (rv-field 4 x)))
       ((when erp) (mv (cons "StrLit.span" erp) irr)))
    (mv nil
        (make-rustc-str-lit :symbol symbol
                            :suffix suffix
                            :symbol-unescaped symbol-unescaped
                            :style style
                            :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-extern ()
  :returns (value rustc-externp)
  :parents nil
  (make-rustc-extern-none))

(define rustc-extern-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-externp))
  :parents nil
  (b* ((irr (irr-rustc-extern))
       (name (rv-tree-name x)))
    (cond ((equal name "None")
           (if (rv-tuple-shape-p x "None" 0)
               (mv nil (make-rustc-extern-none))
             (mv (list :not-a "Extern::None" (rv-tree-summary x)) irr)))
          ((equal name "Implicit")
           (b* (((unless (rv-tuple-shape-p x "Implicit" 1))
                 (mv (list :not-a "Extern::Implicit" (rv-tree-summary x)) irr))
                ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Extern::Implicit.a0" erp) irr)))
             (mv nil (make-rustc-extern-implicit :a0 a0))))
          ((equal name "Explicit")
           (b* (((unless (rv-tuple-shape-p x "Explicit" 2))
                 (mv (list :not-a "Extern::Explicit" (rv-tree-summary x)) irr))
                ((mv erp a0) (rustc-str-lit-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "Extern::Explicit.a0" erp) irr))
                ((mv erp a1) (rv-span-from-export-tree (rv-arg 1 x)))
                ((when erp) (mv (cons "Extern::Explicit.a1" erp) irr)))
             (mv nil (make-rustc-extern-explicit :a0 a0 :a1 a1))))
          (t (mv (list :not-a "Extern" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-fn-header ()
  :returns (value rustc-fn-headerp)
  :parents nil
  (make-rustc-fn-header :safety (irr-rustc-safety)
                        :coroutine-kind (rustc-coroutine-kind-option-none)
                        :constness (irr-rustc-const)
                        :ext (irr-rustc-extern)))

(define rustc-fn-header-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-fn-headerp))
  :parents nil
  (b* ((irr (irr-rustc-fn-header))
       ((unless (rv-struct-shape-p x
                                   "FnHeader"
                                   '("safety" "coroutine_kind" "constness"
                                     "ext")))
        (mv (list :not-a "FnHeader" (rv-tree-summary x)) irr))
       ((mv erp safety) (rustc-safety-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "FnHeader.safety" erp) irr))
       ((mv erp coroutine-kind)
        (rustc-coroutine-kind-option-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "FnHeader.coroutine_kind" erp) irr))
       ((mv erp constness) (rustc-const-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "FnHeader.constness" erp) irr))
       ((mv erp ext) (rustc-extern-from-export-tree (rv-field 3 x)))
       ((when erp) (mv (cons "FnHeader.ext" erp) irr)))
    (mv nil
        (make-rustc-fn-header :safety safety
                              :coroutine-kind coroutine-kind
                              :constness constness
                              :ext ext))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-inline ()
  :returns (value rustc-inlinep)
  :parents nil
  (make-rustc-inline-yes))

(define rustc-inline-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-inlinep))
  :parents nil
  (b* ((irr (irr-rustc-inline))
       (name (rv-tree-name x)))
    (cond ((equal name "Yes")
           (if (rv-tuple-shape-p x "Yes" 0)
               (mv nil (make-rustc-inline-yes))
             (mv (list :not-a "Inline::Yes" (rv-tree-summary x)) irr)))
          ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc-inline-no))
             (mv (list :not-a "Inline::No" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "Inline" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-mod-spans ()
  :returns (value rustc-mod-spansp)
  :parents nil
  (make-rustc-mod-spans :inner-span (rustc-span-none)
                        :inject-use-span (rustc-span-none)))

(define rustc-mod-spans-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-mod-spansp))
  :parents nil
  (b* ((irr (irr-rustc-mod-spans))
       ((unless (rv-struct-shape-p x
                                   "ModSpans"
                                   '("inner_span" "inject_use_span")))
        (mv (list :not-a "ModSpans" (rv-tree-summary x)) irr))
       ((mv erp inner-span) (rv-span-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "ModSpans.inner_span" erp) irr))
       ((mv erp inject-use-span) (rv-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "ModSpans.inject_use_span" erp) irr)))
    (mv nil
        (make-rustc-mod-spans :inner-span inner-span
                              :inject-use-span inject-use-span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-str-lit-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-str-lit-optionp))
  :parents nil
  (b* ((irr (rustc-str-lit-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc-str-lit-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-str-lit-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-ty-alias-where-clause ()
  :returns (value rustc-ty-alias-where-clausep)
  :parents nil
  (make-rustc-ty-alias-where-clause :has-where-token nil
                                    :span (rustc-span-none)))

(define rustc-ty-alias-where-clause-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-ty-alias-where-clausep))
  :parents nil
  (b* ((irr (irr-rustc-ty-alias-where-clause))
       ((unless (rv-struct-shape-p x
                                   "TyAliasWhereClause"
                                   '("has_where_token" "span")))
        (mv (list :not-a "TyAliasWhereClause" (rv-tree-summary x)) irr))
       ((mv erp has-where-token) (rv-bool-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "TyAliasWhereClause.has_where_token" erp) irr))
       ((mv erp span) (rv-span-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "TyAliasWhereClause.span" erp) irr)))
    (mv nil
        (make-rustc-ty-alias-where-clause :has-where-token has-where-token
                                          :span span))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-ty-alias-where-clauses ()
  :returns (value rustc-ty-alias-where-clausesp)
  :parents nil
  (make-rustc-ty-alias-where-clauses :before (irr-rustc-ty-alias-where-clause)
                                     :after (irr-rustc-ty-alias-where-clause)
                                     :split 0))

(define rustc-ty-alias-where-clauses-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-ty-alias-where-clausesp))
  :parents nil
  (b* ((irr (irr-rustc-ty-alias-where-clauses))
       ((unless (rv-struct-shape-p x
                                   "TyAliasWhereClauses"
                                   '("before" "after" "split")))
        (mv (list :not-a "TyAliasWhereClauses" (rv-tree-summary x)) irr))
       ((mv erp before)
        (rustc-ty-alias-where-clause-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "TyAliasWhereClauses.before" erp) irr))
       ((mv erp after)
        (rustc-ty-alias-where-clause-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "TyAliasWhereClauses.after" erp) irr))
       ((mv erp split) (rv-int-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "TyAliasWhereClauses.split" erp) irr)))
    (mv nil
        (make-rustc-ty-alias-where-clauses :before before
                                           :after after
                                           :split split))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-is-auto ()
  :returns (value rustc-is-autop)
  :parents nil
  (make-rustc-is-auto-no))

(define rustc-is-auto-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-is-autop))
  :parents nil
  (b* ((irr (irr-rustc-is-auto))
       (name (rv-tree-name x)))
    (cond ((equal name "No")
           (if (rv-tuple-shape-p x "No" 0)
               (mv nil (make-rustc-is-auto-no))
             (mv (list :not-a "IsAuto::No" (rv-tree-summary x)) irr)))
          ((member-equal name '("Yes"))
           (mv (list :left-out-variant "IsAuto" name) irr))
          (t (mv (list :not-a "IsAuto" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-impl-polarity ()
  :returns (value rustc-impl-polarityp)
  :parents nil
  (make-rustc-impl-polarity-positive))

(define rustc-impl-polarity-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-impl-polarityp))
  :parents nil
  (b* ((irr (irr-rustc-impl-polarity))
       (name (rv-tree-name x)))
    (cond ((equal name "Positive")
           (if (rv-tuple-shape-p x "Positive" 0)
               (mv nil (make-rustc-impl-polarity-positive))
             (mv (list :not-a "ImplPolarity::Positive" (rv-tree-summary x))
                 irr)))
          ((equal name "Negative")
           (b* (((unless (rv-tuple-shape-p x "Negative" 1))
                 (mv (list :not-a "ImplPolarity::Negative" (rv-tree-summary x))
                     irr))
                ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "ImplPolarity::Negative.a0" erp) irr)))
             (mv nil (make-rustc-impl-polarity-negative :a0 a0))))
          (t (mv (list :not-a "ImplPolarity" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-macro-def ()
  :returns (value rustc-macro-defp)
  :parents nil
  (make-rustc-macro-def :body (irr-rustc-delim-args) :macro-rules nil))

(define rustc-macro-def-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-macro-defp))
  :parents nil
  (b* ((irr (irr-rustc-macro-def))
       ((unless (rv-struct-shape-p x "MacroDef" '("body" "macro_rules")))
        (mv (list :not-a "MacroDef" (rv-tree-summary x)) irr))
       ((mv erp body) (rustc-delim-args-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "MacroDef.body" erp) irr))
       ((mv erp macro-rules) (rv-bool-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "MacroDef.macro_rules" erp) irr)))
    (mv nil (make-rustc-macro-def :body body :macro-rules macro-rules))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-mac-stmt-style ()
  :returns (value rustc-mac-stmt-stylep)
  :parents nil
  (make-rustc-mac-stmt-style-semicolon))

(define rustc-mac-stmt-style-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-mac-stmt-stylep))
  :parents nil
  (b* ((irr (irr-rustc-mac-stmt-style))
       (name (rv-tree-name x)))
    (cond ((equal name "Semicolon")
           (if (rv-tuple-shape-p x "Semicolon" 0)
               (mv nil (make-rustc-mac-stmt-style-semicolon))
             (mv (list :not-a "MacStmtStyle::Semicolon" (rv-tree-summary x))
                 irr)))
          ((equal name "Braces")
           (if (rv-tuple-shape-p x "Braces" 0)
               (mv nil (make-rustc-mac-stmt-style-braces))
             (mv (list :not-a "MacStmtStyle::Braces" (rv-tree-summary x))
                 irr)))
          ((equal name "NoBraces")
           (if (rv-tuple-shape-p x "NoBraces" 0)
               (mv nil (make-rustc-mac-stmt-style-no-braces))
             (mv (list :not-a "MacStmtStyle::NoBraces" (rv-tree-summary x))
                 irr)))
          (t (mv (list :not-a "MacStmtStyle" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-unsafe-source ()
  :returns (value rustc-unsafe-sourcep)
  :parents nil
  (make-rustc-unsafe-source-user-provided))

(define rustc-unsafe-source-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-unsafe-sourcep))
  :parents nil
  (b* ((irr (irr-rustc-unsafe-source))
       (name (rv-tree-name x)))
    (cond ((equal name "UserProvided")
           (if (rv-tuple-shape-p x "UserProvided" 0)
               (mv nil (make-rustc-unsafe-source-user-provided))
             (mv (list :not-a "UnsafeSource::UserProvided" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("CompilerGenerated"))
           (mv (list :left-out-variant "UnsafeSource" name) irr))
          (t (mv (list :not-a "UnsafeSource" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-block-check-mode ()
  :returns (value rustc-block-check-modep)
  :parents nil
  (make-rustc-block-check-mode-default))

(define rustc-block-check-mode-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-block-check-modep))
  :parents nil
  (b* ((irr (irr-rustc-block-check-mode))
       (name (rv-tree-name x)))
    (cond ((equal name "Default")
           (if (rv-tuple-shape-p x "Default" 0)
               (mv nil (make-rustc-block-check-mode-default))
             (mv (list :not-a "BlockCheckMode::Default" (rv-tree-summary x))
                 irr)))
          ((equal name "Unsafe")
           (b* (((unless (rv-tuple-shape-p x "Unsafe" 1))
                 (mv (list :not-a "BlockCheckMode::Unsafe" (rv-tree-summary x))
                     irr))
                ((mv erp a0)
                 (rustc-unsafe-source-from-export-tree (rv-arg 0 x)))
                ((when erp) (mv (cons "BlockCheckMode::Unsafe.a0" erp) irr)))
             (mv nil (make-rustc-block-check-mode-unsafe :a0 a0))))
          (t (mv (list :not-a "BlockCheckMode" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-label ()
  :returns (value rustc-labelp)
  :parents nil
  (make-rustc-label :ident (make-rustc-ident :name nil
                                             :span (rustc-span-none))))

(define rustc-label-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-labelp))
  :parents nil
  (b* ((irr (irr-rustc-label))
       ((unless (rv-struct-shape-p x "Label" '("ident")))
        (mv (list :not-a "Label" (rv-tree-summary x)) irr))
       ((mv erp ident) (rv-ident-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Label.ident" erp) irr)))
    (mv nil (make-rustc-label :ident ident))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-label-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-label-optionp))
  :parents nil
  (b* ((irr (rustc-label-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc-label-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-label-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-for-loop-kind ()
  :returns (value rustc-for-loop-kindp)
  :parents nil
  (make-rustc-for-loop-kind-for))

(define rustc-for-loop-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-for-loop-kindp))
  :parents nil
  (b* ((irr (irr-rustc-for-loop-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "For")
           (if (rv-tuple-shape-p x "For" 0)
               (mv nil (make-rustc-for-loop-kind-for))
             (mv (list :not-a "ForLoopKind::For" (rv-tree-summary x)) irr)))
          ((member-equal name '("ForAwait"))
           (mv (list :left-out-variant "ForLoopKind" name) irr))
          (t (mv (list :not-a "ForLoopKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-match-kind ()
  :returns (value rustc-match-kindp)
  :parents nil
  (make-rustc-match-kind-prefix))

(define rustc-match-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-match-kindp))
  :parents nil
  (b* ((irr (irr-rustc-match-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Prefix")
           (if (rv-tuple-shape-p x "Prefix" 0)
               (mv nil (make-rustc-match-kind-prefix))
             (mv (list :not-a "MatchKind::Prefix" (rv-tree-summary x)) irr)))
          ((member-equal name '("Postfix"))
           (mv (list :left-out-variant "MatchKind" name) irr))
          (t (mv (list :not-a "MatchKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-closure-binder ()
  :returns (value rustc-closure-binderp)
  :parents nil
  (make-rustc-closure-binder-not-present))

(define rustc-closure-binder-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-closure-binderp))
  :parents nil
  (b* ((irr (irr-rustc-closure-binder))
       (name (rv-tree-name x)))
    (cond ((equal name "NotPresent")
           (if (rv-tuple-shape-p x "NotPresent" 0)
               (mv nil (make-rustc-closure-binder-not-present))
             (mv (list :not-a "ClosureBinder::NotPresent" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("For"))
           (mv (list :left-out-variant "ClosureBinder" name) irr))
          (t (mv (list :not-a "ClosureBinder" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-capture-by ()
  :returns (value rustc-capture-byp)
  :parents nil
  (make-rustc-capture-by-value :move-kw (rustc-span-none)))

(define rustc-capture-by-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-capture-byp))
  :parents nil
  (b* ((irr (irr-rustc-capture-by))
       (name (rv-tree-name x)))
    (cond ((equal name "Value")
           (b* (((unless (rv-struct-shape-p x "Value" '("move_kw")))
                 (mv (list :not-a "CaptureBy::Value" (rv-tree-summary x)) irr))
                ((mv erp move-kw) (rv-span-from-export-tree (rv-field 0 x)))
                ((when erp) (mv (cons "CaptureBy::Value.move_kw" erp) irr)))
             (mv nil (make-rustc-capture-by-value :move-kw move-kw))))
          ((equal name "Ref")
           (if (rv-tuple-shape-p x "Ref" 0)
               (mv nil (make-rustc-capture-by-ref))
             (mv (list :not-a "CaptureBy::Ref" (rv-tree-summary x)) irr)))
          ((member-equal name '("Use"))
           (mv (list :left-out-variant "CaptureBy" name) irr))
          (t (mv (list :not-a "CaptureBy" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-movability ()
  :returns (value rustc-movabilityp)
  :parents nil
  (make-rustc-movability-movable))

(define rustc-movability-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-movabilityp))
  :parents nil
  (b* ((irr (irr-rustc-movability))
       (name (rv-tree-name x)))
    (cond ((equal name "Movable")
           (if (rv-tuple-shape-p x "Movable" 0)
               (mv nil (make-rustc-movability-movable))
             (mv (list :not-a "Movability::Movable" (rv-tree-summary x)) irr)))
          ((member-equal name '("Static"))
           (mv (list :left-out-variant "Movability" name) irr))
          (t (mv (list :not-a "Movability" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-gen-block-kind ()
  :returns (value rustc-gen-block-kindp)
  :parents nil
  (make-rustc-gen-block-kind-async))

(define rustc-gen-block-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-gen-block-kindp))
  :parents nil
  (b* ((irr (irr-rustc-gen-block-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Async")
           (if (rv-tuple-shape-p x "Async" 0)
               (mv nil (make-rustc-gen-block-kind-async))
             (mv (list :not-a "GenBlockKind::Async" (rv-tree-summary x)) irr)))
          ((member-equal name '("Gen" "AsyncGen"))
           (mv (list :left-out-variant "GenBlockKind" name) irr))
          (t (mv (list :not-a "GenBlockKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-range-limits ()
  :returns (value rustc-range-limitsp)
  :parents nil
  (make-rustc-range-limits-half-open))

(define rustc-range-limits-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-range-limitsp))
  :parents nil
  (b* ((irr (irr-rustc-range-limits))
       (name (rv-tree-name x)))
    (cond ((equal name "HalfOpen")
           (if (rv-tuple-shape-p x "HalfOpen" 0)
               (mv nil (make-rustc-range-limits-half-open))
             (mv (list :not-a "RangeLimits::HalfOpen" (rv-tree-summary x))
                 irr)))
          ((equal name "Closed")
           (if (rv-tuple-shape-p x "Closed" 0)
               (mv nil (make-rustc-range-limits-closed))
             (mv (list :not-a "RangeLimits::Closed" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "RangeLimits" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-borrow-kind ()
  :returns (value rustc-borrow-kindp)
  :parents nil
  (make-rustc-borrow-kind-ref))

(define rustc-borrow-kind-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-borrow-kindp))
  :parents nil
  (b* ((irr (irr-rustc-borrow-kind))
       (name (rv-tree-name x)))
    (cond ((equal name "Ref")
           (if (rv-tuple-shape-p x "Ref" 0)
               (mv nil (make-rustc-borrow-kind-ref))
             (mv (list :not-a "BorrowKind::Ref" (rv-tree-summary x)) irr)))
          ((equal name "Raw")
           (if (rv-tuple-shape-p x "Raw" 0)
               (mv nil (make-rustc-borrow-kind-raw))
             (mv (list :not-a "BorrowKind::Raw" (rv-tree-summary x)) irr)))
          (t (mv (list :not-a "BorrowKind" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rustc-lifetime-option-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-lifetime-optionp))
  :parents nil
  (b* ((irr (rustc-lifetime-option-none))
       ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
       ((unless (rv-tuple-shape-p x "Some" 1))
        (mv (list :not-a "Option" (rv-tree-summary x)) irr))
       ((mv erp value) (rustc-lifetime-from-export-tree (rv-arg 0 x)))
       ((when erp) (mv (cons "Some" erp) irr)))
    (mv nil (rustc-lifetime-option-some value))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-trait-object-syntax ()
  :returns (value rustc-trait-object-syntaxp)
  :parents nil
  (make-rustc-trait-object-syntax-dyn))

(define rustc-trait-object-syntax-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-trait-object-syntaxp))
  :parents nil
  (b* ((irr (irr-rustc-trait-object-syntax))
       (name (rv-tree-name x)))
    (cond ((equal name "Dyn")
           (if (rv-tuple-shape-p x "Dyn" 0)
               (mv nil (make-rustc-trait-object-syntax-dyn))
             (mv (list :not-a "TraitObjectSyntax::Dyn" (rv-tree-summary x))
                 irr)))
          ((equal name "None")
           (if (rv-tuple-shape-p x "None" 0)
               (mv nil (make-rustc-trait-object-syntax-none))
             (mv (list :not-a "TraitObjectSyntax::None" (rv-tree-summary x))
                 irr)))
          ((member-equal name '("DynStar"))
           (mv (list :left-out-variant "TraitObjectSyntax" name) irr))
          (t (mv (list :not-a "TraitObjectSyntax" (rv-tree-summary x)) irr)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-attr-kind ()
  :returns (value rustc-attr-kindp)
  :parents nil
  (make-rustc-attr-kind-doc-comment :a0 (irr-rustc-comment-kind) :a1 nil))

(define irr-rustc-angle-bracketed-args ()
  :returns (value rustc-angle-bracketed-argsp)
  :parents nil
  (make-rustc-angle-bracketed-args :span (rustc-span-none) :args nil))

(define irr-rustc-generic-arg ()
  :returns (value rustc-generic-argp)
  :parents nil
  (make-rustc-generic-arg-lifetime :a0 (irr-rustc-lifetime)))

(define irr-rustc-ty-kind ()
  :returns (value rustc-ty-kindp)
  :parents nil
  (make-rustc-ty-kind-never))

(define irr-rustc-expr-kind ()
  :returns (value rustc-expr-kindp)
  :parents nil
  (make-rustc-expr-kind-lit :a0 (irr-rustc-lit)))

(define irr-rustc-pat-kind ()
  :returns (value rustc-pat-kindp)
  :parents nil
  (make-rustc-pat-kind-wild))

(define irr-rustc-attr-token-stream ()
  :returns (value rustc-attr-token-streamp)
  :parents nil
  (make-rustc-attr-token-stream :a0 nil))

(define irr-rustc-attr-token-tree ()
  :returns (value rustc-attr-token-treep)
  :parents nil
  (make-rustc-attr-token-tree-token :a0 (irr-rustc-token)
                                    :a1 (irr-rustc-spacing)))

(define irr-rustc-stmt-kind ()
  :returns (value rustc-stmt-kindp)
  :parents nil
  (make-rustc-stmt-kind-empty))

(define irr-rustc-local-kind ()
  :returns (value rustc-local-kindp)
  :parents nil
  (make-rustc-local-kind-decl))

(define irr-rustc-item-kind ()
  :returns (value rustc-item-kindp)
  :parents nil
  (make-rustc-item-kind-extern-crate :a0 (rustc-symbol-option-none)))

(define irr-rustc-use-tree-kind ()
  :returns (value rustc-use-tree-kindp)
  :parents nil
  (make-rustc-use-tree-kind-simple :a0 (rustc-ident-option-none)))

(define irr-rustc-generic-bound ()
  :returns (value rustc-generic-boundp)
  :parents nil
  (make-rustc-generic-bound-outlives :a0 (irr-rustc-lifetime)))

(define irr-rustc-precise-capturing-arg ()
  :returns (value rustc-precise-capturing-argp)
  :parents nil
  (make-rustc-precise-capturing-arg-lifetime :a0 (irr-rustc-lifetime)))

(define irr-rustc-generic-param-kind ()
  :returns (value rustc-generic-param-kindp)
  :parents nil
  (make-rustc-generic-param-kind-lifetime))

(define irr-rustc-where-clause ()
  :returns (value rustc-where-clausep)
  :parents nil
  (make-rustc-where-clause :has-where-token nil
                           :predicates nil
                           :span (rustc-span-none)))

(define irr-rustc-where-region-predicate ()
  :returns (value rustc-where-region-predicatep)
  :parents nil
  (make-rustc-where-region-predicate :lifetime (irr-rustc-lifetime)
                                     :bounds nil))

(define irr-rustc-fn-ret-ty ()
  :returns (value rustc-fn-ret-typ)
  :parents nil
  (make-rustc-fn-ret-ty-default :a0 (rustc-span-none)))

(define irr-rustc-mod-kind ()
  :returns (value rustc-mod-kindp)
  :parents nil
  (make-rustc-mod-kind-unloaded))

(define irr-rustc-visibility-kind ()
  :returns (value rustc-visibility-kindp)
  :parents nil
  (make-rustc-visibility-kind-public))

(define irr-rustc-foreign-mod ()
  :returns (value rustc-foreign-modp)
  :parents nil
  (make-rustc-foreign-mod :extern-span (rustc-span-none)
                          :safety (irr-rustc-safety)
                          :abi (rustc-str-lit-option-none)
                          :items nil))

(define irr-rustc-enum-def ()
  :returns (value rustc-enum-defp)
  :parents nil
  (make-rustc-enum-def :variants nil))

(define irr-rustc-variant-data ()
  :returns (value rustc-variant-datap)
  :parents nil
  (make-rustc-variant-data-unit))

(define irr-rustc-struct-rest ()
  :returns (value rustc-struct-restp)
  :parents nil
  (make-rustc-struct-rest-rest :a0 (rustc-span-none)))

(define irr-rustc-assoc-item-constraint-kind ()
  :returns (value rustc-assoc-item-constraint-kindp)
  :parents nil
  (make-rustc-assoc-item-constraint-kind-bound :bounds nil))

(define irr-rustc-attr-args ()
  :returns (value rustc-attr-argsp)
  :parents nil
  (make-rustc-attr-args-empty))

(define irr-rustc-attribute ()
  :returns (value rustc-attributep)
  :parents nil
  (make-rustc-attribute :kind (irr-rustc-attr-kind)
                        :id 0
                        :style (irr-rustc-attr-style)
                        :span (rustc-span-none)))

(define irr-rustc-path ()
  :returns (value rustc-pathp)
  :parents nil
  (make-rustc-path :span (rustc-span-none)
                   :segments nil
                   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-path-segment ()
  :returns (value rustc-path-segmentp)
  :parents nil
  (make-rustc-path-segment :ident (make-rustc-ident :name nil
                                                    :span (rustc-span-none))
                           :args (rustc-generic-args-option-none)))

(define irr-rustc-generic-args ()
  :returns (value rustc-generic-argsp)
  :parents nil
  (make-rustc-generic-args-angle-bracketed
   :a0 (irr-rustc-angle-bracketed-args)))

(define irr-rustc-angle-bracketed-arg ()
  :returns (value rustc-angle-bracketed-argp)
  :parents nil
  (make-rustc-angle-bracketed-arg-arg :a0 (irr-rustc-generic-arg)))

(define irr-rustc-ty ()
  :returns (value rustc-typ)
  :parents nil
  (make-rustc-ty :kind (irr-rustc-ty-kind)
                 :span (rustc-span-none)
                 :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-expr ()
  :returns (value rustc-exprp)
  :parents nil
  (make-rustc-expr :kind (irr-rustc-expr-kind)
                   :span (rustc-span-none)
                   :attrs nil
                   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-pat ()
  :returns (value rustc-patp)
  :parents nil
  (make-rustc-pat :kind (irr-rustc-pat-kind)
                  :span (rustc-span-none)
                  :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-lazy-attr-token-stream ()
  :returns (value rustc-lazy-attr-token-streamp)
  :parents nil
  (make-rustc-lazy-attr-token-stream :a0 (irr-rustc-attr-token-stream)))

(define irr-rustc-block ()
  :returns (value rustc-blockp)
  :parents nil
  (make-rustc-block :stmts nil
                    :rules (irr-rustc-block-check-mode)
                    :span (rustc-span-none)
                    :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-stmt ()
  :returns (value rustc-stmtp)
  :parents nil
  (make-rustc-stmt :kind (irr-rustc-stmt-kind) :span (rustc-span-none)))

(define irr-rustc-generics ()
  :returns (value rustc-genericsp)
  :parents nil
  (make-rustc-generics :params nil
                       :where-clause (irr-rustc-where-clause)
                       :span (rustc-span-none)))

(define irr-rustc-generic-param ()
  :returns (value rustc-generic-paramp)
  :parents nil
  (make-rustc-generic-param :ident (make-rustc-ident :name nil
                                                     :span (rustc-span-none))
                            :attrs nil
                            :bounds nil
                            :kind (irr-rustc-generic-param-kind)
                            :colon-span (rustc-span-option-none)))

(define irr-rustc-fn-decl ()
  :returns (value rustc-fn-declp)
  :parents nil
  (make-rustc-fn-decl :inputs nil :output (irr-rustc-fn-ret-ty)))

(define irr-rustc-visibility ()
  :returns (value rustc-visibilityp)
  :parents nil
  (make-rustc-visibility :kind (irr-rustc-visibility-kind)
                         :span (rustc-span-none)
                         :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-assoc-item-constraint ()
  :returns (value rustc-assoc-item-constraintp)
  :parents nil
  (make-rustc-assoc-item-constraint
   :ident (make-rustc-ident :name nil :span (rustc-span-none))
   :gen-args (rustc-generic-args-option-none)
   :kind (irr-rustc-assoc-item-constraint-kind)
   :span (rustc-span-none)))

(define irr-rustc-parenthesized-args ()
  :returns (value rustc-parenthesized-argsp)
  :parents nil
  (make-rustc-parenthesized-args :span (rustc-span-none)
                                 :inputs nil
                                 :inputs-span (rustc-span-none)
                                 :output (irr-rustc-fn-ret-ty)))

(define irr-rustc-attr-item ()
  :returns (value rustc-attr-itemp)
  :parents nil
  (make-rustc-attr-item :unsafety (irr-rustc-safety)
                        :path (irr-rustc-path)
                        :args (irr-rustc-attr-args)
                        :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-anon-const ()
  :returns (value rustc-anon-constp)
  :parents nil
  (make-rustc-anon-const :value (irr-rustc-expr)))

(define irr-rustc-method-call ()
  :returns (value rustc-method-callp)
  :parents nil
  (make-rustc-method-call :seg (irr-rustc-path-segment)
                          :receiver (irr-rustc-expr)
                          :args nil
                          :span (rustc-span-none)))

(define irr-rustc-q-self ()
  :returns (value rustc-q-selfp)
  :parents nil
  (make-rustc-q-self :ty (irr-rustc-ty)
                     :path-span (rustc-span-none)
                     :position 0))

(define irr-rustc-pat-field ()
  :returns (value rustc-pat-fieldp)
  :parents nil
  (make-rustc-pat-field :ident (make-rustc-ident :name nil
                                                 :span (rustc-span-none))
                        :pat (irr-rustc-pat)
                        :is-shorthand nil
                        :attrs nil
                        :span (rustc-span-none)))

(define irr-rustc-mac-call ()
  :returns (value rustc-mac-callp)
  :parents nil
  (make-rustc-mac-call :path (irr-rustc-path) :args (irr-rustc-delim-args)))

(define irr-rustc-attrs-target ()
  :returns (value rustc-attrs-targetp)
  :parents nil
  (make-rustc-attrs-target :attrs nil
                           :tokens (irr-rustc-lazy-attr-token-stream)))

(define irr-rustc-local ()
  :returns (value rustc-localp)
  :parents nil
  (make-rustc-local :pat (irr-rustc-pat)
                    :ty (rustc-ty-option-none)
                    :kind (irr-rustc-local-kind)
                    :span (rustc-span-none)
                    :colon-sp (rustc-span-option-none)
                    :attrs nil
                    :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-use-tree ()
  :returns (value rustc-use-treep)
  :parents nil
  (make-rustc-use-tree :prefix (irr-rustc-path)
                       :kind (irr-rustc-use-tree-kind)
                       :span (rustc-span-none)))

(define irr-rustc-static-item ()
  :returns (value rustc-static-itemp)
  :parents nil
  (make-rustc-static-item :ty (irr-rustc-ty)
                          :safety (irr-rustc-safety)
                          :mutability (irr-rustc-mutability)
                          :expr (rustc-expr-option-none)))

(define irr-rustc-const-item ()
  :returns (value rustc-const-itemp)
  :parents nil
  (make-rustc-const-item :defaultness (irr-rustc-defaultness)
                         :generics (irr-rustc-generics)
                         :ty (irr-rustc-ty)
                         :expr (rustc-expr-option-none)))

(define irr-rustc-trait-ref ()
  :returns (value rustc-trait-refp)
  :parents nil
  (make-rustc-trait-ref :path (irr-rustc-path)))

(define irr-rustc-where-bound-predicate ()
  :returns (value rustc-where-bound-predicatep)
  :parents nil
  (make-rustc-where-bound-predicate :bound-generic-params nil
                                    :bounded-ty (irr-rustc-ty)
                                    :bounds nil))

(define irr-rustc-where-eq-predicate ()
  :returns (value rustc-where-eq-predicatep)
  :parents nil
  (make-rustc-where-eq-predicate :lhs-ty (irr-rustc-ty)
                                 :rhs-ty (irr-rustc-ty)))

(define irr-rustc-fn-sig ()
  :returns (value rustc-fn-sigp)
  :parents nil
  (make-rustc-fn-sig :header (irr-rustc-fn-header)
                     :decl (irr-rustc-fn-decl)
                     :span (rustc-span-none)))

(define irr-rustc-param ()
  :returns (value rustc-paramp)
  :parents nil
  (make-rustc-param :attrs nil
                    :ty (irr-rustc-ty)
                    :pat (irr-rustc-pat)
                    :span (rustc-span-none)))

(define irr-rustc-item ()
  :returns (value rustc-itemp)
  :parents nil
  (make-rustc-item :attrs nil
                   :span (rustc-span-none)
                   :vis (irr-rustc-visibility)
                   :ident (make-rustc-ident :name nil :span (rustc-span-none))
                   :kind (irr-rustc-item-kind)
                   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-ty-alias ()
  :returns (value rustc-ty-aliasp)
  :parents nil
  (make-rustc-ty-alias :defaultness (irr-rustc-defaultness)
                       :generics (irr-rustc-generics)
                       :where-clauses (irr-rustc-ty-alias-where-clauses)
                       :bounds nil
                       :ty (rustc-ty-option-none)))

(define irr-rustc-variant ()
  :returns (value rustc-variantp)
  :parents nil
  (make-rustc-variant :attrs nil
                      :span (rustc-span-none)
                      :vis (irr-rustc-visibility)
                      :ident (make-rustc-ident :name nil
                                               :span (rustc-span-none))
                      :data (irr-rustc-variant-data)
                      :disr-expr (rustc-anon-const-option-none)))

(define irr-rustc-field-def ()
  :returns (value rustc-field-defp)
  :parents nil
  (make-rustc-field-def :attrs nil
                        :span (rustc-span-none)
                        :vis (irr-rustc-visibility)
                        :safety (irr-rustc-safety)
                        :ident (rustc-ident-option-none)
                        :ty (irr-rustc-ty)))

(define irr-rustc-trait ()
  :returns (value rustc-traitp)
  :parents nil
  (make-rustc-trait :safety (irr-rustc-safety)
                    :is-auto (irr-rustc-is-auto)
                    :generics (irr-rustc-generics)
                    :bounds nil
                    :items nil))

(define irr-rustc-impl ()
  :returns (value rustc-implp)
  :parents nil
  (make-rustc-impl :defaultness (irr-rustc-defaultness)
                   :safety (irr-rustc-safety)
                   :generics (irr-rustc-generics)
                   :constness (irr-rustc-const)
                   :polarity (irr-rustc-impl-polarity)
                   :of-trait (rustc-trait-ref-option-none)
                   :self-ty (irr-rustc-ty)
                   :items nil))

(define irr-rustc-arm ()
  :returns (value rustc-armp)
  :parents nil
  (make-rustc-arm :attrs nil
                  :pat (irr-rustc-pat)
                  :guard (rustc-expr-option-none)
                  :body (rustc-expr-option-none)
                  :span (rustc-span-none)))

(define irr-rustc-closure ()
  :returns (value rustc-closurep)
  :parents nil
  (make-rustc-closure :binder (irr-rustc-closure-binder)
                      :capture-clause (irr-rustc-capture-by)
                      :constness (irr-rustc-const)
                      :coroutine-kind (rustc-coroutine-kind-option-none)
                      :movability (irr-rustc-movability)
                      :fn-decl (irr-rustc-fn-decl)
                      :body (irr-rustc-expr)
                      :fn-decl-span (rustc-span-none)
                      :fn-arg-span (rustc-span-none)))

(define irr-rustc-struct-expr ()
  :returns (value rustc-struct-exprp)
  :parents nil
  (make-rustc-struct-expr :qself (rustc-q-self-option-none)
                          :path (irr-rustc-path)
                          :fields nil
                          :rest (irr-rustc-struct-rest)))

(define irr-rustc-expr-field ()
  :returns (value rustc-expr-fieldp)
  :parents nil
  (make-rustc-expr-field :attrs nil
                         :span (rustc-span-none)
                         :ident (make-rustc-ident :name nil
                                                  :span (rustc-span-none))
                         :expr (irr-rustc-expr)
                         :is-shorthand nil))

(define irr-rustc-mut-ty ()
  :returns (value rustc-mut-typ)
  :parents nil
  (make-rustc-mut-ty :ty (irr-rustc-ty) :mutbl (irr-rustc-mutability)))

(define irr-rustc-bare-fn-ty ()
  :returns (value rustc-bare-fn-typ)
  :parents nil
  (make-rustc-bare-fn-ty :safety (irr-rustc-safety)
                         :ext (irr-rustc-extern)
                         :generic-params nil
                         :decl (irr-rustc-fn-decl)
                         :decl-span (rustc-span-none)))

(define irr-rustc-term ()
  :returns (value rustc-termp)
  :parents nil
  (make-rustc-term-ty :a0 (irr-rustc-ty)))

(define irr-rustc-normal-attr ()
  :returns (value rustc-normal-attrp)
  :parents nil
  (make-rustc-normal-attr :item (irr-rustc-attr-item)
                          :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-poly-trait-ref ()
  :returns (value rustc-poly-trait-refp)
  :parents nil
  (make-rustc-poly-trait-ref :bound-generic-params nil
                             :modifiers (irr-rustc-trait-bound-modifiers)
                             :trait-ref (irr-rustc-trait-ref)
                             :span (rustc-span-none)))

(define irr-rustc-where-predicate-kind ()
  :returns (value rustc-where-predicate-kindp)
  :parents nil
  (make-rustc-where-predicate-kind-bound-predicate
   :a0 (irr-rustc-where-bound-predicate)))

(define irr-rustc-fn ()
  :returns (value rustc-fnp)
  :parents nil
  (make-rustc-fn :defaultness (irr-rustc-defaultness)
                 :generics (irr-rustc-generics)
                 :sig (irr-rustc-fn-sig)
                 :body (rustc-block-option-none)))

(define irr-rustc-foreign-item-kind ()
  :returns (value rustc-foreign-item-kindp)
  :parents nil
  (make-rustc-foreign-item-kind-static :a0 (irr-rustc-static-item)))

(define irr-rustc-assoc-item-kind ()
  :returns (value rustc-assoc-item-kindp)
  :parents nil
  (make-rustc-assoc-item-kind-const :a0 (irr-rustc-const-item)))

(define irr-rustc-mac-call-stmt ()
  :returns (value rustc-mac-call-stmtp)
  :parents nil
  (make-rustc-mac-call-stmt
   :mac (irr-rustc-mac-call)
   :style (irr-rustc-mac-stmt-style)
   :attrs nil
   :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-where-predicate ()
  :returns (value rustc-where-predicatep)
  :parents nil
  (make-rustc-where-predicate :attrs nil
                              :kind (irr-rustc-where-predicate-kind)
                              :span (rustc-span-none)))

(define irr-rustc-foreign-item ()
  :returns (value rustc-foreign-itemp)
  :parents nil
  (make-rustc-foreign-item :attrs nil
                           :span (rustc-span-none)
                           :vis (irr-rustc-visibility)
                           :ident (make-rustc-ident :name nil
                                                    :span (rustc-span-none))
                           :kind (irr-rustc-foreign-item-kind)
                           :tokens (rustc-lazy-attr-token-stream-option-none)))

(define irr-rustc-assoc-item ()
  :returns (value rustc-assoc-itemp)
  :parents nil
  (make-rustc-assoc-item :attrs nil
                         :span (rustc-span-none)
                         :vis (irr-rustc-visibility)
                         :ident (make-rustc-ident :name nil
                                                  :span (rustc-span-none))
                         :kind (irr-rustc-assoc-item-kind)
                         :tokens (rustc-lazy-attr-token-stream-option-none)))

(defines rustc-syntax-trees-from-export-trees

  (define rustc-attribute-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attributep))
    :parents nil
    (b* ((irr (irr-rustc-attribute))
         ((unless (rv-struct-shape-p x
                                     "Attribute"
                                     '("kind" "id" "style" "span")))
          (mv (list :not-a "Attribute" (rv-tree-summary x)) irr))
         ((mv erp kind) (rustc-attr-kind-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Attribute.kind" erp) irr))
         ((mv erp id) (rv-attr-id-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Attribute.id" erp) irr))
         ((mv erp style) (rustc-attr-style-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Attribute.style" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Attribute.span" erp) irr)))
      (mv nil
          (make-rustc-attribute :kind kind :id id :style style :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-attr-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attr-kindp))
    :parents nil
    (b* ((irr (irr-rustc-attr-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Normal")
             (b* (((unless (rv-tuple-shape-p x "Normal" 1))
                   (mv (list :not-a "AttrKind::Normal" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-normal-attr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrKind::Normal.a0" erp) irr)))
               (mv nil (make-rustc-attr-kind-normal :a0 a0))))
            ((equal name "DocComment")
             (b* (((unless (rv-tuple-shape-p x "DocComment" 2))
                   (mv (list :not-a "AttrKind::DocComment" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-comment-kind-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrKind::DocComment.a0" erp) irr))
                  ((mv erp a1) (rv-symbol-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "AttrKind::DocComment.a1" erp) irr)))
               (mv nil (make-rustc-attr-kind-doc-comment :a0 a0 :a1 a1))))
            (t (mv (list :not-a "AttrKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-normal-attr-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-normal-attrp))
    :parents nil
    (b* ((irr (irr-rustc-normal-attr))
         ((unless (rv-struct-shape-p x "NormalAttr" '("item" "tokens")))
          (mv (list :not-a "NormalAttr" (rv-tree-summary x)) irr))
         ((mv erp item) (rustc-attr-item-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "NormalAttr.item" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 1
                                                                          x)))
         ((when erp) (mv (cons "NormalAttr.tokens" erp) irr)))
      (mv nil (make-rustc-normal-attr :item item :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-attr-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attr-itemp))
    :parents nil
    (b* ((irr (irr-rustc-attr-item))
         ((unless (rv-struct-shape-p x
                                     "AttrItem"
                                     '("unsafety" "path" "args" "tokens")))
          (mv (list :not-a "AttrItem" (rv-tree-summary x)) irr))
         ((mv erp unsafety) (rustc-safety-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "AttrItem.unsafety" erp) irr))
         ((mv erp path) (rustc-path-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AttrItem.path" erp) irr))
         ((mv erp args) (rustc-attr-args-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "AttrItem.args" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 3
                                                                          x)))
         ((when erp) (mv (cons "AttrItem.tokens" erp) irr)))
      (mv nil
          (make-rustc-attr-item :unsafety unsafety
                                :path path
                                :args args
                                :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-path-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-pathp))
    :parents nil
    (b* ((irr (irr-rustc-path))
         ((unless (rv-struct-shape-p x "Path" '("span" "segments" "tokens")))
          (mv (list :not-a "Path" (rv-tree-summary x)) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Path.span" erp) irr))
         ((mv erp segments)
          (rustc-path-segment-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Path.segments" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 2
                                                                          x)))
         ((when erp) (mv (cons "Path.tokens" erp) irr)))
      (mv nil (make-rustc-path :span span :segments segments :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-path-segment-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-path-segmentp))
    :parents nil
    (b* ((irr (irr-rustc-path-segment))
         ((unless (rv-struct-shape-p x "PathSegment" '("ident" "id" "args")))
          (mv (list :not-a "PathSegment" (rv-tree-summary x)) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "PathSegment.ident" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "PathSegment.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp args)
          (rustc-generic-args-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "PathSegment.args" erp) irr)))
      (mv nil (make-rustc-path-segment :ident ident :args args)))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-argsp))
    :parents nil
    (b* ((irr (irr-rustc-generic-args))
         (name (rv-tree-name x)))
      (cond ((equal name "AngleBracketed")
             (b* (((unless (rv-tuple-shape-p x "AngleBracketed" 1))
                   (mv (list :not-a
                             "GenericArgs::AngleBracketed"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-angle-bracketed-args-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "GenericArgs::AngleBracketed.a0" erp) irr)))
               (mv nil (make-rustc-generic-args-angle-bracketed :a0 a0))))
            ((equal name "Parenthesized")
             (b* (((unless (rv-tuple-shape-p x "Parenthesized" 1))
                   (mv (list :not-a
                             "GenericArgs::Parenthesized"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-parenthesized-args-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "GenericArgs::Parenthesized.a0" erp) irr)))
               (mv nil (make-rustc-generic-args-parenthesized :a0 a0))))
            ((member-equal name '("ParenthesizedElided"))
             (mv (list :left-out-variant "GenericArgs" name) irr))
            (t (mv (list :not-a "GenericArgs" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-angle-bracketed-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-angle-bracketed-argsp))
    :parents nil
    (b* ((irr (irr-rustc-angle-bracketed-args))
         ((unless (rv-struct-shape-p x "AngleBracketedArgs" '("span" "args")))
          (mv (list :not-a "AngleBracketedArgs" (rv-tree-summary x)) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "AngleBracketedArgs.span" erp) irr))
         ((mv erp args)
          (rustc-angle-bracketed-arg-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AngleBracketedArgs.args" erp) irr)))
      (mv nil (make-rustc-angle-bracketed-args :span span :args args)))
    :measure (rustc-export-tree-count x))

  (define rustc-angle-bracketed-arg-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-angle-bracketed-argp))
    :parents nil
    (b* ((irr (irr-rustc-angle-bracketed-arg))
         (name (rv-tree-name x)))
      (cond ((equal name "Arg")
             (b* (((unless (rv-tuple-shape-p x "Arg" 1))
                   (mv (list :not-a
                             "AngleBracketedArg::Arg"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-generic-arg-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AngleBracketedArg::Arg.a0" erp) irr)))
               (mv nil (make-rustc-angle-bracketed-arg-arg :a0 a0))))
            ((equal name "Constraint")
             (b* (((unless (rv-tuple-shape-p x "Constraint" 1))
                   (mv (list :not-a
                             "AngleBracketedArg::Constraint"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-assoc-item-constraint-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "AngleBracketedArg::Constraint.a0" erp) irr)))
               (mv nil (make-rustc-angle-bracketed-arg-constraint :a0 a0))))
            (t
             (mv (list :not-a "AngleBracketedArg" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-arg-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-argp))
    :parents nil
    (b* ((irr (irr-rustc-generic-arg))
         (name (rv-tree-name x)))
      (cond ((equal name "Lifetime")
             (b* (((unless (rv-tuple-shape-p x "Lifetime" 1))
                   (mv (list :not-a "GenericArg::Lifetime" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-lifetime-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericArg::Lifetime.a0" erp) irr)))
               (mv nil (make-rustc-generic-arg-lifetime :a0 a0))))
            ((equal name "Type")
             (b* (((unless (rv-tuple-shape-p x "Type" 1))
                   (mv (list :not-a "GenericArg::Type" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericArg::Type.a0" erp) irr)))
               (mv nil (make-rustc-generic-arg-type :a0 a0))))
            ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "GenericArg::Const" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericArg::Const.a0" erp) irr)))
               (mv nil (make-rustc-generic-arg-const :a0 a0))))
            (t (mv (list :not-a "GenericArg" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-typ))
    :parents nil
    (b* ((irr (irr-rustc-ty))
         ((unless (rv-struct-shape-p x "Ty" '("id" "kind" "span" "tokens")))
          (mv (list :not-a "Ty" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Ty.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc-ty-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Ty.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Ty.span" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 3
                                                                          x)))
         ((when erp) (mv (cons "Ty.tokens" erp) irr)))
      (mv nil (make-rustc-ty :kind kind :span span :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-ty-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-ty-kindp))
    :parents nil
    (b* ((irr (irr-rustc-ty-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Slice")
             (b* (((unless (rv-tuple-shape-p x "Slice" 1))
                   (mv (list :not-a "TyKind::Slice" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Slice.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-slice :a0 a0))))
            ((equal name "Array")
             (b* (((unless (rv-tuple-shape-p x "Array" 2))
                   (mv (list :not-a "TyKind::Array" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Array.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-anon-const-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::Array.a1" erp) irr)))
               (mv nil (make-rustc-ty-kind-array :a0 a0 :a1 a1))))
            ((equal name "Ptr")
             (b* (((unless (rv-tuple-shape-p x "Ptr" 1))
                   (mv (list :not-a "TyKind::Ptr" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-mut-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Ptr.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-ptr :a0 a0))))
            ((equal name "Ref")
             (b* (((unless (rv-tuple-shape-p x "Ref" 2))
                   (mv (list :not-a "TyKind::Ref" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-lifetime-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Ref.a0" erp) irr))
                  ((mv erp a1) (rustc-mut-ty-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::Ref.a1" erp) irr)))
               (mv nil (make-rustc-ty-kind-ref :a0 a0 :a1 a1))))
            ((equal name "BareFn")
             (b* (((unless (rv-tuple-shape-p x "BareFn" 1))
                   (mv (list :not-a "TyKind::BareFn" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-bare-fn-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::BareFn.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-bare-fn :a0 a0))))
            ((equal name "Never")
             (if (rv-tuple-shape-p x "Never" 0)
                 (mv nil (make-rustc-ty-kind-never))
               (mv (list :not-a "TyKind::Never" (rv-tree-summary x)) irr)))
            ((equal name "Tup")
             (b* (((unless (rv-tuple-shape-p x "Tup" 1))
                   (mv (list :not-a "TyKind::Tup" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-ty-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Tup.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-tup :a0 a0))))
            ((equal name "Path")
             (b* (((unless (rv-tuple-shape-p x "Path" 2))
                   (mv (list :not-a "TyKind::Path" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Path.a0" erp) irr))
                  ((mv erp a1) (rustc-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::Path.a1" erp) irr)))
               (mv nil (make-rustc-ty-kind-path :a0 a0 :a1 a1))))
            ((equal name "TraitObject")
             (b* (((unless (rv-tuple-shape-p x "TraitObject" 2))
                   (mv (list :not-a "TyKind::TraitObject" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-generic-bound-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::TraitObject.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-trait-object-syntax-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::TraitObject.a1" erp) irr)))
               (mv nil (make-rustc-ty-kind-trait-object :a0 a0 :a1 a1))))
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
                   (rustc-generic-bound-list-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "TyKind::ImplTrait.a1" erp) irr)))
               (mv nil (make-rustc-ty-kind-impl-trait :a1 a1))))
            ((equal name "Paren")
             (b* (((unless (rv-tuple-shape-p x "Paren" 1))
                   (mv (list :not-a "TyKind::Paren" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Paren.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-paren :a0 a0))))
            ((equal name "Typeof")
             (b* (((unless (rv-tuple-shape-p x "Typeof" 1))
                   (mv (list :not-a "TyKind::Typeof" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::Typeof.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-typeof :a0 a0))))
            ((equal name "Infer")
             (if (rv-tuple-shape-p x "Infer" 0)
                 (mv nil (make-rustc-ty-kind-infer))
               (mv (list :not-a "TyKind::Infer" (rv-tree-summary x)) irr)))
            ((equal name "ImplicitSelf")
             (if (rv-tuple-shape-p x "ImplicitSelf" 0)
                 (mv nil (make-rustc-ty-kind-implicit-self))
               (mv (list :not-a "TyKind::ImplicitSelf" (rv-tree-summary x))
                   irr)))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "TyKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "TyKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-ty-kind-mac-call :a0 a0))))
            ((equal name "CVarArgs")
             (if (rv-tuple-shape-p x "CVarArgs" 0)
                 (mv nil (make-rustc-ty-kind-c-var-args))
               (mv (list :not-a "TyKind::CVarArgs" (rv-tree-summary x)) irr)))
            ((member-equal name
                           '("PinnedRef" "UnsafeBinder" "Pat" "Dummy" "Err"))
             (mv (list :left-out-variant "TyKind" name) irr))
            (t (mv (list :not-a "TyKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-anon-const-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-anon-constp))
    :parents nil
    (b* ((irr (irr-rustc-anon-const))
         ((unless (rv-struct-shape-p x "AnonConst" '("id" "value")))
          (mv (list :not-a "AnonConst" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "AnonConst.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp value) (rustc-expr-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AnonConst.value" erp) irr)))
      (mv nil (make-rustc-anon-const :value value)))
    :measure (rustc-export-tree-count x))

  (define rustc-expr-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-exprp))
    :parents nil
    (b* ((irr (irr-rustc-expr))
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
         ((mv erp kind) (rustc-expr-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Expr.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Expr.span" erp) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Expr.attrs" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 4
                                                                          x)))
         ((when erp) (mv (cons "Expr.tokens" erp) irr)))
      (mv nil
          (make-rustc-expr :kind kind :span span :attrs attrs :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-expr-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-expr-kindp))
    :parents nil
    (b* ((irr (irr-rustc-expr-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Array")
             (b* (((unless (rv-tuple-shape-p x "Array" 1))
                   (mv (list :not-a "ExprKind::Array" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Array.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-array :a0 a0))))
            ((equal name "ConstBlock")
             (b* (((unless (rv-tuple-shape-p x "ConstBlock" 1))
                   (mv (list :not-a "ExprKind::ConstBlock" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::ConstBlock.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-const-block :a0 a0))))
            ((equal name "Call")
             (b* (((unless (rv-tuple-shape-p x "Call" 2))
                   (mv (list :not-a "ExprKind::Call" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Call.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-list-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Call.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-call :a0 a0 :a1 a1))))
            ((equal name "MethodCall")
             (b* (((unless (rv-tuple-shape-p x "MethodCall" 1))
                   (mv (list :not-a "ExprKind::MethodCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-method-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::MethodCall.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-method-call :a0 a0))))
            ((equal name "Tup")
             (b* (((unless (rv-tuple-shape-p x "Tup" 1))
                   (mv (list :not-a "ExprKind::Tup" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Tup.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-tup :a0 a0))))
            ((equal name "Binary")
             (b* (((unless (rv-tuple-shape-p x "Binary" 3))
                   (mv (list :not-a "ExprKind::Binary" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-bin-op-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Binary.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Binary.a1" erp) irr))
                  ((mv erp a2) (rustc-expr-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Binary.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-binary :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Unary")
             (b* (((unless (rv-tuple-shape-p x "Unary" 2))
                   (mv (list :not-a "ExprKind::Unary" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-un-op-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Unary.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Unary.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-unary :a0 a0 :a1 a1))))
            ((equal name "Lit")
             (b* (((unless (rv-tuple-shape-p x "Lit" 1))
                   (mv (list :not-a "ExprKind::Lit" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-lit-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Lit.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-lit :a0 a0))))
            ((equal name "Cast")
             (b* (((unless (rv-tuple-shape-p x "Cast" 2))
                   (mv (list :not-a "ExprKind::Cast" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Cast.a0" erp) irr))
                  ((mv erp a1) (rustc-ty-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Cast.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-cast :a0 a0 :a1 a1))))
            ((equal name "Let")
             (b* (((unless (rv-tuple-shape-p x "Let" 4))
                   (mv (list :not-a "ExprKind::Let" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-pat-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Let.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Let.a1" erp) irr))
                  ((mv erp a2) (rv-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Let.a2" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 3 x) :no))
                   (mv (list "ExprKind::Let.a3"
                             :left-out-field-differs
                             :no
                             (rv-tree-summary (rv-arg 3 x)))
                       irr)))
               (mv nil (make-rustc-expr-kind-let :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "If")
             (b* (((unless (rv-tuple-shape-p x "If" 3))
                   (mv (list :not-a "ExprKind::If" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::If.a0" erp) irr))
                  ((mv erp a1) (rustc-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::If.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-expr-option-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::If.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-if :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "While")
             (b* (((unless (rv-tuple-shape-p x "While" 3))
                   (mv (list :not-a "ExprKind::While" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::While.a0" erp) irr))
                  ((mv erp a1) (rustc-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::While.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-label-option-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::While.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-while :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "ForLoop")
             (b* (((unless (rv-struct-shape-p x
                                              "ForLoop"
                                              '("pat" "iter" "body" "label"
                                                "kind")))
                   (mv (list :not-a "ExprKind::ForLoop" (rv-tree-summary x))
                       irr))
                  ((mv erp pat) (rustc-pat-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "ExprKind::ForLoop.pat" erp) irr))
                  ((mv erp iter) (rustc-expr-from-export-tree (rv-field 1 x)))
                  ((when erp) (mv (cons "ExprKind::ForLoop.iter" erp) irr))
                  ((mv erp body) (rustc-block-from-export-tree (rv-field 2 x)))
                  ((when erp) (mv (cons "ExprKind::ForLoop.body" erp) irr))
                  ((mv erp label)
                   (rustc-label-option-from-export-tree (rv-field 3 x)))
                  ((when erp) (mv (cons "ExprKind::ForLoop.label" erp) irr))
                  ((mv erp kind)
                   (rustc-for-loop-kind-from-export-tree (rv-field 4 x)))
                  ((when erp) (mv (cons "ExprKind::ForLoop.kind" erp) irr)))
               (mv nil
                   (make-rustc-expr-kind-for-loop :pat pat
                                                  :iter iter
                                                  :body body
                                                  :label label
                                                  :kind kind))))
            ((equal name "Loop")
             (b* (((unless (rv-tuple-shape-p x "Loop" 3))
                   (mv (list :not-a "ExprKind::Loop" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-block-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Loop.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-label-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Loop.a1" erp) irr))
                  ((mv erp a2) (rv-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Loop.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-loop :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Match")
             (b* (((unless (rv-tuple-shape-p x "Match" 3))
                   (mv (list :not-a "ExprKind::Match" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Match.a0" erp) irr))
                  ((mv erp a1) (rustc-arm-list-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Match.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-match-kind-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Match.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-match :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Closure")
             (b* (((unless (rv-tuple-shape-p x "Closure" 1))
                   (mv (list :not-a "ExprKind::Closure" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-closure-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Closure.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-closure :a0 a0))))
            ((equal name "Block")
             (b* (((unless (rv-tuple-shape-p x "Block" 2))
                   (mv (list :not-a "ExprKind::Block" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-block-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Block.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-label-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Block.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-block :a0 a0 :a1 a1))))
            ((equal name "Gen")
             (b* (((unless (rv-tuple-shape-p x "Gen" 4))
                   (mv (list :not-a "ExprKind::Gen" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-capture-by-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a0" erp) irr))
                  ((mv erp a1) (rustc-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-gen-block-kind-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a2" erp) irr))
                  ((mv erp a3) (rv-span-from-export-tree (rv-arg 3 x)))
                  ((when erp) (mv (cons "ExprKind::Gen.a3" erp) irr)))
               (mv nil
                   (make-rustc-expr-kind-gen :a0 a0 :a1 a1 :a2 a2 :a3 a3))))
            ((equal name "Await")
             (b* (((unless (rv-tuple-shape-p x "Await" 2))
                   (mv (list :not-a "ExprKind::Await" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Await.a0" erp) irr))
                  ((mv erp a1) (rv-span-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Await.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-await :a0 a0 :a1 a1))))
            ((equal name "Assign")
             (b* (((unless (rv-tuple-shape-p x "Assign" 3))
                   (mv (list :not-a "ExprKind::Assign" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Assign.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Assign.a1" erp) irr))
                  ((mv erp a2) (rv-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Assign.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-assign :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "AssignOp")
             (b* (((unless (rv-tuple-shape-p x "AssignOp" 3))
                   (mv (list :not-a "ExprKind::AssignOp" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-bin-op-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::AssignOp.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::AssignOp.a1" erp) irr))
                  ((mv erp a2) (rustc-expr-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::AssignOp.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-assign-op :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Field")
             (b* (((unless (rv-tuple-shape-p x "Field" 2))
                   (mv (list :not-a "ExprKind::Field" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Field.a0" erp) irr))
                  ((mv erp a1) (rv-ident-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Field.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-field :a0 a0 :a1 a1))))
            ((equal name "Index")
             (b* (((unless (rv-tuple-shape-p x "Index" 3))
                   (mv (list :not-a "ExprKind::Index" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Index.a0" erp) irr))
                  ((mv erp a1) (rustc-expr-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Index.a1" erp) irr))
                  ((mv erp a2) (rv-span-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Index.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-index :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Range")
             (b* (((unless (rv-tuple-shape-p x "Range" 3))
                   (mv (list :not-a "ExprKind::Range" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-expr-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Range.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-expr-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Range.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-range-limits-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::Range.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-range :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Underscore")
             (if (rv-tuple-shape-p x "Underscore" 0)
                 (mv nil (make-rustc-expr-kind-underscore))
               (mv (list :not-a "ExprKind::Underscore" (rv-tree-summary x))
                   irr)))
            ((equal name "Path")
             (b* (((unless (rv-tuple-shape-p x "Path" 2))
                   (mv (list :not-a "ExprKind::Path" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Path.a0" erp) irr))
                  ((mv erp a1) (rustc-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Path.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-path :a0 a0 :a1 a1))))
            ((equal name "AddrOf")
             (b* (((unless (rv-tuple-shape-p x "AddrOf" 3))
                   (mv (list :not-a "ExprKind::AddrOf" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-borrow-kind-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::AddrOf.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-mutability-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::AddrOf.a1" erp) irr))
                  ((mv erp a2) (rustc-expr-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ExprKind::AddrOf.a2" erp) irr)))
               (mv nil (make-rustc-expr-kind-addr-of :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Break")
             (b* (((unless (rv-tuple-shape-p x "Break" 2))
                   (mv (list :not-a "ExprKind::Break" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-label-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Break.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-expr-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Break.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-break :a0 a0 :a1 a1))))
            ((equal name "Continue")
             (b* (((unless (rv-tuple-shape-p x "Continue" 1))
                   (mv (list :not-a "ExprKind::Continue" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-label-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Continue.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-continue :a0 a0))))
            ((equal name "Ret")
             (b* (((unless (rv-tuple-shape-p x "Ret" 1))
                   (mv (list :not-a "ExprKind::Ret" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-expr-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Ret.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-ret :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "ExprKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-mac-call :a0 a0))))
            ((equal name "Struct")
             (b* (((unless (rv-tuple-shape-p x "Struct" 1))
                   (mv (list :not-a "ExprKind::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-struct-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Struct.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-struct :a0 a0))))
            ((equal name "Repeat")
             (b* (((unless (rv-tuple-shape-p x "Repeat" 2))
                   (mv (list :not-a "ExprKind::Repeat" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Repeat.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-anon-const-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ExprKind::Repeat.a1" erp) irr)))
               (mv nil (make-rustc-expr-kind-repeat :a0 a0 :a1 a1))))
            ((equal name "Paren")
             (b* (((unless (rv-tuple-shape-p x "Paren" 1))
                   (mv (list :not-a "ExprKind::Paren" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Paren.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-paren :a0 a0))))
            ((equal name "Try")
             (b* (((unless (rv-tuple-shape-p x "Try" 1))
                   (mv (list :not-a "ExprKind::Try" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ExprKind::Try.a0" erp) irr)))
               (mv nil (make-rustc-expr-kind-try :a0 a0))))
            ((member-equal name
                           '("Type" "Use" "TryBlock" "InlineAsm" "OffsetOf"
                             "Yield" "Yeet" "Become" "IncludedBytes"
                             "FormatArgs" "UnsafeBinderCast" "Err" "Dummy"))
             (mv (list :left-out-variant "ExprKind" name) irr))
            (t (mv (list :not-a "ExprKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-method-call-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-method-callp))
    :parents nil
    (b* ((irr (irr-rustc-method-call))
         ((unless (rv-struct-shape-p x
                                     "MethodCall"
                                     '("seg" "receiver" "args" "span")))
          (mv (list :not-a "MethodCall" (rv-tree-summary x)) irr))
         ((mv erp seg) (rustc-path-segment-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MethodCall.seg" erp) irr))
         ((mv erp receiver) (rustc-expr-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MethodCall.receiver" erp) irr))
         ((mv erp args) (rustc-expr-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "MethodCall.args" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "MethodCall.span" erp) irr)))
      (mv nil
          (make-rustc-method-call :seg seg
                                  :receiver receiver
                                  :args args
                                  :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-pat-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-patp))
    :parents nil
    (b* ((irr (irr-rustc-pat))
         ((unless (rv-struct-shape-p x "Pat" '("id" "kind" "span" "tokens")))
          (mv (list :not-a "Pat" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Pat.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc-pat-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Pat.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Pat.span" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 3
                                                                          x)))
         ((when erp) (mv (cons "Pat.tokens" erp) irr)))
      (mv nil (make-rustc-pat :kind kind :span span :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-pat-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-pat-kindp))
    :parents nil
    (b* ((irr (irr-rustc-pat-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Wild")
             (if (rv-tuple-shape-p x "Wild" 0)
                 (mv nil (make-rustc-pat-kind-wild))
               (mv (list :not-a "PatKind::Wild" (rv-tree-summary x)) irr)))
            ((equal name "Ident")
             (b* (((unless (rv-tuple-shape-p x "Ident" 3))
                   (mv (list :not-a "PatKind::Ident" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-binding-mode-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Ident.a0" erp) irr))
                  ((mv erp a1) (rv-ident-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Ident.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-pat-option-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Ident.a2" erp) irr)))
               (mv nil (make-rustc-pat-kind-ident :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Struct")
             (b* (((unless (rv-tuple-shape-p x "Struct" 4))
                   (mv (list :not-a "PatKind::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a0" erp) irr))
                  ((mv erp a1) (rustc-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-pat-field-list-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a2" erp) irr))
                  ((mv erp a3)
                   (rustc-pat-fields-rest-from-export-tree (rv-arg 3 x)))
                  ((when erp) (mv (cons "PatKind::Struct.a3" erp) irr)))
               (mv nil
                   (make-rustc-pat-kind-struct :a0 a0 :a1 a1 :a2 a2 :a3 a3))))
            ((equal name "TupleStruct")
             (b* (((unless (rv-tuple-shape-p x "TupleStruct" 3))
                   (mv (list :not-a "PatKind::TupleStruct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::TupleStruct.a0" erp) irr))
                  ((mv erp a1) (rustc-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::TupleStruct.a1" erp) irr))
                  ((mv erp a2) (rustc-pat-list-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::TupleStruct.a2" erp) irr)))
               (mv nil
                   (make-rustc-pat-kind-tuple-struct :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Or")
             (b* (((unless (rv-tuple-shape-p x "Or" 1))
                   (mv (list :not-a "PatKind::Or" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-pat-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Or.a0" erp) irr)))
               (mv nil (make-rustc-pat-kind-or :a0 a0))))
            ((equal name "Path")
             (b* (((unless (rv-tuple-shape-p x "Path" 2))
                   (mv (list :not-a "PatKind::Path" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-q-self-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Path.a0" erp) irr))
                  ((mv erp a1) (rustc-path-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Path.a1" erp) irr)))
               (mv nil (make-rustc-pat-kind-path :a0 a0 :a1 a1))))
            ((equal name "Tuple")
             (b* (((unless (rv-tuple-shape-p x "Tuple" 1))
                   (mv (list :not-a "PatKind::Tuple" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-pat-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Tuple.a0" erp) irr)))
               (mv nil (make-rustc-pat-kind-tuple :a0 a0))))
            ((equal name "Ref")
             (b* (((unless (rv-tuple-shape-p x "Ref" 2))
                   (mv (list :not-a "PatKind::Ref" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-pat-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Ref.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-mutability-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Ref.a1" erp) irr)))
               (mv nil (make-rustc-pat-kind-ref :a0 a0 :a1 a1))))
            ((equal name "Expr")
             (b* (((unless (rv-tuple-shape-p x "Expr" 1))
                   (mv (list :not-a "PatKind::Expr" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Expr.a0" erp) irr)))
               (mv nil (make-rustc-pat-kind-expr :a0 a0))))
            ((equal name "Range")
             (b* (((unless (rv-tuple-shape-p x "Range" 3))
                   (mv (list :not-a "PatKind::Range" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-expr-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Range.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-expr-option-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "PatKind::Range.a1" erp) irr))
                  ((mv erp a2)
                   (rustc-spanned-range-end-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "PatKind::Range.a2" erp) irr)))
               (mv nil (make-rustc-pat-kind-range :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Slice")
             (b* (((unless (rv-tuple-shape-p x "Slice" 1))
                   (mv (list :not-a "PatKind::Slice" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-pat-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Slice.a0" erp) irr)))
               (mv nil (make-rustc-pat-kind-slice :a0 a0))))
            ((equal name "Rest")
             (if (rv-tuple-shape-p x "Rest" 0)
                 (mv nil (make-rustc-pat-kind-rest))
               (mv (list :not-a "PatKind::Rest" (rv-tree-summary x)) irr)))
            ((equal name "Paren")
             (b* (((unless (rv-tuple-shape-p x "Paren" 1))
                   (mv (list :not-a "PatKind::Paren" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-pat-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::Paren.a0" erp) irr)))
               (mv nil (make-rustc-pat-kind-paren :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "PatKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "PatKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-pat-kind-mac-call :a0 a0))))
            ((member-equal name '("Box" "Deref" "Never" "Guard" "Err"))
             (mv (list :left-out-variant "PatKind" name) irr))
            (t (mv (list :not-a "PatKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-q-self-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-q-selfp))
    :parents nil
    (b* ((irr (irr-rustc-q-self))
         ((unless (rv-struct-shape-p x "QSelf" '("ty" "path_span" "position")))
          (mv (list :not-a "QSelf" (rv-tree-summary x)) irr))
         ((mv erp ty) (rustc-ty-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "QSelf.ty" erp) irr))
         ((mv erp path-span) (rv-span-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "QSelf.path_span" erp) irr))
         ((mv erp position) (rv-int-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "QSelf.position" erp) irr)))
      (mv nil
          (make-rustc-q-self :ty ty :path-span path-span :position position)))
    :measure (rustc-export-tree-count x))

  (define rustc-pat-field-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-pat-fieldp))
    :parents nil
    (b* ((irr (irr-rustc-pat-field))
         ((unless (rv-struct-shape-p x
                                     "PatField"
                                     '("ident" "pat" "is_shorthand" "attrs"
                                       "id" "span" "is_placeholder")))
          (mv (list :not-a "PatField" (rv-tree-summary x)) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "PatField.ident" erp) irr))
         ((mv erp pat) (rustc-pat-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "PatField.pat" erp) irr))
         ((mv erp is-shorthand) (rv-bool-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "PatField.is_shorthand" erp) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "PatField.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :node-id))
          (mv (list "PatField.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "PatField.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 6 x) :false))
          (mv (list "PatField.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 6 x)))
              irr)))
      (mv nil
          (make-rustc-pat-field :ident ident
                                :pat pat
                                :is-shorthand is-shorthand
                                :attrs attrs
                                :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-mac-call-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-mac-callp))
    :parents nil
    (b* ((irr (irr-rustc-mac-call))
         ((unless (rv-struct-shape-p x "MacCall" '("path" "args")))
          (mv (list :not-a "MacCall" (rv-tree-summary x)) irr))
         ((mv erp path) (rustc-path-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MacCall.path" erp) irr))
         ((mv erp args) (rustc-delim-args-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MacCall.args" erp) irr)))
      (mv nil (make-rustc-mac-call :path path :args args)))
    :measure (rustc-export-tree-count x))

  (define rustc-lazy-attr-token-stream-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc-lazy-attr-token-streamp))
    :parents nil
    (b* ((irr (irr-rustc-lazy-attr-token-stream))
         ((unless (rv-tuple-shape-p x "LazyAttrTokenStream" 1))
          (mv (list :not-a "LazyAttrTokenStream" (rv-tree-summary x)) irr))
         ((mv erp a0) (rustc-attr-token-stream-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "LazyAttrTokenStream.a0" erp) irr)))
      (mv nil (make-rustc-lazy-attr-token-stream :a0 a0)))
    :measure (rustc-export-tree-count x))

  (define rustc-attr-token-stream-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attr-token-streamp))
    :parents nil
    (b* ((irr (irr-rustc-attr-token-stream))
         ((unless (rv-tuple-shape-p x "AttrTokenStream" 1))
          (mv (list :not-a "AttrTokenStream" (rv-tree-summary x)) irr))
         ((mv erp a0)
          (rustc-attr-token-tree-list-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "AttrTokenStream.a0" erp) irr)))
      (mv nil (make-rustc-attr-token-stream :a0 a0)))
    :measure (rustc-export-tree-count x))

  (define rustc-attr-token-tree-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attr-token-treep))
    :parents nil
    (b* ((irr (irr-rustc-attr-token-tree))
         (name (rv-tree-name x)))
      (cond ((equal name "Token")
             (b* (((unless (rv-tuple-shape-p x "Token" 2))
                   (mv (list :not-a "AttrTokenTree::Token" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-token-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrTokenTree::Token.a0" erp) irr))
                  ((mv erp a1) (rustc-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "AttrTokenTree::Token.a1" erp) irr)))
               (mv nil (make-rustc-attr-token-tree-token :a0 a0 :a1 a1))))
            ((equal name "Delimited")
             (b* (((unless (rv-tuple-shape-p x "Delimited" 4))
                   (mv (list :not-a
                             "AttrTokenTree::Delimited"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-delim-span-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a0" erp) irr))
                  ((mv erp a1)
                   (rustc-delim-spacing-from-export-tree (rv-arg 1 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a1" erp) irr))
                  ((mv erp a2) (rustc-delimiter-from-export-tree (rv-arg 2 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a2" erp) irr))
                  ((mv erp a3)
                   (rustc-attr-token-stream-from-export-tree (rv-arg 3 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::Delimited.a3" erp) irr)))
               (mv nil
                   (make-rustc-attr-token-tree-delimited :a0 a0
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
                   (rustc-attrs-target-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "AttrTokenTree::AttrsTarget.a0" erp) irr)))
               (mv nil (make-rustc-attr-token-tree-attrs-target :a0 a0))))
            (t (mv (list :not-a "AttrTokenTree" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-attrs-target-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attrs-targetp))
    :parents nil
    (b* ((irr (irr-rustc-attrs-target))
         ((unless (rv-struct-shape-p x "AttrsTarget" '("attrs" "tokens")))
          (mv (list :not-a "AttrsTarget" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "AttrsTarget.attrs" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AttrsTarget.tokens" erp) irr)))
      (mv nil (make-rustc-attrs-target :attrs attrs :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-block-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-blockp))
    :parents nil
    (b* ((irr (irr-rustc-block))
         ((unless (rv-struct-shape-p x
                                     "Block"
                                     '("stmts" "id" "rules" "span" "tokens")))
          (mv (list :not-a "Block" (rv-tree-summary x)) irr))
         ((mv erp stmts) (rustc-stmt-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Block.stmts" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Block.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp rules)
          (rustc-block-check-mode-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Block.rules" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Block.span" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 4
                                                                          x)))
         ((when erp) (mv (cons "Block.tokens" erp) irr)))
      (mv nil
          (make-rustc-block :stmts stmts
                            :rules rules
                            :span span
                            :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-stmt-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-stmtp))
    :parents nil
    (b* ((irr (irr-rustc-stmt))
         ((unless (rv-struct-shape-p x "Stmt" '("id" "kind" "span")))
          (mv (list :not-a "Stmt" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Stmt.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp kind) (rustc-stmt-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Stmt.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Stmt.span" erp) irr)))
      (mv nil (make-rustc-stmt :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-stmt-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-stmt-kindp))
    :parents nil
    (b* ((irr (irr-rustc-stmt-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Let")
             (b* (((unless (rv-tuple-shape-p x "Let" 1))
                   (mv (list :not-a "StmtKind::Let" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-local-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Let.a0" erp) irr)))
               (mv nil (make-rustc-stmt-kind-let :a0 a0))))
            ((equal name "Item")
             (b* (((unless (rv-tuple-shape-p x "Item" 1))
                   (mv (list :not-a "StmtKind::Item" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Item.a0" erp) irr)))
               (mv nil (make-rustc-stmt-kind-item :a0 a0))))
            ((equal name "Expr")
             (b* (((unless (rv-tuple-shape-p x "Expr" 1))
                   (mv (list :not-a "StmtKind::Expr" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Expr.a0" erp) irr)))
               (mv nil (make-rustc-stmt-kind-expr :a0 a0))))
            ((equal name "Semi")
             (b* (((unless (rv-tuple-shape-p x "Semi" 1))
                   (mv (list :not-a "StmtKind::Semi" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::Semi.a0" erp) irr)))
               (mv nil (make-rustc-stmt-kind-semi :a0 a0))))
            ((equal name "Empty")
             (if (rv-tuple-shape-p x "Empty" 0)
                 (mv nil (make-rustc-stmt-kind-empty))
               (mv (list :not-a "StmtKind::Empty" (rv-tree-summary x)) irr)))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "StmtKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-mac-call-stmt-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StmtKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-stmt-kind-mac-call :a0 a0))))
            (t (mv (list :not-a "StmtKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-local-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-localp))
    :parents nil
    (b* ((irr (irr-rustc-local))
         ((unless (rv-struct-shape-p x
                                     "Local"
                                     '("id" "pat" "ty" "kind" "span" "colon_sp"
                                       "attrs" "tokens")))
          (mv (list :not-a "Local" (rv-tree-summary x)) irr))
         ((unless (rv-left-out-p (rv-field 0 x) :node-id))
          (mv (list "Local.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 0 x)))
              irr))
         ((mv erp pat) (rustc-pat-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Local.pat" erp) irr))
         ((mv erp ty) (rustc-ty-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Local.ty" erp) irr))
         ((mv erp kind) (rustc-local-kind-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Local.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Local.span" erp) irr))
         ((mv erp colon-sp)
          (rustc-span-option-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Local.colon_sp" erp) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Local.attrs" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 7
                                                                          x)))
         ((when erp) (mv (cons "Local.tokens" erp) irr)))
      (mv nil
          (make-rustc-local :pat pat
                            :ty ty
                            :kind kind
                            :span span
                            :colon-sp colon-sp
                            :attrs attrs
                            :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-local-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-local-kindp))
    :parents nil
    (b* ((irr (irr-rustc-local-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Decl")
             (if (rv-tuple-shape-p x "Decl" 0)
                 (mv nil (make-rustc-local-kind-decl))
               (mv (list :not-a "LocalKind::Decl" (rv-tree-summary x)) irr)))
            ((equal name "Init")
             (b* (((unless (rv-tuple-shape-p x "Init" 1))
                   (mv (list :not-a "LocalKind::Init" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "LocalKind::Init.a0" erp) irr)))
               (mv nil (make-rustc-local-kind-init :a0 a0))))
            ((equal name "InitElse")
             (b* (((unless (rv-tuple-shape-p x "InitElse" 2))
                   (mv (list :not-a "LocalKind::InitElse" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "LocalKind::InitElse.a0" erp) irr))
                  ((mv erp a1) (rustc-block-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "LocalKind::InitElse.a1" erp) irr)))
               (mv nil (make-rustc-local-kind-init-else :a0 a0 :a1 a1))))
            (t (mv (list :not-a "LocalKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-item-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-item-kindp))
    :parents nil
    (b* ((irr (irr-rustc-item-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "ExternCrate")
             (b* (((unless (rv-tuple-shape-p x "ExternCrate" 1))
                   (mv (list :not-a
                             "ItemKind::ExternCrate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-symbol-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::ExternCrate.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-extern-crate :a0 a0))))
            ((equal name "Use")
             (b* (((unless (rv-tuple-shape-p x "Use" 1))
                   (mv (list :not-a "ItemKind::Use" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-use-tree-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Use.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-use :a0 a0))))
            ((equal name "Static")
             (b* (((unless (rv-tuple-shape-p x "Static" 1))
                   (mv (list :not-a "ItemKind::Static" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-static-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Static.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-static :a0 a0))))
            ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "ItemKind::Const" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-const-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Const.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-const :a0 a0))))
            ((equal name "Fn")
             (b* (((unless (rv-tuple-shape-p x "Fn" 1))
                   (mv (list :not-a "ItemKind::Fn" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-fn-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Fn.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-fn :a0 a0))))
            ((equal name "Mod")
             (b* (((unless (rv-tuple-shape-p x "Mod" 2))
                   (mv (list :not-a "ItemKind::Mod" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-safety-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Mod.a0" erp) irr))
                  ((mv erp a1) (rustc-mod-kind-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Mod.a1" erp) irr)))
               (mv nil (make-rustc-item-kind-mod :a0 a0 :a1 a1))))
            ((equal name "ForeignMod")
             (b* (((unless (rv-tuple-shape-p x "ForeignMod" 1))
                   (mv (list :not-a "ItemKind::ForeignMod" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-foreign-mod-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::ForeignMod.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-foreign-mod :a0 a0))))
            ((equal name "TyAlias")
             (b* (((unless (rv-tuple-shape-p x "TyAlias" 1))
                   (mv (list :not-a "ItemKind::TyAlias" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-ty-alias-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::TyAlias.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-ty-alias :a0 a0))))
            ((equal name "Enum")
             (b* (((unless (rv-tuple-shape-p x "Enum" 2))
                   (mv (list :not-a "ItemKind::Enum" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-enum-def-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Enum.a0" erp) irr))
                  ((mv erp a1) (rustc-generics-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Enum.a1" erp) irr)))
               (mv nil (make-rustc-item-kind-enum :a0 a0 :a1 a1))))
            ((equal name "Struct")
             (b* (((unless (rv-tuple-shape-p x "Struct" 2))
                   (mv (list :not-a "ItemKind::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-variant-data-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Struct.a0" erp) irr))
                  ((mv erp a1) (rustc-generics-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Struct.a1" erp) irr)))
               (mv nil (make-rustc-item-kind-struct :a0 a0 :a1 a1))))
            ((equal name "Union")
             (b* (((unless (rv-tuple-shape-p x "Union" 2))
                   (mv (list :not-a "ItemKind::Union" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-variant-data-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Union.a0" erp) irr))
                  ((mv erp a1) (rustc-generics-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ItemKind::Union.a1" erp) irr)))
               (mv nil (make-rustc-item-kind-union :a0 a0 :a1 a1))))
            ((equal name "Trait")
             (b* (((unless (rv-tuple-shape-p x "Trait" 1))
                   (mv (list :not-a "ItemKind::Trait" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-trait-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Trait.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-trait :a0 a0))))
            ((equal name "Impl")
             (b* (((unless (rv-tuple-shape-p x "Impl" 1))
                   (mv (list :not-a "ItemKind::Impl" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-impl-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::Impl.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-impl :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a "ItemKind::MacCall" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-mac-call :a0 a0))))
            ((equal name "MacroDef")
             (b* (((unless (rv-tuple-shape-p x "MacroDef" 1))
                   (mv (list :not-a "ItemKind::MacroDef" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-macro-def-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ItemKind::MacroDef.a0" erp) irr)))
               (mv nil (make-rustc-item-kind-macro-def :a0 a0))))
            ((member-equal name
                           '("GlobalAsm" "TraitAlias" "Delegation"
                             "DelegationMac"))
             (mv (list :left-out-variant "ItemKind" name) irr))
            (t (mv (list :not-a "ItemKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-use-tree-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-use-treep))
    :parents nil
    (b* ((irr (irr-rustc-use-tree))
         ((unless (rv-struct-shape-p x "UseTree" '("prefix" "kind" "span")))
          (mv (list :not-a "UseTree" (rv-tree-summary x)) irr))
         ((mv erp prefix) (rustc-path-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "UseTree.prefix" erp) irr))
         ((mv erp kind) (rustc-use-tree-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "UseTree.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "UseTree.span" erp) irr)))
      (mv nil (make-rustc-use-tree :prefix prefix :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-use-tree-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-use-tree-kindp))
    :parents nil
    (b* ((irr (irr-rustc-use-tree-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Simple")
             (b* (((unless (rv-tuple-shape-p x "Simple" 1))
                   (mv (list :not-a "UseTreeKind::Simple" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-ident-option-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "UseTreeKind::Simple.a0" erp) irr)))
               (mv nil (make-rustc-use-tree-kind-simple :a0 a0))))
            ((equal name "Nested")
             (b* (((unless (rv-struct-shape-p x "Nested" '("items" "span")))
                   (mv (list :not-a "UseTreeKind::Nested" (rv-tree-summary x))
                       irr))
                  ((mv erp items)
                   (rustc-use-tree-list-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "UseTreeKind::Nested.items" erp) irr))
                  ((mv erp span) (rv-span-from-export-tree (rv-field 1 x)))
                  ((when erp) (mv (cons "UseTreeKind::Nested.span" erp) irr)))
               (mv nil
                   (make-rustc-use-tree-kind-nested :items items :span span))))
            ((equal name "Glob")
             (if (rv-tuple-shape-p x "Glob" 0)
                 (mv nil (make-rustc-use-tree-kind-glob))
               (mv (list :not-a "UseTreeKind::Glob" (rv-tree-summary x)) irr)))
            (t (mv (list :not-a "UseTreeKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-static-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-static-itemp))
    :parents nil
    (b* ((irr (irr-rustc-static-item))
         ((unless (rv-struct-shape-p x
                                     "StaticItem"
                                     '("ty" "safety" "mutability" "expr"
                                       "define_opaque")))
          (mv (list :not-a "StaticItem" (rv-tree-summary x)) irr))
         ((mv erp ty) (rustc-ty-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "StaticItem.ty" erp) irr))
         ((mv erp safety) (rustc-safety-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "StaticItem.safety" erp) irr))
         ((mv erp mutability)
          (rustc-mutability-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "StaticItem.mutability" erp) irr))
         ((mv erp expr) (rustc-expr-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "StaticItem.expr" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :none))
          (mv (list "StaticItem.define_opaque"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 4 x)))
              irr)))
      (mv nil
          (make-rustc-static-item :ty ty
                                  :safety safety
                                  :mutability mutability
                                  :expr expr)))
    :measure (rustc-export-tree-count x))

  (define rustc-const-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-const-itemp))
    :parents nil
    (b* ((irr (irr-rustc-const-item))
         ((unless (rv-struct-shape-p x
                                     "ConstItem"
                                     '("defaultness" "generics" "ty" "expr"
                                       "define_opaque")))
          (mv (list :not-a "ConstItem" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ConstItem.defaultness" erp) irr))
         ((mv erp generics) (rustc-generics-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ConstItem.generics" erp) irr))
         ((mv erp ty) (rustc-ty-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ConstItem.ty" erp) irr))
         ((mv erp expr) (rustc-expr-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ConstItem.expr" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :none))
          (mv (list "ConstItem.define_opaque"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 4 x)))
              irr)))
      (mv nil
          (make-rustc-const-item :defaultness defaultness
                                 :generics generics
                                 :ty ty
                                 :expr expr)))
    :measure (rustc-export-tree-count x))

  (define rustc-generics-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-genericsp))
    :parents nil
    (b* ((irr (irr-rustc-generics))
         ((unless (rv-struct-shape-p x
                                     "Generics"
                                     '("params" "where_clause" "span")))
          (mv (list :not-a "Generics" (rv-tree-summary x)) irr))
         ((mv erp params)
          (rustc-generic-param-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Generics.params" erp) irr))
         ((mv erp where-clause)
          (rustc-where-clause-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Generics.where_clause" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Generics.span" erp) irr)))
      (mv nil
          (make-rustc-generics :params params
                               :where-clause where-clause
                               :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-param-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-paramp))
    :parents nil
    (b* ((irr (irr-rustc-generic-param))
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
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "GenericParam.ident" erp) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "GenericParam.attrs" erp) irr))
         ((mv erp bounds)
          (rustc-generic-bound-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "GenericParam.bounds" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :false))
          (mv (list "GenericParam.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((mv erp kind)
          (rustc-generic-param-kind-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "GenericParam.kind" erp) irr))
         ((mv erp colon-span)
          (rustc-span-option-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "GenericParam.colon_span" erp) irr)))
      (mv nil
          (make-rustc-generic-param :ident ident
                                    :attrs attrs
                                    :bounds bounds
                                    :kind kind
                                    :colon-span colon-span)))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-bound-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-boundp))
    :parents nil
    (b* ((irr (irr-rustc-generic-bound))
         (name (rv-tree-name x)))
      (cond ((equal name "Trait")
             (b* (((unless (rv-tuple-shape-p x "Trait" 1))
                   (mv (list :not-a "GenericBound::Trait" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-poly-trait-ref-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericBound::Trait.a0" erp) irr)))
               (mv nil (make-rustc-generic-bound-trait :a0 a0))))
            ((equal name "Outlives")
             (b* (((unless (rv-tuple-shape-p x "Outlives" 1))
                   (mv (list :not-a
                             "GenericBound::Outlives"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-lifetime-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "GenericBound::Outlives.a0" erp) irr)))
               (mv nil (make-rustc-generic-bound-outlives :a0 a0))))
            ((equal name "Use")
             (b* (((unless (rv-tuple-shape-p x "Use" 2))
                   (mv (list :not-a "GenericBound::Use" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-precise-capturing-arg-list-from-export-tree (rv-arg
                                                                       0
                                                                       x)))
                  ((when erp) (mv (cons "GenericBound::Use.a0" erp) irr))
                  ((mv erp a1) (rv-span-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "GenericBound::Use.a1" erp) irr)))
               (mv nil (make-rustc-generic-bound-use :a0 a0 :a1 a1))))
            (t (mv (list :not-a "GenericBound" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-poly-trait-ref-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-poly-trait-refp))
    :parents nil
    (b* ((irr (irr-rustc-poly-trait-ref))
         ((unless (rv-struct-shape-p x
                                     "PolyTraitRef"
                                     '("bound_generic_params" "modifiers"
                                       "trait_ref" "span")))
          (mv (list :not-a "PolyTraitRef" (rv-tree-summary x)) irr))
         ((mv erp bound-generic-params)
          (rustc-generic-param-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "PolyTraitRef.bound_generic_params" erp) irr))
         ((mv erp modifiers)
          (rustc-trait-bound-modifiers-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "PolyTraitRef.modifiers" erp) irr))
         ((mv erp trait-ref) (rustc-trait-ref-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "PolyTraitRef.trait_ref" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "PolyTraitRef.span" erp) irr)))
      (mv nil
          (make-rustc-poly-trait-ref :bound-generic-params bound-generic-params
                                     :modifiers modifiers
                                     :trait-ref trait-ref
                                     :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-trait-ref-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-trait-refp))
    :parents nil
    (b* ((irr (irr-rustc-trait-ref))
         ((unless (rv-struct-shape-p x "TraitRef" '("path" "ref_id")))
          (mv (list :not-a "TraitRef" (rv-tree-summary x)) irr))
         ((mv erp path) (rustc-path-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "TraitRef.path" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "TraitRef.ref_id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr)))
      (mv nil (make-rustc-trait-ref :path path)))
    :measure (rustc-export-tree-count x))

  (define rustc-precise-capturing-arg-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-precise-capturing-argp))
    :parents nil
    (b* ((irr (irr-rustc-precise-capturing-arg))
         (name (rv-tree-name x)))
      (cond ((equal name "Lifetime")
             (b* (((unless (rv-tuple-shape-p x "Lifetime" 1))
                   (mv (list :not-a
                             "PreciseCapturingArg::Lifetime"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-lifetime-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "PreciseCapturingArg::Lifetime.a0" erp) irr)))
               (mv nil (make-rustc-precise-capturing-arg-lifetime :a0 a0))))
            ((equal name "Arg")
             (b* (((unless (rv-tuple-shape-p x "Arg" 2))
                   (mv (list :not-a
                             "PreciseCapturingArg::Arg"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-path-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "PreciseCapturingArg::Arg.a0" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 1 x) :node-id))
                   (mv (list "PreciseCapturingArg::Arg.a1"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-arg 1 x)))
                       irr)))
               (mv nil (make-rustc-precise-capturing-arg-arg :a0 a0))))
            (t
             (mv (list :not-a "PreciseCapturingArg" (rv-tree-summary x))
                 irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-param-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-param-kindp))
    :parents nil
    (b* ((irr (irr-rustc-generic-param-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Lifetime")
             (if (rv-tuple-shape-p x "Lifetime" 0)
                 (mv nil (make-rustc-generic-param-kind-lifetime))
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
                   (rustc-ty-option-from-export-tree (rv-field 0 x)))
                  ((when erp)
                   (mv (cons "GenericParamKind::Type.default" erp) irr)))
               (mv nil (make-rustc-generic-param-kind-type :default default))))
            ((equal name "Const")
             (b* (((unless (rv-struct-shape-p x
                                              "Const"
                                              '("ty" "kw_span" "default")))
                   (mv (list :not-a
                             "GenericParamKind::Const"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp ty) (rustc-ty-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "GenericParamKind::Const.ty" erp) irr))
                  ((mv erp kw-span) (rv-span-from-export-tree (rv-field 1 x)))
                  ((when erp)
                   (mv (cons "GenericParamKind::Const.kw_span" erp) irr))
                  ((mv erp default)
                   (rustc-anon-const-option-from-export-tree (rv-field 2 x)))
                  ((when erp)
                   (mv (cons "GenericParamKind::Const.default" erp) irr)))
               (mv nil
                   (make-rustc-generic-param-kind-const :ty ty
                                                        :kw-span kw-span
                                                        :default default))))
            (t (mv (list :not-a "GenericParamKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-where-clause-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-clausep))
    :parents nil
    (b* ((irr (irr-rustc-where-clause))
         ((unless (rv-struct-shape-p x
                                     "WhereClause"
                                     '("has_where_token" "predicates" "span")))
          (mv (list :not-a "WhereClause" (rv-tree-summary x)) irr))
         ((mv erp has-where-token) (rv-bool-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WhereClause.has_where_token" erp) irr))
         ((mv erp predicates)
          (rustc-where-predicate-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereClause.predicates" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "WhereClause.span" erp) irr)))
      (mv nil
          (make-rustc-where-clause :has-where-token has-where-token
                                   :predicates predicates
                                   :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-where-predicate-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-predicatep))
    :parents nil
    (b* ((irr (irr-rustc-where-predicate))
         ((unless (rv-struct-shape-p x
                                     "WherePredicate"
                                     '("attrs" "kind" "id" "span"
                                       "is_placeholder")))
          (mv (list :not-a "WherePredicate" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WherePredicate.attrs" erp) irr))
         ((mv erp kind)
          (rustc-where-predicate-kind-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WherePredicate.kind" erp) irr))
         ((unless (rv-left-out-p (rv-field 2 x) :node-id))
          (mv (list "WherePredicate.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 2 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "WherePredicate.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 4 x) :false))
          (mv (list "WherePredicate.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 4 x)))
              irr)))
      (mv nil (make-rustc-where-predicate :attrs attrs :kind kind :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-where-predicate-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-predicate-kindp))
    :parents nil
    (b* ((irr (irr-rustc-where-predicate-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "BoundPredicate")
             (b* (((unless (rv-tuple-shape-p x "BoundPredicate" 1))
                   (mv (list :not-a
                             "WherePredicateKind::BoundPredicate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-where-bound-predicate-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "WherePredicateKind::BoundPredicate.a0" erp)
                       irr)))
               (mv nil
                   (make-rustc-where-predicate-kind-bound-predicate :a0 a0))))
            ((equal name "RegionPredicate")
             (b* (((unless (rv-tuple-shape-p x "RegionPredicate" 1))
                   (mv (list :not-a
                             "WherePredicateKind::RegionPredicate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-where-region-predicate-from-export-tree (rv-arg 0
                                                                          x)))
                  ((when erp)
                   (mv (cons "WherePredicateKind::RegionPredicate.a0" erp)
                       irr)))
               (mv nil
                   (make-rustc-where-predicate-kind-region-predicate :a0 a0))))
            ((equal name "EqPredicate")
             (b* (((unless (rv-tuple-shape-p x "EqPredicate" 1))
                   (mv (list :not-a
                             "WherePredicateKind::EqPredicate"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-where-eq-predicate-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "WherePredicateKind::EqPredicate.a0" erp) irr)))
               (mv nil (make-rustc-where-predicate-kind-eq-predicate :a0 a0))))
            (t
             (mv (list :not-a "WherePredicateKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-where-bound-predicate-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-bound-predicatep))
    :parents nil
    (b* ((irr (irr-rustc-where-bound-predicate))
         ((unless (rv-struct-shape-p x
                                     "WhereBoundPredicate"
                                     '("bound_generic_params" "bounded_ty"
                                       "bounds")))
          (mv (list :not-a "WhereBoundPredicate" (rv-tree-summary x)) irr))
         ((mv erp bound-generic-params)
          (rustc-generic-param-list-from-export-tree (rv-field 0 x)))
         ((when erp)
          (mv (cons "WhereBoundPredicate.bound_generic_params" erp) irr))
         ((mv erp bounded-ty) (rustc-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereBoundPredicate.bounded_ty" erp) irr))
         ((mv erp bounds)
          (rustc-generic-bound-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "WhereBoundPredicate.bounds" erp) irr)))
      (mv nil
          (make-rustc-where-bound-predicate
           :bound-generic-params bound-generic-params
           :bounded-ty bounded-ty
           :bounds bounds)))
    :measure (rustc-export-tree-count x))

  (define rustc-where-region-predicate-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-region-predicatep))
    :parents nil
    (b* ((irr (irr-rustc-where-region-predicate))
         ((unless (rv-struct-shape-p x
                                     "WhereRegionPredicate"
                                     '("lifetime" "bounds")))
          (mv (list :not-a "WhereRegionPredicate" (rv-tree-summary x)) irr))
         ((mv erp lifetime) (rustc-lifetime-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WhereRegionPredicate.lifetime" erp) irr))
         ((mv erp bounds)
          (rustc-generic-bound-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereRegionPredicate.bounds" erp) irr)))
      (mv nil
          (make-rustc-where-region-predicate :lifetime lifetime
                                             :bounds bounds)))
    :measure (rustc-export-tree-count x))

  (define rustc-where-eq-predicate-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-eq-predicatep))
    :parents nil
    (b* ((irr (irr-rustc-where-eq-predicate))
         ((unless (rv-struct-shape-p x
                                     "WhereEqPredicate"
                                     '("lhs_ty" "rhs_ty")))
          (mv (list :not-a "WhereEqPredicate" (rv-tree-summary x)) irr))
         ((mv erp lhs-ty) (rustc-ty-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "WhereEqPredicate.lhs_ty" erp) irr))
         ((mv erp rhs-ty) (rustc-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "WhereEqPredicate.rhs_ty" erp) irr)))
      (mv nil (make-rustc-where-eq-predicate :lhs-ty lhs-ty :rhs-ty rhs-ty)))
    :measure (rustc-export-tree-count x))

  (define rustc-fn-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-fnp))
    :parents nil
    (b* ((irr (irr-rustc-fn))
         ((unless (rv-struct-shape-p x
                                     "Fn"
                                     '("defaultness" "generics" "sig"
                                       "contract" "define_opaque" "body")))
          (mv (list :not-a "Fn" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Fn.defaultness" erp) irr))
         ((mv erp generics) (rustc-generics-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Fn.generics" erp) irr))
         ((mv erp sig) (rustc-fn-sig-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Fn.sig" erp) irr))
         ((unless (rv-left-out-p (rv-field 3 x) :none))
          (mv (list "Fn.contract"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 3 x)))
              irr))
         ((unless (rv-left-out-p (rv-field 4 x) :none))
          (mv (list "Fn.define_opaque"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 4 x)))
              irr))
         ((mv erp body) (rustc-block-option-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Fn.body" erp) irr)))
      (mv nil
          (make-rustc-fn :defaultness defaultness
                         :generics generics
                         :sig sig
                         :body body)))
    :measure (rustc-export-tree-count x))

  (define rustc-fn-sig-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-fn-sigp))
    :parents nil
    (b* ((irr (irr-rustc-fn-sig))
         ((unless (rv-struct-shape-p x "FnSig" '("header" "decl" "span")))
          (mv (list :not-a "FnSig" (rv-tree-summary x)) irr))
         ((mv erp header) (rustc-fn-header-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FnSig.header" erp) irr))
         ((mv erp decl) (rustc-fn-decl-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "FnSig.decl" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "FnSig.span" erp) irr)))
      (mv nil (make-rustc-fn-sig :header header :decl decl :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-fn-decl-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-fn-declp))
    :parents nil
    (b* ((irr (irr-rustc-fn-decl))
         ((unless (rv-struct-shape-p x "FnDecl" '("inputs" "output")))
          (mv (list :not-a "FnDecl" (rv-tree-summary x)) irr))
         ((mv erp inputs) (rustc-param-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FnDecl.inputs" erp) irr))
         ((mv erp output) (rustc-fn-ret-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "FnDecl.output" erp) irr)))
      (mv nil (make-rustc-fn-decl :inputs inputs :output output)))
    :measure (rustc-export-tree-count x))

  (define rustc-param-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-paramp))
    :parents nil
    (b* ((irr (irr-rustc-param))
         ((unless (rv-struct-shape-p x
                                     "Param"
                                     '("attrs" "ty" "pat" "id" "span"
                                       "is_placeholder")))
          (mv (list :not-a "Param" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Param.attrs" erp) irr))
         ((mv erp ty) (rustc-ty-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Param.ty" erp) irr))
         ((mv erp pat) (rustc-pat-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Param.pat" erp) irr))
         ((unless (rv-left-out-p (rv-field 3 x) :node-id))
          (mv (list "Param.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 3 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Param.span" erp) irr))
         ((unless (rv-left-out-p (rv-field 5 x) :false))
          (mv (list "Param.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 5 x)))
              irr)))
      (mv nil (make-rustc-param :attrs attrs :ty ty :pat pat :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-fn-ret-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-fn-ret-typ))
    :parents nil
    (b* ((irr (irr-rustc-fn-ret-ty))
         (name (rv-tree-name x)))
      (cond ((equal name "Default")
             (b* (((unless (rv-tuple-shape-p x "Default" 1))
                   (mv (list :not-a "FnRetTy::Default" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "FnRetTy::Default.a0" erp) irr)))
               (mv nil (make-rustc-fn-ret-ty-default :a0 a0))))
            ((equal name "Ty")
             (b* (((unless (rv-tuple-shape-p x "Ty" 1))
                   (mv (list :not-a "FnRetTy::Ty" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "FnRetTy::Ty.a0" erp) irr)))
               (mv nil (make-rustc-fn-ret-ty-ty :a0 a0))))
            (t (mv (list :not-a "FnRetTy" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-mod-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-mod-kindp))
    :parents nil
    (b* ((irr (irr-rustc-mod-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Loaded")
             (b* (((unless (rv-tuple-shape-p x "Loaded" 4))
                   (mv (list :not-a "ModKind::Loaded" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-item-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ModKind::Loaded.a0" erp) irr))
                  ((mv erp a1) (rustc-inline-from-export-tree (rv-arg 1 x)))
                  ((when erp) (mv (cons "ModKind::Loaded.a1" erp) irr))
                  ((mv erp a2) (rustc-mod-spans-from-export-tree (rv-arg 2 x)))
                  ((when erp) (mv (cons "ModKind::Loaded.a2" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 3 x) :ok))
                   (mv (list "ModKind::Loaded.a3"
                             :left-out-field-differs
                             :ok
                             (rv-tree-summary (rv-arg 3 x)))
                       irr)))
               (mv nil (make-rustc-mod-kind-loaded :a0 a0 :a1 a1 :a2 a2))))
            ((equal name "Unloaded")
             (if (rv-tuple-shape-p x "Unloaded" 0)
                 (mv nil (make-rustc-mod-kind-unloaded))
               (mv (list :not-a "ModKind::Unloaded" (rv-tree-summary x)) irr)))
            (t (mv (list :not-a "ModKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-itemp))
    :parents nil
    (b* ((irr (irr-rustc-item))
         ((unless (rv-struct-shape-p x
                                     "Item"
                                     '("attrs" "id" "span" "vis" "ident" "kind"
                                       "tokens")))
          (mv (list :not-a "Item<ItemKind>" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Item<ItemKind>.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Item<ItemKind>.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Item<ItemKind>.span" erp) irr))
         ((mv erp vis) (rustc-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Item<ItemKind>.vis" erp) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Item<ItemKind>.ident" erp) irr))
         ((mv erp kind) (rustc-item-kind-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Item<ItemKind>.kind" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 6
                                                                          x)))
         ((when erp) (mv (cons "Item<ItemKind>.tokens" erp) irr)))
      (mv nil
          (make-rustc-item :attrs attrs
                           :span span
                           :vis vis
                           :ident ident
                           :kind kind
                           :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-visibility-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-visibilityp))
    :parents nil
    (b* ((irr (irr-rustc-visibility))
         ((unless (rv-struct-shape-p x "Visibility" '("kind" "span" "tokens")))
          (mv (list :not-a "Visibility" (rv-tree-summary x)) irr))
         ((mv erp kind)
          (rustc-visibility-kind-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Visibility.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Visibility.span" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 2
                                                                          x)))
         ((when erp) (mv (cons "Visibility.tokens" erp) irr)))
      (mv nil (make-rustc-visibility :kind kind :span span :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-visibility-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-visibility-kindp))
    :parents nil
    (b* ((irr (irr-rustc-visibility-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Public")
             (if (rv-tuple-shape-p x "Public" 0)
                 (mv nil (make-rustc-visibility-kind-public))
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
                  ((mv erp path) (rustc-path-from-export-tree (rv-field 0 x)))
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
                   (make-rustc-visibility-kind-restricted
                    :path path
                    :shorthand shorthand))))
            ((equal name "Inherited")
             (if (rv-tuple-shape-p x "Inherited" 0)
                 (mv nil (make-rustc-visibility-kind-inherited))
               (mv (list :not-a
                         "VisibilityKind::Inherited"
                         (rv-tree-summary x))
                   irr)))
            (t (mv (list :not-a "VisibilityKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-foreign-mod-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-foreign-modp))
    :parents nil
    (b* ((irr (irr-rustc-foreign-mod))
         ((unless (rv-struct-shape-p x
                                     "ForeignMod"
                                     '("extern_span" "safety" "abi" "items")))
          (mv (list :not-a "ForeignMod" (rv-tree-summary x)) irr))
         ((mv erp extern-span) (rv-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ForeignMod.extern_span" erp) irr))
         ((mv erp safety) (rustc-safety-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ForeignMod.safety" erp) irr))
         ((mv erp abi) (rustc-str-lit-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ForeignMod.abi" erp) irr))
         ((mv erp items)
          (rustc-foreign-item-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ForeignMod.items" erp) irr)))
      (mv nil
          (make-rustc-foreign-mod :extern-span extern-span
                                  :safety safety
                                  :abi abi
                                  :items items)))
    :measure (rustc-export-tree-count x))

  (define rustc-foreign-item-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-foreign-item-kindp))
    :parents nil
    (b* ((irr (irr-rustc-foreign-item-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Static")
             (b* (((unless (rv-tuple-shape-p x "Static" 1))
                   (mv (list :not-a
                             "ForeignItemKind::Static"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-static-item-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "ForeignItemKind::Static.a0" erp) irr)))
               (mv nil (make-rustc-foreign-item-kind-static :a0 a0))))
            ((equal name "Fn")
             (b* (((unless (rv-tuple-shape-p x "Fn" 1))
                   (mv (list :not-a "ForeignItemKind::Fn" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-fn-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "ForeignItemKind::Fn.a0" erp) irr)))
               (mv nil (make-rustc-foreign-item-kind-fn :a0 a0))))
            ((equal name "TyAlias")
             (b* (((unless (rv-tuple-shape-p x "TyAlias" 1))
                   (mv (list :not-a
                             "ForeignItemKind::TyAlias"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-ty-alias-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "ForeignItemKind::TyAlias.a0" erp) irr)))
               (mv nil (make-rustc-foreign-item-kind-ty-alias :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a
                             "ForeignItemKind::MacCall"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp)
                   (mv (cons "ForeignItemKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-foreign-item-kind-mac-call :a0 a0))))
            (t (mv (list :not-a "ForeignItemKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-ty-alias-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-ty-aliasp))
    :parents nil
    (b* ((irr (irr-rustc-ty-alias))
         ((unless (rv-struct-shape-p x
                                     "TyAlias"
                                     '("defaultness" "generics" "where_clauses"
                                       "bounds" "ty")))
          (mv (list :not-a "TyAlias" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "TyAlias.defaultness" erp) irr))
         ((mv erp generics) (rustc-generics-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "TyAlias.generics" erp) irr))
         ((mv erp where-clauses)
          (rustc-ty-alias-where-clauses-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "TyAlias.where_clauses" erp) irr))
         ((mv erp bounds)
          (rustc-generic-bound-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "TyAlias.bounds" erp) irr))
         ((mv erp ty) (rustc-ty-option-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "TyAlias.ty" erp) irr)))
      (mv nil
          (make-rustc-ty-alias :defaultness defaultness
                               :generics generics
                               :where-clauses where-clauses
                               :bounds bounds
                               :ty ty)))
    :measure (rustc-export-tree-count x))

  (define rustc-foreign-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-foreign-itemp))
    :parents nil
    (b* ((irr (irr-rustc-foreign-item))
         ((unless (rv-struct-shape-p x
                                     "Item"
                                     '("attrs" "id" "span" "vis" "ident" "kind"
                                       "tokens")))
          (mv (list :not-a "Item<ForeignItemKind>" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Item<ForeignItemKind>.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.span" erp) irr))
         ((mv erp vis) (rustc-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.vis" erp) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.ident" erp) irr))
         ((mv erp kind)
          (rustc-foreign-item-kind-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.kind" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 6
                                                                          x)))
         ((when erp) (mv (cons "Item<ForeignItemKind>.tokens" erp) irr)))
      (mv nil
          (make-rustc-foreign-item :attrs attrs
                                   :span span
                                   :vis vis
                                   :ident ident
                                   :kind kind
                                   :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-enum-def-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-enum-defp))
    :parents nil
    (b* ((irr (irr-rustc-enum-def))
         ((unless (rv-struct-shape-p x "EnumDef" '("variants")))
          (mv (list :not-a "EnumDef" (rv-tree-summary x)) irr))
         ((mv erp variants)
          (rustc-variant-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "EnumDef.variants" erp) irr)))
      (mv nil (make-rustc-enum-def :variants variants)))
    :measure (rustc-export-tree-count x))

  (define rustc-variant-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-variantp))
    :parents nil
    (b* ((irr (irr-rustc-variant))
         ((unless (rv-struct-shape-p x
                                     "Variant"
                                     '("attrs" "id" "span" "vis" "ident" "data"
                                       "disr_expr" "is_placeholder")))
          (mv (list :not-a "Variant" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Variant.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Variant.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Variant.span" erp) irr))
         ((mv erp vis) (rustc-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Variant.vis" erp) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Variant.ident" erp) irr))
         ((mv erp data) (rustc-variant-data-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Variant.data" erp) irr))
         ((mv erp disr-expr)
          (rustc-anon-const-option-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Variant.disr_expr" erp) irr))
         ((unless (rv-left-out-p (rv-field 7 x) :false))
          (mv (list "Variant.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 7 x)))
              irr)))
      (mv nil
          (make-rustc-variant :attrs attrs
                              :span span
                              :vis vis
                              :ident ident
                              :data data
                              :disr-expr disr-expr)))
    :measure (rustc-export-tree-count x))

  (define rustc-variant-data-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-variant-datap))
    :parents nil
    (b* ((irr (irr-rustc-variant-data))
         (name (rv-tree-name x)))
      (cond ((equal name "Struct")
             (b* (((unless (rv-struct-shape-p x
                                              "Struct"
                                              '("fields" "recovered")))
                   (mv (list :not-a "VariantData::Struct" (rv-tree-summary x))
                       irr))
                  ((mv erp fields)
                   (rustc-field-def-list-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "VariantData::Struct.fields" erp) irr))
                  ((unless (rv-left-out-p (rv-field 1 x) :no))
                   (mv (list "VariantData::Struct.recovered"
                             :left-out-field-differs
                             :no
                             (rv-tree-summary (rv-field 1 x)))
                       irr)))
               (mv nil (make-rustc-variant-data-struct :fields fields))))
            ((equal name "Tuple")
             (b* (((unless (rv-tuple-shape-p x "Tuple" 2))
                   (mv (list :not-a "VariantData::Tuple" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-field-def-list-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "VariantData::Tuple.a0" erp) irr))
                  ((unless (rv-left-out-p (rv-arg 1 x) :node-id))
                   (mv (list "VariantData::Tuple.a1"
                             :left-out-field-differs
                             :node-id
                             (rv-tree-summary (rv-arg 1 x)))
                       irr)))
               (mv nil (make-rustc-variant-data-tuple :a0 a0))))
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
               (mv nil (make-rustc-variant-data-unit))))
            (t (mv (list :not-a "VariantData" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-field-def-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-field-defp))
    :parents nil
    (b* ((irr (irr-rustc-field-def))
         ((unless (rv-struct-shape-p x
                                     "FieldDef"
                                     '("attrs" "id" "span" "vis" "safety"
                                       "ident" "ty" "default"
                                       "is_placeholder")))
          (mv (list :not-a "FieldDef" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "FieldDef.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "FieldDef.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "FieldDef.span" erp) irr))
         ((mv erp vis) (rustc-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "FieldDef.vis" erp) irr))
         ((mv erp safety) (rustc-safety-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "FieldDef.safety" erp) irr))
         ((mv erp ident) (rustc-ident-option-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "FieldDef.ident" erp) irr))
         ((mv erp ty) (rustc-ty-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "FieldDef.ty" erp) irr))
         ((unless (rv-left-out-p (rv-field 7 x) :none))
          (mv (list "FieldDef.default"
                    :left-out-field-differs
                    :none
                    (rv-tree-summary (rv-field 7 x)))
              irr))
         ((unless (rv-left-out-p (rv-field 8 x) :false))
          (mv (list "FieldDef.is_placeholder"
                    :left-out-field-differs
                    :false
                    (rv-tree-summary (rv-field 8 x)))
              irr)))
      (mv nil
          (make-rustc-field-def :attrs attrs
                                :span span
                                :vis vis
                                :safety safety
                                :ident ident
                                :ty ty)))
    :measure (rustc-export-tree-count x))

  (define rustc-trait-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-traitp))
    :parents nil
    (b* ((irr (irr-rustc-trait))
         ((unless (rv-struct-shape-p x
                                     "Trait"
                                     '("safety" "is_auto" "generics" "bounds"
                                       "items")))
          (mv (list :not-a "Trait" (rv-tree-summary x)) irr))
         ((mv erp safety) (rustc-safety-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Trait.safety" erp) irr))
         ((mv erp is-auto) (rustc-is-auto-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Trait.is_auto" erp) irr))
         ((mv erp generics) (rustc-generics-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Trait.generics" erp) irr))
         ((mv erp bounds)
          (rustc-generic-bound-list-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Trait.bounds" erp) irr))
         ((mv erp items)
          (rustc-assoc-item-list-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Trait.items" erp) irr)))
      (mv nil
          (make-rustc-trait :safety safety
                            :is-auto is-auto
                            :generics generics
                            :bounds bounds
                            :items items)))
    :measure (rustc-export-tree-count x))

  (define rustc-assoc-item-kind-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-assoc-item-kindp))
    :parents nil
    (b* ((irr (irr-rustc-assoc-item-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "AssocItemKind::Const" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-const-item-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::Const.a0" erp) irr)))
               (mv nil (make-rustc-assoc-item-kind-const :a0 a0))))
            ((equal name "Fn")
             (b* (((unless (rv-tuple-shape-p x "Fn" 1))
                   (mv (list :not-a "AssocItemKind::Fn" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-fn-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::Fn.a0" erp) irr)))
               (mv nil (make-rustc-assoc-item-kind-fn :a0 a0))))
            ((equal name "Type")
             (b* (((unless (rv-tuple-shape-p x "Type" 1))
                   (mv (list :not-a "AssocItemKind::Type" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-ty-alias-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::Type.a0" erp) irr)))
               (mv nil (make-rustc-assoc-item-kind-type :a0 a0))))
            ((equal name "MacCall")
             (b* (((unless (rv-tuple-shape-p x "MacCall" 1))
                   (mv (list :not-a
                             "AssocItemKind::MacCall"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-mac-call-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AssocItemKind::MacCall.a0" erp) irr)))
               (mv nil (make-rustc-assoc-item-kind-mac-call :a0 a0))))
            ((member-equal name '("Delegation" "DelegationMac"))
             (mv (list :left-out-variant "AssocItemKind" name) irr))
            (t (mv (list :not-a "AssocItemKind" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-assoc-item-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-assoc-itemp))
    :parents nil
    (b* ((irr (irr-rustc-assoc-item))
         ((unless (rv-struct-shape-p x
                                     "Item"
                                     '("attrs" "id" "span" "vis" "ident" "kind"
                                       "tokens")))
          (mv (list :not-a "Item<AssocItemKind>" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "Item<AssocItemKind>.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.span" erp) irr))
         ((mv erp vis) (rustc-visibility-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.vis" erp) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.ident" erp) irr))
         ((mv erp kind)
          (rustc-assoc-item-kind-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.kind" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 6
                                                                          x)))
         ((when erp) (mv (cons "Item<AssocItemKind>.tokens" erp) irr)))
      (mv nil
          (make-rustc-assoc-item :attrs attrs
                                 :span span
                                 :vis vis
                                 :ident ident
                                 :kind kind
                                 :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-impl-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-implp))
    :parents nil
    (b* ((irr (irr-rustc-impl))
         ((unless (rv-struct-shape-p x
                                     "Impl"
                                     '("defaultness" "safety" "generics"
                                       "constness" "polarity" "of_trait"
                                       "self_ty" "items")))
          (mv (list :not-a "Impl" (rv-tree-summary x)) irr))
         ((mv erp defaultness)
          (rustc-defaultness-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Impl.defaultness" erp) irr))
         ((mv erp safety) (rustc-safety-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Impl.safety" erp) irr))
         ((mv erp generics) (rustc-generics-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Impl.generics" erp) irr))
         ((mv erp constness) (rustc-const-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Impl.constness" erp) irr))
         ((mv erp polarity)
          (rustc-impl-polarity-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Impl.polarity" erp) irr))
         ((mv erp of-trait)
          (rustc-trait-ref-option-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Impl.of_trait" erp) irr))
         ((mv erp self-ty) (rustc-ty-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Impl.self_ty" erp) irr))
         ((mv erp items)
          (rustc-assoc-item-list-from-export-tree (rv-field 7 x)))
         ((when erp) (mv (cons "Impl.items" erp) irr)))
      (mv nil
          (make-rustc-impl :defaultness defaultness
                           :safety safety
                           :generics generics
                           :constness constness
                           :polarity polarity
                           :of-trait of-trait
                           :self-ty self-ty
                           :items items)))
    :measure (rustc-export-tree-count x))

  (define rustc-mac-call-stmt-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-mac-call-stmtp))
    :parents nil
    (b* ((irr (irr-rustc-mac-call-stmt))
         ((unless (rv-struct-shape-p x
                                     "MacCallStmt"
                                     '("mac" "style" "attrs" "tokens")))
          (mv (list :not-a "MacCallStmt" (rv-tree-summary x)) irr))
         ((mv erp mac) (rustc-mac-call-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MacCallStmt.mac" erp) irr))
         ((mv erp style)
          (rustc-mac-stmt-style-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MacCallStmt.style" erp) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "MacCallStmt.attrs" erp) irr))
         ((mv erp tokens)
          (rustc-lazy-attr-token-stream-option-from-export-tree (rv-field 3
                                                                          x)))
         ((when erp) (mv (cons "MacCallStmt.tokens" erp) irr)))
      (mv nil
          (make-rustc-mac-call-stmt :mac mac
                                    :style style
                                    :attrs attrs
                                    :tokens tokens)))
    :measure (rustc-export-tree-count x))

  (define rustc-arm-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-armp))
    :parents nil
    (b* ((irr (irr-rustc-arm))
         ((unless (rv-struct-shape-p x
                                     "Arm"
                                     '("attrs" "pat" "guard" "body" "span" "id"
                                       "is_placeholder")))
          (mv (list :not-a "Arm" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Arm.attrs" erp) irr))
         ((mv erp pat) (rustc-pat-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Arm.pat" erp) irr))
         ((mv erp guard) (rustc-expr-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Arm.guard" erp) irr))
         ((mv erp body) (rustc-expr-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Arm.body" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 4 x)))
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
          (make-rustc-arm :attrs attrs
                          :pat pat
                          :guard guard
                          :body body
                          :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-closure-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-closurep))
    :parents nil
    (b* ((irr (irr-rustc-closure))
         ((unless (rv-struct-shape-p x
                                     "Closure"
                                     '("binder" "capture_clause" "constness"
                                       "coroutine_kind" "movability" "fn_decl"
                                       "body" "fn_decl_span" "fn_arg_span")))
          (mv (list :not-a "Closure" (rv-tree-summary x)) irr))
         ((mv erp binder)
          (rustc-closure-binder-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "Closure.binder" erp) irr))
         ((mv erp capture-clause)
          (rustc-capture-by-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "Closure.capture_clause" erp) irr))
         ((mv erp constness) (rustc-const-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "Closure.constness" erp) irr))
         ((mv erp coroutine-kind)
          (rustc-coroutine-kind-option-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "Closure.coroutine_kind" erp) irr))
         ((mv erp movability)
          (rustc-movability-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "Closure.movability" erp) irr))
         ((mv erp fn-decl) (rustc-fn-decl-from-export-tree (rv-field 5 x)))
         ((when erp) (mv (cons "Closure.fn_decl" erp) irr))
         ((mv erp body) (rustc-expr-from-export-tree (rv-field 6 x)))
         ((when erp) (mv (cons "Closure.body" erp) irr))
         ((mv erp fn-decl-span) (rv-span-from-export-tree (rv-field 7 x)))
         ((when erp) (mv (cons "Closure.fn_decl_span" erp) irr))
         ((mv erp fn-arg-span) (rv-span-from-export-tree (rv-field 8 x)))
         ((when erp) (mv (cons "Closure.fn_arg_span" erp) irr)))
      (mv nil
          (make-rustc-closure :binder binder
                              :capture-clause capture-clause
                              :constness constness
                              :coroutine-kind coroutine-kind
                              :movability movability
                              :fn-decl fn-decl
                              :body body
                              :fn-decl-span fn-decl-span
                              :fn-arg-span fn-arg-span)))
    :measure (rustc-export-tree-count x))

  (define rustc-struct-expr-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-struct-exprp))
    :parents nil
    (b* ((irr (irr-rustc-struct-expr))
         ((unless (rv-struct-shape-p x
                                     "StructExpr"
                                     '("qself" "path" "fields" "rest")))
          (mv (list :not-a "StructExpr" (rv-tree-summary x)) irr))
         ((mv erp qself) (rustc-q-self-option-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "StructExpr.qself" erp) irr))
         ((mv erp path) (rustc-path-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "StructExpr.path" erp) irr))
         ((mv erp fields)
          (rustc-expr-field-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "StructExpr.fields" erp) irr))
         ((mv erp rest) (rustc-struct-rest-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "StructExpr.rest" erp) irr)))
      (mv nil
          (make-rustc-struct-expr :qself qself
                                  :path path
                                  :fields fields
                                  :rest rest)))
    :measure (rustc-export-tree-count x))

  (define rustc-expr-field-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-expr-fieldp))
    :parents nil
    (b* ((irr (irr-rustc-expr-field))
         ((unless (rv-struct-shape-p x
                                     "ExprField"
                                     '("attrs" "id" "span" "ident" "expr"
                                       "is_shorthand" "is_placeholder")))
          (mv (list :not-a "ExprField" (rv-tree-summary x)) irr))
         ((mv erp attrs)
          (rustc-attribute-list-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ExprField.attrs" erp) irr))
         ((unless (rv-left-out-p (rv-field 1 x) :node-id))
          (mv (list "ExprField.id"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-field 1 x)))
              irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ExprField.span" erp) irr))
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ExprField.ident" erp) irr))
         ((mv erp expr) (rustc-expr-from-export-tree (rv-field 4 x)))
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
          (make-rustc-expr-field :attrs attrs
                                 :span span
                                 :ident ident
                                 :expr expr
                                 :is-shorthand is-shorthand)))
    :measure (rustc-export-tree-count x))

  (define rustc-struct-rest-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-struct-restp))
    :parents nil
    (b* ((irr (irr-rustc-struct-rest))
         (name (rv-tree-name x)))
      (cond ((equal name "Base")
             (b* (((unless (rv-tuple-shape-p x "Base" 1))
                   (mv (list :not-a "StructRest::Base" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rustc-expr-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StructRest::Base.a0" erp) irr)))
               (mv nil (make-rustc-struct-rest-base :a0 a0))))
            ((equal name "Rest")
             (b* (((unless (rv-tuple-shape-p x "Rest" 1))
                   (mv (list :not-a "StructRest::Rest" (rv-tree-summary x))
                       irr))
                  ((mv erp a0) (rv-span-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "StructRest::Rest.a0" erp) irr)))
               (mv nil (make-rustc-struct-rest-rest :a0 a0))))
            ((equal name "None")
             (if (rv-tuple-shape-p x "None" 0)
                 (mv nil (make-rustc-struct-rest-none))
               (mv (list :not-a "StructRest::None" (rv-tree-summary x)) irr)))
            (t (mv (list :not-a "StructRest" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-mut-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-mut-typ))
    :parents nil
    (b* ((irr (irr-rustc-mut-ty))
         ((unless (rv-struct-shape-p x "MutTy" '("ty" "mutbl")))
          (mv (list :not-a "MutTy" (rv-tree-summary x)) irr))
         ((mv erp ty) (rustc-ty-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "MutTy.ty" erp) irr))
         ((mv erp mutbl) (rustc-mutability-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "MutTy.mutbl" erp) irr)))
      (mv nil (make-rustc-mut-ty :ty ty :mutbl mutbl)))
    :measure (rustc-export-tree-count x))

  (define rustc-bare-fn-ty-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-bare-fn-typ))
    :parents nil
    (b* ((irr (irr-rustc-bare-fn-ty))
         ((unless (rv-struct-shape-p x
                                     "BareFnTy"
                                     '("safety" "ext" "generic_params" "decl"
                                       "decl_span")))
          (mv (list :not-a "BareFnTy" (rv-tree-summary x)) irr))
         ((mv erp safety) (rustc-safety-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "BareFnTy.safety" erp) irr))
         ((mv erp ext) (rustc-extern-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "BareFnTy.ext" erp) irr))
         ((mv erp generic-params)
          (rustc-generic-param-list-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "BareFnTy.generic_params" erp) irr))
         ((mv erp decl) (rustc-fn-decl-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "BareFnTy.decl" erp) irr))
         ((mv erp decl-span) (rv-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "BareFnTy.decl_span" erp) irr)))
      (mv nil
          (make-rustc-bare-fn-ty :safety safety
                                 :ext ext
                                 :generic-params generic-params
                                 :decl decl
                                 :decl-span decl-span)))
    :measure (rustc-export-tree-count x))

  (define rustc-assoc-item-constraint-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-assoc-item-constraintp))
    :parents nil
    (b* ((irr (irr-rustc-assoc-item-constraint))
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
         ((mv erp ident) (rv-ident-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "AssocItemConstraint.ident" erp) irr))
         ((mv erp gen-args)
          (rustc-generic-args-option-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "AssocItemConstraint.gen_args" erp) irr))
         ((mv erp kind)
          (rustc-assoc-item-constraint-kind-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "AssocItemConstraint.kind" erp) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 4 x)))
         ((when erp) (mv (cons "AssocItemConstraint.span" erp) irr)))
      (mv nil
          (make-rustc-assoc-item-constraint :ident ident
                                            :gen-args gen-args
                                            :kind kind
                                            :span span)))
    :measure (rustc-export-tree-count x))

  (define rustc-assoc-item-constraint-kind-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc-assoc-item-constraint-kindp))
    :parents nil
    (b* ((irr (irr-rustc-assoc-item-constraint-kind))
         (name (rv-tree-name x)))
      (cond ((equal name "Equality")
             (b* (((unless (rv-struct-shape-p x "Equality" '("term")))
                   (mv (list :not-a
                             "AssocItemConstraintKind::Equality"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp term) (rustc-term-from-export-tree (rv-field 0 x)))
                  ((when erp)
                   (mv (cons "AssocItemConstraintKind::Equality.term" erp)
                       irr)))
               (mv nil
                   (make-rustc-assoc-item-constraint-kind-equality
                    :term term))))
            ((equal name "Bound")
             (b* (((unless (rv-struct-shape-p x "Bound" '("bounds")))
                   (mv (list :not-a
                             "AssocItemConstraintKind::Bound"
                             (rv-tree-summary x))
                       irr))
                  ((mv erp bounds)
                   (rustc-generic-bound-list-from-export-tree (rv-field 0 x)))
                  ((when erp)
                   (mv (cons "AssocItemConstraintKind::Bound.bounds" erp)
                       irr)))
               (mv nil
                   (make-rustc-assoc-item-constraint-kind-bound
                    :bounds bounds))))
            (t
             (mv (list :not-a "AssocItemConstraintKind" (rv-tree-summary x))
                 irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-term-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-termp))
    :parents nil
    (b* ((irr (irr-rustc-term))
         (name (rv-tree-name x)))
      (cond ((equal name "Ty")
             (b* (((unless (rv-tuple-shape-p x "Ty" 1))
                   (mv (list :not-a "Term::Ty" (rv-tree-summary x)) irr))
                  ((mv erp a0) (rustc-ty-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "Term::Ty.a0" erp) irr)))
               (mv nil (make-rustc-term-ty :a0 a0))))
            ((equal name "Const")
             (b* (((unless (rv-tuple-shape-p x "Const" 1))
                   (mv (list :not-a "Term::Const" (rv-tree-summary x)) irr))
                  ((mv erp a0)
                   (rustc-anon-const-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "Term::Const.a0" erp) irr)))
               (mv nil (make-rustc-term-const :a0 a0))))
            (t (mv (list :not-a "Term" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-parenthesized-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-parenthesized-argsp))
    :parents nil
    (b* ((irr (irr-rustc-parenthesized-args))
         ((unless (rv-struct-shape-p x
                                     "ParenthesizedArgs"
                                     '("span" "inputs" "inputs_span"
                                       "output")))
          (mv (list :not-a "ParenthesizedArgs" (rv-tree-summary x)) irr))
         ((mv erp span) (rv-span-from-export-tree (rv-field 0 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.span" erp) irr))
         ((mv erp inputs) (rustc-ty-list-from-export-tree (rv-field 1 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.inputs" erp) irr))
         ((mv erp inputs-span) (rv-span-from-export-tree (rv-field 2 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.inputs_span" erp) irr))
         ((mv erp output) (rustc-fn-ret-ty-from-export-tree (rv-field 3 x)))
         ((when erp) (mv (cons "ParenthesizedArgs.output" erp) irr)))
      (mv nil
          (make-rustc-parenthesized-args :span span
                                         :inputs inputs
                                         :inputs-span inputs-span
                                         :output output)))
    :measure (rustc-export-tree-count x))

  (define rustc-attr-args-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attr-argsp))
    :parents nil
    (b* ((irr (irr-rustc-attr-args))
         (name (rv-tree-name x)))
      (cond ((equal name "Empty")
             (if (rv-tuple-shape-p x "Empty" 0)
                 (mv nil (make-rustc-attr-args-empty))
               (mv (list :not-a "AttrArgs::Empty" (rv-tree-summary x)) irr)))
            ((equal name "Delimited")
             (b* (((unless (rv-tuple-shape-p x "Delimited" 1))
                   (mv (list :not-a "AttrArgs::Delimited" (rv-tree-summary x))
                       irr))
                  ((mv erp a0)
                   (rustc-delim-args-from-export-tree (rv-arg 0 x)))
                  ((when erp) (mv (cons "AttrArgs::Delimited.a0" erp) irr)))
               (mv nil (make-rustc-attr-args-delimited :a0 a0))))
            ((equal name "Eq")
             (b* (((unless (rv-struct-shape-p x "Eq" '("eq_span" "expr")))
                   (mv (list :not-a "AttrArgs::Eq" (rv-tree-summary x)) irr))
                  ((mv erp eq-span) (rv-span-from-export-tree (rv-field 0 x)))
                  ((when erp) (mv (cons "AttrArgs::Eq.eq_span" erp) irr))
                  ((mv erp expr) (rustc-expr-from-export-tree (rv-field 1 x)))
                  ((when erp) (mv (cons "AttrArgs::Eq.expr" erp) irr)))
               (mv nil (make-rustc-attr-args-eq :eq-span eq-span :expr expr))))
            (t (mv (list :not-a "AttrArgs" (rv-tree-summary x)) irr))))
    :measure (rustc-export-tree-count x))

  (define rustc-attribute-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-attribute-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-attribute-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-attribute-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-attribute-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attribute-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-attribute-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-item-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-item-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-item-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-item-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-item-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-item-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-item-list-from-export-trees (rustc-export-tree-seq->elements x)
                                           0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-lazy-attr-token-stream-option-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc-lazy-attr-token-stream-optionp))
    :parents nil
    (b* ((irr (rustc-lazy-attr-token-stream-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value)
          (rustc-lazy-attr-token-stream-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-lazy-attr-token-stream-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-path-segment-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-path-segment-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-path-segment-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-path-segment-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-path-segment-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-path-segment-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-path-segment-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-args-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-args-optionp))
    :parents nil
    (b* ((irr (rustc-generic-args-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-generic-args-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-generic-args-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-angle-bracketed-arg-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-angle-bracketed-arg-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-angle-bracketed-arg-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-angle-bracketed-arg-list-from-export-trees (cdr xs)
                                                            (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-angle-bracketed-arg-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc-angle-bracketed-arg-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-angle-bracketed-arg-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-ty-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-ty-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-ty-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-ty-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-ty-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-ty-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-ty-list-from-export-trees (rustc-export-tree-seq->elements x) 0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-q-self-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-q-self-optionp))
    :parents nil
    (b* ((irr (rustc-q-self-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-q-self-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-q-self-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-bound-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-generic-bound-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-generic-bound-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-generic-bound-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-generic-bound-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-bound-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-generic-bound-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-expr-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-expr-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-expr-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-expr-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-expr-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-expr-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-expr-list-from-export-trees (rustc-export-tree-seq->elements x)
                                           0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-expr-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-expr-optionp))
    :parents nil
    (b* ((irr (rustc-expr-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-expr-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-expr-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-arm-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-arm-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-arm-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-arm-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-arm-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-arm-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-arm-list-from-export-trees (rustc-export-tree-seq->elements x)
                                          0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-pat-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-pat-optionp))
    :parents nil
    (b* ((irr (rustc-pat-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-pat-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-pat-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-pat-field-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-pat-field-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-pat-field-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-pat-field-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-pat-field-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-pat-field-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-pat-field-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-pat-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-pat-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-pat-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-pat-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-pat-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-pat-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-pat-list-from-export-trees (rustc-export-tree-seq->elements x)
                                          0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-attr-token-tree-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-attr-token-tree-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-attr-token-tree-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-attr-token-tree-list-from-export-trees (cdr xs)
                                                        (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-attr-token-tree-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-attr-token-tree-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-attr-token-tree-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-stmt-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-stmt-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-stmt-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-stmt-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-stmt-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-stmt-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-stmt-list-from-export-trees (rustc-export-tree-seq->elements x)
                                           0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-ty-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-ty-optionp))
    :parents nil
    (b* ((irr (rustc-ty-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-ty-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-ty-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-use-tree-from-export-tuple ((x rustc-export-treep))
    :returns (mv erp (value rustc-use-treep))
    :parents nil
    (b* ((irr (irr-rustc-use-tree))
         ((unless (rv-tuple-shape-p x "" 2))
          (mv (list :not-a "(UseTree, NodeId)" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-use-tree-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "(UseTree, NodeId).0" erp) irr))
         ((unless (rv-left-out-p (rv-arg 1 x) :node-id))
          (mv (list "(UseTree, NodeId).1"
                    :left-out-field-differs
                    :node-id
                    (rv-tree-summary (rv-arg 1 x)))
              irr)))
      (mv nil value))
    :measure (rustc-export-tree-count x))

  (define rustc-use-tree-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-use-tree-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-use-tree-from-export-tuple (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-use-tree-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-use-tree-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-use-tree-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-use-tree-list-from-export-trees (rustc-export-tree-seq->elements
                                                x)
                                               0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-generic-param-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-generic-param-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-generic-param-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-generic-param-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-generic-param-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-generic-param-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-generic-param-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-precise-capturing-arg-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-precise-capturing-arg-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem)
          (rustc-precise-capturing-arg-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-precise-capturing-arg-list-from-export-trees (cdr xs)
                                                              (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-precise-capturing-arg-list-from-export-tree
    ((x rustc-export-treep))
    :returns (mv erp (value rustc-precise-capturing-arg-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-precise-capturing-arg-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-anon-const-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-anon-const-optionp))
    :parents nil
    (b* ((irr (rustc-anon-const-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-anon-const-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-anon-const-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-where-predicate-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-where-predicate-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-where-predicate-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-where-predicate-list-from-export-trees (cdr xs)
                                                        (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-where-predicate-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-where-predicate-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-where-predicate-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-block-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-block-optionp))
    :parents nil
    (b* ((irr (rustc-block-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-block-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-block-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-param-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-param-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-param-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-param-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-param-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-param-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-param-list-from-export-trees (rustc-export-tree-seq->elements x)
                                            0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-foreign-item-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-foreign-item-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-foreign-item-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-foreign-item-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-foreign-item-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-foreign-item-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-foreign-item-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-variant-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-variant-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-variant-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-variant-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-variant-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-variant-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-variant-list-from-export-trees (rustc-export-tree-seq->elements
                                               x)
                                              0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-field-def-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-field-def-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-field-def-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-field-def-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-field-def-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-field-def-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-field-def-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-assoc-item-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-assoc-item-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-assoc-item-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-assoc-item-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-assoc-item-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-assoc-item-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-assoc-item-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  (define rustc-trait-ref-option-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-trait-ref-optionp))
    :parents nil
    (b* ((irr (rustc-trait-ref-option-none))
         ((when (rv-tuple-shape-p x "None" 0)) (mv nil irr))
         ((unless (rv-tuple-shape-p x "Some" 1))
          (mv (list :not-a "Option" (rv-tree-summary x)) irr))
         ((mv erp value) (rustc-trait-ref-from-export-tree (rv-arg 0 x)))
         ((when erp) (mv (cons "Some" erp) irr)))
      (mv nil (rustc-trait-ref-option-some value)))
    :measure (rustc-export-tree-count x))

  (define rustc-expr-field-list-from-export-trees
    ((xs rustc-export-tree-listp) (i natp))
    :returns (mv erp (value rustc-expr-field-listp))
    :parents nil
    (b* (((when (endp xs)) (mv nil nil))
         ((mv erp elem) (rustc-expr-field-from-export-tree (car xs)))
         ((when erp) (mv (cons (lnfix i) erp) nil))
         ((mv erp elems)
          (rustc-expr-field-list-from-export-trees (cdr xs) (1+ (lnfix i))))
         ((when erp) (mv erp nil)))
      (mv nil (cons elem elems)))
    :measure (rustc-export-tree-list-count xs))

  (define rustc-expr-field-list-from-export-tree ((x rustc-export-treep))
    :returns (mv erp (value rustc-expr-field-listp))
    :parents nil
    (if (rustc-export-tree-case x :seq)
        (rustc-expr-field-list-from-export-trees
         (rustc-export-tree-seq->elements x)
         0)
      (mv (list :not-a "list" (rv-tree-summary x)) nil))
    :measure (rustc-export-tree-count x))

  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define irr-rustc-crate ()
  :returns (value rustc-cratep)
  :parents nil
  (make-rustc-crate :attrs nil :items nil :spans (irr-rustc-mod-spans)))

(define rustc-crate-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value rustc-cratep))
  :parents nil
  (b* ((irr (irr-rustc-crate))
       ((unless (rv-struct-shape-p x
                                   "Crate"
                                   '("attrs" "items" "spans" "id"
                                     "is_placeholder")))
        (mv (list :not-a "Crate" (rv-tree-summary x)) irr))
       ((mv erp attrs) (rustc-attribute-list-from-export-tree (rv-field 0 x)))
       ((when erp) (mv (cons "Crate.attrs" erp) irr))
       ((mv erp items) (rustc-item-list-from-export-tree (rv-field 1 x)))
       ((when erp) (mv (cons "Crate.items" erp) irr))
       ((mv erp spans) (rustc-mod-spans-from-export-tree (rv-field 2 x)))
       ((when erp) (mv (cons "Crate.spans" erp) irr))
       ((unless (rv-left-out-p (rv-field 3 x) :node-id))
        (mv (list "Crate.id"
                  :left-out-field-differs
                  :node-id
                  (rv-tree-summary (rv-field 3 x)))
            irr))
       ((unless (rv-left-out-p (rv-field 4 x) :false))
        (mv (list "Crate.is_placeholder"
                  :left-out-field-differs
                  :false
                  (rv-tree-summary (rv-field 4 x)))
            irr)))
    (mv nil (make-rustc-crate :attrs attrs :items items :spans spans))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Checks on small trees, written as rustc-ast-driver writes them:
; the error of the conversion, or nil.

(defmacro rv-conversion-error (fn tree)
  `(b* (((mv okp tree) (rustc-export-tree-from-object ',tree))
        ((unless okp) :unreadable)
        ((mv erp &) (,fn tree)))
     erp))

; The path segment f of x.f(1).
(assert-event
 (null (rv-conversion-error rustc-path-segment-from-export-tree
                            (:s "PathSegment"
                             ("ident" (:ident "f" (:span 11 12)))
                             ("id" (:node-id 4294967040))
                             ("args" (:t "None"))))))

; A node id other than the one that the parser gives every node.
(assert-event
 (equal (rv-conversion-error rustc-path-segment-from-export-tree
                             (:s "PathSegment"
                              ("ident" (:ident "f" (:span 11 12)))
                              ("id" (:node-id 5))
                              ("args" (:t "None"))))
        (list "PathSegment.id" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 5))))

; The fields in another order.
(assert-event
 (equal (rv-conversion-error rustc-path-segment-from-export-tree
                             (:s "PathSegment"
                              ("id" (:node-id 4294967040))
                              ("ident" (:ident "f" (:span 11 12)))
                              ("args" (:t "None"))))
        '(:not-a "PathSegment"
                 (:struct "PathSegment" ("id" "ident" "args")))))

; A variant that rustc does not have, and one that the fixtypes leave out.
(assert-event
 (equal (rv-conversion-error rustc-expr-kind-from-export-tree (:t "Foo"))
        '(:not-a "ExprKind" (:tuple "Foo" 0))))

(assert-event
 (equal (rv-conversion-error rustc-expr-kind-from-export-tree
                             (:t "TryBlock" (:int 0)))
        '(:left-out-variant "ExprKind" "TryBlock")))

; An option without its value, and a variant without arguments.
(assert-event
 (equal (rv-conversion-error rustc-generic-args-option-from-export-tree
                             (:t "Some"))
        '(:not-a "Option" (:tuple "Some" 0))))

(assert-event
 (null (rv-conversion-error rustc-spacing-from-export-tree (:t "Alone"))))

; Two nested items of a use declaration, each a tuple of a use tree (a glob)
; and a node id; the second has another node id, which the error places
; in the second element of the list.
(assert-event
 (equal (rv-conversion-error
         rustc-use-tree-list-from-export-tree
         (:l (:t "" (:s "UseTree"
                     ("prefix" (:s "Path"
                                ("span" (:span 4 5))
                                ("segments" (:l))
                                ("tokens" (:t "None"))))
                     ("kind" (:t "Glob"))
                     ("span" (:span 4 8)))
              (:node-id 4294967040))
             (:t "" (:s "UseTree"
                     ("prefix" (:s "Path"
                                ("span" (:span 10 11))
                                ("segments" (:l))
                                ("tokens" (:t "None"))))
                     ("kind" (:t "Glob"))
                     ("span" (:span 10 14)))
              (:node-id 7))))
        (list 1 "(UseTree, NodeId).1" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 7))))
