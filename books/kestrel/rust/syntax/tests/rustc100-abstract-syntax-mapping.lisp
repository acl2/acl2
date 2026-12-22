; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../tokenizer")
(include-book "../token-tree-builder")
(include-book "../parser")
(include-book "../rustc100-abstract-syntax-mapping")

; Tests of the mapping of our abstract syntax trees
; to the shape of rustc 1.100.0.
; Each test parses a type or a pattern and maps it;
; the result, modulo node information, is compared with a value
; built with the functions r-... below, which give every span :none
; and keep no tokens of the text of a node.
; The shapes are those that rustc 1.100.0 makes of the same text.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The token trees of a string, or an error.

(define trees ((string stringp))
  (b* ((tokens (tokenize-rust-from-string string
                                          (rust::edition-2024)
                                          (rust::version-1.100.0)))
       ((when (reserrp tokens)) tokens))
    (build-token-trees tokens))
  :guard-hints
  (("Goal" :in-theory (enable token+span-listp-when-result-not-error))))

; The type of a string, mapped to rustc's shape:
; the error of the mapping, or the type modulo node information;
; :fail if the string is not a type.

(defun mapped-type (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-type t trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp ty) (type-to-rustc100 ast))
       ((when erp) erp))
    (rustc100-ty-erase-info ty)))

; The type of a string, mapped to rustc's shape, with its spans.

(defun mapped-type-with-spans (string)
  (b* ((trees (trees string))
       ((mv ast & &) (parse-type t trees))
       ((mv & ty) (type-to-rustc100 ast)))
    ty))

; The pattern of a string, mapped to rustc's shape, as for types.

(defun mapped-pattern (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-pattern trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp pat) (pattern-to-rustc100 ast))
       ((when erp) erp))
    (rustc100-pat-erase-info pat)))

; The expression of a string, mapped to rustc's shape, as for types.

(defun mapped-expression (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-expression trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp expr) (expression-to-rustc100 ast))
       ((when erp) erp))
    (rustc100-expr-erase-info expr)))

; The statements of rustc's block of a block in a string.

(defun mapped-statements (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-block-expression trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp block &)
        (block-expression-to-rustc100 ast (rustc100-block-check-mode-default)))
       ((when erp) erp))
    (rustc100-stmt-list-erase-info (rustc100-block->stmts block))))

; The items of a crate in a string, mapped to rustc's shape.

(defun mapped-items (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       (crate (parse-crate trees))
       ((when (reserrp crate)) :fail)
       ((mv erp crate) (crate-to-rustc100 crate))
       ((when erp) erp))
    (rustc100-item-list-erase-info (rustc100-crate->items crate))))

; The kind of the one item of a crate in a string, mapped to rustc's shape.

(defun mapped-item-kind (string)
  (b* ((items (mapped-items string)))
    (if (and (rustc100-item-listp items) (consp items))
        (rustc100-item->kind (car items))
      :fail)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Values of rustc's shape without spans, from names in ASCII.

(defun r-codes (name)
  (acl2::chars=>nats (acl2::explode name)))

(defun r-ident (name)
  (make-rustc100-ident :name (r-codes name) :span (rustc100-span-none)))

(defun r-no-tokens ()
  (rustc100-lazy-attr-token-stream-option-none))

(defun r-ty (kind)
  (make-rustc100-ty :kind kind :span (rustc100-span-none)))

(defun r-seg (name)
  (make-rustc100-path-segment :ident (r-ident name)
                              :args (rustc100-generic-args-option-none)))

(defun r-seg-with-args (name args)
  (make-rustc100-path-segment
   :ident (r-ident name)
   :args (rustc100-generic-args-option-some
          (rustc100-generic-args-angle-bracketed
           (make-rustc100-angle-bracketed-args :span (rustc100-span-none)
                                               :args args)))))

(defun r-segs (names)
  (if (atom names)
      nil
    (cons (r-seg (car names)) (r-segs (cdr names)))))

(defun r-path (segments)
  (make-rustc100-path :span (rustc100-span-none) :segments segments))

(defun r-path-ty (names)
  (r-ty (rustc100-ty-kind-path (rustc100-q-self-option-none)
                               (r-path (r-segs names)))))

(defun r-lifetime (name)
  (make-rustc100-lifetime :ident (r-ident name)))

(defun r-expr (kind)
  (make-rustc100-expr :kind kind :span (rustc100-span-none) :attrs nil
                      :tokens (r-no-tokens)))

(defun r-lit (kind text suffix)
  (make-rustc100-lit :kind kind
                     :symbol (r-codes text)
                     :suffix (if suffix
                                 (rustc100-symbol-option-some (r-codes suffix))
                               (rustc100-symbol-option-none))))

(defun r-lit-expr (kind text suffix)
  (r-expr (rustc100-expr-kind-lit (r-lit kind text suffix))))

(defun r-const-arg (expr)
  (rustc100-angle-bracketed-arg-arg
   (rustc100-generic-arg-const (make-rustc100-anon-const :value expr))))

(defun r-type-arg (ty)
  (rustc100-angle-bracketed-arg-arg (rustc100-generic-arg-type ty)))

(defun r-trait-bound (maybe names)
  (rustc100-generic-bound-trait
   (make-rustc100-poly-trait-ref
    :bound-generic-params nil
    :modifiers (make-rustc100-trait-bound-modifiers
                :constness (rustc100-bound-constness-never)
                :asyncness (rustc100-bound-asyncness-normal)
                :polarity (if maybe
                              (rustc100-bound-polarity-maybe (rustc100-span-none))
                            (rustc100-bound-polarity-positive)))
    :trait-ref (make-rustc100-trait-ref :path (r-path (r-segs names)))
    :span (rustc100-span-none)
    :parens (rustc100-parens-no))))

; A trait bound in parentheses.

(defun r-parens (bound)
  (rustc100-generic-bound-trait
   (change-rustc100-poly-trait-ref (rustc100-generic-bound-trait->a0 bound)
                                   :parens (rustc100-parens-yes))))

(defun r-pat-ident (name mutbl)
  (make-rustc100-pat
   :kind (rustc100-pat-kind-ident (make-rustc100-binding-mode :a0 (rustc100-by-ref-no)
                                                              :a1 mutbl)
                                  (r-ident name)
                                  (rustc100-pat-option-none))
   :span (rustc100-span-none)))

(defun r-param (ty pat)
  (make-rustc100-param :attrs nil :ty ty :pat pat :span (rustc100-span-none)))

(defun r-fn-ptr (safety ext params inputs output)
  (r-ty (rustc100-ty-kind-fn-ptr
         (make-rustc100-fn-ptr-ty :safety safety
                                  :ext ext
                                  :generic-params params
                                  :decl (make-rustc100-fn-decl :inputs inputs
                                                               :output output)
                                  :decl-span (rustc100-span-none)))))

(defun r-pat (kind)
  (make-rustc100-pat :kind kind :span (rustc100-span-none)))

; The pattern of a parameter without a name.

(defun r-missing-pat ()
  (r-pat (rustc100-pat-kind-missing)))

(defun r-path-pat (names)
  (r-pat (rustc100-pat-kind-path (rustc100-q-self-option-none)
                                 (r-path (r-segs names)))))

(defun r-lit-pat (kind text)
  (r-pat (rustc100-pat-kind-expr (r-lit-expr kind text nil))))

(defun r-range-pat (lower upper end)
  (r-pat (rustc100-pat-kind-range
          lower
          upper
          (make-rustc100-spanned-range-end :node end :span (rustc100-span-none)))))

(defun r-int-expr (text)
  (rustc100-expr-option-some (r-lit-expr (rustc100-lit-kind-integer) text nil)))

(defun r-pat-field (name pat shorthand attrs)
  (make-rustc100-pat-field :ident (r-ident name)
                           :pat pat
                           :is-shorthand shorthand
                           :attrs attrs
                           :span (rustc100-span-none)))

(defun r-attr (names args)
  (make-rustc100-attribute
   :kind (rustc100-attr-kind-normal
          (make-rustc100-normal-attr
           :item (make-rustc100-attr-item :unsafety (rustc100-safety-default)
                                          :path (r-path (r-segs names))
                                          :args args
                                          :span (rustc100-span-none))
           :tokens (r-no-tokens)))
   :id 0
   :style (rustc100-attr-style-outer)
   :span (rustc100-span-none)))

(defun r-tok (kind spacing)
  (rustc100-token-tree-token (make-rustc100-token :kind kind :span (rustc100-span-none))
                             spacing))

(defun r-ident-tok (name raw)
  (rustc100-token-kind-ident (r-codes name)
                             (if raw
                                 (rustc100-ident-kind-raw)
                               (rustc100-ident-kind-normal))))

(defun r-delim-args (delim trees)
  (make-rustc100-delim-args :dspan (make-rustc100-delim-span :open (rustc100-span-none)
                                                             :close (rustc100-span-none))
                            :delim delim
                            :tokens (make-rustc100-token-stream :a0 trees)))

(defun r-mac-call (names delim trees)
  (make-rustc100-mac-call :path (r-path (r-segs names))
                          :args (r-delim-args delim trees)))

(defun r-mac-ty (names delim trees)
  (r-ty (rustc100-ty-kind-mac-call (r-mac-call names delim trees))))

(defmacro test-map (string expected)
  `(assert-event (equal (mapped-type ,string) ,expected)))

(defmacro test-same (string1 string2)
  `(assert-event (b* ((ty1 (mapped-type ,string1)))
                   (and (rustc100-typ ty1)
                        (equal ty1 (mapped-type ,string2))))))

(defun r-path-expr (names)
  (r-expr (rustc100-expr-kind-path (rustc100-q-self-option-none)
                                   (r-path (r-segs names)))))

(defun r-bin-op (kind)
  (make-rustc100-bin-op :node kind :span (rustc100-span-none)))

(defun r-block (stmts)
  (make-rustc100-block :stmts stmts
                       :rules (rustc100-block-check-mode-default)
                       :span (rustc100-span-none)))

(defun r-stmt (kind)
  (make-rustc100-stmt :kind kind :span (rustc100-span-none)))

(defun r-mac-stmt (names delim trees style)
  (r-stmt (rustc100-stmt-kind-mac-call
           (make-rustc100-mac-call-stmt :mac (r-mac-call names delim trees)
                                        :style style
                                        :attrs nil
                                        :tokens (r-no-tokens)))))

(defun r-inner-attr (names)
  (change-rustc100-attribute (r-attr names (rustc100-attr-args-empty))
                             :style (rustc100-attr-style-inner)))

(defmacro test-map-pat (string expected)
  `(assert-event (equal (mapped-pattern ,string) ,expected)))

(defmacro test-map-expr (string expected)
  `(assert-event (equal (mapped-expression ,string) ,expected)))

(defmacro test-map-stmts (string expected)
  `(assert-event (equal (mapped-statements ,string) ,expected)))

(defmacro test-map-item-kind (string expected)
  `(assert-event (equal (mapped-item-kind ,string)
                        (rustc100-item-kind-erase-info ,expected))))

(defmacro test-same-pat (string1 string2)
  `(assert-event (b* ((pat1 (mapped-pattern ,string1)))
                   (and (rustc100-patp pat1)
                        (equal pat1 (mapped-pattern ,string2))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paths (note N4 of the table of rules).

(test-map "u8" (r-path-ty '("u8")))

(test-map "a::b::C" (r-path-ty '("a" "b" "C")))

; A leading :: is a first segment {{root}}.

(test-map "::a::B" (r-path-ty '("{{root}}" "a" "B")))

; A qualified path is the path with a qualified self type,
; whose position is the number of the segments of the trait,
; with {{root}} if the trait's path starts with ::.

(test-map "<T as a::Tr>::X"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-some
                  (make-rustc100-q-self :ty (r-path-ty '("T"))
                                        :path-span (rustc100-span-none)
                                        :position 2))
                 (r-path (r-segs '("a" "Tr" "X"))))))

(test-map "<T as ::Tr>::X"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-some
                  (make-rustc100-q-self :ty (r-path-ty '("T"))
                                        :path-span (rustc100-span-none)
                                        :position 2))
                 (r-path (r-segs '("{{root}}" "Tr" "X"))))))

(test-map "<T>::X"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-some
                  (make-rustc100-q-self :ty (r-path-ty '("T"))
                                        :path-span (rustc100-span-none)
                                        :position 0))
                 (r-path (r-segs '("X"))))))

; Keywords as segments.

(test-map "crate::a" (r-path-ty '("crate" "a")))

(test-map "super::Self" (r-path-ty '("super" "Self")))

; Generic arguments, with :: before them or not, which rustc does not record.

(test-map "Vec<u8>"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-none)
                 (r-path (list (r-seg-with-args
                                "Vec"
                                (list (r-type-arg (r-path-ty '("u8"))))))))))

(test-same "Vec::<u8>" "Vec<u8>")

(test-same "Vec<u8,>" "Vec<u8>")

; A binding and a bound are constraints.

(test-map "I<Item = u8>"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-none)
                 (r-path
                  (list
                   (r-seg-with-args
                    "I"
                    (list (rustc100-angle-bracketed-arg-constraint
                           (make-rustc100-assoc-item-constraint
                            :ident (r-ident "Item")
                            :gen-args (rustc100-generic-args-option-none)
                            :kind (make-rustc100-assoc-item-constraint-kind-equality
                                   :term (rustc100-term-ty (r-path-ty '("u8"))))
                            :span (rustc100-span-none))))))))))

(test-map "I<Item: Send>"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-none)
                 (r-path
                  (list
                   (r-seg-with-args
                    "I"
                    (list (rustc100-angle-bracketed-arg-constraint
                           (make-rustc100-assoc-item-constraint
                            :ident (r-ident "Item")
                            :gen-args (rustc100-generic-args-option-none)
                            :kind (make-rustc100-assoc-item-constraint-kind-bound
                                   :bounds (list (r-trait-bound nil
                                                                '("Send"))))
                            :span (rustc100-span-none))))))))))

; Const arguments: literals with the prefix of their radix and their suffix,
; a negated literal, a Boolean literal, string literals as written.

(test-map "A<0x1F_u8, -1, true, 'c', \"a\\n\", r#\"b\"#>"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-none)
                 (r-path
                  (list
                   (r-seg-with-args
                    "A"
                    (list
                     (r-const-arg
                      (r-lit-expr (rustc100-lit-kind-integer) "0x1F_" "u8"))
                     (r-const-arg
                      (r-expr (rustc100-expr-kind-unary
                               (rustc100-un-op-neg)
                               (r-lit-expr (rustc100-lit-kind-integer) "1" nil))))
                     (r-const-arg (r-lit-expr (rustc100-lit-kind-bool) "true" nil))
                     (r-const-arg (r-lit-expr (rustc100-lit-kind-char) "c" nil))
                     (r-const-arg (r-lit-expr (rustc100-lit-kind-str) "a\\n" nil))
                     (r-const-arg
                      (r-lit-expr (rustc100-lit-kind-str-raw 1) "b" nil)))))))))

; The arguments of a function trait are parameters without names.

(test-map "Fn(u8) -> u16"
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-none)
                 (r-path
                  (list
                   (make-rustc100-path-segment
                    :ident (r-ident "Fn")
                    :args (rustc100-generic-args-option-some
                           (rustc100-generic-args-parenthesized
                            (make-rustc100-parenthesized-args
                             :span (rustc100-span-none)
                             :inputs (list (r-param (r-path-ty '("u8"))
                                                    (r-missing-pat)))
                             :inputs-span (rustc100-span-none)
                             :output (rustc100-fn-ret-ty-ty
                                      (r-path-ty '("u16"))))))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

(test-map "!" (r-ty (rustc100-ty-kind-never)))

(test-map "_" (r-ty (rustc100-ty-kind-infer)))

(test-map "()" (r-ty (rustc100-ty-kind-tup nil)))

(test-map "(u8,)" (r-ty (rustc100-ty-kind-tup (list (r-path-ty '("u8"))))))

(test-same "(u8, u16,)" "(u8, u16)")

(test-map "(u8)" (r-ty (rustc100-ty-kind-paren (r-path-ty '("u8")))))

(test-map "[u8]" (r-ty (rustc100-ty-kind-slice (r-path-ty '("u8")))))

(test-map "[u8; N]"
          (r-ty (rustc100-ty-kind-array
                 (r-path-ty '("u8"))
                 (make-rustc100-anon-const
                  :value (r-expr (rustc100-expr-kind-path
                                  (rustc100-q-self-option-none)
                                  (r-path (r-segs '("N")))))))))

(test-map "*const u8"
          (r-ty (rustc100-ty-kind-ptr
                 (make-rustc100-mut-ty :ty (r-path-ty '("u8"))
                                       :mutbl (rustc100-mutability-not)))))

; A lifetime's name has its quote.

(test-map "&'a mut u8"
          (r-ty (rustc100-ty-kind-ref
                 (rustc100-lifetime-option-some (r-lifetime "'a"))
                 (make-rustc100-mut-ty :ty (r-path-ty '("u8"))
                                       :mutbl (rustc100-mutability-mut)))))

; && is two references (note N2), the inner one with what follows it.

(test-map "&&'a mut u8"
          (r-ty (rustc100-ty-kind-ref
                 (rustc100-lifetime-option-none)
                 (make-rustc100-mut-ty
                  :ty (r-ty (rustc100-ty-kind-ref
                             (rustc100-lifetime-option-some (r-lifetime "'a"))
                             (make-rustc100-mut-ty :ty (r-path-ty '("u8"))
                                                   :mutbl (rustc100-mutability-mut))))
                  :mutbl (rustc100-mutability-not)))))

(test-same "&&u8" "& &u8")

; Bounds; rustc 1.100.0 records the parentheses of a trait bound.

(test-map "impl ?Sized + 'a"
          (r-ty (rustc100-ty-kind-impl-trait
                 (list (r-trait-bound t '("Sized"))
                       (rustc100-generic-bound-outlives (r-lifetime "'a"))))))

(test-map "impl (?Sized) + 'a"
          (r-ty (rustc100-ty-kind-impl-trait
                 (list (r-parens (r-trait-bound t '("Sized")))
                       (rustc100-generic-bound-outlives (r-lifetime "'a"))))))

; In a trait object without dyn, a first bound in parentheses
; is in parentheses if it is a path, and not if it has ? or for.

(test-map "(A) + B"
          (r-ty (rustc100-ty-kind-trait-object
                 (list (r-parens (r-trait-bound nil '("A")))
                       (r-trait-bound nil '("B")))
                 (rustc100-trait-object-syntax-none))))

(test-map "(?A) + B"
          (r-ty (rustc100-ty-kind-trait-object
                 (list (r-trait-bound t '("A"))
                       (r-trait-bound nil '("B")))
                 (rustc100-trait-object-syntax-none))))

(test-map "dyn (?A) + B"
          (r-ty (rustc100-ty-kind-trait-object
                 (list (r-parens (r-trait-bound t '("A")))
                       (r-trait-bound nil '("B")))
                 (rustc100-trait-object-syntax-dyn))))

(test-map "dyn A"
          (r-ty (rustc100-ty-kind-trait-object
                 (list (r-trait-bound nil '("A")))
                 (rustc100-trait-object-syntax-dyn))))

(test-map "A + B"
          (r-ty (rustc100-ty-kind-trait-object
                 (list (r-trait-bound nil '("A"))
                       (r-trait-bound nil '("B")))
                 (rustc100-trait-object-syntax-none))))

(test-map "impl use<'a, T, Self> + Send"
          (r-ty (rustc100-ty-kind-impl-trait
                 (list (rustc100-generic-bound-use
                        (list (rustc100-precise-capturing-arg-lifetime
                               (r-lifetime "'a"))
                              (rustc100-precise-capturing-arg-arg
                               (r-path (r-segs '("T"))))
                              (rustc100-precise-capturing-arg-arg
                               (r-path (r-segs '("Self")))))
                        (rustc100-span-none))
                       (r-trait-bound nil '("Send"))))))

; Function pointer types: a parameter without a name has the missing pattern;
; ... is the type c-var-args.

(test-map "fn(u8)"
          (r-fn-ptr (rustc100-safety-default)
                    (rustc100-extern-none)
                    nil
                    (list (r-param (r-path-ty '("u8")) (r-missing-pat)))
                    (rustc100-fn-ret-ty-default (rustc100-span-none))))

(test-map "unsafe extern \"C\" fn(x: u8, ...) -> u8"
          (r-fn-ptr (rustc100-safety-unsafe (rustc100-span-none))
                    (rustc100-extern-explicit
                     (make-rustc100-str-lit :symbol (r-codes "C")
                                            :suffix (rustc100-symbol-option-none)
                                            :symbol-unescaped (r-codes "C")
                                            :style (rustc100-str-style-cooked)
                                            :span (rustc100-span-none))
                     (rustc100-span-none))
                    nil
                    (list (r-param (r-path-ty '("u8"))
                                   (r-pat-ident "x" (rustc100-mutability-not)))
                          (r-param (r-ty (rustc100-ty-kind-c-var-args))
                                   (r-missing-pat)))
                    (rustc100-fn-ret-ty-ty (r-path-ty '("u8")))))

(test-map "extern fn()"
          (r-fn-ptr (rustc100-safety-default)
                    (rustc100-extern-implicit (rustc100-span-none))
                    nil
                    nil
                    (rustc100-fn-ret-ty-default (rustc100-span-none))))

; A self parameter is an ordinary parameter (note N8),
; which rustc's parser accepts here and a later check rejects.

(test-map "fn(&'a mut self, mut x: u8)"
          (r-fn-ptr (rustc100-safety-default)
                    (rustc100-extern-none)
                    nil
                    (list (r-param (r-ty (rustc100-ty-kind-ref
                                          (rustc100-lifetime-option-some
                                           (r-lifetime "'a"))
                                          (make-rustc100-mut-ty
                                           :ty (r-ty
                                                (rustc100-ty-kind-implicit-self))
                                           :mutbl (rustc100-mutability-mut))))
                                   (r-pat-ident "self"
                                                (rustc100-mutability-not)))
                          (r-param (r-path-ty '("u8"))
                                   (r-pat-ident "x" (rustc100-mutability-mut))))
                    (rustc100-fn-ret-ty-default (rustc100-span-none))))

; A lifetime parameter after for.

(test-map "for<'a> fn(&'a u8)"
          (r-fn-ptr (rustc100-safety-default)
                    (rustc100-extern-none)
                    (list (make-rustc100-generic-param
                           :ident (r-ident "'a")
                           :attrs nil
                           :bounds nil
                           :kind (rustc100-generic-param-kind-lifetime)
                           :colon-span (rustc100-span-option-none)))
                    (list (r-param (r-ty (rustc100-ty-kind-ref
                                          (rustc100-lifetime-option-some
                                           (r-lifetime "'a"))
                                          (make-rustc100-mut-ty
                                           :ty (r-path-ty '("u8"))
                                           :mutbl (rustc100-mutability-not))))
                                   (r-missing-pat)))
                    (rustc100-fn-ret-ty-default (rustc100-span-none))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers: rustc's name is the code points of ours,
; which is in Normalization Form C; a raw identifier is not marked.
; The string given to the tokenizer has a character for each code point,
; here e with an acute accent, which the token holds in UTF-8.

(test-map (acl2::implode (list (code-char #xe9)))
          (r-ty (rustc100-ty-kind-path
                 (rustc100-q-self-option-none)
                 (r-path (list (make-rustc100-path-segment
                                :ident (make-rustc100-ident
                                        :name (list #xe9)
                                        :span (rustc100-span-none))
                                :args (rustc100-generic-args-option-none)))))))

(test-same "r#u8" "u8")

; The spans are ours: offsets that count code points.

(assert-event
 (b* ((ty (mapped-type-with-spans "  u8")))
   (equal (rustc100-ty->span ty)
          (make-rustc100-span-offsets :lo 2 :hi 4))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(test-map-pat "x" (r-pat-ident "x" (rustc100-mutability-not)))

(test-map-pat "_" (r-pat (rustc100-pat-kind-wild)))

; In the binding mode, with ref, mut is the mutability of the reference;
; without it, the mutability of the binding.

(test-map-pat "ref mut x @ _"
              (r-pat (rustc100-pat-kind-ident
                      (make-rustc100-binding-mode
                       :a0 (rustc100-by-ref-yes (rustc100-pinnedness-not)
                                                (rustc100-mutability-mut))
                       :a1 (rustc100-mutability-not))
                      (r-ident "x")
                      (rustc100-pat-option-some (r-pat (rustc100-pat-kind-wild))))))

(test-map-pat "mut x" (r-pat-ident "x" (rustc100-mutability-mut)))

; Alternatives (note N5): an or-pattern when there are two or more,
; and when there is one with | before it.

(test-map-pat "a | b::C"
              (r-pat (rustc100-pat-kind-or
                      (list (r-pat-ident "a" (rustc100-mutability-not))
                            (r-path-pat '("b" "C"))))))

(test-same-pat "| a | b::C" "a | b::C")

(test-map-pat "| a"
              (r-pat (rustc100-pat-kind-or
                      (list (r-pat-ident "a" (rustc100-mutability-not))))))

; Literals (note N3): an expression, the literal or its negation.

(test-map-pat "-1"
              (r-pat (rustc100-pat-kind-expr
                      (r-expr (rustc100-expr-kind-unary
                               (rustc100-un-op-neg)
                               (r-lit-expr (rustc100-lit-kind-integer) "1" nil))))))

(test-map-pat "true" (r-lit-pat (rustc100-lit-kind-bool) "true"))

(test-map-pat "b'a'" (r-lit-pat (rustc100-lit-kind-byte) "a"))

; Ranges: optional bounds, and the kind of the end.

(test-map-pat "1..=2"
              (r-range-pat (r-int-expr "1")
                           (r-int-expr "2")
                           (rustc100-range-end-included
                            (rustc100-range-syntax-dot-dot-eq))))

(test-map-pat "1...2"
              (r-range-pat (r-int-expr "1")
                           (r-int-expr "2")
                           (rustc100-range-end-included
                            (rustc100-range-syntax-dot-dot-dot))))

(test-map-pat "1..2"
              (r-range-pat (r-int-expr "1")
                           (r-int-expr "2")
                           (rustc100-range-end-excluded)))

(test-map-pat "1.."
              (r-range-pat (r-int-expr "1")
                           (rustc100-expr-option-none)
                           (rustc100-range-end-excluded)))

(test-map-pat "..=2"
              (r-range-pat (rustc100-expr-option-none)
                           (r-int-expr "2")
                           (rustc100-range-end-included
                            (rustc100-range-syntax-dot-dot-eq))))

(test-map-pat "a::B..=-1"
              (r-range-pat (rustc100-expr-option-some
                            (r-expr (rustc100-expr-kind-path
                                     (rustc100-q-self-option-none)
                                     (r-path (r-segs '("a" "B"))))))
                           (rustc100-expr-option-some
                            (r-expr (rustc100-expr-kind-unary
                                     (rustc100-un-op-neg)
                                     (r-lit-expr (rustc100-lit-kind-integer)
                                                 "1"
                                                 nil))))
                           (rustc100-range-end-included
                            (rustc100-range-syntax-dot-dot-eq))))

; && is two references (note N2), the inner one with mut.

(test-map-pat "&&mut x"
              (r-pat (rustc100-pat-kind-ref
                      (r-pat (rustc100-pat-kind-ref
                              (r-pat-ident "x" (rustc100-mutability-not))
                              (rustc100-pinnedness-not)
                              (rustc100-mutability-mut)))
                      (rustc100-pinnedness-not)
                      (rustc100-mutability-not))))

(test-same-pat "&&x" "& &x")

; Struct patterns: a tuple index is named by its literal,
; and the shorthand has an identifier pattern.

(test-map-pat "S { 0: a, ref mut b, .. }"
              (r-pat (rustc100-pat-kind-struct
                      (rustc100-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field "0"
                                         (r-pat-ident "a" (rustc100-mutability-not))
                                         nil
                                         nil)
                            (r-pat-field
                             "b"
                             (r-pat (rustc100-pat-kind-ident
                                     (make-rustc100-binding-mode
                                      :a0 (rustc100-by-ref-yes
                                           (rustc100-pinnedness-not)
                                           (rustc100-mutability-mut))
                                      :a1 (rustc100-mutability-not))
                                     (r-ident "b")
                                     (rustc100-pat-option-none)))
                             t
                             nil))
                      (rustc100-pat-fields-rest-rest (rustc100-span-none)))))

(test-same-pat "S { a: b, }" "S { a: b }")

; Tuple struct patterns, tuples, parentheses, slices.

(test-map-pat "S(a, ..)"
              (r-pat (rustc100-pat-kind-tuple-struct
                      (rustc100-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-ident "a" (rustc100-mutability-not))
                            (r-pat (rustc100-pat-kind-rest))))))

(test-map-pat "(a,)"
              (r-pat (rustc100-pat-kind-tuple
                      (list (r-pat-ident "a" (rustc100-mutability-not))))))

(test-map-pat "(a)"
              (r-pat (rustc100-pat-kind-paren
                      (r-pat-ident "a" (rustc100-mutability-not)))))

(test-map-pat "(..)"
              (r-pat (rustc100-pat-kind-tuple
                      (list (r-pat (rustc100-pat-kind-rest))))))

(test-map-pat "[a, b @ ..]"
              (r-pat (rustc100-pat-kind-slice
                      (list (r-pat-ident "a" (rustc100-mutability-not))
                            (r-pat (rustc100-pat-kind-ident
                                    (make-rustc100-binding-mode
                                     :a0 (rustc100-by-ref-no)
                                     :a1 (rustc100-mutability-not))
                                    (r-ident "b")
                                    (rustc100-pat-option-some
                                     (r-pat (rustc100-pat-kind-rest)))))))))

; A qualified path.

(test-map-pat "<T as Tr>::C"
              (r-pat (rustc100-pat-kind-path
                      (rustc100-q-self-option-some
                       (make-rustc100-q-self :ty (r-path-ty '("T"))
                                             :path-span (rustc100-span-none)
                                             :position 1))
                      (r-path (r-segs '("Tr" "C"))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Macro invocations, whose argument is rustc's token stream:
; each token has its spacing, which says whether the next token
; follows at once (:joint if it is punctuation, :joint-hidden if not)
; or after whitespace (:alone); after the last token comes the delimiter.

(test-map "m!(a>>b c)"
          (r-mac-ty '("m")
                    (rustc100-delimiter-parenthesis)
                    (list (r-tok (r-ident-tok "a" nil) (rustc100-spacing-joint))
                          (r-tok (rustc100-token-kind-shr)
                                 (rustc100-spacing-joint-hidden))
                          (r-tok (r-ident-tok "b" nil) (rustc100-spacing-alone))
                          (r-tok (r-ident-tok "c" nil)
                                 (rustc100-spacing-joint-hidden)))))

; _ and keywords are identifiers; a raw lifetime has its quote;
; a doc comment is a token, without its marker.

(test-map "m![_ 'r#a 1u8 r#fn true //! d
]"
          (r-mac-ty '("m")
                    (rustc100-delimiter-bracket)
                    (list (r-tok (r-ident-tok "_" nil) (rustc100-spacing-alone))
                          (r-tok (rustc100-token-kind-lifetime
                                  (r-codes "'a")
                                  (rustc100-ident-kind-raw))
                                 (rustc100-spacing-alone))
                          (r-tok (rustc100-token-kind-literal
                                  (r-lit (rustc100-lit-kind-integer) "1" "u8"))
                                 (rustc100-spacing-alone))
                          (r-tok (r-ident-tok "fn" t) (rustc100-spacing-alone))
                          (r-tok (r-ident-tok "true" nil) (rustc100-spacing-alone))
                          (r-tok (rustc100-token-kind-doc-comment
                                  (rustc100-comment-kind-line)
                                  (rustc100-attr-style-inner)
                                  (r-codes " d"))
                                 (rustc100-spacing-alone)))))

; A group has the spacing of its delimiters.

(test-map "m!{(x)+}"
          (r-mac-ty '("m")
                    (rustc100-delimiter-brace)
                    (list (rustc100-token-tree-delimited
                           (make-rustc100-delim-span :open (rustc100-span-none)
                                                     :close (rustc100-span-none))
                           (make-rustc100-delim-spacing
                            :open (rustc100-spacing-joint-hidden)
                            :close (rustc100-spacing-joint))
                           (rustc100-delimiter-parenthesis)
                           (make-rustc100-token-stream
                            :a0 (list (r-tok (r-ident-tok "x" nil)
                                             (rustc100-spacing-joint-hidden)))))
                          (r-tok (rustc100-token-kind-plus)
                                 (rustc100-spacing-joint-hidden)))))

(test-map "m!()" (r-mac-ty '("m") (rustc100-delimiter-parenthesis) nil))

(test-map-pat "m!(a)"
              (r-pat (rustc100-pat-kind-mac-call
                      (r-mac-call '("m")
                                  (rustc100-delimiter-parenthesis)
                                  (list (r-tok (r-ident-tok "a" nil)
                                               (rustc100-spacing-joint-hidden)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Attributes: a path and arguments, with the id 0 and no tokens of the text;
; a doc comment is an attribute of its own kind.

(test-map-pat "S { #[a] x }"
              (r-pat (rustc100-pat-kind-struct
                      (rustc100-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field "x"
                                         (r-pat-ident "x" (rustc100-mutability-not))
                                         t
                                         (list (r-attr '("a")
                                                       (rustc100-attr-args-empty)))))
                      (rustc100-pat-fields-rest-none))))

(test-map-pat "S { #[a::b(c)] #[d = 1] x }"
              (r-pat (rustc100-pat-kind-struct
                      (rustc100-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field
                             "x"
                             (r-pat-ident "x" (rustc100-mutability-not))
                             t
                             (list (r-attr '("a" "b")
                                           (rustc100-attr-args-delimited
                                            (r-delim-args
                                             (rustc100-delimiter-parenthesis)
                                             (list (r-tok
                                                    (r-ident-tok "c" nil)
                                                    (rustc100-spacing-joint-hidden))))))
                                   (r-attr '("d")
                                           (make-rustc100-attr-args-eq
                                            :eq-span (rustc100-span-none)
                                            :expr (r-lit-expr
                                                   (rustc100-lit-kind-integer)
                                                   "1"
                                                   nil))))))
                      (rustc100-pat-fields-rest-none))))

(test-map-pat "S { /** d */ x }"
              (r-pat (rustc100-pat-kind-struct
                      (rustc100-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field
                             "x"
                             (r-pat-ident "x" (rustc100-mutability-not))
                             t
                             (list (make-rustc100-attribute
                                    :kind (rustc100-attr-kind-doc-comment
                                           (rustc100-comment-kind-block)
                                           (r-codes " d "))
                                    :id 0
                                    :style (rustc100-attr-style-outer)
                                    :span (rustc100-span-none)))))
                      (rustc100-pat-fields-rest-none))))

(test-map "fn(#[a] u8)"
          (r-fn-ptr (rustc100-safety-default)
                    (rustc100-extern-none)
                    nil
                    (list (make-rustc100-param
                           :attrs (list (r-attr '("a") (rustc100-attr-args-empty)))
                           :ty (r-path-ty '("u8"))
                           :pat (r-missing-pat)
                           :span (rustc100-span-none)))
                    (rustc100-fn-ret-ty-default (rustc100-span-none))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions.

; && is two borrows (note N2), the inner one with mut.

(test-map-expr "&&mut x"
               (r-expr (rustc100-expr-kind-addr-of
                        (rustc100-borrow-kind-ref)
                        (rustc100-mutability-not)
                        (r-expr (rustc100-expr-kind-addr-of
                                 (rustc100-borrow-kind-ref)
                                 (rustc100-mutability-mut)
                                 (r-path-expr '("x")))))))

(test-map-expr "&raw const x"
               (r-expr (rustc100-expr-kind-addr-of (rustc100-borrow-kind-raw)
                                                   (rustc100-mutability-not)
                                                   (r-path-expr '("x")))))

; Binary operators are rustc's, as is the grouping of the operands;
; the operators of compound assignments have kinds of their own.

(test-map-expr "a + b * c"
               (r-expr (rustc100-expr-kind-binary
                        (r-bin-op (rustc100-bin-op-kind-add))
                        (r-path-expr '("a"))
                        (r-expr (rustc100-expr-kind-binary
                                 (r-bin-op (rustc100-bin-op-kind-mul))
                                 (r-path-expr '("b"))
                                 (r-path-expr '("c")))))))

(test-map-expr "a <<= b"
               (r-expr (rustc100-expr-kind-assign-op
                        (make-rustc100-assign-op
                         :node (rustc100-assign-op-kind-shl-assign)
                         :span (rustc100-span-none))
                        (r-path-expr '("a"))
                        (r-path-expr '("b")))))

; A tuple index after . is a field named by the text of its literal,
; also when a float literal holds two of them.

(test-map-expr "x.0.1"
               (r-expr (rustc100-expr-kind-field
                        (r-expr (rustc100-expr-kind-field (r-path-expr '("x"))
                                                          (r-ident "0")))
                        (r-ident "1"))))

; A struct expression: the shorthand is a path, and .. without an expression
; is rustc's rest.

(test-map-expr "S { a, ..s }"
               (r-expr (rustc100-expr-kind-struct
                        (make-rustc100-struct-expr
                         :qself (rustc100-q-self-option-none)
                         :path (r-path (r-segs '("S")))
                         :fields (list (make-rustc100-expr-field
                                        :attrs nil
                                        :span (rustc100-span-none)
                                        :ident (r-ident "a")
                                        :expr (r-path-expr '("a"))
                                        :is-shorthand t))
                         :rest (rustc100-struct-rest-base (r-path-expr '("s")))))))

(assert-event
 (b* ((expr (mapped-expression "S { .. }")))
   (and (rustc100-exprp expr)
        (rustc100-expr-kind-case (rustc100-expr->kind expr) :struct)
        (rustc100-struct-rest-case
         (rustc100-struct-expr->rest
          (rustc100-expr-kind-struct->a0 (rustc100-expr->kind expr)))
         :rest))))

; A closure parameter without a type has the inferred type.

(test-map-expr "move |x| x"
               (r-expr (rustc100-expr-kind-closure
                        (make-rustc100-closure
                         :binder (rustc100-closure-binder-not-present)
                         :capture-clause (rustc100-capture-by-value
                                          (rustc100-span-none))
                         :constness (rustc100-const-no)
                         :coroutine-marker (rustc100-coroutine-marker-option-none)
                         :movability (rustc100-movability-movable)
                         :fn-decl (make-rustc100-fn-decl
                                   :inputs (list (r-param
                                                  (r-ty (rustc100-ty-kind-infer))
                                                  (r-pat-ident
                                                   "x"
                                                   (rustc100-mutability-not))))
                                   :output (rustc100-fn-ret-ty-default
                                            (rustc100-span-none)))
                         :body (r-path-expr '("x"))
                         :fn-decl-span (rustc100-span-none)
                         :fn-arg-span (rustc100-span-none)))))

; async on a closure is a marker with the kind of coroutine,
; and an async block has the kind of coroutine.

(test-map-expr "async || x"
               (r-expr (rustc100-expr-kind-closure
                        (make-rustc100-closure
                         :binder (rustc100-closure-binder-not-present)
                         :capture-clause (rustc100-capture-by-ref)
                         :constness (rustc100-const-no)
                         :coroutine-marker (rustc100-coroutine-marker-option-some
                                            (make-rustc100-coroutine-marker
                                             :kind (rustc100-coroutine-kind-async)
                                             :span (rustc100-span-none)))
                         :movability (rustc100-movability-movable)
                         :fn-decl (make-rustc100-fn-decl
                                   :inputs nil
                                   :output (rustc100-fn-ret-ty-default
                                            (rustc100-span-none)))
                         :body (r-path-expr '("x"))
                         :fn-decl-span (rustc100-span-none)
                         :fn-arg-span (rustc100-span-none)))))

(test-map-expr "async move {}"
               (r-expr (rustc100-expr-kind-gen (rustc100-capture-by-value
                                                (rustc100-span-none))
                                               (r-block nil)
                                               (rustc100-coroutine-kind-async)
                                               (rustc100-span-none))))

; A for loop holds a struct of its parts.

(test-map-expr "for x in y {}"
               (r-expr (rustc100-expr-kind-for-loop
                        (make-rustc100-for-loop
                         :pat (r-pat-ident "x" (rustc100-mutability-not))
                         :iter (r-path-expr '("y"))
                         :body (r-block nil)
                         :label (rustc100-label-option-none)
                         :kind (rustc100-for-loop-kind-for)))))

; The guard of a match arm is rustc's guard,
; which may be a let chain, in both editions.

(test-map-expr "match x { a if b => c }"
               (r-expr (rustc100-expr-kind-match
                        (r-path-expr '("x"))
                        (list (make-rustc100-arm
                               :attrs nil
                               :pat (r-pat-ident "a" (rustc100-mutability-not))
                               :guard (rustc100-guard-option-some
                                       (make-rustc100-guard
                                        :cond (r-path-expr '("b"))
                                        :span-with-leading-if (rustc100-span-none)))
                               :body (rustc100-expr-option-some (r-path-expr '("c")))
                               :span (rustc100-span-none)))
                        (rustc100-match-kind-prefix))))

(test-map-expr "match x { _ if let a = b && c => d }"
               (r-expr (rustc100-expr-kind-match
                        (r-path-expr '("x"))
                        (list (make-rustc100-arm
                               :attrs nil
                               :pat (r-pat (rustc100-pat-kind-wild))
                               :guard (rustc100-guard-option-some
                                       (make-rustc100-guard
                                        :cond (r-expr
                                               (rustc100-expr-kind-binary
                                                (r-bin-op (rustc100-bin-op-kind-and))
                                                (r-expr (rustc100-expr-kind-let
                                                         (r-pat-ident
                                                          "a"
                                                          (rustc100-mutability-not))
                                                         (r-path-expr '("b"))
                                                         (rustc100-span-none)))
                                                (r-path-expr '("c"))))
                                        :span-with-leading-if (rustc100-span-none)))
                               :body (rustc100-expr-option-some (r-path-expr '("d")))
                               :span (rustc100-span-none)))
                        (rustc100-match-kind-prefix))))

; if let has the condition :let (note N7);
; the block after else is an expression.

(test-map-expr "if let a = b {} else {}"
               (r-expr (rustc100-expr-kind-if
                        (r-expr (rustc100-expr-kind-let
                                 (r-pat-ident "a" (rustc100-mutability-not))
                                 (r-path-expr '("b"))
                                 (rustc100-span-none)))
                        (r-block nil)
                        (rustc100-expr-option-some
                         (r-expr (rustc100-expr-kind-block
                                  (r-block nil)
                                  (rustc100-label-option-none)))))))

; Kinds of blocks (note N10): a label, the rules of unsafe,
; a constant around a block; the final operand is the last statement
; (note N1); the inner attributes of a block or a match
; are on the expression.

(test-map-expr "'a: loop { break 'a; }"
               (r-expr (rustc100-expr-kind-loop
                        (r-block (list (r-stmt
                                        (rustc100-stmt-kind-semi
                                         (r-expr (rustc100-expr-kind-break
                                                  (rustc100-label-option-some
                                                   (make-rustc100-label
                                                    :ident (r-ident "'a")))
                                                  (rustc100-expr-option-none)))))))
                        (rustc100-label-option-some
                         (make-rustc100-label :ident (r-ident "'a")))
                        (rustc100-span-none))))

(test-map-expr "unsafe { 1 }"
               (r-expr (rustc100-expr-kind-block
                        (change-rustc100-block
                         (r-block (list (r-stmt (rustc100-stmt-kind-expr
                                                 (r-lit-expr
                                                  (rustc100-lit-kind-integer)
                                                  "1"
                                                  nil)))))
                         :rules (rustc100-block-check-mode-unsafe
                                 (rustc100-unsafe-source-user-provided)))
                        (rustc100-label-option-none))))

(test-map-expr "const {}"
               (r-expr (rustc100-expr-kind-const-block
                        (make-rustc100-anon-const
                         :value (r-expr (rustc100-expr-kind-block
                                         (r-block nil)
                                         (rustc100-label-option-none)))))))

(test-map-expr "{ #![a] }"
               (change-rustc100-expr
                (r-expr (rustc100-expr-kind-block (r-block nil)
                                                  (rustc100-label-option-none)))
                :attrs (list (r-inner-attr '("a")))))

(test-map-expr "match x { #![a] }"
               (change-rustc100-expr
                (r-expr (rustc100-expr-kind-match (r-path-expr '("x"))
                                                  nil
                                                  (rustc100-match-kind-prefix)))
                :attrs (list (r-inner-attr '("a")))))

; Arrays, ranges, await.

(test-map-expr "[0; 3]"
               (r-expr (rustc100-expr-kind-repeat
                        (r-lit-expr (rustc100-lit-kind-integer) "0" nil)
                        (make-rustc100-anon-const
                         :value (r-lit-expr (rustc100-lit-kind-integer) "3" nil)))))

(test-map-expr "..=b"
               (r-expr (rustc100-expr-kind-range (rustc100-expr-option-none)
                                                 (rustc100-expr-option-some
                                                  (r-path-expr '("b")))
                                                 (rustc100-range-limits-closed))))

(test-map-expr "x?.await"
               (r-expr (rustc100-expr-kind-await
                        (r-expr (rustc100-expr-kind-try (r-path-expr '("x"))))
                        (rustc100-span-none))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Statements.

; A macro invocation in braces followed by ; is one statement of rustc,
; whose style says that a semicolon follows it (point S15).

(test-map-stmts "{ m! {x}; }"
                (list (r-mac-stmt '("m")
                                  (rustc100-delimiter-brace)
                                  (list (r-tok (r-ident-tok "x" nil)
                                               (rustc100-spacing-joint-hidden)))
                                  (rustc100-mac-stmt-style-semicolon))))

(test-map-stmts "{ m! {x} }"
                (list (r-mac-stmt '("m")
                                  (rustc100-delimiter-brace)
                                  (list (r-tok (r-ident-tok "x" nil)
                                               (rustc100-spacing-joint-hidden)))
                                  (rustc100-mac-stmt-style-braces))))

(test-map-stmts "{ m!(x); 1 }"
                (list (r-mac-stmt '("m")
                                  (rustc100-delimiter-parenthesis)
                                  (list (r-tok (r-ident-tok "x" nil)
                                               (rustc100-spacing-joint-hidden)))
                                  (rustc100-mac-stmt-style-semicolon))
                      (r-stmt (rustc100-stmt-kind-expr
                               (r-lit-expr (rustc100-lit-kind-integer) "1" nil)))))

; An empty statement after an item stays.

(assert-event
 (b* ((stmts (mapped-statements "{ fn f() {}; }")))
   (and (rustc100-stmt-listp stmts)
        (equal (len stmts) 2)
        (rustc100-stmt-kind-case (rustc100-stmt->kind (car stmts)) :item)
        (rustc100-stmt-kind-case (rustc100-stmt->kind (cadr stmts)) :empty))))

; A let statement with a type, an expression, and else.

(test-map-stmts "{ let x: u8 = 1 else { return; }; }"
                (list (r-stmt
                       (rustc100-stmt-kind-let
                        (make-rustc100-local
                         :pat (r-pat-ident "x" (rustc100-mutability-not))
                         :ty (rustc100-ty-option-some (r-path-ty '("u8")))
                         :kind (rustc100-local-kind-init-else
                                (r-lit-expr (rustc100-lit-kind-integer) "1" nil)
                                (r-block (list (r-stmt
                                                (rustc100-stmt-kind-semi
                                                 (r-expr (rustc100-expr-kind-ret
                                                          (rustc100-expr-option-none))))))))
                         :span (rustc100-span-none)
                         :colon-sp (rustc100-span-option-some (rustc100-span-none))
                         :attrs nil
                         :tokens (r-no-tokens))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items (note N6): the visibility is outside the kind,
; and the name, if the item has one, is in it;
; the inner attributes of the body of a function come after its outer ones.

(assert-event
 (b* ((items (mapped-items "#[a] pub(crate) fn f() { #![b] }")))
   (and (rustc100-item-listp items)
        (equal (len items) 1)
        (b* (((rustc100-item item) (car items)))
          (and (equal item.attrs
                      (list (r-attr '("a") (rustc100-attr-args-empty))
                            (r-inner-attr '("b"))))
               (rustc100-item-kind-case item.kind :fn)
               (equal (rustc100-fn->ident (rustc100-item-kind-fn->a0 item.kind))
                      (r-ident "f"))
               (equal (rustc100-visibility->kind item.vis)
                      (make-rustc100-visibility-kind-restricted
                       :path (r-path (r-segs '("crate")))
                       :shorthand t)))))))

; A type alias has the where clause before = in its generics,
; and the one after the type beside them (note N9).

(assert-event
 (b* ((kind (mapped-item-kind "type A where T: C = D where U: E, V: F;")))
   (and (rustc100-item-kindp kind)
        (rustc100-item-kind-case kind :ty-alias)
        (b* (((rustc100-ty-alias alias) (rustc100-item-kind-ty-alias->a0 kind)))
          (and (equal alias.ident (r-ident "A"))
               (equal (len (rustc100-where-clause->predicates
                            (rustc100-generics->where-clause alias.generics)))
                      1)
               (equal (len (rustc100-where-clause->predicates
                            alias.after-where-clause))
                      2))))))

; A struct with ; is a unit struct; one with braces has fields.

(test-map-item-kind "struct S;" (rustc100-item-kind-struct
                                 (r-ident "S")
                                 (make-rustc100-generics
                                  :params nil
                                  :where-clause (rustc100-where-clause-none)
                                  :span (rustc100-span-none))
                                 (rustc100-variant-data-unit)))

(test-map-item-kind "struct S {}" (rustc100-item-kind-struct
                                   (r-ident "S")
                                   (make-rustc100-generics
                                    :params nil
                                    :where-clause (rustc100-where-clause-none)
                                    :span (rustc100-span-none))
                                   (rustc100-variant-data-struct nil)))

; A trait has an impl restriction and a constness.

(test-map-item-kind "unsafe trait T {}"
                    (rustc100-item-kind-trait
                     (make-rustc100-trait
                      :impl-restriction (make-rustc100-impl-restriction
                                         :kind (rustc100-restriction-kind-unrestricted)
                                         :span (rustc100-span-none))
                      :constness (rustc100-const-no)
                      :safety (rustc100-safety-unsafe (rustc100-span-none))
                      :is-auto (rustc100-is-auto-no)
                      :ident (r-ident "T")
                      :generics (make-rustc100-generics
                                 :params nil
                                 :where-clause (rustc100-where-clause-none)
                                 :span (rustc100-span-none))
                      :bounds nil
                      :items nil)))

; The safety and the polarity of an implementation of a trait
; are in its header, which an inherent implementation does not have;
; rustc 1.100.0 does not allow unsafe or ! on an inherent implementation.

(test-map-item-kind "unsafe impl !Tr for S {}"
                    (rustc100-item-kind-impl
                     (make-rustc100-impl
                      :generics (make-rustc100-generics
                                 :params nil
                                 :where-clause (rustc100-where-clause-none)
                                 :span (rustc100-span-none))
                      :constness (rustc100-const-no)
                      :of-trait (rustc100-trait-impl-header-option-some
                                 (make-rustc100-trait-impl-header
                                  :defaultness (rustc100-defaultness-implicit)
                                  :safety (rustc100-safety-unsafe (rustc100-span-none))
                                  :polarity (rustc100-impl-polarity-negative
                                             (rustc100-span-none))
                                  :trait-ref (make-rustc100-trait-ref
                                              :path (r-path (r-segs '("Tr"))))))
                      :self-ty (r-path-ty '("S"))
                      :items nil)))

(test-map-item-kind "impl S {}"
                    (rustc100-item-kind-impl
                     (make-rustc100-impl
                      :generics (make-rustc100-generics
                                 :params nil
                                 :where-clause (rustc100-where-clause-none)
                                 :span (rustc100-span-none))
                      :constness (rustc100-const-no)
                      :of-trait (rustc100-trait-impl-header-option-none)
                      :self-ty (r-path-ty '("S"))
                      :items nil)))

(assert-event (equal (mapped-items "unsafe impl S {}")
                     '(:restricted :unsafe-inherent-impl)))

(assert-event (equal (mapped-items "impl !S {}")
                     '(:restricted :negative-inherent-impl)))

; rustc 1.100.0 has no equality of types in a where clause,
; and no typeof type.

(assert-event (equal (mapped-items "fn f() where T = U {}")
                     '(:restricted :type-equality-where-clause-item)))

(test-map "typeof(x)" '(:restricted :typeof-type))

; The type .. of an implementation of a trait is rustc's :dummy.

(assert-event
 (b* ((kind (mapped-item-kind "impl Tr for .. {}")))
   (and (rustc100-item-kindp kind)
        (rustc100-item-kind-case kind :impl)
        (rustc100-ty-kind-case
         (rustc100-ty->kind (rustc100-impl->self-ty (rustc100-item-kind-impl->a0 kind)))
         :dummy))))

; extern crate with a rename: the kind has the name of the crate
; and the new name.

(test-map-item-kind "extern crate a as b;"
                    (rustc100-item-kind-extern-crate
                     (rustc100-symbol-option-some (r-codes "a"))
                     (r-ident "b")))

; use trees (note N11): :: without a path is a prefix {{root}};
; a use tree has no span, but the * of a glob has one.

(test-map-item-kind "use ::{a, b::*};"
                    (rustc100-item-kind-use
                     (make-rustc100-use-tree
                      :prefix (r-path (r-segs '("{{root}}")))
                      :kind (make-rustc100-use-tree-kind-nested
                             :items (list (make-rustc100-use-tree-and-id
                                           :inner (make-rustc100-use-tree
                                                   :prefix (r-path (r-segs '("a")))
                                                   :kind (rustc100-use-tree-kind-simple
                                                          (rustc100-ident-option-none))))
                                          (make-rustc100-use-tree-and-id
                                           :inner (make-rustc100-use-tree
                                                   :prefix (r-path (r-segs '("b")))
                                                   :kind (rustc100-use-tree-kind-glob
                                                          (rustc100-span-none)))))
                             :span (rustc100-span-none)))))

; The ABI of an extern block, as written and without its escapes.

(assert-event
 (b* ((kind (mapped-item-kind "extern \"C\\x41\" {}")))
   (and (rustc100-item-kindp kind)
        (rustc100-item-kind-case kind :foreign-mod)
        (b* ((abi (rustc100-foreign-mod->abi (rustc100-item-kind-foreign-mod->a0 kind))))
          (and (rustc100-str-lit-option-case abi :some)
               (equal (rustc100-str-lit->symbol (rustc100-str-lit-option-some->value abi))
                      (r-codes "C\\x41"))
               (equal (rustc100-str-lit->symbol-unescaped
                       (rustc100-str-lit-option-some->value abi))
                      (r-codes "CA")))))))

; The escapes of a string literal, and \ before a line feed,
; which skips the whitespace after it.

(assert-event
 (equal (unescape-string-codes
         (list 97 92 110 92 10 32 32 99 92 117 123 52 49 125 92 120 52 50))
        (list 97 10 99 65 66)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Spans. The span of a node of ours leaves out its outer attributes
; (see node-info), and so does the span of rustc's node,
; but for the parameters of functions and of closures other than self,
; whose spans start at their first outer attribute
; (see param-span-to-rustc100).
; The spans below are those that rustc 1.100.0 gives.

(defun param-spans (params)
  (if (atom params)
      nil
    (cons (rustc100-param->span (car params)) (param-spans (cdr params)))))

(assert-event
 (b* ((crate (parse-crate (trees "fn f(#[a] &self, #[b] x: u8) {}")))
      ((mv erp crate) (crate-to-rustc100 crate))
      (kind (rustc100-item->kind (car (rustc100-crate->items crate)))))
   (and (not erp)
        (rustc100-item-kind-case kind :fn)
        (equal (param-spans (rustc100-fn-decl->inputs
                             (rustc100-fn-sig->decl
                              (rustc100-fn->sig (rustc100-item-kind-fn->a0 kind)))))
               (list (rustc100-span-offsets 10 15)
                     (rustc100-span-offsets 17 27))))))

(assert-event
 (b* (((mv ast & &) (parse-expression (trees "|#[a] x| x")))
      ((mv erp expr) (expression-to-rustc100 ast))
      (kind (rustc100-expr->kind expr)))
   (and (not erp)
        (rustc100-expr-kind-case kind :closure)
        (equal (param-spans (rustc100-fn-decl->inputs
                             (rustc100-closure->fn-decl
                              (rustc100-expr-kind-closure->a0 kind))))
               (list (rustc100-span-offsets 1 7))))))
