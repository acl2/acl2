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
(include-book "../rustc-abstract-syntax-mapping")

; Tests of the mapping of our abstract syntax trees to rustc's shape.
; Each test parses a type or a pattern and maps it;
; the result, modulo node information, is compared with a value
; built with the functions r-... below, which give every span :none
; and keep no tokens of the text of a node.
; The shapes are those that rustc 1.87.0 makes of the same text.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The token trees of a string, or an error.

(define trees ((string stringp))
  (b* ((tokens (tokenize-rust-from-string string
                                          (rust::edition-2024)
                                          (rust::version-1.87.0)))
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
       ((mv erp ty) (type-to-rustc ast))
       ((when erp) erp))
    (rustc-ty-erase-info ty)))

; The type of a string, mapped to rustc's shape, with its spans.

(defun mapped-type-with-spans (string)
  (b* ((trees (trees string))
       ((mv ast & &) (parse-type t trees))
       ((mv & ty) (type-to-rustc ast)))
    ty))

; The pattern of a string, mapped to rustc's shape, as for types.

(defun mapped-pattern (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-pattern trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp pat) (pattern-to-rustc ast))
       ((when erp) erp))
    (rustc-pat-erase-info pat)))

; The expression of a string, mapped to rustc's shape, as for types.

(defun mapped-expression (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-expression trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp expr) (expression-to-rustc ast))
       ((when erp) erp))
    (rustc-expr-erase-info expr)))

; The statements of rustc's block of a block in a string.

(defun mapped-statements (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast & rest) (parse-block-expression trees))
       ((when (or (reserrp ast) (consp rest))) :fail)
       ((mv erp block &)
        (block-expression-to-rustc ast (rustc-block-check-mode-default)))
       ((when erp) erp))
    (rustc-stmt-list-erase-info (rustc-block->stmts block))))

; The items of a crate in a string, mapped to rustc's shape.

(defun mapped-items (string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       (crate (parse-crate trees))
       ((when (reserrp crate)) :fail)
       ((mv erp crate) (crate-to-rustc crate))
       ((when erp) erp))
    (rustc-item-list-erase-info (rustc-crate->items crate))))

; The kind of the one item of a crate in a string, mapped to rustc's shape.

(defun mapped-item-kind (string)
  (b* ((items (mapped-items string)))
    (if (and (rustc-item-listp items) (consp items))
        (rustc-item->kind (car items))
      :fail)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Values of rustc's shape without spans, from names in ASCII.

(defun r-codes (name)
  (acl2::chars=>nats (acl2::explode name)))

(defun r-ident (name)
  (make-rustc-ident :name (r-codes name) :span (rustc-span-none)))

(defun r-no-tokens ()
  (rustc-lazy-attr-token-stream-option-none))

(defun r-ty (kind)
  (make-rustc-ty :kind kind :span (rustc-span-none) :tokens (r-no-tokens)))

(defun r-seg (name)
  (make-rustc-path-segment :ident (r-ident name)
                           :args (rustc-generic-args-option-none)))

(defun r-seg-with-args (name args)
  (make-rustc-path-segment
   :ident (r-ident name)
   :args (rustc-generic-args-option-some
          (rustc-generic-args-angle-bracketed
           (make-rustc-angle-bracketed-args :span (rustc-span-none)
                                            :args args)))))

(defun r-segs (names)
  (if (atom names)
      nil
    (cons (r-seg (car names)) (r-segs (cdr names)))))

(defun r-path (segments)
  (make-rustc-path :span (rustc-span-none) :segments segments
                   :tokens (r-no-tokens)))

(defun r-path-ty (names)
  (r-ty (rustc-ty-kind-path (rustc-q-self-option-none)
                            (r-path (r-segs names)))))

(defun r-lifetime (name)
  (make-rustc-lifetime :ident (r-ident name)))

(defun r-expr (kind)
  (make-rustc-expr :kind kind :span (rustc-span-none) :attrs nil
                   :tokens (r-no-tokens)))

(defun r-lit (kind text suffix)
  (make-rustc-lit :kind kind
                  :symbol (r-codes text)
                  :suffix (if suffix
                              (rustc-symbol-option-some (r-codes suffix))
                            (rustc-symbol-option-none))))

(defun r-lit-expr (kind text suffix)
  (r-expr (rustc-expr-kind-lit (r-lit kind text suffix))))

(defun r-const-arg (expr)
  (rustc-angle-bracketed-arg-arg
   (rustc-generic-arg-const (make-rustc-anon-const :value expr))))

(defun r-type-arg (ty)
  (rustc-angle-bracketed-arg-arg (rustc-generic-arg-type ty)))

(defun r-trait-bound (maybe names)
  (rustc-generic-bound-trait
   (make-rustc-poly-trait-ref
    :bound-generic-params nil
    :modifiers (make-rustc-trait-bound-modifiers
                :constness (rustc-bound-constness-never)
                :asyncness (rustc-bound-asyncness-normal)
                :polarity (if maybe
                              (rustc-bound-polarity-maybe (rustc-span-none))
                            (rustc-bound-polarity-positive)))
    :trait-ref (make-rustc-trait-ref :path (r-path (r-segs names)))
    :span (rustc-span-none))))

(defun r-pat-ident (name mutbl)
  (make-rustc-pat
   :kind (rustc-pat-kind-ident (make-rustc-binding-mode :a0 (rustc-by-ref-no)
                                                        :a1 mutbl)
                               (r-ident name)
                               (rustc-pat-option-none))
   :span (rustc-span-none)
   :tokens (r-no-tokens)))

(defun r-param (ty pat)
  (make-rustc-param :attrs nil :ty ty :pat pat :span (rustc-span-none)))

(defun r-bare-fn (safety ext params inputs output)
  (r-ty (rustc-ty-kind-bare-fn
         (make-rustc-bare-fn-ty :safety safety
                                :ext ext
                                :generic-params params
                                :decl (make-rustc-fn-decl :inputs inputs
                                                          :output output)
                                :decl-span (rustc-span-none)))))

(defun r-pat (kind)
  (make-rustc-pat :kind kind :span (rustc-span-none) :tokens (r-no-tokens)))

(defun r-path-pat (names)
  (r-pat (rustc-pat-kind-path (rustc-q-self-option-none)
                              (r-path (r-segs names)))))

(defun r-lit-pat (kind text)
  (r-pat (rustc-pat-kind-expr (r-lit-expr kind text nil))))

(defun r-range-pat (lower upper end)
  (r-pat (rustc-pat-kind-range
          lower
          upper
          (make-rustc-spanned-range-end :node end :span (rustc-span-none)))))

(defun r-int-expr (text)
  (rustc-expr-option-some (r-lit-expr (rustc-lit-kind-integer) text nil)))

(defun r-pat-field (name pat shorthand attrs)
  (make-rustc-pat-field :ident (r-ident name)
                        :pat pat
                        :is-shorthand shorthand
                        :attrs attrs
                        :span (rustc-span-none)))

(defun r-attr (names args)
  (make-rustc-attribute
   :kind (rustc-attr-kind-normal
          (make-rustc-normal-attr
           :item (make-rustc-attr-item :unsafety (rustc-safety-default)
                                       :path (r-path (r-segs names))
                                       :args args
                                       :tokens (r-no-tokens))
           :tokens (r-no-tokens)))
   :id 0
   :style (rustc-attr-style-outer)
   :span (rustc-span-none)))

(defun r-tok (kind spacing)
  (rustc-token-tree-token (make-rustc-token :kind kind :span (rustc-span-none))
                          spacing))

(defun r-ident-tok (name raw)
  (rustc-token-kind-ident (r-codes name)
                          (if raw (rustc-ident-is-raw-yes) (rustc-ident-is-raw-no))))

(defun r-delim-args (delim trees)
  (make-rustc-delim-args :dspan (make-rustc-delim-span :open (rustc-span-none)
                                                       :close (rustc-span-none))
                         :delim delim
                         :tokens (make-rustc-token-stream :a0 trees)))

(defun r-mac-call (names delim trees)
  (make-rustc-mac-call :path (r-path (r-segs names))
                       :args (r-delim-args delim trees)))

(defun r-mac-ty (names delim trees)
  (r-ty (rustc-ty-kind-mac-call (r-mac-call names delim trees))))

(defmacro test-map (string expected)
  `(assert-event (equal (mapped-type ,string) ,expected)))

(defmacro test-same (string1 string2)
  `(assert-event (b* ((ty1 (mapped-type ,string1)))
                   (and (rustc-typ ty1)
                        (equal ty1 (mapped-type ,string2))))))

(defun r-path-expr (names)
  (r-expr (rustc-expr-kind-path (rustc-q-self-option-none)
                                (r-path (r-segs names)))))

(defun r-bin-op (kind)
  (make-rustc-bin-op :node kind :span (rustc-span-none)))

(defun r-block (stmts)
  (make-rustc-block :stmts stmts
                    :rules (rustc-block-check-mode-default)
                    :span (rustc-span-none)
                    :tokens (r-no-tokens)))

(defun r-stmt (kind)
  (make-rustc-stmt :kind kind :span (rustc-span-none)))

(defun r-mac-stmt (names delim trees style)
  (r-stmt (rustc-stmt-kind-mac-call
           (make-rustc-mac-call-stmt :mac (r-mac-call names delim trees)
                                     :style style
                                     :attrs nil
                                     :tokens (r-no-tokens)))))

(defun r-inner-attr (names)
  (change-rustc-attribute (r-attr names (rustc-attr-args-empty))
                          :style (rustc-attr-style-inner)))

(defmacro test-map-pat (string expected)
  `(assert-event (equal (mapped-pattern ,string) ,expected)))

(defmacro test-map-expr (string expected)
  `(assert-event (equal (mapped-expression ,string) ,expected)))

(defmacro test-map-stmts (string expected)
  `(assert-event (equal (mapped-statements ,string) ,expected)))

(defmacro test-map-item-kind (string expected)
  `(assert-event (equal (mapped-item-kind ,string)
                        (rustc-item-kind-erase-info ,expected))))

(defmacro test-same-pat (string1 string2)
  `(assert-event (b* ((pat1 (mapped-pattern ,string1)))
                   (and (rustc-patp pat1)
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
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-some
                  (make-rustc-q-self :ty (r-path-ty '("T"))
                                     :path-span (rustc-span-none)
                                     :position 2))
                 (r-path (r-segs '("a" "Tr" "X"))))))

(test-map "<T as ::Tr>::X"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-some
                  (make-rustc-q-self :ty (r-path-ty '("T"))
                                     :path-span (rustc-span-none)
                                     :position 2))
                 (r-path (r-segs '("{{root}}" "Tr" "X"))))))

(test-map "<T>::X"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-some
                  (make-rustc-q-self :ty (r-path-ty '("T"))
                                     :path-span (rustc-span-none)
                                     :position 0))
                 (r-path (r-segs '("X"))))))

; Keywords as segments.

(test-map "crate::a" (r-path-ty '("crate" "a")))

(test-map "super::Self" (r-path-ty '("super" "Self")))

; Generic arguments, with :: before them or not, which rustc does not record.

(test-map "Vec<u8>"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-none)
                 (r-path (list (r-seg-with-args
                                "Vec"
                                (list (r-type-arg (r-path-ty '("u8"))))))))))

(test-same "Vec::<u8>" "Vec<u8>")

(test-same "Vec<u8,>" "Vec<u8>")

; A binding and a bound are constraints.

(test-map "I<Item = u8>"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-none)
                 (r-path
                  (list
                   (r-seg-with-args
                    "I"
                    (list (rustc-angle-bracketed-arg-constraint
                           (make-rustc-assoc-item-constraint
                            :ident (r-ident "Item")
                            :gen-args (rustc-generic-args-option-none)
                            :kind (make-rustc-assoc-item-constraint-kind-equality
                                   :term (rustc-term-ty (r-path-ty '("u8"))))
                            :span (rustc-span-none))))))))))

(test-map "I<Item: Send>"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-none)
                 (r-path
                  (list
                   (r-seg-with-args
                    "I"
                    (list (rustc-angle-bracketed-arg-constraint
                           (make-rustc-assoc-item-constraint
                            :ident (r-ident "Item")
                            :gen-args (rustc-generic-args-option-none)
                            :kind (make-rustc-assoc-item-constraint-kind-bound
                                   :bounds (list (r-trait-bound nil
                                                                '("Send"))))
                            :span (rustc-span-none))))))))))

; Const arguments: literals with the prefix of their radix and their suffix,
; a negated literal, a Boolean literal, string literals as written.

(test-map "A<0x1F_u8, -1, true, 'c', \"a\\n\", r#\"b\"#>"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-none)
                 (r-path
                  (list
                   (r-seg-with-args
                    "A"
                    (list
                     (r-const-arg
                      (r-lit-expr (rustc-lit-kind-integer) "0x1F_" "u8"))
                     (r-const-arg
                      (r-expr (rustc-expr-kind-unary
                               (rustc-un-op-neg)
                               (r-lit-expr (rustc-lit-kind-integer) "1" nil))))
                     (r-const-arg (r-lit-expr (rustc-lit-kind-bool) "true" nil))
                     (r-const-arg (r-lit-expr (rustc-lit-kind-char) "c" nil))
                     (r-const-arg (r-lit-expr (rustc-lit-kind-str) "a\\n" nil))
                     (r-const-arg
                      (r-lit-expr (rustc-lit-kind-str-raw 1) "b" nil)))))))))

; The arguments of a function trait.

(test-map "Fn(u8) -> u16"
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-none)
                 (r-path
                  (list
                   (make-rustc-path-segment
                    :ident (r-ident "Fn")
                    :args (rustc-generic-args-option-some
                           (rustc-generic-args-parenthesized
                            (make-rustc-parenthesized-args
                             :span (rustc-span-none)
                             :inputs (list (r-path-ty '("u8")))
                             :inputs-span (rustc-span-none)
                             :output (rustc-fn-ret-ty-ty
                                      (r-path-ty '("u16"))))))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

(test-map "!" (r-ty (rustc-ty-kind-never)))

(test-map "_" (r-ty (rustc-ty-kind-infer)))

(test-map "()" (r-ty (rustc-ty-kind-tup nil)))

(test-map "(u8,)" (r-ty (rustc-ty-kind-tup (list (r-path-ty '("u8"))))))

(test-same "(u8, u16,)" "(u8, u16)")

(test-map "(u8)" (r-ty (rustc-ty-kind-paren (r-path-ty '("u8")))))

(test-map "[u8]" (r-ty (rustc-ty-kind-slice (r-path-ty '("u8")))))

(test-map "[u8; N]"
          (r-ty (rustc-ty-kind-array
                 (r-path-ty '("u8"))
                 (make-rustc-anon-const
                  :value (r-expr (rustc-expr-kind-path
                                  (rustc-q-self-option-none)
                                  (r-path (r-segs '("N")))))))))

(test-map "*const u8"
          (r-ty (rustc-ty-kind-ptr
                 (make-rustc-mut-ty :ty (r-path-ty '("u8"))
                                    :mutbl (rustc-mutability-not)))))

; A lifetime's name has its quote.

(test-map "&'a mut u8"
          (r-ty (rustc-ty-kind-ref
                 (rustc-lifetime-option-some (r-lifetime "'a"))
                 (make-rustc-mut-ty :ty (r-path-ty '("u8"))
                                    :mutbl (rustc-mutability-mut)))))

; && is two references (note N2), the inner one with what follows it.

(test-map "&&'a mut u8"
          (r-ty (rustc-ty-kind-ref
                 (rustc-lifetime-option-none)
                 (make-rustc-mut-ty
                  :ty (r-ty (rustc-ty-kind-ref
                             (rustc-lifetime-option-some (r-lifetime "'a"))
                             (make-rustc-mut-ty :ty (r-path-ty '("u8"))
                                                :mutbl (rustc-mutability-mut))))
                  :mutbl (rustc-mutability-not)))))

(test-same "&&u8" "& &u8")

; Bounds; rustc does not record the parentheses of a bound (note N12).

(test-map "impl ?Sized + 'a"
          (r-ty (rustc-ty-kind-impl-trait
                 (list (r-trait-bound t '("Sized"))
                       (rustc-generic-bound-outlives (r-lifetime "'a"))))))

(test-same "impl (?Sized) + 'a" "impl ?Sized + 'a")

(test-map "dyn A"
          (r-ty (rustc-ty-kind-trait-object
                 (list (r-trait-bound nil '("A")))
                 (rustc-trait-object-syntax-dyn))))

(test-map "A + B"
          (r-ty (rustc-ty-kind-trait-object
                 (list (r-trait-bound nil '("A"))
                       (r-trait-bound nil '("B")))
                 (rustc-trait-object-syntax-none))))

(test-map "impl use<'a, T, Self> + Send"
          (r-ty (rustc-ty-kind-impl-trait
                 (list (rustc-generic-bound-use
                        (list (rustc-precise-capturing-arg-lifetime
                               (r-lifetime "'a"))
                              (rustc-precise-capturing-arg-arg
                               (r-path (r-segs '("T"))))
                              (rustc-precise-capturing-arg-arg
                               (r-path (r-segs '("Self")))))
                        (rustc-span-none))
                       (r-trait-bound nil '("Send"))))))

; Function pointer types: a parameter without a name has the empty identifier
; as its pattern; ... is the type c-var-args.

(test-map "fn(u8)"
          (r-bare-fn (rustc-safety-default)
                     (rustc-extern-none)
                     nil
                     (list (r-param (r-path-ty '("u8"))
                                    (r-pat-ident "" (rustc-mutability-not))))
                     (rustc-fn-ret-ty-default (rustc-span-none))))

(test-map "unsafe extern \"C\" fn(x: u8, ...) -> u8"
          (r-bare-fn (rustc-safety-unsafe (rustc-span-none))
                     (rustc-extern-explicit
                      (make-rustc-str-lit :symbol (r-codes "C")
                                          :suffix (rustc-symbol-option-none)
                                          :symbol-unescaped (r-codes "C")
                                          :style (rustc-str-style-cooked)
                                          :span (rustc-span-none))
                      (rustc-span-none))
                     nil
                     (list (r-param (r-path-ty '("u8"))
                                    (r-pat-ident "x" (rustc-mutability-not)))
                           (r-param (r-ty (rustc-ty-kind-c-var-args))
                                    (r-pat-ident "" (rustc-mutability-not))))
                     (rustc-fn-ret-ty-ty (r-path-ty '("u8")))))

(test-map "extern fn()"
          (r-bare-fn (rustc-safety-default)
                     (rustc-extern-implicit (rustc-span-none))
                     nil
                     nil
                     (rustc-fn-ret-ty-default (rustc-span-none))))

; A self parameter is an ordinary parameter (note N8),
; which rustc's parser accepts here and a later check rejects.

(test-map "fn(&'a mut self, mut x: u8)"
          (r-bare-fn (rustc-safety-default)
                     (rustc-extern-none)
                     nil
                     (list (r-param (r-ty (rustc-ty-kind-ref
                                           (rustc-lifetime-option-some
                                            (r-lifetime "'a"))
                                           (make-rustc-mut-ty
                                            :ty (r-ty
                                                 (rustc-ty-kind-implicit-self))
                                            :mutbl (rustc-mutability-mut))))
                                    (r-pat-ident "self"
                                                 (rustc-mutability-not)))
                           (r-param (r-path-ty '("u8"))
                                    (r-pat-ident "x" (rustc-mutability-mut))))
                     (rustc-fn-ret-ty-default (rustc-span-none))))

; A lifetime parameter after for.

(test-map "for<'a> fn(&'a u8)"
          (r-bare-fn (rustc-safety-default)
                     (rustc-extern-none)
                     (list (make-rustc-generic-param
                            :ident (r-ident "'a")
                            :attrs nil
                            :bounds nil
                            :kind (rustc-generic-param-kind-lifetime)
                            :colon-span (rustc-span-option-none)))
                     (list (r-param (r-ty (rustc-ty-kind-ref
                                           (rustc-lifetime-option-some
                                            (r-lifetime "'a"))
                                           (make-rustc-mut-ty
                                            :ty (r-path-ty '("u8"))
                                            :mutbl (rustc-mutability-not))))
                                    (r-pat-ident "" (rustc-mutability-not))))
                     (rustc-fn-ret-ty-default (rustc-span-none))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Identifiers: rustc's name is the code points of ours,
; which is in Normalization Form C; a raw identifier is not marked.
; The string given to the tokenizer has a character for each code point,
; here e with an acute accent, which the token holds in UTF-8.

(test-map (acl2::implode (list (code-char #xe9)))
          (r-ty (rustc-ty-kind-path
                 (rustc-q-self-option-none)
                 (r-path (list (make-rustc-path-segment
                                :ident (make-rustc-ident
                                        :name (list #xe9)
                                        :span (rustc-span-none))
                                :args (rustc-generic-args-option-none)))))))

(test-same "r#u8" "u8")

; The spans are ours: offsets that count code points.

(assert-event
 (b* ((ty (mapped-type-with-spans "  u8")))
   (equal (rustc-ty->span ty)
          (make-rustc-span-offsets :lo 2 :hi 4))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(test-map-pat "x" (r-pat-ident "x" (rustc-mutability-not)))

(test-map-pat "_" (r-pat (rustc-pat-kind-wild)))

; In the binding mode, with ref, mut is the mutability of the reference;
; without it, the mutability of the binding.

(test-map-pat "ref mut x @ _"
              (r-pat (rustc-pat-kind-ident
                      (make-rustc-binding-mode
                       :a0 (rustc-by-ref-yes (rustc-mutability-mut))
                       :a1 (rustc-mutability-not))
                      (r-ident "x")
                      (rustc-pat-option-some (r-pat (rustc-pat-kind-wild))))))

(test-map-pat "mut x" (r-pat-ident "x" (rustc-mutability-mut)))

; Alternatives (note N5): an or-pattern when there are two or more,
; and when there is one with | before it.

(test-map-pat "a | b::C"
              (r-pat (rustc-pat-kind-or
                      (list (r-pat-ident "a" (rustc-mutability-not))
                            (r-path-pat '("b" "C"))))))

(test-same-pat "| a | b::C" "a | b::C")

(test-map-pat "| a"
              (r-pat (rustc-pat-kind-or
                      (list (r-pat-ident "a" (rustc-mutability-not))))))

; Literals (note N3): an expression, the literal or its negation.

(test-map-pat "-1"
              (r-pat (rustc-pat-kind-expr
                      (r-expr (rustc-expr-kind-unary
                               (rustc-un-op-neg)
                               (r-lit-expr (rustc-lit-kind-integer) "1" nil))))))

(test-map-pat "true" (r-lit-pat (rustc-lit-kind-bool) "true"))

(test-map-pat "b'a'" (r-lit-pat (rustc-lit-kind-byte) "a"))

; Ranges: optional bounds, and the kind of the end.

(test-map-pat "1..=2"
              (r-range-pat (r-int-expr "1")
                           (r-int-expr "2")
                           (rustc-range-end-included
                            (rustc-range-syntax-dot-dot-eq))))

(test-map-pat "1...2"
              (r-range-pat (r-int-expr "1")
                           (r-int-expr "2")
                           (rustc-range-end-included
                            (rustc-range-syntax-dot-dot-dot))))

(test-map-pat "1..2"
              (r-range-pat (r-int-expr "1")
                           (r-int-expr "2")
                           (rustc-range-end-excluded)))

(test-map-pat "1.."
              (r-range-pat (r-int-expr "1")
                           (rustc-expr-option-none)
                           (rustc-range-end-excluded)))

(test-map-pat "..=2"
              (r-range-pat (rustc-expr-option-none)
                           (r-int-expr "2")
                           (rustc-range-end-included
                            (rustc-range-syntax-dot-dot-eq))))

(test-map-pat "a::B..=-1"
              (r-range-pat (rustc-expr-option-some
                            (r-expr (rustc-expr-kind-path
                                     (rustc-q-self-option-none)
                                     (r-path (r-segs '("a" "B"))))))
                           (rustc-expr-option-some
                            (r-expr (rustc-expr-kind-unary
                                     (rustc-un-op-neg)
                                     (r-lit-expr (rustc-lit-kind-integer)
                                                 "1"
                                                 nil))))
                           (rustc-range-end-included
                            (rustc-range-syntax-dot-dot-eq))))

; && is two references (note N2), the inner one with mut.

(test-map-pat "&&mut x"
              (r-pat (rustc-pat-kind-ref
                      (r-pat (rustc-pat-kind-ref
                              (r-pat-ident "x" (rustc-mutability-not))
                              (rustc-mutability-mut)))
                      (rustc-mutability-not))))

(test-same-pat "&&x" "& &x")

; Struct patterns: a tuple index is named by its literal,
; and the shorthand has an identifier pattern.

(test-map-pat "S { 0: a, ref mut b, .. }"
              (r-pat (rustc-pat-kind-struct
                      (rustc-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field "0"
                                         (r-pat-ident "a" (rustc-mutability-not))
                                         nil
                                         nil)
                            (r-pat-field
                             "b"
                             (r-pat (rustc-pat-kind-ident
                                     (make-rustc-binding-mode
                                      :a0 (rustc-by-ref-yes (rustc-mutability-mut))
                                      :a1 (rustc-mutability-not))
                                     (r-ident "b")
                                     (rustc-pat-option-none)))
                             t
                             nil))
                      (rustc-pat-fields-rest-rest))))

(test-same-pat "S { a: b, }" "S { a: b }")

; Tuple struct patterns, tuples, parentheses, slices.

(test-map-pat "S(a, ..)"
              (r-pat (rustc-pat-kind-tuple-struct
                      (rustc-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-ident "a" (rustc-mutability-not))
                            (r-pat (rustc-pat-kind-rest))))))

(test-map-pat "(a,)"
              (r-pat (rustc-pat-kind-tuple
                      (list (r-pat-ident "a" (rustc-mutability-not))))))

(test-map-pat "(a)"
              (r-pat (rustc-pat-kind-paren
                      (r-pat-ident "a" (rustc-mutability-not)))))

(test-map-pat "(..)"
              (r-pat (rustc-pat-kind-tuple
                      (list (r-pat (rustc-pat-kind-rest))))))

(test-map-pat "[a, b @ ..]"
              (r-pat (rustc-pat-kind-slice
                      (list (r-pat-ident "a" (rustc-mutability-not))
                            (r-pat (rustc-pat-kind-ident
                                    (make-rustc-binding-mode
                                     :a0 (rustc-by-ref-no)
                                     :a1 (rustc-mutability-not))
                                    (r-ident "b")
                                    (rustc-pat-option-some
                                     (r-pat (rustc-pat-kind-rest)))))))))

; A qualified path.

(test-map-pat "<T as Tr>::C"
              (r-pat (rustc-pat-kind-path
                      (rustc-q-self-option-some
                       (make-rustc-q-self :ty (r-path-ty '("T"))
                                          :path-span (rustc-span-none)
                                          :position 1))
                      (r-path (r-segs '("Tr" "C"))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Macro invocations, whose argument is rustc's token stream:
; each token has its spacing, which says whether the next token
; follows at once (:joint if it is punctuation, :joint-hidden if not)
; or after whitespace (:alone); after the last token comes the delimiter.

(test-map "m!(a>>b c)"
          (r-mac-ty '("m")
                    (rustc-delimiter-parenthesis)
                    (list (r-tok (r-ident-tok "a" nil) (rustc-spacing-joint))
                          (r-tok (rustc-token-kind-shr)
                                 (rustc-spacing-joint-hidden))
                          (r-tok (r-ident-tok "b" nil) (rustc-spacing-alone))
                          (r-tok (r-ident-tok "c" nil)
                                 (rustc-spacing-joint-hidden)))))

; _ and keywords are identifiers; a raw lifetime has its quote;
; a doc comment is a token, without its marker.

(test-map "m![_ 'r#a 1u8 r#fn true //! d
]"
          (r-mac-ty '("m")
                    (rustc-delimiter-bracket)
                    (list (r-tok (r-ident-tok "_" nil) (rustc-spacing-alone))
                          (r-tok (rustc-token-kind-lifetime
                                  (r-codes "'a")
                                  (rustc-ident-is-raw-yes))
                                 (rustc-spacing-alone))
                          (r-tok (rustc-token-kind-literal
                                  (r-lit (rustc-lit-kind-integer) "1" "u8"))
                                 (rustc-spacing-alone))
                          (r-tok (r-ident-tok "fn" t) (rustc-spacing-alone))
                          (r-tok (r-ident-tok "true" nil) (rustc-spacing-alone))
                          (r-tok (rustc-token-kind-doc-comment
                                  (rustc-comment-kind-line)
                                  (rustc-attr-style-inner)
                                  (r-codes " d"))
                                 (rustc-spacing-alone)))))

; A group has the spacing of its delimiters.

(test-map "m!{(x)+}"
          (r-mac-ty '("m")
                    (rustc-delimiter-brace)
                    (list (rustc-token-tree-delimited
                           (make-rustc-delim-span :open (rustc-span-none)
                                                  :close (rustc-span-none))
                           (make-rustc-delim-spacing
                            :open (rustc-spacing-joint-hidden)
                            :close (rustc-spacing-joint))
                           (rustc-delimiter-parenthesis)
                           (make-rustc-token-stream
                            :a0 (list (r-tok (r-ident-tok "x" nil)
                                             (rustc-spacing-joint-hidden)))))
                          (r-tok (rustc-token-kind-plus)
                                 (rustc-spacing-joint-hidden)))))

(test-map "m!()" (r-mac-ty '("m") (rustc-delimiter-parenthesis) nil))

(test-map-pat "m!(a)"
              (r-pat (rustc-pat-kind-mac-call
                      (r-mac-call '("m")
                                  (rustc-delimiter-parenthesis)
                                  (list (r-tok (r-ident-tok "a" nil)
                                               (rustc-spacing-joint-hidden)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Attributes: a path and arguments, with the id 0 and no tokens of the text;
; a doc comment is an attribute of its own kind.

(test-map-pat "S { #[a] x }"
              (r-pat (rustc-pat-kind-struct
                      (rustc-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field "x"
                                         (r-pat-ident "x" (rustc-mutability-not))
                                         t
                                         (list (r-attr '("a")
                                                       (rustc-attr-args-empty)))))
                      (rustc-pat-fields-rest-none))))

(test-map-pat "S { #[a::b(c)] #[d = 1] x }"
              (r-pat (rustc-pat-kind-struct
                      (rustc-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field
                             "x"
                             (r-pat-ident "x" (rustc-mutability-not))
                             t
                             (list (r-attr '("a" "b")
                                           (rustc-attr-args-delimited
                                            (r-delim-args
                                             (rustc-delimiter-parenthesis)
                                             (list (r-tok
                                                    (r-ident-tok "c" nil)
                                                    (rustc-spacing-joint-hidden))))))
                                   (r-attr '("d")
                                           (make-rustc-attr-args-eq
                                            :eq-span (rustc-span-none)
                                            :expr (r-lit-expr
                                                   (rustc-lit-kind-integer)
                                                   "1"
                                                   nil))))))
                      (rustc-pat-fields-rest-none))))

(test-map-pat "S { /** d */ x }"
              (r-pat (rustc-pat-kind-struct
                      (rustc-q-self-option-none)
                      (r-path (r-segs '("S")))
                      (list (r-pat-field
                             "x"
                             (r-pat-ident "x" (rustc-mutability-not))
                             t
                             (list (make-rustc-attribute
                                    :kind (rustc-attr-kind-doc-comment
                                           (rustc-comment-kind-block)
                                           (r-codes " d "))
                                    :id 0
                                    :style (rustc-attr-style-outer)
                                    :span (rustc-span-none)))))
                      (rustc-pat-fields-rest-none))))

(test-map "fn(#[a] u8)"
          (r-bare-fn (rustc-safety-default)
                     (rustc-extern-none)
                     nil
                     (list (make-rustc-param
                            :attrs (list (r-attr '("a") (rustc-attr-args-empty)))
                            :ty (r-path-ty '("u8"))
                            :pat (r-pat-ident "" (rustc-mutability-not))
                            :span (rustc-span-none)))
                     (rustc-fn-ret-ty-default (rustc-span-none))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions.

; && is two borrows (note N2), the inner one with mut.

(test-map-expr "&&mut x"
               (r-expr (rustc-expr-kind-addr-of
                        (rustc-borrow-kind-ref)
                        (rustc-mutability-not)
                        (r-expr (rustc-expr-kind-addr-of
                                 (rustc-borrow-kind-ref)
                                 (rustc-mutability-mut)
                                 (r-path-expr '("x")))))))

(test-map-expr "&raw const x"
               (r-expr (rustc-expr-kind-addr-of (rustc-borrow-kind-raw)
                                                (rustc-mutability-not)
                                                (r-path-expr '("x")))))

; Binary operators are rustc's, as is the grouping of the operands.

(test-map-expr "a + b * c"
               (r-expr (rustc-expr-kind-binary
                        (r-bin-op (rustc-bin-op-kind-add))
                        (r-path-expr '("a"))
                        (r-expr (rustc-expr-kind-binary
                                 (r-bin-op (rustc-bin-op-kind-mul))
                                 (r-path-expr '("b"))
                                 (r-path-expr '("c")))))))

(test-map-expr "a <<= b"
               (r-expr (rustc-expr-kind-assign-op
                        (r-bin-op (rustc-bin-op-kind-shl))
                        (r-path-expr '("a"))
                        (r-path-expr '("b")))))

; A tuple index after . is a field named by the text of its literal,
; also when a float literal holds two of them.

(test-map-expr "x.0.1"
               (r-expr (rustc-expr-kind-field
                        (r-expr (rustc-expr-kind-field (r-path-expr '("x"))
                                                       (r-ident "0")))
                        (r-ident "1"))))

; A struct expression: the shorthand is a path, and .. without an expression
; is rustc's rest.

(test-map-expr "S { a, ..s }"
               (r-expr (rustc-expr-kind-struct
                        (make-rustc-struct-expr
                         :qself (rustc-q-self-option-none)
                         :path (r-path (r-segs '("S")))
                         :fields (list (make-rustc-expr-field
                                        :attrs nil
                                        :span (rustc-span-none)
                                        :ident (r-ident "a")
                                        :expr (r-path-expr '("a"))
                                        :is-shorthand t))
                         :rest (rustc-struct-rest-base (r-path-expr '("s")))))))

(assert-event
 (b* ((expr (mapped-expression "S { .. }")))
   (and (rustc-exprp expr)
        (rustc-expr-kind-case (rustc-expr->kind expr) :struct)
        (rustc-struct-rest-case
         (rustc-struct-expr->rest
          (rustc-expr-kind-struct->a0 (rustc-expr->kind expr)))
         :rest))))

; A closure parameter without a type has the inferred type.

(test-map-expr "move |x| x"
               (r-expr (rustc-expr-kind-closure
                        (make-rustc-closure
                         :binder (rustc-closure-binder-not-present)
                         :capture-clause (rustc-capture-by-value
                                          (rustc-span-none))
                         :constness (rustc-const-no)
                         :coroutine-kind (rustc-coroutine-kind-option-none)
                         :movability (rustc-movability-movable)
                         :fn-decl (make-rustc-fn-decl
                                   :inputs (list (r-param
                                                  (r-ty (rustc-ty-kind-infer))
                                                  (r-pat-ident
                                                   "x"
                                                   (rustc-mutability-not))))
                                   :output (rustc-fn-ret-ty-default
                                            (rustc-span-none)))
                         :body (r-path-expr '("x"))
                         :fn-decl-span (rustc-span-none)
                         :fn-arg-span (rustc-span-none)))))

; if let has the condition :let (note N7);
; the block after else is an expression.

(test-map-expr "if let a = b {} else {}"
               (r-expr (rustc-expr-kind-if
                        (r-expr (rustc-expr-kind-let
                                 (r-pat-ident "a" (rustc-mutability-not))
                                 (r-path-expr '("b"))
                                 (rustc-span-none)))
                        (r-block nil)
                        (rustc-expr-option-some
                         (r-expr (rustc-expr-kind-block
                                  (r-block nil)
                                  (rustc-label-option-none)))))))

; Kinds of blocks (note N10): a label, the rules of unsafe,
; a constant around a block; the final operand is the last statement
; (note N1); the inner attributes of a block or a match
; are on the expression.

(test-map-expr "'a: loop { break 'a; }"
               (r-expr (rustc-expr-kind-loop
                        (r-block (list (r-stmt
                                        (rustc-stmt-kind-semi
                                         (r-expr (rustc-expr-kind-break
                                                  (rustc-label-option-some
                                                   (make-rustc-label
                                                    :ident (r-ident "'a")))
                                                  (rustc-expr-option-none)))))))
                        (rustc-label-option-some
                         (make-rustc-label :ident (r-ident "'a")))
                        (rustc-span-none))))

(test-map-expr "unsafe { 1 }"
               (r-expr (rustc-expr-kind-block
                        (change-rustc-block
                         (r-block (list (r-stmt (rustc-stmt-kind-expr
                                                 (r-lit-expr
                                                  (rustc-lit-kind-integer)
                                                  "1"
                                                  nil)))))
                         :rules (rustc-block-check-mode-unsafe
                                 (rustc-unsafe-source-user-provided)))
                        (rustc-label-option-none))))

(test-map-expr "const {}"
               (r-expr (rustc-expr-kind-const-block
                        (make-rustc-anon-const
                         :value (r-expr (rustc-expr-kind-block
                                         (r-block nil)
                                         (rustc-label-option-none)))))))

(test-map-expr "{ #![a] }"
               (change-rustc-expr
                (r-expr (rustc-expr-kind-block (r-block nil)
                                               (rustc-label-option-none)))
                :attrs (list (r-inner-attr '("a")))))

(test-map-expr "match x { #![a] }"
               (change-rustc-expr
                (r-expr (rustc-expr-kind-match (r-path-expr '("x"))
                                               nil
                                               (rustc-match-kind-prefix)))
                :attrs (list (r-inner-attr '("a")))))

; Arrays, ranges, await.

(test-map-expr "[0; 3]"
               (r-expr (rustc-expr-kind-repeat
                        (r-lit-expr (rustc-lit-kind-integer) "0" nil)
                        (make-rustc-anon-const
                         :value (r-lit-expr (rustc-lit-kind-integer) "3" nil)))))

(test-map-expr "..=b"
               (r-expr (rustc-expr-kind-range (rustc-expr-option-none)
                                              (rustc-expr-option-some
                                               (r-path-expr '("b")))
                                              (rustc-range-limits-closed))))

(test-map-expr "x?.await"
               (r-expr (rustc-expr-kind-await
                        (r-expr (rustc-expr-kind-try (r-path-expr '("x"))))
                        (rustc-span-none))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Statements.

; A macro invocation in braces followed by ; is one statement of rustc,
; whose style says that a semicolon follows it (point S15).

(test-map-stmts "{ m! {x}; }"
                (list (r-mac-stmt '("m")
                                  (rustc-delimiter-brace)
                                  (list (r-tok (r-ident-tok "x" nil)
                                               (rustc-spacing-joint-hidden)))
                                  (rustc-mac-stmt-style-semicolon))))

(test-map-stmts "{ m! {x} }"
                (list (r-mac-stmt '("m")
                                  (rustc-delimiter-brace)
                                  (list (r-tok (r-ident-tok "x" nil)
                                               (rustc-spacing-joint-hidden)))
                                  (rustc-mac-stmt-style-braces))))

(test-map-stmts "{ m!(x); 1 }"
                (list (r-mac-stmt '("m")
                                  (rustc-delimiter-parenthesis)
                                  (list (r-tok (r-ident-tok "x" nil)
                                               (rustc-spacing-joint-hidden)))
                                  (rustc-mac-stmt-style-semicolon))
                      (r-stmt (rustc-stmt-kind-expr
                               (r-lit-expr (rustc-lit-kind-integer) "1" nil)))))

; An empty statement after an item stays.

(assert-event
 (b* ((stmts (mapped-statements "{ fn f() {}; }")))
   (and (rustc-stmt-listp stmts)
        (equal (len stmts) 2)
        (rustc-stmt-kind-case (rustc-stmt->kind (car stmts)) :item)
        (rustc-stmt-kind-case (rustc-stmt->kind (cadr stmts)) :empty))))

; A let statement with a type, an expression, and else.

(test-map-stmts "{ let x: u8 = 1 else { return; }; }"
                (list (r-stmt
                       (rustc-stmt-kind-let
                        (make-rustc-local
                         :pat (r-pat-ident "x" (rustc-mutability-not))
                         :ty (rustc-ty-option-some (r-path-ty '("u8")))
                         :kind (rustc-local-kind-init-else
                                (r-lit-expr (rustc-lit-kind-integer) "1" nil)
                                (r-block (list (r-stmt
                                                (rustc-stmt-kind-semi
                                                 (r-expr (rustc-expr-kind-ret
                                                          (rustc-expr-option-none))))))))
                         :span (rustc-span-none)
                         :colon-sp (rustc-span-option-some (rustc-span-none))
                         :attrs nil
                         :tokens (r-no-tokens))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items (note N6): the name and the visibility are outside the kind;
; an item without a name has the empty identifier;
; the inner attributes of the body of a function come after its outer ones.

(assert-event
 (b* ((items (mapped-items "#[a] pub(crate) fn f() { #![b] }")))
   (and (rustc-item-listp items)
        (equal (len items) 1)
        (b* (((rustc-item item) (car items)))
          (and (equal item.attrs
                      (list (r-attr '("a") (rustc-attr-args-empty))
                            (r-inner-attr '("b"))))
               (equal item.ident (r-ident "f"))
               (equal (rustc-visibility->kind item.vis)
                      (make-rustc-visibility-kind-restricted
                       :path (r-path (r-segs '("crate")))
                       :shorthand t)))))))

(assert-event
 (b* ((items (mapped-items "impl S {}")))
   (and (rustc-item-listp items)
        (equal (rustc-item->ident (car items)) (r-ident "")))))

; A type alias has the predicates of its two where clauses in its generics,
; and the number of the first ones (note N9).

(assert-event
 (b* ((kind (mapped-item-kind "type A where T: C = D where U: E, V: F;")))
   (and (rustc-item-kindp kind)
        (rustc-item-kind-case kind :ty-alias)
        (b* (((rustc-ty-alias alias) (rustc-item-kind-ty-alias->a0 kind)))
          (and (equal (rustc-ty-alias-where-clauses->split alias.where-clauses)
                      1)
               (equal (len (rustc-where-clause->predicates
                            (rustc-generics->where-clause alias.generics)))
                      3))))))

; A struct with ; is a unit struct; one with braces has fields.

(test-map-item-kind "struct S;" (rustc-item-kind-struct
                                    (rustc-variant-data-unit)
                                    (make-rustc-generics
                                     :params nil
                                     :where-clause (rustc-where-clause-none)
                                     :span (rustc-span-none))))

(test-map-item-kind "struct S {}" (rustc-item-kind-struct
                                      (rustc-variant-data-struct nil)
                                      (make-rustc-generics
                                       :params nil
                                       :where-clause (rustc-where-clause-none)
                                       :span (rustc-span-none))))

; The type .. of an implementation of a trait is rustc's :dummy.

(assert-event
 (b* ((kind (mapped-item-kind "impl Tr for .. {}")))
   (and (rustc-item-kindp kind)
        (rustc-item-kind-case kind :impl)
        (rustc-ty-kind-case
         (rustc-ty->kind (rustc-impl->self-ty (rustc-item-kind-impl->a0 kind)))
         :dummy))))

; extern crate with a rename: the item has the new name,
; and its kind the name of the crate.

(assert-event
 (b* ((items (mapped-items "extern crate a as b;")))
   (and (rustc-item-listp items)
        (equal (rustc-item->ident (car items)) (r-ident "b"))
        (equal (rustc-item->kind (car items))
               (rustc-item-kind-extern-crate
                (rustc-symbol-option-some (r-codes "a")))))))

; use trees (note N11): :: without a path is a prefix {{root}}.

(test-map-item-kind "use ::{a, b::*};"
                       (rustc-item-kind-use
                        (make-rustc-use-tree
                         :prefix (r-path (r-segs '("{{root}}")))
                         :kind (make-rustc-use-tree-kind-nested
                                :items (list (make-rustc-use-tree
                                              :prefix (r-path (r-segs '("a")))
                                              :kind (rustc-use-tree-kind-simple
                                                     (rustc-ident-option-none))
                                              :span (rustc-span-none))
                                             (make-rustc-use-tree
                                              :prefix (r-path (r-segs '("b")))
                                              :kind (rustc-use-tree-kind-glob)
                                              :span (rustc-span-none)))
                                :span (rustc-span-none))
                         :span (rustc-span-none))))

; The ABI of an extern block, as written and without its escapes.

(assert-event
 (b* ((kind (mapped-item-kind "extern \"C\\x41\" {}")))
   (and (rustc-item-kindp kind)
        (rustc-item-kind-case kind :foreign-mod)
        (b* ((abi (rustc-foreign-mod->abi (rustc-item-kind-foreign-mod->a0 kind))))
          (and (rustc-str-lit-option-case abi :some)
               (equal (rustc-str-lit->symbol (rustc-str-lit-option-some->value abi))
                      (r-codes "C\\x41"))
               (equal (rustc-str-lit->symbol-unescaped
                       (rustc-str-lit-option-some->value abi))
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
; (see param-span-to-rustc).
; The spans below are those that rustc 1.87.0 gives.

(defun param-spans (params)
  (if (atom params)
      nil
    (cons (rustc-param->span (car params)) (param-spans (cdr params)))))

(assert-event
 (b* ((crate (parse-crate (trees "fn f(#[a] &self, #[b] x: u8) {}")))
      ((mv erp crate) (crate-to-rustc crate))
      (kind (rustc-item->kind (car (rustc-crate->items crate)))))
   (and (not erp)
        (rustc-item-kind-case kind :fn)
        (equal (param-spans (rustc-fn-decl->inputs
                             (rustc-fn-sig->decl
                              (rustc-fn->sig (rustc-item-kind-fn->a0 kind)))))
               (list (rustc-span-offsets 10 15)
                     (rustc-span-offsets 17 27))))))

(assert-event
 (b* (((mv ast & &) (parse-expression (trees "|#[a] x| x")))
      ((mv erp expr) (expression-to-rustc ast))
      (kind (rustc-expr->kind expr)))
   (and (not erp)
        (rustc-expr-kind-case kind :closure)
        (equal (param-spans (rustc-fn-decl->inputs
                             (rustc-closure->fn-decl
                              (rustc-expr-kind-closure->a0 kind))))
               (list (rustc-span-offsets 1 7))))))
