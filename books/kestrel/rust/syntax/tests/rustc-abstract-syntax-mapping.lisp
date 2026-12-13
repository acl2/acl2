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
; Each test parses a type and maps it;
; the result, modulo node information, is compared with a value
; built with the functions r-... below, which give every span :none.
; The shapes are those that rustc 1.87.0 makes of the same text.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The token trees of a string, or an error.

(define trees ((string stringp))
  (b* ((tokens (tokenize-rust-from-string string (rust::edition-2024)))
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

(defmacro test-map (string expected)
  `(assert-event (equal (mapped-type ,string) ,expected)))

(defmacro test-same (string1 string2)
  `(assert-event (b* ((ty1 (mapped-type ,string1)))
                   (and (rustc-typ ty1)
                        (equal ty1 (mapped-type ,string2))))))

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

; What is not mapped yet.

(test-map "[u8; {N}]" '(:not-yet :expression :block-expression))

(test-map "m!()" '(:not-yet :macro-invocation))

(test-map "fn(#[a] u8)" '(:not-yet :attribute))
