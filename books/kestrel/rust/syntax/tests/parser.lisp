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
(include-book "../abstract-syntax-tokens")
(include-book "../abstract-syntax-derivations")
(include-book "../parser")

; Tests of the parser and of the specification of parsing,
; on the token trees of source text.
; A test that a construct parses checks that the parser uses all the trees,
; that the tokens of the abstract syntax tree glue to the trees
; (see marked-token-tree-list-glues-p in abstract-syntax-tokens.lisp),
; and that the tree is grammatical (see grammaticality.lisp),
; which is the soundness that the parser is to be proved to have;
; and that the parser returns the same tree, modulo node information,
; from the tree's own token trees,
; which is the completeness that the parser is to be proved to have,
; on that tree;
; and that the derivation of the tree matches the grammar,
; with the tokens of the tree as its leaves
; (see abstract-syntax-derivations.lisp).
; A test that a construct does not parse checks that
; the parser returns an error or leaves some trees.
; Some tests also check the shape of the tree.
; At the end, tests of trees that are not grammatical check that
; the predicates of grammaticality reject them,
; and that the parser does not return them from their token trees.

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

; For each kind of construct that the tests parse:
; the result of its parsing function on token trees,
; with the token trees that remain, or :fail for an unknown kind;
; the token trees of a tree of that kind;
; whether a tree of that kind, alone in its input, is grammatical;
; and a tree of that kind without node information.

(defun parse-kind (kind trees)
  (case kind
    (:type
     (b* (((mv ast & rest) (parse-type t trees))) (mv ast rest)))
    (:type-no-bounds
     (b* (((mv ast & rest) (parse-type nil trees))) (mv ast rest)))
    (:generic-params
     (b* (((mv ast & rest) (parse-generic-params trees))) (mv ast rest)))
    (:where-clause
     (b* (((mv ast & rest) (parse-where-clause trees))) (mv ast rest)))
    (:outer-attribute
     (b* (((mv ast & rest) (parse-outer-attribute trees))) (mv ast rest)))
    (:inner-attribute
     (b* (((mv ast & rest) (parse-inner-attribute trees))) (mv ast rest)))
    (:expression
     (b* (((mv ast & rest) (parse-expression trees))) (mv ast rest)))
    (:pattern
     (b* (((mv ast & rest) (parse-pattern trees))) (mv ast rest)))
    (:pattern-no-top-alt
     (b* (((mv ast & rest) (parse-pattern-no-top-alt trees))) (mv ast rest)))
    (:block
     (b* (((mv ast & rest) (parse-block-expression trees))) (mv ast rest)))
    (:crate (mv (parse-crate trees) nil))
    (otherwise (mv :fail nil))))

(defun kind-token-trees (kind ast)
  (case kind
    ((:type :type-no-bounds) (type-token-trees ast))
    (:generic-params (generic-params-token-trees ast))
    (:where-clause (where-clause-token-trees ast))
    ((:outer-attribute :inner-attribute) (attribute-token-trees ast))
    (:expression (expression-token-trees ast))
    (:pattern (pattern-token-trees ast))
    (:pattern-no-top-alt (pattern-no-top-alt-token-trees ast))
    (:block (block-expression-token-trees ast))
    (:crate (crate-token-trees ast))
    (otherwise nil)))

; The plain token trees of an abstract syntax tree:
; what the parser is given to parse the tokens of the tree again.

(defun kind-plain-token-trees (kind ast)
  (plain-token-trees (kind-token-trees kind ast)))

(defun kind-grammaticalp (kind ast)
  (case kind
    (:type (type-grammaticalp ast t nil))
    (:type-no-bounds (type-grammaticalp ast nil nil))
    (:generic-params (generic-params-grammaticalp ast))
    (:where-clause (where-clause-grammaticalp ast nil))
    (:outer-attribute (attribute-grammaticalp ast (doc-style-outer)))
    (:inner-attribute (attribute-grammaticalp ast (doc-style-inner)))
    (:expression
     (expression-grammaticalp ast (top-position) (no-restrictions) nil))
    (:pattern (pattern-grammaticalp ast nil))
    (:pattern-no-top-alt (pattern-no-top-alt-grammaticalp ast nil))
    (:block (block-expression-grammaticalp ast))
    (:crate (crate-grammaticalp ast))
    (otherwise nil)))

(defun kind-erase-info (kind ast)
  (case kind
    ((:type :type-no-bounds) (type-erase-info ast))
    (:generic-params (generic-params-erase-info ast))
    (:where-clause (where-clause-erase-info ast))
    ((:outer-attribute :inner-attribute) (attribute-erase-info ast))
    (:expression (expression-erase-info ast))
    (:pattern (pattern-erase-info ast))
    (:pattern-no-top-alt (pattern-no-top-alt-erase-info ast))
    (:block (block-expression-erase-info ast))
    (:crate (crate-erase-info ast))
    (otherwise nil)))

(defun kind-derivation (kind ast)
  (case kind
    (:type (type-derivation ast t))
    (:type-no-bounds (type-derivation ast nil))
    (:generic-params (generic-params-derivation ast))
    (:where-clause (where-clause-derivation ast))
    ((:outer-attribute :inner-attribute) (attribute-derivation ast))
    (:expression (expression-derivation ast))
    (:pattern (pattern-derivation ast))
    (:pattern-no-top-alt (pattern-no-top-alt-derivation ast))
    (:block (block-expression-derivation ast))
    (:crate (crate-derivation ast))
    (otherwise (no-tree))))

(defun kind-rule (kind)
  (case kind
    (:type "type")
    (:type-no-bounds "type-no-bounds")
    (:generic-params "generic-params")
    (:where-clause "where-clause")
    (:outer-attribute "outer-attribute")
    (:inner-attribute "inner-attribute")
    (:expression "expression")
    (:pattern "pattern")
    (:pattern-no-top-alt "pattern-no-top-alt")
    (:block "block-expression")
    (:crate "crate")
    (otherwise "")))

; The code points of the texts of tokens with spans, put together.

(defun codes-of-tokens (tokens)
  (if (atom tokens)
      nil
    (append (utf-8-string-to-code-points
             (token-text (token+span->token (car tokens))))
            (codes-of-tokens (cdr tokens)))))

; Whether the derivation of a tree matches the grammar,
; and its string is the text of the tokens of the tree.

(defun derivation-ok-p (kind ast)
  (b* ((tree (kind-derivation kind ast)))
    (and (derivation-matches-p tree (kind-rule kind))
         (equal (abnf::tree->string tree)
                (codes-of-tokens (token-tree-list->tokens
                                  (kind-plain-token-trees kind ast)))))))

; Whether the parser returns a tree, modulo node information,
; from the tree's own token trees, using all of them.

(defun reparses-p (kind ast)
  (b* (((mv ast2 rest2) (parse-kind kind (kind-plain-token-trees kind ast))))
    (and (not (eq ast2 :fail))
         (not (reserrp ast2))
         (atom rest2)
         (equal (kind-erase-info kind ast2)
                (kind-erase-info kind ast)))))

; The result of a parsing function on the token trees of a string,
; with the token trees of the result and the token trees of the string,
; or :fail if the string is not token trees,
; the parser returns an error, or it leaves some trees.

(defun parse-string (kind string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) (mv :fail nil nil))
       ((mv ast rest) (parse-kind kind trees))
       ((when (or (eq ast :fail) (reserrp ast) (consp rest)))
        (mv :fail nil nil)))
    (mv ast (kind-token-trees kind ast) trees)))

; The checks of a test that a string parses:
; :ok and the abstract syntax tree,
; or the name of the check that fails and nil.

(defun parse-check (kind string)
  (b* (((mv ast ast-trees trees) (parse-string kind string))
       ((when (eq ast :fail)) (mv :parse nil))
       ((unless (and (marked-token-tree-list-glues-p ast-trees trees)
                     (token-tree-list-glues-p (plain-token-trees ast-trees)
                                              trees)))
        (mv :glue nil))
       ((unless (kind-grammaticalp kind ast)) (mv :grammatical nil))
       ((unless (reparses-p kind ast)) (mv :reparse nil))
       ((unless (derivation-ok-p kind ast)) (mv :derivation nil)))
    (mv :ok ast)))

; The abstract syntax tree of a string, if all the checks hold;
; :fail otherwise.

(defun parse-ok (kind string)
  (b* (((mv status ast) (parse-check kind string)))
    (if (eq status :ok) ast :fail)))

(defmacro test-parse (kind string)
  `(assert-event (not (eq (parse-ok ,kind ,string) :fail))))

(defmacro test-parse-fail (kind string)
  `(assert-event (b* (((mv ast & &) (parse-string ,kind ,string)))
                   (eq ast :fail))))

; A tree that is not grammatical, alone in its input,
; and that the parser does not return from its token trees.

(defun ungrammatical-p (kind ast)
  (and (not (kind-grammaticalp kind ast))
       (not (reparses-p kind ast))))

(defmacro test-ungrammatical (kind ast)
  `(assert-event (ungrammatical-p ,kind ,ast)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

; Paths.

(test-parse :type "u8")
(test-parse :type "std::vec::Vec<T>")
(test-parse :type "::std::Vec<T>")
(test-parse :type "Self")
(test-parse :type "self::T")
(test-parse :type "crate::m::T")
(test-parse :type "super::T")
(test-parse :type "T::A<u8>")
(test-parse :type "Foo::<u8>")
(test-parse :type "Foo<a::b>")

; A >> that closes two lists of generic arguments,
; and a >>> that closes three.

(test-parse :type "Vec<u8>")
(test-parse :type "Vec<Vec<u8>>")
(test-parse :type "Vec<Vec<Vec<u8>>>")
(test-parse-fail :type "Vec<u8>>")

; Generic arguments: lifetimes, types, consts, bindings, and bounds.

(test-parse :type "Foo<'a>")
(test-parse :type "Foo<'a, T, 3, {N}, -1, true>")
(test-parse :type "Foo<-1>")
(test-parse :type "Foo<>")
(test-parse :type "Foo<u8,>")
(test-parse :type "Iterator<Item = u8>")
(test-parse :type "Iterator<Item: Clone + Send>")
(test-parse :type "Iterator<Item:>")
(test-parse :type "Tr<A<'a> = u8>")

(assert-event
 (b* ((ty (parse-ok :type "Foo<'a, T, 3, Item = u8, Item: Clone>"))
      ((unless (type-case ty :type-path)) nil)
      (segs (type-path->segments (type-type-path->path ty)))
      (args (generic-args->args
             (type-path-segment->generic-args (car segs)))))
   (equal (list (generic-arg-kind (nth 0 args))
                (generic-arg-kind (nth 1 args))
                (generic-arg-kind (nth 2 args))
                (generic-arg-kind (nth 3 args))
                (generic-arg-kind (nth 4 args)))
          '(:lifetime :type :generic-args-const
            :generic-args-binding :generic-args-bounds))))

; A lifetime followed by + is the first bound of a trait object.

(assert-event
 (b* ((ty (parse-ok :type "Box<'a + Send>"))
      (segs (type-path->segments (type-type-path->path ty)))
      (arg (car (generic-args->args
                 (type-path-segment->generic-args (car segs))))))
   (and (generic-arg-case arg :type)
        (type-case (generic-arg-type->type arg) :trait-object-type))))

; The arguments of function traits.

(test-parse :type "Fn(u8, u16) -> bool")
(test-parse :type "FnOnce()")
(test-parse :type "Foo::(u8)")

; The name and arguments of an associated item constraint
; are a type path segment, as in rustc's parser:
; :: can come before the arguments,
; and the segment can be a keyword or have function arguments.

(test-parse :type "Tr<A::<u8>: Send>")
(test-parse :type "Tr<A::<'static> = u8>")
(test-parse :type "Tr<Self = u8>")
(test-parse :type "Tr<self = u8>")
(test-parse :type "Tr<A(u8) = u8>")
(test-parse-fail :type "Tr<::A = u8>")

(assert-event
 (b* ((ty (parse-ok :type "Tr<A::<u8>: Send>"))
      (segs (type-path->segments (type-type-path->path ty)))
      (arg (car (generic-args->args
                 (type-path-segment->generic-args (car segs))))))
   (and (generic-arg-case arg :generic-args-bounds)
        (type-path-segment->colons (generic-args-bounds->segment arg)))))

; Qualified paths.

(test-parse :type "<T as Trait>::Assoc")
(test-parse :type "<T>::Assoc")
(test-parse :type "<Vec<T> as IntoIterator>::Item")
(test-parse :type "<<A as B>::C as D>::E")
(test-parse-fail :type "<T as Tr>")

; References and pointers.

(test-parse :type "&'a mut T")
(test-parse :type "&&'a mut T")
(test-parse :type "*const T")
(test-parse :type "*mut [u8; 4]")
(test-parse-fail :type "&mut 'a T")
(test-parse-fail :type "*T")

(assert-event
 (b* ((ty (parse-ok :type "&&T")))
   (and (type-case ty :reference-type)
        (reference-type->and-and ty))))

; Arrays, slices, tuples, parentheses, never, inferred.

(test-parse :type "[u8]")
(test-parse :type "[u8; N]")
(test-parse :type "[u8; {N}]")
(test-parse :type "()")
(test-parse :type "(u8,)")
(test-parse :type "(u8, u16)")
(test-parse :type "(u8)")
(test-parse :type "!")
(test-parse :type "_")

(assert-event (type-case (parse-ok :type "(u8)") :parenthesized-type))
(assert-event (type-case (parse-ok :type "(u8,)") :tuple-type))

; Function pointers.

(test-parse :type "fn()")
(test-parse :type "fn(u8) -> u8")
(test-parse :type "unsafe extern \"C\" fn(i32, ...)")
(test-parse :type "for<'a> fn(&'a u8) -> &'a u8")
(test-parse :type "extern fn(x: u8, _: u16,)")
(test-parse-fail :type "fn<'a>()")

; The qualifier safe, which rustc's parser accepts before fn or extern;
; otherwise safe is a path.

(test-parse :type "safe fn()")
(test-parse :type "safe extern \"C\" fn()")
(test-parse :type "for<'a> safe fn(&'a u8)")
(test-parse-fail :type "unsafe safe fn()")
(test-parse-fail :type "safe unsafe fn()")
(test-parse-fail :type "extern safe fn()")
(test-parse-fail :type "r#safe fn()")

(assert-event (type-case (parse-ok :type "safe") :type-path))
(assert-event (type-case (parse-ok :type "safe::A") :type-path))
(assert-event (type-case (parse-ok :type "Foo<safe>") :type-path))

; The parameters are parsed as those of a function,
; without required names, as in rustc's parser:
; ... alone, with a name, or with a comma after it;
; the patterns of rustc's is_named_param;
; and a self parameter first.

(test-parse :type "unsafe extern \"C\" fn(...)")
(test-parse :type "unsafe extern \"C\" fn(_: u8, x: ...)")
(test-parse :type "unsafe extern \"C\" fn(u8, ...,)")
(test-parse :type "fn(_: ...)")
(test-parse :type "fn(mut x: u8)")
(test-parse :type "fn(&x: u8)")
(test-parse :type "fn(&&x: u8)")
(test-parse :type "fn(r#fn: u8)")
(test-parse :type "fn(crate: u8)")
(test-parse :type "fn(Self: u8)")
(test-parse :type "fn(true: u8)")
(test-parse :type "fn(&&self: u8)")
(test-parse :type "fn(&&self)")
(test-parse :type "fn(self)")
(test-parse :type "fn(&self)")
(test-parse :type "fn(&'a mut self, u8)")
(test-parse :type "fn(self: u8)")
(test-parse :type "fn(mut self: Box<Self>)")
(test-parse :type "fn(#[a] self)")
(test-parse :type "fn(self,)")
(test-parse :type "fn(self, u8,)")
(test-parse-fail :type "fn(u8, self)")
(test-parse-fail :type "fn(*mut self)")
(test-parse-fail :type "fn(&self: u8)")
(test-parse-fail :type "fn(mut true: u8)")
(test-parse-fail :type "fn(ref x: u8)")
(test-parse-fail :type "fn(&mut x: u8)")
(test-parse-fail :type "fn((a, b): u8)")
(test-parse-fail :type "fn(self self)")

(assert-event
 (b* ((ty (parse-ok :type "fn(&'a mut self, x: ...)"))
      (params (bare-function-type->parameters ty)))
   (and (bare-function-type->self-param ty)
        (equal (len params) 1)
        (function-param-case (car params) :function-param-pattern)
        (not (function-param-pattern->type (car params))))))

; typeof, which rustc's parser accepts.

(test-parse :type "typeof(x)")
(test-parse :type "typeof(1)")
(test-parse-fail :type "typeof x")

; Trait objects and impl types.

(test-parse :type "impl Trait")
(test-parse :type "impl Trait + 'a")
(test-parse :type "impl Sized + use<'a, T>")
(test-parse :type "dyn Trait + Send + 'static")
(test-parse :type "dyn for<'a> Fn(&'a u8) -> u8 + Send")
(test-parse :type "Box<dyn Fn() + Send>")
(test-parse :type "Box<dyn Send +>")
(test-parse :type "dyn (Send) + Sync")
(test-parse :type "Trait + Send")
(test-parse :type "?Sized + Send")
(test-parse :type "'a + Send")
(test-parse :type "for<'a> Trait<'a> + Send")
(test-parse :type "use<'a>")
(test-parse :type "impl")
(test-parse-fail :type "'a")
(test-parse-fail :type "for<'a> 'a")
(test-parse-fail :type "for<'a> ?Sized")
(test-parse-fail :type "?for<'a> T")
(test-parse-fail :type "dyn (A + B)")

(assert-event
 (b* ((ty (parse-ok :type "Trait + Send")))
   (and (type-case ty :trait-object-type)
        (not (trait-object-type->dyn ty))
        (equal (len (type-param-bounds->bounds
                     (trait-object-type->bounds ty)))
               2))))

; A parenthesized type that is a path, or a trait object of one bound,
; followed by +, is the first bound of a trait object,
; in parentheses.

(test-parse :type "(Send) + Sync")
(test-parse :type "(?Sized) + Sync")
(test-parse :type "(for<'a> Fn(&'a u8)) + Sync")
(test-parse-fail :type "((T)) + U")
(test-parse-fail :type "(T +) + U")

(assert-event
 (b* ((ty (parse-ok :type "(Send) + Sync"))
      (bounds (type-param-bounds->bounds (trait-object-type->bounds ty))))
   (and (type-case ty :trait-object-type)
        (type-param-bound-case (car bounds) :trait-bound)
        (trait-bound->paren (car bounds)))))

; A use bound in parentheses, which rustc's parser accepts there.

(test-parse :type "(use<'a>) + Send")
(test-parse :type "Box<(use<'a>) + Send>")

(assert-event
 (b* ((ty (parse-ok :type "(use<'a>) + Send"))
      (bounds (type-param-bounds->bounds (trait-object-type->bounds ty))))
   (and (type-param-bound-case (car bounds) :use-bound)
        (use-bound->paren (car bounds)))))

; A + after a type that is not a path is not part of the type.

(test-parse-fail :type "&T + Send")

; Where + is not allowed.

(test-parse :type-no-bounds "impl A")
(test-parse :type-no-bounds "&dyn 'a")
(test-parse-fail :type-no-bounds "impl A + B")
(test-parse-fail :type-no-bounds "dyn A + B")
(test-parse-fail :type-no-bounds "dyn A +")
(test-parse-fail :type-no-bounds "T + U")
(test-parse-fail :type-no-bounds "?Sized + Send")
(test-parse-fail :type-no-bounds "'a + Send")

; Macro invocations.

(test-parse :type "m!()")
(test-parse :type "a::b![x]")
(test-parse :type "a::b!{x}")

(assert-event (type-case (parse-ok :type "m!()") :macro-invocation))

; The path of a macro invocation in a type is a type path,
; whose segments can have arguments, as in rustc's parser.

(test-parse :type "a<u8>!()")
(test-parse :type "a::<u8>!()")
(test-parse :type "a<u8>::b!()")
(test-parse :type "a()!()")
(test-parse :type "a(u8) -> u8 !()")
(test-parse :type "Self!()")
(test-parse :type "::a!()")
(test-parse-fail :type "<T>::m!()")
(test-parse-fail :type "a<u8>!")

(assert-event
 (b* ((ty (parse-ok :type "a<u8>!()"))
      ((unless (type-case ty :macro-invocation)) nil)
      (path (macro-invocation->path (type-macro-invocation->invocation ty)))
      (seg (car (type-path->segments path))))
   (and (type-path-segment->generic-args seg)
        (not (type-path-segment->colons seg)))))

; A <= after a type path does not start generic arguments.

(test-parse-fail :type "T<=")

; A type where + is not allowed, at the end of a bound that a + follows:
; a lifetime that starts it is followed by that +,
; and the bounds after dyn would take that +.

(test-parse :type "dyn Fn() -> &mut 'a + Send")
(test-parse :type "Box<dyn Fn() -> *const 'a + Send>")
(test-parse :type "dyn Fn() -> fn() -> *const 'b + Send")
(test-parse-fail :type "dyn Fn() -> &mut 'a")
(test-parse-fail :type "dyn Fn() -> dyn A + Send")
(test-parse-fail :type "dyn Fn() -> fn() -> &'a dyn 'b + Send")

; The output of a function trait takes the path segments that follow it.

(assert-event
 (b* ((ty (parse-ok :type "Fn() -> T::b"))
      (segs (type-path->segments (type-type-path->path ty))))
   (equal (len segs) 1)))

; Where rustc's parser reads on to report an error [SC23]:
; a bound, at a keyword other than where or at the start of a type,
; after impl, dyn, or a final +;
; a + between a lifetime after impl and an identifier, raw or not
; (rustc 1.87.0 also before a keyword or _, as in <impl 'a as Tr>::A,
; which is a check after the parser);
; and a qualified path, at :: after the output of a function trait
; that ends with the type after *, &, or the -> of a function pointer.

(test-parse-fail :type "<impl as Tr>::A")
(test-parse-fail :type "<dyn as Tr>::A")
(test-parse-fail :type "<Tr + as Tr>::A")
(test-parse-fail :type "impl Tr + dyn Tr")
(test-parse :type "Foo<impl, u8>")
(test-parse :type "Foo<impl>")
(test-parse :type "<impl 'a as Tr>::A")
(test-parse-fail :type "impl 'a Send")
(test-parse-fail :type "impl 'a r#as")
(test-parse-fail :type "impl 'a _")
(test-parse :type "impl 'a + Send")
(test-parse :type "Foo<impl 'a, u8>")
(test-parse :type "<dyn 'a as Tr>::A")
(test-parse-fail :type "Fn() -> *const !::b")
(test-parse-fail :type "Fn() -> fn() -> !::b")
(test-parse-fail :type "Fn() -> &[u8]::b")
(test-parse-fail :type "Fn() -> &dyn 'a::b")
(test-parse :type "Fn() -> !::b")
(test-parse :type "Fn() -> fn()::b")
(test-parse :type "Fn() -> [u8]::b")
(test-parse :type "Fn() -> dyn 'a::b")

(assert-event
 (b* ((ty (parse-ok :type "Fn() -> !::b"))
      (segs (type-path->segments (type-type-path->path ty))))
   (equal (len segs) 2)))

; A generic argument and the type after = in a binding
; start with a token that can start a type [SC24].

(test-parse-fail :type "Foo<use<'a>>")
(test-parse-fail :type "Foo<A = use<'a>>")
(test-parse :type "Foo<(use<'a>) + Send>")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Generic parameters.

(test-parse :generic-params "<>")
(test-parse :generic-params "<T,>")
(test-parse :generic-params "<'a,>")
(test-parse :generic-params
            "<'a, 'b: 'a, T: Clone + 'a = u8, const N: usize = 3>")
(test-parse :generic-params "<#[attr] T>")
(test-parse :generic-params "<'a: 'b + 'c>")
(test-parse :generic-params "<'a:>")
(test-parse :generic-params "<T:>")
(test-parse :generic-params "<T: ?Sized>")
(test-parse :generic-params "<T: for<'a> Fn(&'a u8)>")
(test-parse :generic-params "<T: (Send) + (?Sized)>")
(test-parse :generic-params "<const N: usize = { 1 }>")
(test-parse :generic-params "<const N: usize = -1>")
(test-parse :generic-params "<const N: usize = N>")
(test-parse :generic-params "<const N: usize = crate>")
(test-parse-fail :generic-params "<const N: usize = a::b>")
(test-parse-fail :generic-params "<Self>")
(test-parse-fail :generic-params "<'a = 'b>")

; A += after a bound gives up its +, and its = starts the default.

(test-parse :generic-params "<T: A += B>")
(test-parse :generic-params "<T: A + B += C>")

; rustc's parser reads a bound at a keyword after the colon [SC23].

(test-parse-fail :generic-params "<T: as>")
(test-parse :generic-params "<T: , U>")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where clauses.

(test-parse :where-clause "where")
(test-parse :where-clause
            "where T: Clone, 'a: 'b + 'c, for<'a> &'a T: Trait, <T as Tr>::A: Copy,")
(test-parse :where-clause "where T:")
(test-parse :where-clause "where T: Send +")
(test-parse :where-clause "where for<'a> for<'b> T: Copy")
(test-parse :where-clause "where ?Sized: Copy")
(test-parse :where-clause "where 'a + Send: Copy")
(test-parse-fail :where-clause "where T")

; Generic parameters after where are an error, as in rustc.

(test-parse-fail :where-clause "where <T>::A: Copy")
(test-parse-fail :where-clause "where <'a>")

; Equality, which rustc's parser accepts.

(test-parse :where-clause "where T = U")
(test-parse :where-clause "where T == U")
(test-parse :where-clause "where for<'a> T = U,")
(test-parse :where-clause "where T = U, V: Copy")

; rustc's parser reads a bound at a keyword after the colon [SC23],
; and reads an item only at a token that can start a type,
; but after for and generic parameters [SC24].

(test-parse-fail :where-clause "where T: as")
(test-parse-fail :where-clause "where use<'a>: Tr")
(test-parse :where-clause "where for<'b> use<'a>: Tr")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Attributes.

(test-parse :outer-attribute "#[test]")
(test-parse :outer-attribute "#[cfg(feature = \"x\")]")
(test-parse :outer-attribute "#[path = \"a.rs\"]")
(test-parse :outer-attribute "#[unsafe(no_mangle)]")
(test-parse :outer-attribute "#[a::b]")
(test-parse :outer-attribute "#[::a]")
(test-parse :outer-attribute "#[doc = -1]")
(test-parse :outer-attribute "/// doc")
(test-parse :outer-attribute "/** doc */")
(test-parse :inner-attribute "#![allow(unused)]")
(test-parse :inner-attribute "//! doc")
(test-parse-fail :outer-attribute "#![allow(unused)]")
(test-parse-fail :outer-attribute "//! doc")
(test-parse-fail :outer-attribute "#[unsafe(unsafe(a))]")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, as far as they are written:
; expressions without blocks, and blocks without statements.

(test-parse :expression "1")
(test-parse :expression "-1")
(test-parse :expression "true")
(test-parse :expression "-true")
(test-parse :expression "x")
(test-parse :expression "::a")
(test-parse :expression "a::b::<u8>")
(test-parse :expression "<T>::f")
(test-parse :expression "<T as Tr>::f::<u8>")
(test-parse :expression "{ 1 }")
(test-parse :expression "{}")
(test-parse :expression "m!()")
(test-parse :expression "a::b!{x}")

; The arguments of a function trait in an expression path,
; which rustc's parser accepts after ::.

(test-parse :expression "a::(u8)")
(test-parse :expression "a::(u8) -> u8")
(test-parse :expression "a::b::(u8)")
(test-parse-fail :expression "a::<u8>::(u8)")

; The path of a macro invocation in an expression
; is read as a path in an expression, as in rustc's parser:
; its segments can have arguments of either kind, after ::.
; A path that is the default of a const parameter has neither.

(test-parse :expression "a::(u8)!()")
(test-parse :expression "a::<u8>!()")
(test-parse :expression "a::<u8>::b!{x}")
(test-parse-fail :expression "a<u8>!()")
(test-parse-fail :expression "<a>::b!()")
(test-parse-fail :generic-params "<const N: usize = M::()>")

(assert-event
 (b* ((expr (parse-ok :expression "a::<u8>!()"))
      ((unless (expression-case expr :macro-invocation)) nil)
      (path (macro-invocation->path
             (expression-macro-invocation->invocation expr)))
      (seg (car (type-path->segments path))))
   (and (type-path-segment->generic-args seg)
        (type-path-segment->colons seg))))

; Operators, grouped as rustc's parser groups them [SC28].

(test-parse :expression "a + b * c")
(test-parse :expression "a * b + c")
(test-parse :expression "a - b - c")
(test-parse :expression "a = b = c")
(test-parse :expression "a += b -= c")
(test-parse :expression "a || b && c")
(test-parse :expression "a && b || c")
(test-parse :expression "a | b ^ c & d")
(test-parse :expression "a << b >> c")
(test-parse :expression "a == b && c != d")
(test-parse :expression "a < b || c >= d")
(test-parse :expression "x as u8 as u16")
(test-parse :expression "x as u8 + y as u16")
(test-parse :expression "x as u8 <= 1")
(test-parse :expression "!x as u8")
(test-parse :expression "-x.y")
(test-parse :expression "*x = 1")
(test-parse :expression "&mut x.y")
(test-parse :expression "&&x")
(test-parse :expression "&&mut x")
(test-parse :expression "& &x")
(test-parse :expression "&raw const x")
(test-parse :expression "&raw mut x")
(test-parse :expression "--x")
(test-parse :expression "!-*x")
(test-parse :expression "(a < b) < c")

(assert-event
 (b* ((expr (parse-ok :expression "a + b * c")))
   (and (expression-case expr :arithmetic-or-logical-expression)
        (arithmetic-or-logical-operator-case
         (arithmetic-or-logical-expression->operator expr)
         :add)
        (expression-case (arithmetic-or-logical-expression->right expr)
                         :arithmetic-or-logical-expression))))

(assert-event
 (b* ((expr (parse-ok :expression "a = b = c")))
   (and (expression-case expr :assignment-expression)
        (expression-case (assignment-expression->right expr)
                         :assignment-expression))))

; Comparisons do not chain,
; and rustc's parser rejects these operators and prefix tokens [SC23].

(test-parse-fail :expression "a < b < c")
(test-parse-fail :expression "a == b == c")
(test-parse-fail :expression "a < b > c")
(test-parse-fail :expression "a <- 1")
(test-parse-fail :expression "+1")
(test-parse-fail :expression "~x")
(test-parse-fail :expression "&'a x")
(test-parse-fail :expression "box x")
(test-parse-fail :expression "not x")
(test-parse-fail :expression "r#not x")
(test-parse :expression "not + 1")

; Ranges.  A range without a lower bound takes all that follows it
; of higher precedence, and the loop ends after a range [SC28].

(test-parse :expression "..")
(test-parse :expression "x..")
(test-parse :expression "..y")
(test-parse :expression "x..y")
(test-parse :expression "x..=y")
(test-parse :expression "..=y")
(test-parse :expression "a + ..b + c")
(test-parse :expression "-..1")
(test-parse :expression "&..")
(test-parse :expression "x = a..b = c")
(test-parse :expression "x = ..b = c")
(test-parse :expression "-x..y")
(test-parse :expression "x..y.z")
(test-parse :expression "x..{}")
(test-parse :expression ".. ..x")
(test-parse-fail :expression "a..b..c")
(test-parse-fail :expression "a..b = c")
(test-parse-fail :expression ".. + 1")
(test-parse-fail :expression "..=")
(test-parse-fail :expression "5..=")
(test-parse-fail :expression "a...b")
(test-parse-fail :expression "x.. _")

(assert-event
 (b* ((expr (parse-ok :expression "a + ..b + c")))
   (and (expression-case expr :arithmetic-or-logical-expression)
        (b* ((right (arithmetic-or-logical-expression->right expr)))
          (and (expression-case right :range-to-expr)
               (expression-case (range-to-expr->upper right)
                                :arithmetic-or-logical-expression))))))

(assert-event
 (b* ((expr (parse-ok :expression "x = a..b = c")))
   (and (expression-case expr :assignment-expression)
        (expression-case (assignment-expression->left expr)
                         :assignment-expression))))

; Postfix operators.

(test-parse :expression "x?")
(test-parse :expression "x.await")
(test-parse :expression "x.await?")
(test-parse :expression "x.await(1)")
(test-parse :expression "(x.await)()")
(test-parse-fail :expression "x.await()")
(test-parse-fail :expression "x.await() + 1")
(test-parse :expression "x.f")
(test-parse :expression "x.f()")
(test-parse :expression "x.f::<u8>()")
(test-parse :expression "x.f::(u8)()")
(test-parse :expression "x.self")
(test-parse :expression "a.self()")
(test-parse :expression "x.r#match")
(test-parse :expression "x.0")
(test-parse :expression "x.0.1")
(test-parse :expression "x.1e2")
(test-parse :expression "x.1.2e3")
(test-parse :expression "x.1. y")
(test-parse :expression "x.0x1")
(test-parse :expression "x.0u32")
(test-parse :expression "x.0()")
(test-parse :expression "f(1, 2)")
(test-parse :expression "f(1, 2,)")
(test-parse :expression "f()")
(test-parse :expression "a[0](1)[2]")
(test-parse :expression "(x.f)()")
(test-parse-fail :expression "x.0u8")
(test-parse-fail :expression "x.1e+2")
(test-parse-fail :expression "x.f::<u8>")
(test-parse-fail :expression "x.match")
(test-parse-fail :expression "x.fn()")
(test-parse-fail :expression "f(,)")
(test-parse-fail :expression "x as u8.f")
(test-parse-fail :expression "x as u8?")
(test-parse-fail :expression "x as u8 << 1")

; The float literal 0.1 of x.0.1 is two tuple indices.

(assert-event
 (b* ((expr (parse-ok :expression "x.0.1")))
   (and (expression-case expr :tuple-indexing-expression)
        (expression-case (tuple-indexing-expression->expression expr)
                         :tuple-indexing-expression))))

; Grouped, tuple, and array expressions.

(test-parse :expression "(x)")
(test-parse :expression "()")
(test-parse :expression "(1,)")
(test-parse :expression "(1, 2)")
(test-parse :expression "(1, 2,)")
(test-parse :expression "[]")
(test-parse :expression "[1]")
(test-parse :expression "[1, 2,]")
(test-parse :expression "[0; 3]")
(test-parse :expression "[_; 3]")
(test-parse-fail :expression "[;]")
(test-parse-fail :expression "(,)")

; Struct expressions.

(test-parse :expression "S {}")
(test-parse :expression "S { a }")
(test-parse :expression "S { a, b: 1, }")
(test-parse :expression "S { 0: x, 1: y }")
(test-parse :expression "S { a, ..b }")
(test-parse :expression "S { ..b }")
(test-parse :expression "S { .. }")
(test-parse :expression "S { a, .. }")
(test-parse :expression "S::<u8> { a }")
(test-parse :expression "S { #[a] x: 1 }")
(test-parse :expression "Self { x }")
(test-parse-fail :expression "S { ..c, }")
(test-parse-fail :expression "S { a = 1 }")
(test-parse-fail :expression "S { 0 }")
(test-parse-fail :expression "S { 0u8: x }")
(test-parse-fail :expression "<S>::A { }")
(test-parse-fail :expression "<S>::a!()")
(test-parse-fail :expression "x! + 1")

; Closures.

(test-parse :expression "|| 1")
(test-parse :expression "| | 1")
(test-parse :expression "|x| x + 1")
(test-parse :expression "|x: u8, y| x")
(test-parse :expression "|x,| x")
(test-parse :expression "|&x| x")
(test-parse :expression "|(a, b)| a")
(test-parse :expression "|#[a] x| x")
(test-parse :expression "move |x| x")
(test-parse :expression "async |x| x")
(test-parse :expression "async move |x| x")
(test-parse :expression "|| -> u8 { 1 }")
(test-parse :expression "|| -> impl A + B { x }")
(test-parse :expression "|| -> u8 { 1 }.f()")
(test-parse :expression "|x|| y| z")
(test-parse :expression "x = |y| y = z")
(test-parse-fail :expression "move async |x| x")
(test-parse-fail :expression "|x|= y")
(test-parse-fail :expression "|,| 1")
(test-parse-fail :expression "|| -> u8 1")

(assert-event
 (b* ((expr (parse-ok :expression "|x|| y| z")))
   (and (expression-case expr :closure-expression)
        (expression-case (closure-expression->body expr)
                         :closure-expression))))

; Blocks.

(test-parse :expression "async {}")
(test-parse :expression "async move {}")
(test-parse :expression "unsafe {}")
(test-parse :expression "const {}")
(test-parse :expression "{} + 1")
(test-parse :expression "if x {} else {}.f()")

; If expressions.
; The conditions are an expression, or a let chain:
; conditions separated by &&, each an expression or a let,
; with operators of higher precedence than && only (SC32).
; A let elsewhere is an error.  Which versions and editions allow
; a let chain of more than one condition is a check after the parser.

(test-parse :expression "if a { 1 }")
(test-parse :expression "if a { 1 } else { 2 }")
(test-parse :expression "if a { 1 } else if b { 2 } else { 3 }")
(test-parse :expression "if let Some(x) = y { x } else { 0 }")
(test-parse :expression "if x {} else if let y = z {} else {}")
(test-parse :expression "if let A | B = x {}")
(test-parse :expression "if let | A = x {}")
(test-parse :expression "if #[a] let x = y {}")
(test-parse :expression "if let x = #[a] y {}")
(test-parse :expression "if #[a] x {}")
(test-parse :expression "if let x = a == b {}")
(test-parse :expression "if let x = a as u8 {}")
(test-parse :expression "if let x = ..5 {}")
(test-parse :expression "if let x = |y| y {}")
(test-parse :expression "if let x = 'a: {} {}")
(test-parse :expression "if return {} {}")
(test-parse :expression "if let x = a && b {}")
(test-parse :expression "if a && let x = b {}")
(test-parse :expression "if let x = a && let y = b {}")
(test-parse :expression "if a && b && let x = c {}")
(test-parse :expression "if let x = a && b == c {}")
(test-parse :expression "if let x = a && .. {}")
(test-parse :expression "if #[a] let x = y && #[b] let z = w {}")
(test-parse :expression "if a && b || c {}")
(test-parse :expression "if ..a && b {}")
(test-parse :expression "if a && ..b {}")
(test-parse-fail :expression "if ..a .. b {}")
(test-parse-fail :expression "if .. = a {}")
(test-parse-fail :expression "if let x = a && b || c {}")
(test-parse-fail :expression "if a || let x = b {}")
(test-parse-fail :expression "if a && b || let x = c {}")
(test-parse-fail :expression "if let x = a && S {} {}")
(test-parse-fail :expression "if let x = a && (let y = b) {}")
(test-parse-fail :expression "if let x = a || b {}")
(test-parse-fail :expression "if let x = a = b {}")
(test-parse-fail :expression "if let x = 0..5 {}")
(test-parse-fail :expression "if let x = a.. {}")
(test-parse-fail :expression "if (let x = y) {}")
(test-parse-fail :expression "if !let x = y {}")
(test-parse-fail :expression "if let x = let y = z {}")
(test-parse-fail :expression "if let x: u8 = y {}")
(test-parse-fail :expression "if let x == y {}")
(test-parse-fail :expression "if x { #![a] }")
(test-parse-fail :expression "if x {} else { #![a] }")
(test-parse-fail :expression "if x #[a] {}")
(test-parse-fail :expression "if x {} else #[a] {}")
(test-parse-fail :expression "if x {} else #[a] if y {}")
(test-parse-fail :expression "if x {} else y")
(test-parse-fail :expression "if S { a: 1 } {}")

; Loops and labeled blocks.  A labeled for loop is read without the check
; for a closure with a binder, as in rustc's parser.

(test-parse :expression "loop {}")
(test-parse :expression "loop { #![a] }")
(test-parse :expression "while x {}")
(test-parse :expression "while x { #![a] }")
(test-parse :expression "while let Some(x) = it.next() {}")
(test-parse :expression "while #[a] let x = y {}")
(test-parse :expression "while let x = y && let z = w {}")
(test-parse-fail :expression "while let x = y || z {}")
(test-parse :expression "for x in 0..n {}")
(test-parse :expression "for x in y { #![a] }")
(test-parse :expression "for | x in y {}")
(test-parse :expression "for x | y in z {}")
(test-parse :expression "for <T as Tr>::C in x {}")
(test-parse :expression "'a: for <T>::C in x {}")
(test-parse :expression "'a: loop { break 'a; }")
(test-parse :expression "'a: while x {}")
(test-parse :expression "'a: while let x = y {}")
(test-parse :expression "'a: for x in y {}")
(test-parse :expression "'a: {}")
(test-parse :expression "'a: { #![a] }")
(test-parse-fail :expression "for <T>::C in x {}")
(test-parse-fail :expression "for await x in y {}")
(test-parse :expression "while let x = y && z {}")
(test-parse-fail :expression "'a: if x {}")
(test-parse-fail :expression "'a: x")
(test-parse-fail :expression "'a: match x {}")
(test-parse-fail :expression "'a loop {}")
(test-parse-fail :expression "loop {} else {}")

; A label is not 'static or '_, which are lifetimes only [SC23];
; a raw one is a label.
; A label, like a lifetime, whose name is a keyword parses:
; it is rejected after the parser, in the editions where it is a keyword
; (see reserved-lifetimes.lisp and the tests of the entry points).

(test-parse :expression "'r#static: loop { break 'r#static; }")
(test-parse :expression "'fn: loop { break 'fn; }")
(test-parse :expression "'gen: { continue 'gen }")
(test-parse-fail :expression "'static: loop {}")
(test-parse-fail :expression "'_: loop {}")
(test-parse-fail :expression "'static: while x {}")
(test-parse-fail :expression "'_: while let x = y {}")
(test-parse-fail :expression "'static: for x in y {}")
(test-parse-fail :expression "'_: {}")
(test-parse-fail :expression "break 'static")
(test-parse-fail :expression "break '_ 1")
(test-parse-fail :expression "continue 'static")
(test-parse-fail :expression "continue '_")

; Match expressions.  A comma follows an arm's expression without a block,
; unless the arm is the last one.  The expression of an arm
; starts a statement [SC29]: after an expression with a block,
; what follows starts the next arm.

(test-parse :expression "match x {}")
(test-parse :expression "match x { #![a] }")
(test-parse :expression "match x { a => b }")
(test-parse :expression "match x { a => b, }")
(test-parse :expression "match x { a => {} c => d }")
(test-parse :expression "match x { a => {} - 1 => d }")
(test-parse :expression "match x { _ => {} (a, b) => c }")
(test-parse :expression "match x { | a => b }")
(test-parse :expression "match x { a | b => c }")
(test-parse :expression "match x { a if S {} == y => b }")
(test-parse :expression "match x { #[a] a => b }")
(test-parse :expression "match x { a => #[a] b }")
(test-parse :expression "match x { a => {}, }")
(test-parse :expression "match x { a => {}.x, c => d }")
(test-parse :expression "match x { a => if y {} else {} c => d }")
(test-parse :expression "match x { a => unsafe {} c => d }")
(test-parse :expression "match x { a => 'l: {} c => d }")
(test-parse :expression "match x { a => loop {} c => d }")
(test-parse :expression "match x { a if let y = z => b }")
(test-parse :expression "match x { a if let y = z && w => b }")
(test-parse :expression "match x { a if let y = S {} => b }")
(test-parse-fail :expression "match x { a if let y = z || w => b }")
(test-parse-fail :expression "match x { a => b c => d }")
(test-parse-fail :expression "match x { a, }")
(test-parse-fail :expression "match x { a }")
(test-parse-fail :expression "match x { a => {}.x c => d }")
(test-parse-fail :expression "match x { a => async {} c => d }")
(test-parse-fail :expression "match x { a => m! {} c => d }")
(test-parse-fail :expression "match S { a } {}")

(assert-event
 (b* ((expr (parse-ok :expression "match x { a => {} - 1 => d }")))
   (and (expression-case expr :match-expression)
        (equal (len (match-expression->arms expr)) 2))))

; Blocks and statements.  An expression statement starts a statement
; [SC29]: after an expression with a block,
; what follows starts the next statement,
; but for "?" and ".", and for the operators at which rustc's parser
; reports an error.

(test-parse :block "{}")
(test-parse :block "{ #![a] }")
(test-parse :block "{ ; }")
(test-parse :block "{ ;;; }")
(test-parse :block "{ x }")
(test-parse :block "{ x; }")
(test-parse :block "{ let x; }")
(test-parse :block "{ let x: u8; }")
(test-parse :block "{ let x = 1; }")
(test-parse :block "{ let x: u8 = 1; }")
(test-parse :block "{ let (a, b) = c; }")
(test-parse :block "{ let x = 1;; let y = 2; }")
(test-parse :block "{ let x = 1 else { return }; }")
(test-parse :block "{ let x = a as u8 else {}; }")
(test-parse :block "{ let x = y as (m! {}) else {}; }")
(test-parse :block "{ let x = m!() else {}; }")
(test-parse :block "{ let x = return else {}; }")
(test-parse :block "{ let x = {}.f() else {}; }")
(test-parse :block "{ let x = 1.. else {}; }")
(test-parse :block "{ #[a] let x = 1; }")
(test-parse :block "{ #[a] x }")
(test-parse :block "{ #[a] x; }")
(test-parse :block "{ #[a] x + 1; }")
(test-parse :block "{ #[a] if x {} }")
(test-parse :block "{ if x {} - 1 }")
(test-parse :block "{ if x {} else {} - 1 }")
(test-parse :block "{ match x {} - 1 }")
(test-parse :block "{ {} - 1 }")
(test-parse :block "{ {}.x }")
(test-parse :block "{ {}? }")
(test-parse :block "{ loop {} .x }")
(test-parse :block "{ {} (1) }")
(test-parse :block "{ if x {} [1] }")
(test-parse :block "{ match x {} (1) }")
(test-parse :block "{ while x {} ;; }")
(test-parse :block "{ if x {}; }")
(test-parse :block "{ const {} - 1 }")
(test-parse :block "{ const {}; }")
(test-parse :block "{ unsafe {} - 1 }")
(test-parse :block "{ async {} - 1 }")
(test-parse :block "{ 'a: {} - 1 }")
(test-parse :block "{ x = if a {} else {} - 1 }")
(test-parse :block "{ S { a } }")
(test-parse :block "{ S { a }; }")
(test-parse :block "{ S { a }.x; }")
(test-parse :block "{ m!(x) - 1; }")
(test-parse :block "{ m!(x).f(); }")
(test-parse :block "{ m! {x}.f(); }")
(test-parse :block "{ m! {x}?; }")
(test-parse :block "{ m!(x) }")
(test-parse-fail :block "{ let x = 1 }")
(test-parse-fail :block "{ let | x = 1; }")
(test-parse-fail :block "{ let x | y = 1; }")
(test-parse-fail :block "{ let x += 1; }")
(test-parse-fail :block "{ let x = if a {} else {} else {}; }")
(test-parse-fail :block "{ let x = a && b else {}; }")
(test-parse-fail :block "{ let x = a || b else {}; }")
(test-parse-fail :block "{ let x = S {} else {}; }")
(test-parse-fail :block "{ let x = m! {} else {}; }")
(test-parse-fail :block "{ let x = -{ 1 } else {}; }")
(test-parse-fail :block "{ let x = || {} else {}; }")
(test-parse-fail :block "{ let x = ..{} else {}; }")
(test-parse-fail :block "{ let x = break {} else {}; }")
(test-parse-fail :block "{ let x = y as m! {} else {}; }")
(test-parse-fail :block "{ let x = y as fn() -> m! {} else {}; }")
(test-parse :block "{ let x = y as dyn (F() -> m! {}) else {}; }")
(test-parse-fail :block "{ let x = y as <T>::A() -> m! {} else {}; }")
(test-parse-fail :block "{ let x = y else { #![a] }; }")
(test-parse-fail :block "{ let x else {}; }")
(test-parse-fail :block "{ #[a] ; }")
(test-parse-fail :block "{ #[a] }")
(test-parse-fail :block "{ x y }")
(test-parse-fail :block "{ x = 1 else {}; }")
(test-parse-fail :block "{ {} as u8 }")
(test-parse-fail :block "{ {} = 1 }")
(test-parse-fail :block "{ {} / 2 }")
(test-parse-fail :block "{ if x {} >= 1 }")

; Macro invocation statements:
; rustc's parser reads a statement that starts with a path,
; followed by ! and a group, as one
; when the group is in braces and not followed by . or ?,
; or when it is in parentheses or brackets and followed by ;.
; The path is a path in an expression.

(test-parse :block "{ m! {x} }")
(test-parse :block "{ m!(x); }")
(test-parse :block "{ m![x]; }")
(test-parse :block "{ a::<u8>!(); }")
(test-parse :block "{ a::<u8>! {} }")
(test-parse :block "{ a::(u8)! {} }")
(test-parse :block "{ m! {} - 1 }")
(test-parse :block "{ m! {}; }")
(test-parse :block "{ #[a] m!(); }")
(test-parse :block "{ #[a] m! {} }")
(test-parse :block "{ m! {} 1 }")
(test-parse :block "{ m! {} {} }")
(test-parse :block "{ m! {} [0] }")
(test-parse :block "{ x; m! {} }")
(test-parse :block "{ self::m! {} }")
(test-parse :block "{ ::m! {} }")
(test-parse :block "{ m![] [0] }")
(test-parse :block "{ m!() - 1 }")
(test-parse :block "{ m! {}.f() }")
(test-parse :block "{ m! {}? }")
(test-parse :block "{ m!() + 1; }")
(test-parse :block "{ { m! {} } }")
(test-parse :block "{ m![] }")
(test-parse-fail :block "{ m! {} + 1 }")
(test-parse-fail :block "{ <T>::m! {} }")
(test-parse-fail :block "{ m!() x }")

(assert-event
 (b* ((block (parse-ok :block "{ m! {} - 1 }")))
   (and (block-expressionp block)
        (equal (len (block-expression->statements block)) 1)
        (statement-case (car (block-expression->statements block)) :item)
        (expression-case (block-expression->final-operand block)
                         :negation-expression))))

(assert-event
 (b* ((block (parse-ok :block "{ m! {}; }")))
   (and (block-expressionp block)
        (equal (len (block-expression->statements block)) 2)
        (statement-case (cadr (block-expression->statements block)) :empty))))

(assert-event
 (b* ((block (parse-ok :block "{ m!() }")))
   (and (block-expressionp block)
        (endp (block-expression->statements block))
        (expression-case (block-expression->final-operand block)
                         :macro-invocation))))

; Items in blocks.
; rustc's parser reads a statement that starts with a path
; before it looks for an item,
; so that safe fn f() {} is an error in a block;
; a union and a macro_rules! definition are items there.
; Items of unstable features are errors.

(test-parse :block "{ struct S {}; }")
(test-parse :block "{ fn f() {} }")
(test-parse :block "{ fn f() {} 1 }")
(test-parse :block "{ fn f() {}; }")
(test-parse :block "{ struct S; 1 }")
(test-parse :block "{ macro_rules! m {} }")
(test-parse :block "{ macro_rules! m {} ; }")
(test-parse :block "{ macro_rules! {} }")
(test-parse :block "{ union U { a: u8 } }")
(test-parse :block "{ union U {}; }")
(test-parse :block "{ union::f(); }")
(test-parse :block "{ pub fn f() {} }")
(test-parse :block "{ pub(crate) struct S; }")
(test-parse :block "{ mod m {} }")
(test-parse :block "{ mod m; }")
(test-parse :block "{ impl S {} }")
(test-parse :block "{ use a; }")
(test-parse :block "{ extern crate a; }")
(test-parse :block "{ const C: u8 = 1; }")
(test-parse :block "{ static S: u8 = 1; }")
(test-parse :block "{ trait T {} }")
(test-parse :block "{ enum E {} }")
(test-parse :block "{ type T = u8; }")
(test-parse :block "{ extern \"C\" {} }")
(test-parse :block "{ unsafe fn f() {} }")
(test-parse :block "{ async fn f() {} }")
(test-parse :block "{ async safe fn f() {} }")
(test-parse :block "{ unsafe extern \"C\" {} }")
(test-parse :block "{ unsafe extern \"C\" fn f() {} }")
(test-parse :block "{ unsafe impl Tr for S {} }")
(test-parse :block "{ unsafe trait T {} }")
(test-parse :block "{ unsafe mod m {} }")
(test-parse :block "{ const fn f() {} }")
(test-parse :block "{ extern fn f() {} }")
(test-parse :block "{ #[a] struct S; }")
(test-parse :block "{ let x = m! {}; }")
(test-parse :block "{ impl Tr for .. {} }")
(test-parse-fail :block "{ safe fn f() {} }")
(test-parse-fail :block "{ default fn f() {} }")
(test-parse-fail :block "{ pub let x = 1; }")
(test-parse-fail :block "{ reuse a; }")
(test-parse-fail :block "{ reuse < x; }")
(test-parse-fail :block "{ builtin # x; }")
(test-parse-fail :block "{ auto trait T {} }")

(assert-event
 (b* ((block (parse-ok :block "{ if x {} - 1 }")))
   (and (block-expressionp block)
        (equal (len (block-expression->statements block)) 1)
        (expression-case (block-expression->final-operand block)
                         :negation-expression))))

(assert-event
 (b* ((block (parse-ok :block "{ {} (1) }")))
   (and (block-expressionp block)
        (equal (len (block-expression->statements block)) 1)
        (expression-case (block-expression->final-operand block)
                         :grouped-expression))))

(assert-event
 (b* ((block (parse-ok :block "{ if x {}; }"))
      (stmt (car (block-expression->statements block))))
   (and (equal (len (block-expression->statements block)) 1)
        (statement-case stmt :expression-statement)
        (expression-statement->semicolon stmt))))

; Return, break, and continue expressions, and _.
; return and break end at their keyword when what follows
; cannot start an expression [SC28].

(test-parse :expression "return")
(test-parse :expression "return 1")
(test-parse :expression "return + 1")
(test-parse :expression "return?")
(test-parse :expression "return.x")
(test-parse :expression "return return")
(test-parse :expression "a + return b + c")
(test-parse :expression "x = return = y")
(test-parse :expression "return {}")
(test-parse :expression "break")
(test-parse :expression "break 1")
(test-parse :expression "break 'a")
(test-parse :expression "break 'a 1")
(test-parse :expression "break {}")
(test-parse :expression "x = break = y")
(test-parse :expression "continue")
(test-parse :expression "continue 'a")
(test-parse :expression "_")
(test-parse-fail :expression "return _")
(test-parse-fail :expression "break a b")
(test-parse-fail :expression "break 'a: loop {}")
(test-parse-fail :expression "continue as u8")
(test-parse-fail :expression "continue x")

(assert-event
 (b* ((expr (parse-ok :expression "return + 1")))
   (and (expression-case expr :arithmetic-or-logical-expression)
        (expression-case (arithmetic-or-logical-expression->left expr)
                         :return-expression))))

; Outer attributes, which go on the leftmost operand
; and on an expression of postfix operators as a whole.

(test-parse :expression "#[a] x")
(test-parse :expression "#[a] x + y")
(test-parse :expression "x + #[a] y")
(test-parse :expression "- #[a] x")
(test-parse :expression "#[a] -x")
(test-parse :expression "#[a] x.f()")
(test-parse :expression "f(#[a] x)")
(test-parse :expression "[#[a] 1]")
(test-parse :expression "(#[a] x)")
(test-parse-fail :expression "#[a] ..x")
(test-parse-fail :expression "!#[a] ..x")

; Expressions of unstable features, which rustc's parser reads:
; static, const, use, and for<...> closures, .match, .use, yield,
; gen blocks, try blocks, do yeet, become, and builtin #.

(test-parse-fail :expression "static || 1")
(test-parse-fail :expression "const || 1")
(test-parse-fail :expression "use || x")
(test-parse-fail :expression "for<'a> |x: &'a u8| x")
(test-parse-fail :expression "x.match {}")
(test-parse-fail :expression "x.use")
(test-parse-fail :expression "yield 1")
(test-parse-fail :expression "gen {}")
(test-parse-fail :expression "try {}")
(test-parse-fail :expression "do yeet 1")
(test-parse-fail :expression "become f()")
(test-parse-fail :expression "builtin # offset_of(S, a)")

(assert-event
 (b* ((expr (parse-ok :expression "#[a] x + y")))
   (and (expression-case expr :arithmetic-or-logical-expression)
        (endp (arithmetic-or-logical-expression->attrs expr))
        (consp (expression-path-expression->attrs
                (arithmetic-or-logical-expression->left expr))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates and items.

(test-parse :crate "")
(test-parse :crate "#![a]")
(test-parse :crate "#![a] fn f() {}")
(test-parse :crate "//! d
fn f() {}")
(test-parse :crate "/// d
fn f() {}")
(test-parse-fail :crate ";")
(test-parse-fail :crate "#[a]")
(test-parse-fail :crate "fn f() {} #![a]")
(test-parse-fail :crate "let x = 1;")

; Visibilities.

(test-parse :crate "pub fn f() {}")
(test-parse :crate "pub(crate) fn f() {}")
(test-parse :crate "pub(self) fn f() {}")
(test-parse :crate "pub(super) fn f() {}")
(test-parse :crate "pub(in a::b) fn f() {}")
(test-parse :crate "pub(in self) fn f() {}")
(test-parse-fail :crate "pub(a) fn f() {}")
(test-parse-fail :crate "pub(crate::a) fn f() {}")
(test-parse-fail :crate "pub pub fn f() {}")

; Modules, extern crates, and use declarations.

(test-parse :crate "mod m;")
(test-parse :crate "mod m {}")
(test-parse :crate "unsafe mod m {}")
(test-parse :crate "unsafe mod m;")
(test-parse :crate "pub mod m {}")
(test-parse :crate "mod m { #![a] fn f() {} }")
(test-parse-fail :crate "mod m { ; }")
(test-parse :crate "extern crate a;")
(test-parse :crate "extern crate a as b;")
(test-parse :crate "extern crate a as _;")
(test-parse :crate "extern crate self;")
(test-parse :crate "extern crate self as a;")
(test-parse :crate "extern crate r#a;")
(test-parse-fail :crate "extern crate crate;")
(test-parse-fail :crate "extern crate super;")
(test-parse-fail :crate "extern crate a-b;")
(test-parse :crate "use a;")
(test-parse :crate "use a::b;")
(test-parse :crate "use a::*;")
(test-parse :crate "use a::{b, c};")
(test-parse :crate "use ::a;")
(test-parse :crate "use *;")
(test-parse :crate "use ::*;")
(test-parse :crate "use {a, b};")
(test-parse :crate "use {};")
(test-parse :crate "use a::{self};")
(test-parse :crate "use a::{self as b};")
(test-parse :crate "use a as b;")
(test-parse :crate "use a as _;")
(test-parse :crate "use a::self;")
(test-parse :crate "use self::a;")
(test-parse :crate "use super::a;")
(test-parse :crate "use crate::a;")
(test-parse :crate "use Self::a;")
(test-parse :crate "use a::{b::{c, d}, e};")
(test-parse :crate "use a::{b,};")
(test-parse :crate "use a::{*};")
(test-parse :crate "use ::{a};")
(test-parse :crate "use r#fn;")
(test-parse :crate "use a as r#fn;")
(test-parse-fail :crate "use a::<b>;")
(test-parse-fail :crate "use a:b;")
(test-parse-fail :crate "use a::;")
(test-parse-fail :crate "use a::*::b;")
(test-parse-fail :crate "use a::{,};")
(test-parse-fail :crate "use a as fn;")
(test-parse-fail :crate "use a")

; Functions.

(test-parse :crate "fn f() {}")
(test-parse :crate "fn f();")
(test-parse :crate "fn f(...) {}")
(test-parse :crate "fn f(x: ...) {}")
(test-parse :crate "fn f(x: u8, ...) {}")
(test-parse :crate "fn f(self) {}")
(test-parse :crate "fn f(&self) {}")
(test-parse :crate "fn f(&'a mut self) {}")
(test-parse :crate "fn f(self: Box<Self>) {}")
(test-parse :crate "fn f(mut self: Box<Self>) {}")
(test-parse :crate "fn f(self, x: u8) {}")
(test-parse :crate "fn f(#[a] x: u8) {}")
(test-parse :crate "fn f((a | b): u8) {}")
(test-parse :crate "fn f(_: u8) {}")
(test-parse :crate "fn f(&x: u8) {}")
(test-parse :crate "fn f(self,) {}")
(test-parse :crate "fn f(x: u8,) {}")
(test-parse :crate "fn f() -> impl A + B {}")
(test-parse :crate "fn f() -> u8;")
(test-parse :crate "fn f() where T: A;")
(test-parse :crate "fn f<T>() where T: A {}")
(test-parse :crate "fn f<'a, T: A, const N: usize>(x: &'a T) -> [T; N] {}")
(test-parse :crate "fn f() { #![a] }")
(test-parse-fail :crate "fn f(u8) {}")
(test-parse-fail :crate "fn f(x: u8, self) {}")
(test-parse-fail :crate "fn f(&self: S) {}")
(test-parse-fail :crate "fn f(| x: u8) {}")
(test-parse-fail :crate "fn f(a | b: u8) {}")
(test-parse-fail :crate "fn f(,) {}")
(test-parse-fail :crate "fn f() = 1;")
(test-parse-fail :crate "fn f() -> u8")
(test-parse :crate "const fn f() {}")
(test-parse :crate "async fn f() {}")
(test-parse :crate "unsafe fn f() {}")
(test-parse :crate "extern \"C\" fn f() {}")
(test-parse :crate "extern fn f() {}")
(test-parse :crate "const async unsafe extern \"C\" fn f() {}")
(test-parse :crate "safe fn f() {}")
(test-parse :crate "safe extern \"C\" fn f() {}")
(test-parse :crate "const unsafe fn f() {}")
(test-parse :crate "async unsafe fn f() {}")
(test-parse :crate "const extern \"C\" fn f() {}")
(test-parse :crate "extern r\"C\" fn f() {}")
(test-parse :crate "async safe fn f() {}")
(test-parse :crate "async safe extern \"C\" fn f() {}")
(test-parse :crate "const async safe fn f() {}")
(test-parse :crate "pub(crate) async safe fn f() {}")
(test-parse-fail :crate "async const fn f() {}")
(test-parse-fail :crate "unsafe const fn f() {}")
(test-parse-fail :crate "extern \"C\" unsafe fn f() {}")
(test-parse-fail :crate "const safe fn f() {}")
(test-parse-fail :crate "unsafe safe fn f() {}")
(test-parse-fail :crate "safe safe fn f() {}")
(test-parse-fail :crate "pub async safe fn f() {}")
(test-parse-fail :crate "const safe extern \"C\" fn f() {}")
(test-parse-fail :crate "async unsafe safe fn f() {}")
(test-parse-fail :crate "extern b\"C\" fn f() {}")

; Type aliases.

(test-parse :crate "type T = u8;")
(test-parse :crate "type T;")
(test-parse :crate "type T<U> = U;")
(test-parse :crate "type T: A = u8;")
(test-parse :crate "type T: = u8;")
(test-parse :crate "type T where A: B;")
(test-parse :crate "type T = u8 where A: B;")
(test-parse :crate "type T where A: B = u8 where C: D;")
(test-parse :crate "type T where where C: D;")
(test-parse :crate "type T where = u8;")
(test-parse :crate "type T where A: B, = u8 where;")
(test-parse :crate "type T where U = u8;")
(test-parse-fail :crate "type T where A: B where C: D;")
(test-parse-fail :crate "type T where A: B, where C: D;")
(test-parse-fail :crate "type T = u8 where A: B where C: D;")
(test-parse-fail :crate "type T where<'a> A: B;")

; Structs, enumerations, and unions.

(test-parse :crate "struct S;")
(test-parse :crate "struct S {}")
(test-parse :crate "struct S();")
(test-parse :crate "struct S(u8) where u8: Copy;")
(test-parse :crate "struct S<T> where T: A;")
(test-parse :crate "struct S<T> where T: A {}")
(test-parse :crate "struct S where T: A (u8);")
(test-parse :crate "struct S(pub u8, pub(crate) u8, pub (u8));")
(test-parse :crate "struct S { pub(crate) a: u8, }")
(test-parse :crate "struct S(u8,);")
(test-parse :crate "struct S { a: u8, b: u8 }")
(test-parse :crate "struct S(pub(in a) u8);")
(test-parse :crate "struct S { r#fn: u8 }")
(test-parse :crate "struct S { #[a] a: u8 }")
(test-parse :crate "struct S(#[a] u8);")
(test-parse :crate "struct S(pub (crate::A));")
(test-parse-fail :crate "struct S {};")
(test-parse-fail :crate "struct S { a: u8 = 1 }")
(test-parse-fail :crate "struct S { unsafe a: u8 }")
(test-parse-fail :crate "struct S { a: u8 b: u8 }")
(test-parse-fail :crate "struct S { a: u8; b: u8 }")
(test-parse-fail :crate "struct S(pub(a) u8);")
(test-parse-fail :crate "struct S { pub(a) a: u8 }")
(test-parse-fail :crate "struct S { fn: u8 }")
(test-parse-fail :crate "struct S { 0: u8 }")
(test-parse-fail :crate "struct S where T: A, (u8);")
(test-parse-fail :crate "struct S")
(test-parse :crate "enum E {}")
(test-parse :crate "enum E { A, B(u8), C { x: u8 }, D = 1, }")
(test-parse :crate "enum E { pub A }")
(test-parse :crate "enum E { A(u8) = 1 }")
(test-parse :crate "enum E { #[a] A }")
(test-parse :crate "enum E<T> where T: A { A }")
(test-parse :crate "enum E { union }")
(test-parse-fail :crate "enum E;")
(test-parse-fail :crate "enum E { A! }")
(test-parse-fail :crate "enum E { A,, }")
(test-parse-fail :crate "enum E { , }")
(test-parse-fail :crate "enum E { union U }")
(test-parse-fail :crate "enum struct E {}")
(test-parse :crate "union U { a: u8 }")
(test-parse :crate "union U where T: A { a: u8 }")
(test-parse :crate "union U {}")
(test-parse :crate "union U<T> { a: T, }")
(test-parse-fail :crate "union U;")
(test-parse-fail :crate "union U(u8);")
(test-parse-fail :crate "union<T> U {}")

; Constant and static items.

(test-parse :crate "const C: u8 = 1;")
(test-parse :crate "const _: u8 = 1;")
(test-parse :crate "const C: u8;")
(test-parse :crate "const C: impl A + B = x;")
(test-parse :crate "const safe: u8 = 1;")
(test-parse-fail :crate "const C = 1;")
(test-parse-fail :crate "const C<T>: u8 = 1;")
(test-parse-fail :crate "const C: u8 = 1 where u8: Copy;")
(test-parse-fail :crate "const mut C: u8 = 1;")
(test-parse-fail :crate "const impl Tr for S {}")
(test-parse :crate "static S: u8 = 1;")
(test-parse :crate "static mut S: u8;")
(test-parse :crate "unsafe static S: u8 = 1;")
(test-parse :crate "safe static S: u8 = 1;")
(test-parse-fail :crate "static S = 1;")
(test-parse-fail :crate "static S<T>: u8 = 1;")
(test-parse-fail :crate "static _: u8 = 1;")

; Traits and implementations.

(test-parse :crate "trait T {}")
(test-parse :crate "unsafe trait T {}")
(test-parse :crate "trait T: {}")
(test-parse :crate "trait T: A + B where Self: C {}")
(test-parse :crate "trait T<X> {}")
(test-parse :crate "pub trait T {}")
(test-parse :crate "trait T { #![a] }")
(test-parse :crate "trait T {
  fn f();
  fn f() {}
  const C: u8;
  const C: u8 = 1;
  type T;
  type T: A = u8;
  type T where Self: A;
  type T<X>: A where X: B = u8 where X: C;
  m! {}
  m!();
  pub fn f();
  fn f(self);
  const fn f();
  async fn f();
  unsafe fn f();
  extern \"C\" fn f();
  safe fn f();
  const _: u8 = 1;
}")
(test-parse-fail :crate "trait T { m!() }")
(test-parse-fail :crate "trait T { static S: u8; }")
(test-parse-fail :crate "trait T { struct S; }")
(test-parse-fail :crate "trait T { macro_rules! m {} }")
(test-parse-fail :crate "trait T { ; }")
(test-parse-fail :crate "trait T { fn f(u8); }")
(test-parse-fail :crate "trait T { use a; }")
(test-parse-fail :crate "trait T { impl S {} }")
(test-parse-fail :crate "trait T { fn f() {}; }")
(test-parse-fail :crate "trait T { m! {}; }")
(test-parse-fail :crate "trait T { a::<u8>!(); }")
(test-parse-fail :crate "trait T { /// d
}")
(test-parse-fail :crate "trait T { #[a] }")
(test-parse-fail :crate "trait T { default fn f() {} }")
(test-parse-fail :crate "trait A = B;")
(test-parse-fail :crate "auto trait T {}")
(test-parse-fail :crate "trait T;")
(test-parse :crate "impl S {}")
(test-parse :crate "impl<T> S<T> {}")
(test-parse :crate "impl Tr for S {}")
(test-parse :crate "unsafe impl Tr for S {}")
(test-parse :crate "impl<T> Tr for S<T> where T: A {}")
(test-parse :crate "impl<T> !Tr for S {}")
(test-parse :crate "impl Fn() for S {}")
(test-parse :crate "impl Fn(u8) -> u8 for S {}")
(test-parse :crate "impl S + Send {}")
(test-parse :crate "impl ::Tr for S {}")
(test-parse :crate "impl <T>::A {}")
(test-parse :crate "impl unsafe fn() {}")
(test-parse :crate "unsafe impl S {}")
(test-parse :crate "impl !S {}")
(test-parse :crate "impl !Tr for S {}")
(test-parse :crate "impl Tr for .. {}")
(test-parse :crate "impl ! {}")
(test-parse :crate "impl !! {}")
(test-parse :crate "impl S {
  #![a]
  fn f() {}
  fn f();
  const C: u8 = 1;
  type T = u8;
  pub fn f() {}
  pub(crate) const C: u8 = 1;
  m! {}
  m!();
}")
(test-parse-fail :crate "impl S { static S: u8 = 1; }")
(test-parse-fail :crate "impl S { enum E {} }")
(test-parse-fail :crate "impl S { fn f(u8) {} }")
(test-parse-fail :crate "impl S { default fn f() {} }")
(test-parse-fail :crate "impl const Tr for S {}")
(test-parse-fail :crate "impl Tr S {}")
(test-parse-fail :crate "impl (Tr) for S {}")
(test-parse-fail :crate "impl dyn Tr for S {}")
(test-parse-fail :crate "impl S;")
(test-parse-fail :crate "impl Tr + Send for S {}")
(test-parse-fail :crate "impl for S {}")
(test-parse-fail :crate "impl <T as A>::B for S {}")
(test-parse-fail :crate "default impl Tr for S {}")

(assert-event
 (b* ((crate (parse-ok :crate "impl <T>::A {}"))
      (item (car (crate->items crate))))
   (and (item-case item :inherent-impl)
        (inherent-impl->generic-params item))))

(assert-event
 (b* ((crate (parse-ok :crate "impl Tr for .. {}"))
      (item (car (crate->items crate))))
   (and (item-case item :trait-impl)
        (not (trait-impl->type item)))))

(assert-event
 (b* ((crate (parse-ok :crate "impl ! {}"))
      (item (car (crate->items crate))))
   (and (item-case item :inherent-impl)
        (not (inherent-impl->negative item))
        (type-case (inherent-impl->type item) :never-type))))

; Extern blocks.

(test-parse :crate "extern \"C\" {}")
(test-parse :crate "extern {}")
(test-parse :crate "unsafe extern \"C\" {}")
(test-parse :crate "unsafe extern {}")
(test-parse :crate "pub extern \"C\" {}")
(test-parse :crate "extern \"C\" { #![a] }")
(test-parse :crate "extern \"C\" {
  fn f();
  fn f(x: u8, ...);
  fn f(...);
  static S: u8;
  static mut S: u8;
  safe static S: u8;
  unsafe static S: u8;
  safe fn f();
  unsafe fn f();
  pub fn f();
  m! {}
  m!();
  fn f() {}
  static S: u8 = 1;
  const fn f();
  async fn f();
  extern \"C\" fn f();
}")
(test-parse-fail :crate "extern \"C\" unsafe {}")
(test-parse-fail :crate "extern \"C\" { type T; }")
(test-parse-fail :crate "extern \"C\" { const C: u8; }")
(test-parse-fail :crate "extern \"C\" { struct S; }")
(test-parse-fail :crate "extern \"C\" { macro_rules! m {} }")
(test-parse-fail :crate "extern \"C\" { fn f(u8); }")
(test-parse-fail :crate "extern b\"C\" {}")

; Macro invocation items and macro_rules! definitions.

(test-parse :crate "m!();")
(test-parse :crate "m![];")
(test-parse :crate "m! {}")
(test-parse :crate "a::b! {}")
(test-parse :crate "::a! {}")
(test-parse :crate "self::m! {}")
(test-parse :crate "#[a] m! {}")
(test-parse :crate "union! {}")
(test-parse :crate "default!();")
(test-parse :crate "safe!();")
(test-parse :crate "macro_rules!();")
(test-parse :crate "macro_rules! m {}")
(test-parse :crate "macro_rules! m ();")
(test-parse :crate "macro_rules! m [];")
(test-parse :crate "macro_rules! r#m {}")
(test-parse :crate "macro_rules! m { () => {} }")
(test-parse-fail :crate "m! {};")
(test-parse-fail :crate "m!()")
(test-parse-fail :crate "a::<u8>!();")
(test-parse-fail :crate "<T>::m! {}")
(test-parse-fail :crate "pub m! {}")
(test-parse-fail :crate "macro_rules! m ()")
(test-parse-fail :crate "macro_rules! m {};")
(test-parse-fail :crate "pub macro_rules! m {}")
(test-parse-fail :crate "macro_rules! fn {}")
(test-parse-fail :crate "macro_rules m {}")
(test-parse-fail :crate "macro_rules! m! {}")
(test-parse-fail :crate "macro m() {}")
(test-parse-fail :crate "default fn f() {}")

(assert-event
 (b* ((crate (parse-ok :crate "macro_rules!();"))
      (item (car (crate->items crate))))
   (item-case item :macro-invocation-semi)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

; Literal, identifier, and wildcard patterns, and rest patterns.

(test-parse :pattern "1")
(test-parse :pattern "-1")
(test-parse :pattern "- 1.5")
(test-parse :pattern "'a'")
(test-parse :pattern "b'a'")
(test-parse :pattern "\"s\"")
(test-parse :pattern "r#\"s\"#")
(test-parse :pattern "true")
(test-parse :pattern "x")
(test-parse :pattern "r#match")
(test-parse :pattern "ref x")
(test-parse :pattern "mut x")
(test-parse :pattern "ref mut x")
(test-parse :pattern "x @ 1..=5")
(test-parse :pattern "x @ Some(y)")
(test-parse :pattern "mut x @ y @ z")
(test-parse :pattern "_")
(test-parse :pattern "..")
(test-parse-fail :pattern "match")
(test-parse-fail :pattern "mut mut x")
(test-parse-fail :pattern "mut (a, b)")
(test-parse-fail :pattern "mut _")
(test-parse-fail :pattern "mut self")
(test-parse-fail :pattern "ref self")
(test-parse-fail :pattern "ref x(y)")
(test-parse-fail :pattern "x @ 1 @ y")
(test-parse-fail :pattern "-x")
(test-parse-fail :pattern "--1")
(test-parse-fail :pattern "'a")
(test-parse-fail :pattern "let x")

; Patterns of unstable features, which rustc's parser reads:
; mut ref, box, never patterns, and inline const.

(test-parse-fail :pattern "mut ref x")
(test-parse-fail :pattern "box x")
(test-parse-fail :pattern "!")
(test-parse-fail :pattern "const { 1 }")

; rustc's parser reads - before any literal.

(test-parse :pattern "-true")
(test-parse :pattern "-\"a\"")
(test-parse :pattern "-'a'")

; A number with a suffix with which it is not a valid literal
; does not start a pattern [SC26].

(test-parse :pattern "1u8")
(test-parse :pattern "1f32")
(test-parse :pattern "1.0f64")
(test-parse :pattern "-1foo")
(test-parse :pattern "0..1foo")
(test-parse :pattern "..1foo")
(test-parse :pattern "340282366920938463463374607431768211456")
(test-parse :pattern "340282366920938463463374607431768211455u128")
(test-parse :pattern "\"a\"foo")
(test-parse-fail :pattern "1foo")
(test-parse-fail :pattern "1.0foo")
(test-parse-fail :pattern "0b1f32")
(test-parse-fail :pattern "1foo..2")
(test-parse-fail :pattern "340282366920938463463374607431768211456u128")

; Range patterns.

(test-parse :pattern "0..5")
(test-parse :pattern "0..=5")
(test-parse :pattern "0..")
(test-parse :pattern "..5")
(test-parse :pattern "..=5")
(test-parse :pattern "0...5")
(test-parse :pattern "'a'..='z'")
(test-parse :pattern "-5..=-1")
(test-parse :pattern "A..=B")
(test-parse :pattern "x..")
(test-parse :pattern "a::B..")
(test-parse :pattern "<T>::A..=<T as Tr>::B")
(test-parse-fail :pattern "0..=")
(test-parse-fail :pattern "0...")
(test-parse-fail :pattern "...5")
(test-parse-fail :pattern "(1)..2")
(test-parse-fail :pattern "0..'a")

; rustc's parser reads any literal as a bound.

(test-parse :pattern "true..=false")
(test-parse :pattern "\"a\"..\"b\"")
(test-parse :pattern "b\"a\"..")

; Reference patterns.
; rustc's parser accepts an obsolete range pattern after &.

(test-parse :pattern "&x")
(test-parse :pattern "&&x")
(test-parse :pattern "& &x")
(test-parse :pattern "&mut x")
(test-parse :pattern "&mut mut x")
(test-parse :pattern "&&mut x")
(test-parse :pattern "&(0..=5)")
(test-parse :pattern "&..")
(test-parse :pattern "&0...5")
(test-parse-fail :pattern "&0..=5")
(test-parse-fail :pattern "&0..")
(test-parse-fail :pattern "&..5")
(test-parse-fail :pattern "&'a x")

; Tuple, grouped, and slice patterns.
; (..) is a tuple pattern, and (|..) a grouped pattern.

(test-parse :pattern "()")
(test-parse :pattern "(x,)")
(test-parse :pattern "(x, y)")
(test-parse :pattern "(x, y,)")
(test-parse :pattern "(..)")
(test-parse :pattern "(..,)")
(test-parse :pattern "(x, ..)")
(test-parse :pattern "(x)")
(test-parse :pattern "(|x)")
(test-parse :pattern "(|..)")
(test-parse :pattern "(a | b)")
(test-parse :pattern "[]")
(test-parse :pattern "[x, .., y]")
(test-parse :pattern "[x @ .., y,]")
(test-parse :pattern "[a.., b]")
(test-parse-fail :pattern "(,)")
(test-parse-fail :pattern "[,]")

(assert-event
 (pattern-no-top-alt-case (parse-ok :pattern-no-top-alt "(..)") :tuple-pattern))

(assert-event
 (pattern-no-top-alt-case (parse-ok :pattern-no-top-alt "(|..)")
                          :grouped-pattern))

; Struct and tuple struct patterns.

(test-parse :pattern "S {}")
(test-parse :pattern "S { .. }")
(test-parse :pattern "S { x }")
(test-parse :pattern "S { x, }")
(test-parse :pattern "S { x, .. }")
(test-parse :pattern "S { ref mut x, y: Some(z), 0: w }")
(test-parse :pattern "S { #[a] x, #[b] y: A | B }")
(test-parse :pattern "a::S::<u8> { x }")
(test-parse :pattern "Self { .. }")
(test-parse :pattern "S()")
(test-parse :pattern "S(x, ..)")
(test-parse :pattern "S(x,)")
(test-parse :pattern "a::b::<u8>(x)")
(test-parse :pattern "self::A(x)")
(test-parse-fail :pattern "S { .., }")
(test-parse-fail :pattern "S { .., x }")
(test-parse-fail :pattern "S { #[a] .. }")
(test-parse-fail :pattern "S { , }")
(test-parse-fail :pattern "S { _ }")
(test-parse-fail :pattern "S { ... }")
(test-parse-fail :pattern "S { ref x: y }")
(test-parse-fail :pattern "<T>::A { }")
(test-parse-fail :pattern "<T>::A(x)")

; Fields of unstable features, which rustc's parser reads.

(test-parse-fail :pattern "S { mut ref x }")
(test-parse-fail :pattern "S { box x }")

; rustc's parser accepts a tuple index alone as a field,
; and a tuple index with no suffix or one of a few [SC27].

(test-parse :pattern "S { 0 }")
(test-parse :pattern "S { ref 0 }")
(test-parse :pattern "S { 0u32: x }")
(test-parse :pattern "S { 0x1: x }")
(test-parse :pattern "S { 00: x }")
(test-parse-fail :pattern "S { 0u8: x }")
(test-parse-fail :pattern "S { 0u8 }")

; Path patterns.
; One identifier is an identifier pattern [SC25].
; rustc's parser accepts the arguments of a function trait after ::.

(test-parse :pattern "::x")
(test-parse :pattern "a::b")
(test-parse :pattern "x::<u8>")
(test-parse :pattern "<T>::A")
(test-parse :pattern "<T as Tr>::A::B")
(test-parse :pattern "Self")
(test-parse :pattern "self")
(test-parse :pattern "crate")
(test-parse :pattern "super::A")
(test-parse :pattern "a::(b)")
(test-parse :pattern "a::(b)(c)")
(test-parse-fail :pattern "x<u8>")
(test-parse-fail :pattern "x::")
(test-parse-fail :pattern "x::*")

(assert-event
 (pattern-no-top-alt-case (parse-ok :pattern-no-top-alt "x")
                          :identifier-pattern))

; Macro invocations, whose path is read as a path in an expression.

(test-parse :pattern "m!()")
(test-parse :pattern "a::b!{x}")
(test-parse :pattern "a::<u8>!()")
(test-parse :pattern "deref!(x)")
(test-parse-fail :pattern "a<u8>!()")
(test-parse-fail :pattern "<T>::m!()")
(test-parse-fail :pattern "m!")

; Alternatives.

(test-parse :pattern "a | b")
(test-parse :pattern "|a | b")
(test-parse :pattern "| a")
(test-parse :pattern "0..=1 | 5..")
(test-parse :pattern-no-top-alt "(a | b)")
(test-parse-fail :pattern "a |")
(test-parse-fail :pattern "a || b")
(test-parse-fail :pattern "|| a")
(test-parse-fail :pattern-no-top-alt "a | b")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where an error is.

; The place of the error of the parser on the token trees of a string:
; the start and the end of its span, as offsets into the string;
; :end if the error is at the end of all the token trees;
; or :fail if the string is not token trees or the parser returns no error.

(defun error-place (kind string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) :fail)
       ((mv ast &) (parse-kind kind trees))
       ((unless (reserrp ast)) :fail)
       (info (parser-error->info ast))
       ((unless info) :fail)
       (span (parser-error-info->at info))
       ((unless span) :end))
    (cons (span->start span) (span->end span))))

(defmacro test-error-place (kind string place)
  `(assert-event (equal (error-place ,kind ,string) ',place)))

; An error at a token: the b, the ;, and the second comma.

(test-error-place :expression "f(a b)" (4 . 5))
(test-error-place :block "{ let x = ; }" (10 . 11))
(test-error-place :expression "x.f(a,, b)" (6 . 7))

; An error at the end of the contents of a group
; is at the closing delimiter of the group:
; in expressions and blocks,

(test-error-place :expression "f(a +)" (5 . 6))
(test-error-place :expression "a[]" (2 . 3))
(test-error-place :expression "[a; ]" (4 . 5))
(test-error-place :expression "S { a: }" (7 . 8))
(test-error-place :expression "match x { a => }" (15 . 16))
(test-error-place :expression "match x { a }" (12 . 13))
(test-error-place :block "{ a + }" (6 . 7))
(test-error-place :block "{ let }" (6 . 7))

; in a group within a group, where it is at the inner one's,

(test-error-place :block "{ f(g(1 +)) }" (9 . 10))

; in types, generic parameters, patterns, and attributes,

(test-error-place :type "[u8; ]" (5 . 6))
(test-error-place :type "(u8, &)" (6 . 7))
(test-error-place :type "fn(u8, x: )" (10 . 11))
(test-error-place :type "typeof()" (7 . 8))
(test-error-place :generic-params "<T: (?)>" (6 . 7))
(test-error-place :pattern "S { x: }" (7 . 8))
(test-error-place :pattern "(a, &)" (5 . 6))
(test-error-place :pattern "[a, &]" (5 . 6))
(test-error-place :pattern "S(a, &)" (6 . 7))
(test-error-place :outer-attribute "#[a = ]" (6 . 7))
(test-error-place :outer-attribute "#[unsafe()]" (9 . 10))

; and in items.

(test-error-place :crate "fn f() { a + }" (13 . 14))
(test-error-place :crate "fn f(x: ) {}" (8 . 9))
(test-error-place :crate "struct S { a: }" (14 . 15))
(test-error-place :crate "struct S(pub );" (13 . 14))
(test-error-place :crate "enum E { A = }" (13 . 14))
(test-error-place :crate "enum E { A { b: } }" (16 . 17))
(test-error-place :crate "enum E { A(pub) }" (14 . 15))
(test-error-place :crate "union U { a: }" (13 . 14))
(test-error-place :crate "mod m { fn }" (11 . 12))
(test-error-place :crate "trait T { fn f() }" (17 . 18))
(test-error-place :crate "impl T { const }" (15 . 16))
(test-error-place :crate "extern \"C\" { static }" (20 . 21))
(test-error-place :crate "use a::{b, c::};" (14 . 15))
(test-error-place :crate "pub(in ) fn f() {}" (7 . 8))
(test-error-place :crate "#![a = ]" (7 . 8))

; An error at the end of all the token trees has no span.

(test-error-place :expression "a +" :end)
(test-error-place :crate "fn f()" :end)
(test-error-place :crate "struct S" :end)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Trees that are not grammatical.
; Each is made from a tree that parses, by a change
; that the predicates of grammaticality reject;
; the test also checks that the parser does not return the changed tree
; from its token trees.

; A tuple type of one element without a comma is a parenthesized type,
; and a tuple type without elements has no comma.

(test-ungrammatical
 :type (change-tuple-type (parse-ok :type "(u8,)") :final-comma nil))

(test-ungrammatical
 :type (change-tuple-type (parse-ok :type "()") :final-comma t))

; A trait object type without dyn, with one bound and no final +,
; whose bound is a type path, a lifetime, or in parentheses.

(defun first-bound-only (ty)
  (b* ((bounds (trait-object-type->bounds ty)))
    (change-trait-object-type
     ty
     :bounds (change-type-param-bounds
              bounds
              :bounds (list (car (type-param-bounds->bounds bounds)))
              :final-plus nil))))

(test-ungrammatical :type (first-bound-only (parse-ok :type "Trait + Send")))
(test-ungrammatical :type (first-bound-only (parse-ok :type "'a + Send")))
(test-ungrammatical :type (first-bound-only (parse-ok :type "(Send) + Sync")))

; A use bound in parentheses that is not the first bound.

(test-ungrammatical
 :type (b* ((ty (parse-ok :type "(use<'a>) + Send"))
            (bounds (trait-object-type->bounds ty))
            (list (type-param-bounds->bounds bounds)))
         (change-trait-object-type
          ty
          :bounds (change-type-param-bounds
                   bounds
                   :bounds (list (cadr list) (car list))))))

; More than one bound after impl or dyn where + is not allowed.

(test-ungrammatical :type-no-bounds (parse-ok :type "impl A + B"))
(test-ungrammatical :type-no-bounds (parse-ok :type "dyn A + B"))

; A trait bound with both ? and for.

(test-ungrammatical
 :type (b* ((ty (parse-ok :type "?Sized + Send"))
            (for-ty (parse-ok :type "for<'a> T + U"))
            (for-lifetimes (trait-bound->for-lifetimes
                            (car (type-param-bounds->bounds
                                  (trait-object-type->bounds for-ty)))))
            (bounds (trait-object-type->bounds ty))
            (list (type-param-bounds->bounds bounds)))
         (change-trait-object-type
          ty
          :bounds (change-type-param-bounds
                   bounds
                   :bounds (cons (change-trait-bound
                                  (car list)
                                  :for-lifetimes for-lifetimes)
                                 (cdr list))))))

; A segment of a type path with :: and no arguments,
; and a segment that is $crate, which is not in source text.

(defun change-first-segment (ty segment)
  (b* ((path (type-type-path->path ty)))
    (type-type-path
     (change-type-path path
                       :segments (cons segment
                                       (cdr (type-path->segments path)))))))

(test-ungrammatical
 :type (b* ((ty (parse-ok :type "Foo::<u8>"))
            (seg (car (type-path->segments (type-type-path->path ty)))))
         (change-first-segment
          ty (change-type-path-segment seg :generic-args nil))))

(test-ungrammatical
 :type (b* ((ty (parse-ok :type "a::b"))
            (seg (car (type-path->segments (type-type-path->path ty)))))
         (change-first-segment
          ty (change-type-path-segment
              seg :ident (path-ident-segment-dollar-crate
                          (make-node-info :span (irr-span)))))))

; Bare function types: a comma without parameters,
; a parameter whose type is self, which is a self parameter,
; and a parameter whose pattern is not one of rustc's is_named_param.

(test-ungrammatical
 :type (change-bare-function-type (parse-ok :type "fn()") :final-comma t))

(test-ungrammatical
 :type (b* ((ty (parse-ok :type "fn(self::A)"))
            (param (car (bare-function-type->parameters ty)))
            (path-ty (function-param-type->type param))
            (path (type-type-path->path path-ty)))
         (change-bare-function-type
          ty
          :parameters
          (list (change-function-param-type
                 param
                 :type (type-type-path
                        (change-type-path
                         path
                         :segments (list (car (type-path->segments
                                               path))))))))))

(test-ungrammatical
 :type (b* ((ty (parse-ok :type "fn(x: u8)"))
            (param (car (bare-function-type->parameters ty))))
         (change-bare-function-type
          ty
          :parameters
          (list (change-function-param-pattern
                 param
                 :pattern (change-identifier-pattern
                           (function-param-pattern->pattern param)
                           :ref t))))))

; Where clauses: a comma without items,
; generic parameters after where,
; and a type that does not start as types do, without for [SC24].

(test-ungrammatical
 :where-clause (change-where-clause (parse-ok :where-clause "where")
                                    :final-comma t))

(test-ungrammatical
 :where-clause (b* ((clause (parse-ok :where-clause "where <T as Tr>::A: Copy"))
                    (item (car (where-clause->items clause)))
                    (ty (type-bound-where-clause-item->type item))
                    (qself (qualified-path-in-type->qualified-path-type ty)))
                 (change-where-clause
                  clause
                  :items (list (change-type-bound-where-clause-item
                                item
                                :type (change-qualified-path-in-type
                                       ty
                                       :qualified-path-type
                                       (change-qualified-path-type
                                        qself :trait nil)))))))

(test-ungrammatical
 :where-clause (b* ((clause (parse-ok :where-clause "where for<'b> use<'a>: Tr"))
                    (item (car (where-clause->items clause))))
                 (change-where-clause
                  clause
                  :items (list (change-type-bound-where-clause-item
                                item :for-lifetimes nil)))))

; A macro invocation in an expression
; whose path has arguments without :: before them.

(test-ungrammatical
 :expression (b* ((expr (parse-ok :expression "a::<u8>!()"))
                  (inv (expression-macro-invocation->invocation expr))
                  (path (macro-invocation->path inv))
                  (seg (car (type-path->segments path))))
               (change-expression-macro-invocation
                expr
                :invocation (change-macro-invocation
                             inv
                             :path (change-type-path
                                    path
                                    :segments (list (change-type-path-segment
                                                     seg :colons nil)))))))

; Expressions without the parentheses that rustc's parser needs
; to read them so [SC28]:
; an operand of lower precedence on the left or on the right,
; an assignment as the left operand of an assignment,
; a range or a comparison as a left operand,
; a unary operator or a cast as the operand of a postfix operator,
; a field expression as the function of a call,
; and return and a closure, which take the operator after them,
; as left operands.

(defun ungroup (expr)
  (if (expression-case expr :grouped-expression)
      (grouped-expression->expression expr)
    expr))

(defun ungroup-left (expr)
  (expression-case
   expr
   :arithmetic-or-logical-expression
   (change-arithmetic-or-logical-expression expr :left (ungroup expr.left))
   :comparison-expression
   (change-comparison-expression expr :left (ungroup expr.left))
   :assignment-expression
   (change-assignment-expression expr :left (ungroup expr.left))
   :range-expr (change-range-expr expr :lower (ungroup expr.lower))
   :field-expression
   (change-field-expression expr :expression (ungroup expr.expression))
   :call-expression
   (change-call-expression expr :function (ungroup expr.function))
   :index-expression
   (change-index-expression expr :expression (ungroup expr.expression))
   :otherwise expr))

(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(a + b) * c")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(x = y) = z")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(a..b) = c")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(a < b) < c")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(x..)..y")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(-x).f")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(x as u8).f")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(x.f)()")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(return 1) + 2")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(return) - 1")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(|x| x) + 1")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(..) - 1")))
(test-ungrammatical :expression
                    (ungroup-left (parse-ok :expression "(x.await)()")))

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "a * (b + c)")))
   (change-arithmetic-or-logical-expression
    expr
    :right (ungroup (arithmetic-or-logical-expression->right expr)))))

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "a - (b - c)")))
   (change-arithmetic-or-logical-expression
    expr
    :right (ungroup (arithmetic-or-logical-expression->right expr)))))

; Expressions with blocks that start a statement,
; without the parentheses that rustc's parser needs there [SC29]:
; the left operand of an operator, the function of a call,
; and the operand of an index,
; in the final operand of a block and in an expression statement.

(defun ungroup-final (block)
  (change-block-expression
   block
   :final-operand (ungroup-left (block-expression->final-operand block))))

(defun ungroup-first-statement (block)
  (b* ((stmts (block-expression->statements block))
       (stmt (car stmts)))
    (change-block-expression
     block
     :statements (cons (change-expression-statement
                        stmt
                        :expression (ungroup-left
                                     (expression-statement->expression stmt)))
                       (cdr stmts)))))

(test-ungrammatical :block (ungroup-final (parse-ok :block "{ (if x {}) - 1 }")))
(test-ungrammatical :block (ungroup-final (parse-ok :block "{ ({})(1) }")))
(test-ungrammatical :block (ungroup-final (parse-ok :block "{ ({})[0] }")))
(test-ungrammatical :block
                    (ungroup-first-statement
                     (parse-ok :block "{ (match x {}) - 1; }")))

; A macro invocation that rustc's parser reads as a statement there.

(test-ungrammatical :block
                    (ungroup-first-statement
                     (parse-ok :block "{ (m! {}) - 1; }")))

; An expression statement with a block and without a semicolon,
; followed by an empty statement, which rustc's parser takes as its
; semicolon; one without a block and without a semicolon, before the end;
; and a final operand with a block, which is an expression statement.

(test-ungrammatical
 :block
 (b* ((block (parse-ok :block "{ if x {}; }"))
      (stmt (car (block-expression->statements block))))
   (change-block-expression
    block
    :statements (list (change-expression-statement stmt :semicolon nil)
                      (make-statement-empty :info (make-node-info
                                                   :span (irr-span)))))))

(test-ungrammatical
 :block
 (b* ((block (parse-ok :block "{ x; y }"))
      (stmt (car (block-expression->statements block))))
   (change-block-expression
    block
    :statements (list (change-expression-statement stmt :semicolon nil)))))

(test-ungrammatical
 :block
 (b* ((block (parse-ok :block "{ if x {} }"))
      (stmt (car (block-expression->statements block))))
   (change-block-expression
    block
    :statements nil
    :final-operand (expression-statement->expression stmt))))

; A let chain without a let, whose text is an expression of &&.

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "if a && b {}"))
      (condition (conditions-expression->expression
                  (if-expression->conditions expr))))
   (change-if-expression
    expr
    :conditions (conditions-let-chain
                 (list (let-chain-condition-expression
                        (lazy-boolean-expression->left condition))
                       (let-chain-condition-expression
                        (lazy-boolean-expression->right condition)))))))

; A scrutinee of if let that is a lazy boolean expression,
; and the same in a let statement with else.

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "if let x = (a && b) {}"))
      (condition (car (conditions-let-chain->conditions
                       (if-expression->conditions expr)))))
   (change-if-expression
    expr
    :conditions (conditions-let-chain
                 (list (change-let-chain-condition-let
                        condition
                        :scrutinee (ungroup
                                    (let-chain-condition-let->scrutinee
                                     condition))))))))

(test-ungrammatical
 :block
 (b* ((block (parse-ok :block "{ let x = (a && b) else {}; }"))
      (stmt (car (block-expression->statements block))))
   (change-block-expression
    block
    :statements (list (change-let-statement
                       stmt
                       :expression (ungroup (let-statement->expression
                                             stmt)))))))

; A match arm without a comma after an expression without a block,
; other than the last arm.

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "match x { a => b, c => d }"))
      (arms (match-expression->arms expr)))
   (change-match-expression
    expr
    :arms (cons (change-match-arm (car arms) :comma nil) (cdr arms)))))

; Outer attributes on the branch after else.

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "if x {} else {}"))
      (attrs (expression-path-expression->attrs
              (parse-ok :expression "#[a] x"))))
   (change-if-expression
    expr
    :else (change-expression-block-expression (if-expression->else expr)
                                              :attrs attrs))))

; A tuple expression of one element without a comma,
; which is a grouped expression.

(test-ungrammatical
 :expression
 (change-tuple-expression (parse-ok :expression "(1,)") :final-comma nil))

; Outer attributes on an operator expression,
; which go on its leftmost operand.

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "#[a] x + y"))
      (left (arithmetic-or-logical-expression->left expr)))
   (change-arithmetic-or-logical-expression
    expr
    :attrs (expression-path-expression->attrs left)
    :left (change-expression-path-expression left :attrs nil))))

; Patterns: a path pattern that is one identifier,
; which is an identifier pattern,
; and a grouped pattern that is a rest pattern alone,
; which is a tuple pattern [SC25].

(test-ungrammatical
 :pattern-no-top-alt
 (b* ((pat (parse-ok :pattern-no-top-alt "a::b"))
      (path (path-expression-path-in-expression->path
             (path-pattern->path pat))))
   (path-pattern
    (path-expression-path-in-expression
     (change-path-in-expression
      path
      :segments (list (car (path-in-expression->segments path))))))))

(test-ungrammatical
 :pattern-no-top-alt
 (b* ((pat (parse-ok :pattern-no-top-alt "(..)")))
   (make-grouped-pattern :info (tuple-pattern->info pat)
                         :pattern (car (tuple-pattern->items pat)))))

; A tuple pattern of one item without a comma, which is a grouped pattern.

(test-ungrammatical
 :pattern-no-top-alt
 (change-tuple-pattern (parse-ok :pattern-no-top-alt "(x,)")
                       :final-comma nil))

; A reference pattern whose pattern is a range pattern,
; other than an obsolete one.

(test-ungrammatical
 :pattern-no-top-alt
 (change-reference-pattern (parse-ok :pattern-no-top-alt "&0...5")
                           :pattern (parse-ok :pattern-no-top-alt "0..=5")))

; A struct pattern with a comma after its last field and ..

(test-ungrammatical
 :pattern-no-top-alt
 (change-struct-pattern (parse-ok :pattern-no-top-alt "S { x, .. }")
                        :final-comma t))

; A label that is 'static, and one that is '_ [SC23]:
; of a loop, of a block, of break, and of continue.

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "'a: loop {}")))
   (change-infinite-loop-expression
    expr
    :label (change-lifetime (infinite-loop-expression->label expr)
                            :name "static"))))

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "'a: {}")))
   (change-label-block-expression
    expr
    :label (change-lifetime (label-block-expression->label expr)
                            :name "_"))))

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "break 'a 1")))
   (change-break-expression
    expr
    :label (change-lifetime (break-expression->label expr)
                            :name "static"))))

(test-ungrammatical
 :expression
 (b* ((expr (parse-ok :expression "continue 'a")))
   (change-continue-expression
    expr
    :label (change-lifetime (continue-expression->label expr)
                            :name "_"))))

; A tuple index with a suffix that rustc's parser rejects [SC27],
; and a literal pattern that is a number with an invalid suffix [SC26].

(test-ungrammatical
 :pattern-no-top-alt
 (b* ((pat (parse-ok :pattern-no-top-alt "S { 0: x }"))
      (field (car (struct-pattern->fields pat)))
      (index (struct-pattern-field-tuple-index->index field)))
   (change-struct-pattern
    pat
    :fields (list (change-struct-pattern-field-tuple-index
                   field
                   :index (change-tuple-index
                           index
                           :literal (lit-int
                                     (change-int-lit
                                      (lit-int->int
                                       (tuple-index->literal index))
                                      :suffix "u8"))))))))

(test-ungrammatical
 :pattern-no-top-alt
 (b* ((pat (parse-ok :pattern-no-top-alt "1"))
      (lit (literal-lit->lit (literal-pattern->literal pat))))
   (change-literal-pattern
    pat
    :literal (literal-lit
              (lit-int (change-int-lit (lit-int->int lit) :suffix "foo"))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Generated types.
; Types made from a few atoms, bounds, and constructors, to two levels,
; are grammatical exactly when the parser returns them from their tokens,
; in a place where a type may have bounds and in one where it may not.
; Most of them are not grammatical.
; The constructors include those whose last part is a type
; where + is not allowed
; (the output of a function trait, the type after & and after *,
; the return type of a bare function type),
; also as the first bound of a trait object with a bound after it,
; and the generic arguments, paths, and parameters that hold a type,
; which exercises the side conditions on what follows a construct.

(defun gen-info () (make-node-info :span (irr-span)))

(defun gen-type (s)
  (b* ((ty (parse-ok :type s)))
    (if (eq ty :fail)
        (er hard 'gen-type "The type ~x0 does not pass the checks." s)
      ty)))

(defun gen-first-segment (s)
  (car (type-path->segments (type-type-path->path (gen-type s)))))

(defun gen-bound (s)
  ;; The first bound of the trait object dyn s + Send.
  (car (type-param-bounds->bounds
        (trait-object-type->bounds
         (gen-type (concatenate 'string "dyn " s " + Send"))))))

(defun gen-atoms ()
  (list (gen-type "u8") (gen-type "!") (gen-type "_") (gen-type "()")
        (gen-type "T::A") (gen-type "Self") (gen-type "self::A")))

(defun gen-basic-bounds ()
  (list (gen-bound "Tr") (gen-bound "?Sized") (gen-bound "for<'a> Tr")
        (gen-bound "(Tr)") (gen-bound "use<'a>") (gen-bound "'a")
        (car (type-param-bounds->bounds
              (trait-object-type->bounds (gen-type "(use<'a>) + Send"))))))

(defun gen-singletons (bounds)
  (if (endp bounds)
      nil
    (cons (list (car bounds)) (gen-singletons (cdr bounds)))))

(defun gen-pairs-with (b bounds)
  (if (endp bounds)
      nil
    (cons (list b (car bounds)) (gen-pairs-with b (cdr bounds)))))

(defun gen-pairs (bs all)
  (if (endp bs)
      nil
    (append (gen-pairs-with (car bs) all) (gen-pairs (cdr bs) all))))

(defun gen-bounds-variants (lists)
  (if (endp lists)
      nil
    (list* (make-type-param-bounds :bounds (car lists) :final-plus nil)
           (make-type-param-bounds :bounds (car lists) :final-plus t)
           (gen-bounds-variants (cdr lists)))))

(defun gen-bound-lists (bounds)
  ;; Lists of zero, one, and two of the bounds,
  ;; each without and with a final +.
  (b* ((lists (append (list nil)
                      (gen-singletons bounds)
                      (gen-pairs bounds bounds))))
    (gen-bounds-variants lists)))

(defun gen-trait-objects (bs)
  (if (endp bs)
      nil
    (list* (make-impl-trait-type :info (gen-info) :bounds (car bs))
           (make-trait-object-type :info (gen-info) :dyn t :bounds (car bs))
           (make-trait-object-type :info (gen-info) :dyn nil :bounds (car bs))
           (gen-trait-objects (cdr bs)))))

(defun gen-no-qualifiers ()
  (make-function-type-qualifiers :safety nil :extern nil :abi nil))

(defun gen-references (x)
  (b* ((a (make-lifetime :info (gen-info) :name "a" :raw nil :spelling "a")))
    (list
     (make-reference-type :info (gen-info) :and-and nil
                          :lifetime nil :mut nil :type x)
     (make-reference-type :info (gen-info) :and-and nil
                          :lifetime nil :mut t :type x)
     (make-reference-type :info (gen-info) :and-and nil
                          :lifetime a :mut nil :type x)
     (make-reference-type :info (gen-info) :and-and nil
                          :lifetime a :mut t :type x)
     (make-reference-type :info (gen-info) :and-and t
                          :lifetime nil :mut nil :type x)
     (make-reference-type :info (gen-info) :and-and t
                          :lifetime nil :mut t :type x)
     (make-reference-type :info (gen-info) :and-and t
                          :lifetime a :mut nil :type x)
     (make-reference-type :info (gen-info) :and-and t
                          :lifetime a :mut t :type x))))

(defun gen-wrap (x)
  ;; Each type constructor applied to the type x.
  (append
   (list
    (make-parenthesized-type :info (gen-info) :type x)
    (make-tuple-type :info (gen-info) :elements (list x) :final-comma nil)
    (make-tuple-type :info (gen-info) :elements (list x) :final-comma t)
    (make-raw-pointer-type :info (gen-info) :mut nil :type x)
    (make-raw-pointer-type :info (gen-info) :mut t :type x)
    (make-slice-type :info (gen-info) :type x)
    (make-bare-function-type
     :info (gen-info) :for-lifetimes nil :qualifiers (gen-no-qualifiers)
     :self-param nil :parameters nil :final-comma nil :return-type x)
    (make-bare-function-type
     :info (gen-info) :for-lifetimes nil :qualifiers (gen-no-qualifiers)
     :self-param nil
     :parameters (list (make-function-param-type :info (gen-info)
                                                 :attrs nil
                                                 :type x))
     :final-comma nil :return-type nil)
    (make-qualified-path-in-type
     :info (gen-info)
     :qualified-path-type (make-qualified-path-type :info (gen-info)
                                                    :type x
                                                    :trait nil)
     :segments (list (gen-first-segment "A"))))
   (gen-references x)))

(defun gen-wrap-list (types)
  (if (endp types)
      nil
    (append (gen-wrap (car types)) (gen-wrap-list (cdr types)))))

(defun gen-fn-output-bound (x)
  ;; The bound Fn() -> x.
  (b* ((b (gen-bound "Fn() -> u8"))
       (path (trait-bound->path b))
       (seg (car (type-path->segments path)))
       (fn (type-path-segment->type-path-fn seg)))
    (change-trait-bound
     b :path (change-type-path
              path :segments (list (change-type-path-segment
                                    seg :type-path-fn
                                    (change-type-path-fn fn :output x)))))))

(defun gen-one-arg-path (arg final-comma)
  ;; Foo<arg>, with a comma after the argument or not.
  (b* ((seg (gen-first-segment "Foo<u8>"))
       (args (type-path-segment->generic-args seg)))
    (type-type-path
     (make-type-path :info (gen-info) :leading-colons nil
                     :segments (list (change-type-path-segment
                                      seg :generic-args
                                      (change-generic-args
                                       args
                                       :args (list arg)
                                       :final-comma final-comma)))))))

(defun gen-holders (x)
  ;; Trait objects whose first bound is Fn() -> x,
  ;; and the generic arguments, paths, and parameters that hold x.
  (b* ((fb (gen-fn-output-bound x))
       (send (gen-bound "Send"))
       (fn-seg (gen-first-segment "Fn() -> u8"))
       (fn (type-path-segment->type-path-fn fn-seg)))
    (append
     (gen-trait-objects
      (list (make-type-param-bounds :bounds (list fb send) :final-plus nil)
            (make-type-param-bounds :bounds (list fb) :final-plus t)
            (make-type-param-bounds :bounds (list fb) :final-plus nil)))
     (list
      (gen-one-arg-path (generic-arg-type x) nil)
      (gen-one-arg-path (generic-arg-type x) t)
      (gen-one-arg-path (make-generic-args-binding
                         :info (gen-info)
                         :segment (gen-first-segment "A")
                         :type x)
                        nil)
      ;; Fn() -> x::b, a path whose first segment has an output.
      (type-type-path
       (make-type-path :info (gen-info) :leading-colons nil
                       :segments (list (change-type-path-segment
                                        fn-seg :type-path-fn
                                        (change-type-path-fn fn :output x))
                                       (gen-first-segment "b"))))
      (make-qualified-path-in-type
       :info (gen-info)
       :qualified-path-type (make-qualified-path-type
                             :info (gen-info)
                             :type x
                             :trait (type-type-path->path (gen-type "Tr")))
       :segments (list (gen-first-segment "A")))
      (make-bare-function-type
       :info (gen-info) :for-lifetimes nil :qualifiers (gen-no-qualifiers)
       :self-param nil
       :parameters (list (change-function-param-pattern
                          (car (bare-function-type->parameters
                                (gen-type "fn(p: u8)")))
                          :type x))
       :final-comma nil :return-type nil)
      (make-bare-function-type
       :info (gen-info) :for-lifetimes nil :qualifiers (gen-no-qualifiers)
       :self-param (make-typed-self :info (gen-info) :attrs nil :mut nil
                                    :type x)
       :parameters nil :final-comma nil :return-type nil)))))

(defun gen-holders-list (types)
  (if (endp types)
      nil
    (append (gen-holders (car types)) (gen-holders-list (cdr types)))))

(defun gen-types ()
  ;; The types of the first level, made from the atoms and the bounds,
  ;; and those of the second level, made from those of the first.
  (b* ((level1 (append (gen-wrap-list (gen-atoms))
                       (gen-trait-objects (gen-bound-lists
                                           (gen-basic-bounds))))))
    (append level1
            (gen-wrap-list level1)
            (gen-holders-list level1))))

(defun gen-mismatches (types acc)
  ;; The types and places where grammaticality and reparsing disagree.
  (if (endp types)
      acc
    (b* ((x (car types))
         (acc (if (equal (kind-grammaticalp :type x) (reparses-p :type x))
                  acc
                (cons (list :type x) acc)))
         (acc (if (equal (kind-grammaticalp :type-no-bounds x)
                         (reparses-p :type-no-bounds x))
                  acc
                (cons (list :type-no-bounds x) acc))))
      (gen-mismatches (cdr types) acc))))

(defun gen-derivation-failures (types acc)
  ;; The grammatical types and places whose derivations are not right.
  (if (endp types)
      acc
    (b* ((x (car types))
         (acc (if (and (kind-grammaticalp :type x)
                       (not (derivation-ok-p :type x)))
                  (cons (list :type x) acc)
                acc))
         (acc (if (and (kind-grammaticalp :type-no-bounds x)
                       (not (derivation-ok-p :type-no-bounds x)))
                  (cons (list :type-no-bounds x) acc)
                acc)))
      (gen-derivation-failures (cdr types) acc))))

; The two functions above recur once for each generated type.
; GCL runs the functions of the book that it certifies interpreted
; until they are compiled, and a recursion of that depth exhausts its stacks:
; (comp t) compiles them (on the Lisps that compile every definition,
; it does nothing).

(comp t)

(assert-event (> (len (gen-types)) 15000))

(assert-event (null (gen-mismatches (gen-types) nil)))

; The derivation of every grammatical generated type matches the grammar.

(assert-event (null (gen-derivation-failures (gen-types) nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Gluing, and the token trees that a tree holds.

; Whether the token trees of the tree that a string parses to
; glue to the token trees of another string.

(defun glues-to-p (kind string1 string2)
  (b* (((mv ast ast-trees &) (parse-string kind string1))
       ((when (eq ast :fail)) :fail)
       (trees2 (trees string2))
       ((when (reserrp trees2)) :fail))
    (marked-token-tree-list-glues-p ast-trees trees2)))

(defmacro test-glues (kind string1 string2)
  `(assert-event (equal (glues-to-p ,kind ,string1 ,string2) t)))

(defmacro test-not-glues (kind string1 string2)
  `(assert-event (equal (glues-to-p ,kind ,string1 ,string2) nil)))

; The tokens that the syntax makes glue:
; the tree is the same whether two of them are written as one token or not.

(test-glues :type "Vec<Vec<u8> >" "Vec<Vec<u8>>")
(test-glues :type "Vec<Vec<u8>>" "Vec<Vec<u8> >")
(test-glues :expression "t.0 .1" "t.0.1")
(test-glues :expression "t.0.1" "t.0 .1")
(test-glues :expression "(a as Vec<Vec<u8> >)" "(a as Vec<Vec<u8>>)")
(test-glues :expression "|x| |y| y" "|x|| y| y")

; Other tokens do not.

(test-not-glues :type "Vec<Vec<u8>>" "Vec<Vec<u16>>")
(test-not-glues :expression "a + b" "a + b + c")
(test-not-glues :expression "(a)" "[a]")

; The token trees that a tree holds are those of the text:
; the argument of a macro invocation, in each place of an invocation,
; the body of a macro definition, and the input of an attribute.
; In them one token is not two, nor two tokens one.

(test-glues :expression "m!(a >> b)" "m!(a >> b)")
(test-glues :expression "m!(a > > b)" "m!( a > > b )")
(test-not-glues :expression "m!(a > > b)" "m!(a >> b)")
(test-not-glues :expression "m!(a >> b)" "m!(a > > b)")
(test-not-glues :expression "m!(0 . 1)" "m!(0.1)")
(test-not-glues :expression "m!(0.1)" "m!(0 . 1)")
(test-not-glues :expression "m!(a, (b > > c))" "m!(a, (b >> c))")
(test-not-glues :expression "m!(a | | b)" "m!(a || b)")
(test-not-glues :type "m![A<B<C> >]" "m![A<B<C>>]")
(test-not-glues :pattern "m!{a > = b}" "m!{a >= b}")
(test-not-glues :crate "m!(a > > b);" "m!(a >> b);")
(test-not-glues :crate "fn f() { m!(a > > b); }" "fn f() { m!(a >> b); }")
(test-not-glues :crate
                "macro_rules! m { ($x:expr) => { $x > > 1 }; }"
                "macro_rules! m { ($x:expr) => { $x >> 1 }; }")
(test-not-glues :crate
                "#[a(b > > c)] fn f() {}"
                "#[a(b >> c)] fn f() {}")
(test-not-glues :crate
                "#![a(b > > c)]"
                "#![a(b >> c)]")

; The other input of an attribute is an expression, which is parsed:
; its tokens glue.

(test-glues :crate
            "#[a = b::<Vec<u8> >()] fn f() {}"
            "#[a = b::<Vec<u8>>()] fn f() {}")

; Next to a held token tree, the tokens that the syntax makes still glue.

(test-glues :crate
            "type T = Vec<Vec<u8> >; m!(a > > b);"
            "type T = Vec<Vec<u8>>; m!(a > > b);")
(test-not-glues :crate
                "type T = Vec<Vec<u8> >; m!(a > > b);"
                "type T = Vec<Vec<u8>>; m!(a >> b);")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The span of a node starts after its outer attributes,
; which are nodes with spans of their own (see node-info):
; the start and the end of the span of a node, and of an attribute.

(defun span-of (info)
  (b* ((span (node-info->span info)))
    (list (span->start span) (span->end span))))

(defun attribute-span-of (attr)
  (span-of (attribute-case attr
                           :inner-attribute attr.info
                           :outer-attribute attr.info
                           :doc-comment attr.info)))

; An item, and a parameter of a function.

(assert-event
 (b* ((crate (parse-ok :crate "#[a] fn f(#[b] x: u8) {}"))
      (fn (car (crate->items crate)))
      (param (car (function->parameters fn))))
   (and (equal (span-of (function->info fn)) '(5 24))
        (equal (attribute-span-of (car (function->attrs fn))) '(0 4))
        (equal (span-of (function-param-pattern->info param)) '(15 20))
        (equal (attribute-span-of (car (function-param-pattern->attrs param)))
               '(10 14)))))

; A field with a doc comment.

(assert-event
 (b* ((crate (parse-ok :crate "struct S { /// d
 x: u8 }"))
      (field (car (struct-struct->fields (car (crate->items crate))))))
   (and (equal (span-of (struct-field->info field)) '(18 23))
        (equal (attribute-span-of (car (struct-field->attrs field)))
               '(11 16)))))

; A let statement.

(assert-event
 (b* ((block (parse-ok :block "{ #[a] let x = 1; }"))
      (stmt (car (block-expression->statements block))))
   (equal (span-of (let-statement->info stmt)) '(7 17))))

; An expression, a match arm, and a parameter of a closure.

(assert-event
 (b* ((expr (parse-ok :expression "#[a] x")))
   (expression-case expr
                    :path-expression (equal (span-of expr.info) '(5 6))
                    :otherwise nil)))

(assert-event
 (b* ((expr (parse-ok :expression "match x { #[a] _ => 0 }")))
   (expression-case expr
                    :match-expression (equal (span-of (match-arm->info
                                                       (car expr.arms)))
                                             '(15 21))
                    :otherwise nil)))

(assert-event
 (b* ((expr (parse-ok :expression "|#[a] x| x")))
   (expression-case expr
                    :closure-expression (equal (span-of (closure-param->info
                                                         (car expr.parameters)))
                                               '(6 7))
                    :otherwise nil)))
