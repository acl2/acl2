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
(include-book "../parser")

; Tests of the parser, on the token trees of source text.
; A test that a construct parses checks that the parser uses all the trees,
; and that the tokens of the abstract syntax tree glue to the trees
; (see token-gluing in abstract-syntax-tokens.lisp),
; which is the soundness that the parser is to be proved to have.
; A test that a construct does not parse checks that
; the parser returns an error or leaves some trees.
; Some tests also check the shape of the tree.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The token trees of a string, or an error.

(define trees ((string stringp))
  (b* ((tokens (tokenize-rust-from-string string (rust::edition-2024)))
       ((when (reserrp tokens)) tokens))
    (build-token-trees tokens))
  :guard-hints
  (("Goal" :in-theory (enable token+span-listp-when-result-not-error))))

; The result of a parsing function on the token trees of a string,
; with the token trees of the result,
; or :fail if the string is not token trees,
; the parser returns an error, or it leaves some trees.

(defun parse-string (kind string)
  (b* ((trees (trees string))
       ((when (reserrp trees)) (mv :fail nil nil))
       ((mv ast ast-trees rest)
        (case kind
          (:type
           (b* (((mv ast & rest) (parse-type t trees)))
             (mv ast (and (not (reserrp ast)) (type-token-trees ast)) rest)))
          (:type-no-bounds
           (b* (((mv ast & rest) (parse-type nil trees)))
             (mv ast (and (not (reserrp ast)) (type-token-trees ast)) rest)))
          (:generic-params
           (b* (((mv ast & rest) (parse-generic-params trees)))
             (mv ast
                 (and (not (reserrp ast)) (generic-params-token-trees ast))
                 rest)))
          (:where-clause
           (b* (((mv ast & rest) (parse-where-clause trees)))
             (mv ast
                 (and (not (reserrp ast)) (where-clause-token-trees ast))
                 rest)))
          (:outer-attribute
           (b* (((mv ast & rest) (parse-outer-attribute trees)))
             (mv ast
                 (and (not (reserrp ast)) (attribute-token-trees ast))
                 rest)))
          (:inner-attribute
           (b* (((mv ast & rest) (parse-inner-attribute trees)))
             (mv ast
                 (and (not (reserrp ast)) (attribute-token-trees ast))
                 rest)))
          (:expression
           (b* (((mv ast & rest) (parse-expression trees)))
             (mv ast
                 (and (not (reserrp ast)) (expression-token-trees ast))
                 rest)))
          (otherwise (mv :fail nil nil))))
       ((when (or (eq ast :fail) (reserrp ast) (consp rest)))
        (mv :fail nil nil)))
    (mv ast ast-trees trees)))

; The abstract syntax tree of a string,
; if it parses and its tokens glue to the trees of the string;
; :fail otherwise.

(defun parse-ok (kind string)
  (b* (((mv ast ast-trees trees) (parse-string kind string))
       ((when (eq ast :fail)) :fail)
       ((unless (token-tree-list-glues-p ast-trees trees)) :fail))
    ast))

(defmacro test-parse (kind string)
  `(assert-event (not (eq (parse-ok ,kind ,string) :fail))))

(defmacro test-parse-fail (kind string)
  `(assert-event (b* (((mv ast & &) (parse-string ,kind ,string)))
                   (eq ast :fail))))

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

; A <= after a type path does not start generic arguments.

(test-parse-fail :type "T<=")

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
; literals, paths, macro invocations, and blocks without statements.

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
