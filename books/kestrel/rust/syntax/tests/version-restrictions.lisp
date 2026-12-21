; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../parser-entry-points")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the constructs that a version of Rust, in an edition,
; does not allow: for each construct, texts with it and without it.
; What is allowed and not here is what rustc 1.87.0 and 1.100.0 do
; with the same text in an item with the attribute #[cfg(any())].
; The errors that the entry points report are tested with them.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The descriptions of a list of constructs.

(defun descriptions (constructs)
  (if (endp constructs)
      nil
    (cons (restricted-construct->description (car constructs))
          (descriptions (cdr constructs)))))

; The descriptions of the constructs that a version, in an edition,
; does not allow in the crate of a text, which is parsed in that edition;
; or :fail if the text does not parse.
; The crate is the one that the parser returns,
; without the checks of the entry points.

(defun restricted (string edition version)
  (b* ((unit (source-unit-from-bytes (acl2::string=>nats string)
                                     edition
                                     version
                                     "t"))
       ((when (reserrp unit)) :fail)
       (trees (source-unit-token-trees unit))
       ((when (reserrp trees)) :fail)
       (crate (parse-crate trees))
       ((when (reserrp crate)) :fail))
    (descriptions (crate-version-restrictions crate
                                              version
                                              edition
                                              (source-unit-tokens unit)))))

; The descriptions in rustc 1.87.0, the same in both editions,
; and in rustc 1.100.0, in the edition 2021 and in the edition 2024.

(defmacro test-restricted (string in-1.87.0 in-1.100.0-2021 in-1.100.0-2024)
  `(assert-event
    (and (equal (restricted ,string (rust::edition-2021) (rust::version-1.87.0))
                ,in-1.87.0)
         (equal (restricted ,string (rust::edition-2024) (rust::version-1.87.0))
                ,in-1.87.0)
         (equal (restricted ,string (rust::edition-2021) (rust::version-1.100.0))
                ,in-1.100.0-2021)
         (equal (restricted ,string (rust::edition-2024) (rust::version-1.100.0))
                ,in-1.100.0-2024))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Let chains.

; A let chain of more than one condition in the conditions of if and while,
; which rustc 1.100.0 allows in the edition 2024 only.

(test-restricted "fn f() { if let x = a && b {} }"
                 '("a let chain of more than one condition")
                 '("a let chain of more than one condition")
                 nil)
(test-restricted "fn f() { while a && let x = b {} }"
                 '("a let chain of more than one condition")
                 '("a let chain of more than one condition")
                 nil)

; A let chain of one condition, and an expression with &&.

(test-restricted "fn f() { if let x = a {} }" nil nil nil)
(test-restricted "fn f() { while let x = a {} }" nil nil nil)
(test-restricted "fn f() { if a && b {} }" nil nil nil)

; A let chain in a guard, of one condition or more,
; which rustc 1.100.0 allows in both editions.

(test-restricted "fn f() { match x { _ if let y = z => {} } }"
                 '("a let in a guard")
                 nil
                 nil)
(test-restricted "fn f() { match x { _ if let y = z && w => {} } }"
                 '("a let in a guard")
                 nil
                 nil)
(test-restricted "fn f() { match x { _ if y => {} } }" nil nil nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The constructs that rustc 1.100.0 does not allow.

; unsafe and ! on an inherent implementation, and not on a trait one.

(test-restricted "unsafe impl S {}"
                 nil
                 '("unsafe or ! on an inherent implementation")
                 '("unsafe or ! on an inherent implementation"))
(test-restricted "impl !S {}"
                 nil
                 '("unsafe or ! on an inherent implementation")
                 '("unsafe or ! on an inherent implementation"))
(test-restricted "unsafe impl Tr for S {}" nil nil nil)
(test-restricted "impl !Tr for S {}" nil nil nil)

; A suffix on a tuple index, in a field expression and in a struct field.

(test-restricted "fn f() { x.0u32; }"
                 nil
                 '("a suffix on a tuple index")
                 '("a suffix on a tuple index"))
(test-restricted "fn f() { S { 0usize: x }; }"
                 nil
                 '("a suffix on a tuple index")
                 '("a suffix on a tuple index"))
(test-restricted "fn f() { x.0; S { 0: x }; }" nil nil nil)

; A tuple index as the shorthand of a field of a struct pattern.

(test-restricted "fn f() { let S { 0 } = x; }"
                 nil
                 '("a tuple index as the shorthand of a field")
                 '("a tuple index as the shorthand of a field"))
(test-restricted "fn f() { let S { 0: y } = x; }" nil nil nil)

; An equality in a where clause.

(test-restricted "fn f() where T = U {}"
                 nil
                 '("an equality in a where clause")
                 '("an equality in a where clause"))
(test-restricted "fn f() where T == U {}"
                 nil
                 '("an equality in a where clause")
                 '("an equality in a where clause"))

; A typeof type.

(test-restricted "type T = typeof(x);"
                 nil
                 '("a typeof type")
                 '("a typeof type"))

; A parameter ... without a pattern, in a function
; that is not an item of an extern block, with a body or without one;
; not in an item of an extern block, with a body or without one,
; and not with a pattern.

(test-restricted "fn f(...) {}"
                 nil
                 '("a parameter ... without a pattern")
                 '("a parameter ... without a pattern"))
(test-restricted "fn f(x: u8, ...);"
                 nil
                 '("a parameter ... without a pattern")
                 '("a parameter ... without a pattern"))
(test-restricted "trait T { fn f(...); }"
                 nil
                 '("a parameter ... without a pattern")
                 '("a parameter ... without a pattern"))
(test-restricted "impl S { fn f(...) {} }"
                 nil
                 '("a parameter ... without a pattern")
                 '("a parameter ... without a pattern"))
(test-restricted "extern \"C\" { fn f(x: u8, ...); }" nil nil nil)
(test-restricted "extern \"C\" { fn f(x: u8, ...) {} }" nil nil nil)
(test-restricted "unsafe extern \"C\" fn f(x: u8, y: ...) {}" nil nil nil)
(test-restricted "type T = fn(u8, ...);" nil nil nil)

; A function in a block in an item of an extern block is not foreign.

(test-restricted "extern \"C\" { static X: [u8; { fn g(...) {} 0 }]; }"
                 nil
                 '("a parameter ... without a pattern")
                 '("a parameter ... without a pattern"))

; An argument of a function trait that rustc 1.100.0 reads
; as a self parameter: self, a reference to self, a raw pointer to self.

(test-restricted "type T = F(self);"
                 nil
                 '("a self parameter in the arguments of a function trait")
                 '("a self parameter in the arguments of a function trait"))
(test-restricted "type T = F(&self);"
                 nil
                 '("a self parameter in the arguments of a function trait")
                 '("a self parameter in the arguments of a function trait"))
(test-restricted "type T = F(u8, &'a mut self) -> u8;"
                 nil
                 '("a self parameter in the arguments of a function trait")
                 '("a self parameter in the arguments of a function trait"))
(test-restricted "type T = F(*const self);"
                 nil
                 '("a self parameter in the arguments of a function trait")
                 '("a self parameter in the arguments of a function trait"))

; Not two &, a path that starts with self, or Self.

(test-restricted "type T = F(&&self);" nil nil nil)
(test-restricted "type T = F(self::A);" nil nil nil)
(test-restricted "type T = F(Self, &Self);" nil nil nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The constructs that rustc 1.87.0 does not allow.

; A right brace before else that rustc 1.87.0 finds
; through the parentheses of a bound.

(test-restricted "fn f() { let x = y as dyn (F() -> m! {}) else {}; }"
                 '("a right brace before else in the parentheses of a bound")
                 nil
                 nil)
(test-restricted "fn f() { let x = y as dyn (F() -> u8) else {}; }"
                 nil
                 nil
                 nil)

; An impl trait type whose only bound is a lifetime,
; followed by a keyword; not by another token.

(test-restricted "fn f() -> impl 'a where T: Copy {}"
                 '("a keyword or _ after impl and a lifetime")
                 nil
                 nil)
(test-restricted "type T = <impl 'a as Tr>::A;"
                 '("a keyword or _ after impl and a lifetime")
                 nil
                 nil)
(test-restricted "fn f(x: impl 'a) {}" nil nil nil)
(test-restricted "fn f() -> impl 'a + Send where T: Copy {}" nil nil nil)
(test-restricted "fn f() -> impl Send + 'a where T: Copy {}" nil nil nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The token trees of a macro invocation and of an attribute are not checked.

(test-restricted "m!(unsafe impl S {});" nil nil nil)
(test-restricted "#[a(x.0u32)] fn f() {}" nil nil nil)

; The constructs are in the order of the components of each node:
; the parameters of a function are looked at before their types.
; The entry points report the first one in the text.

(test-restricted "fn f(x: typeof(a), ...) {}"
                 nil
                 '("a parameter ... without a pattern" "a typeof type")
                 '("a parameter ... without a pattern" "a typeof type"))
