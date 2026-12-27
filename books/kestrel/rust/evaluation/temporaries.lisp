; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "operations")
(include-book "../editions")
(include-book "../versions")
(include-book "../types/typing")

(include-book "centaur/fty/baselists" :dir :system)

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/omaps/delete" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ temporaries
  :parents (dynamic-semantics)
  :short "How long locals and temporaries live."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each allocation for a local or a temporary belongs to a scope,
     and is freed when its scope ends, in whatever way it ends ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/destructors.html"
                 "Reference: Destructors")
    "].
     The state of an evaluation has the stack of the scopes that are open
     (see @(tsee eval-state)).
     No value of R0 has a destructor,
     so a program that rustc accepts does the same whatever the scopes are;
     but a scope that ends too soon would make undefined behavior
     of a valid program.")
   (xdoc::p
    "A value expression that is used as a place,
     such as the operand of a borrow or the scrutinee of a @('match'),
     is put in a temporary.
     It lives until the end of the innermost of these
     that the expression is in:")
   (xdoc::ul
    (xdoc::li "a statement, or the body of a function;")
    (xdoc::li "the body of a loop, for one iteration of it,
               with the condition of a @('while') that is a @('let');")
    (xdoc::li "a branch of an @('if');")
    (xdoc::li "the condition of an @('if') or a @('while')
               that is not a @('let');")
    (xdoc::li "an arm of a @('match'), and the guard of an arm;")
    (xdoc::li "an operand of @('&&') or @('||');")
    (xdoc::li "in the edition 2024, the tail of a block,
               and an @('if') whose condition is a @('let'),
               without its @('else')
               (see @(tsee temporaries-end-early-p))."))
   (xdoc::p
    "There are two exceptions.
     Some temporaries of a @('let') live as long as its locals
     (see @(tsee extension)).
     And a temporary for a constant is never freed
     (see @(see promotion))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deflist scope-list
  :short "Fixtype of lists of scopes, each the allocations that it frees."
  :elt-type acl2::nat-list
  :true-listp t
  :elementp-of-nil t
  :pred scope-listp)

(fty::defprod eval-state
  :short "Fixtype of the states of evaluation."
  :long
  (xdoc::topstring
   (xdoc::p
    "A state has the memory
     and the stack of the scopes that are open, the innermost first.
     A scope is named by its number,
     which is the number of the scopes that it is in,
     so 0 is that of the outermost."))
  ((memory memory)
   (scopes scope-list))
  :pred eval-statep)

(fty::defprod extension
  :short "Fixtype of the ways in which a @('let')
          extends the temporaries of an expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "Some temporaries in the initializer of a @('let')
     live until the end of the scope of its locals,
     instead of the end of the statement ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/destructors.html"
                 "Reference: Destructors, Temporary lifetime extension")
    "].
     An expression in the initializer has
     the number of the scope of the locals,
     whether it is an extending expression,
     whose value becomes a part of the value of the @('let'),
     so that what it borrows is extended;
     and whether its own temporary, if it has one, is extended.
     The initializer is an extending expression,
     and its temporary is extended if the pattern of the @('let')
     binds a part of it by reference (see @(tsee pattern-extending-p)).")
   (xdoc::p
    "For example, in @('let x = (&f(), *id(&g()));'),
     the tuple and @('&f()') are extending expressions,
     and the temporary for @('f()') is extended;
     the temporary for @('g()') is not."))
  ((scope nat)
   (extending bool)
   (extended bool))
  :pred extensionp)

(fty::defoption extension-option
  extension
  :short "Fixtype of optional extensions of the temporaries of an expression."
  :pred extension-optionp)

(fty::deftagsum value-source
  :short "Fixtype of the kinds of expressions that a value comes from,
          for promotion (see @(tsee expression-sources))."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are:
     a literal; an array expression without elements;
     a field or an element of a constant;
     another constant;
     the place that a constant reference points to, as in @('*&1u8'),
     which is constant for a borrow of it, but not for a copy of its value;
     and any other expression."))
  (:literal ())
  (:empty-array ())
  (:constant-part ())
  (:constant ())
  (:constant-place ())
  (:other ())
  :pred value-sourcep)

(fty::deflist value-source-list
  :short "Fixtype of lists of kinds of expressions that a value comes from."
  :elt-type value-source
  :true-listp t
  :elementp-of-nil nil
  :pred value-source-listp)

(fty::defprod break-source
  :short "Fixtype of the kinds of expressions that the value of a @('break')
          comes from, with the label of the @('break'),
          or the empty string if it has none."
  ((label string)
   (source value-source))
  :pred break-sourcep)

(fty::deflist break-source-list
  :short "Fixtype of lists of kinds of expressions
          that the values of @('break')s come from."
  :elt-type break-source
  :true-listp t
  :elementp-of-nil nil
  :pred break-source-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Scopes.

(define memory-free-all ((allocations nat-listp) (mem memoryp))
  :returns (new-mem memoryp)
  :short "Free some allocations."
  (if (endp allocations)
      (memory-fix mem)
    (memory-free-all (cdr allocations)
                     (memory-free (car allocations) mem))))

(define scope-list-add ((allocation natp) (scope natp) (scopes scope-listp))
  :returns (new-scopes scope-listp)
  :short "Add an allocation to the scope with a number, if it is open."
  (cond ((endp scopes) nil)
        ((equal (len (cdr scopes)) (lnfix scope))
         (cons (cons (lnfix allocation) (acl2::nat-list-fix (car scopes)))
               (scope-list-fix (cdr scopes))))
        (t (cons (acl2::nat-list-fix (car scopes))
                 (scope-list-add allocation scope (cdr scopes))))))

(define eval-state-enter-scope ((st eval-statep))
  :returns (mv (scope natp) (new-st eval-statep))
  :short "Open a scope, and return its number."
  (b* (((eval-state st) st))
    (mv (len st.scopes)
        (change-eval-state st :scopes (cons nil st.scopes)))))

(define eval-state-exit-scope ((st eval-statep))
  :returns (new-st eval-statep)
  :short "End the innermost scope, and free its allocations."
  (b* (((eval-state st) st)
       ((when (endp st.scopes)) (eval-state-fix st)))
    (make-eval-state :memory (memory-free-all (car st.scopes) st.memory)
                     :scopes (cdr st.scopes))))

(define eval-state-allocate ((val valp)
                             (scope acl2::nat-optionp)
                             (st eval-statep))
  :returns (mv (allocation natp :rule-classes (:rewrite :type-prescription))
               (new-st eval-statep))
  :short "Make an allocation that holds a value and belongs to a scope,
          or to none, if it is never freed."
  (b* (((eval-state st) st)
       (scope (acl2::nat-option-fix scope))
       ((mv allocation mem) (memory-allocate val st.memory)))
    (mv allocation
        (make-eval-state :memory mem
                         :scopes (if scope
                                     (scope-list-add allocation
                                                     scope
                                                     st.scopes)
                                   st.scopes)))))

(defrule eval-state-exit-scope-of-eval-state-enter-scope
  :short "Ending the scope that was just opened gives the state before."
  (equal (eval-state-exit-scope (mv-nth 1 (eval-state-enter-scope st)))
         (eval-state-fix st))
  :enable (eval-state-exit-scope
           eval-state-enter-scope
           memory-free-all))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Editions.

(define temporaries-end-early-p ((edition editionp))
  :returns (yes/no booleanp)
  :short "Check if an edition has the two scopes for temporaries
          that the edition 2024 added:
          the tail of a block,
          and the condition and the first branch of an @('if let')."
  :long
  (xdoc::topstring
   (xdoc::p
    "In the edition 2021,
     the temporaries of the tail of a block, and those of
     the scrutinee of an @('if let'),
     live until the end of the scope that the block or the @('if') is in."))
  (edition-case edition
                :2021 nil
                :2024 t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Extension.

(defines pattern-extending-p
  :short "Check if a pattern is an extending pattern:
          if it binds what it matches, or a part of it, by reference."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are @('ref x') and @('ref mut x'),
     and the patterns of structs, variants, tuples, and arrays,
     and the alternatives, in which there is one.
     Under a pattern @('&'), a binding refers to
     what the reference points to, not to a part of the value;
     and rustc does not look for one after @('@') in @('x @ (ref y, _)')."))
  :flag-local nil

  (define pattern-extending-p ((pattern rust$::patternp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-extending-p
     (rust$::pattern->alternatives pattern)))

  (define pattern-no-top-alt-list-extending-p
    ((patterns rust$::pattern-no-top-alt-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (and (consp patterns)
         (or (pattern-no-top-alt-extending-p (car patterns))
             (pattern-no-top-alt-list-extending-p (cdr patterns)))))

  (define pattern-no-top-alt-extending-p ((pattern rust$::pattern-no-top-altp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern pattern.ref
     :struct-pattern (struct-pattern-field-list-extending-p pattern.fields)
     :tuple-struct-pattern (pattern-list-extending-p pattern.items)
     :tuple-pattern (pattern-list-extending-p pattern.items)
     :grouped-pattern (pattern-extending-p pattern.pattern)
     :slice-pattern (pattern-list-extending-p pattern.items)
     :otherwise nil))

  (define pattern-list-extending-p ((patterns rust$::pattern-listp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    (and (consp patterns)
         (or (pattern-extending-p (car patterns))
             (pattern-list-extending-p (cdr patterns)))))

  (define struct-pattern-field-extending-p
    ((field rust$::struct-pattern-fieldp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index (pattern-extending-p field.pattern)
     :identifier (pattern-extending-p field.pattern)
     :shorthand field.ref
     :tuple-index-shorthand field.ref))

  (define struct-pattern-field-list-extending-p
    ((fields rust$::struct-pattern-field-listp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (and (consp fields)
         (or (struct-pattern-field-extending-p (car fields))
             (struct-pattern-field-list-extending-p (cdr fields)))))

  ///

  (fty::deffixequiv-mutual pattern-extending-p))

(define extension-of-let ((scope natp)
                          (pattern rust$::pattern-no-top-altp))
  :returns (ext extensionp)
  :short "The extension of the initializer of a @('let')."
  (make-extension :scope scope
                  :extending t
                  :extended (pattern-no-top-alt-extending-p pattern)))

(define extension-of-borrowed ((ext extension-optionp))
  :returns (sub-ext extension-optionp)
  :short "The extension of the operand of a borrow."
  :long
  (xdoc::topstring
   (xdoc::p
    "The operand of an extending borrow is extending and extended;
     that of one whose temporary is extended is extended."))
  (extension-option-case
   ext
   :some (b* (((extension ext) ext.val))
           (change-extension ext :extended (or ext.extending ext.extended)))
   :none nil))

(define extension-of-base ((ext extension-optionp))
  :returns (sub-ext extension-optionp)
  :short "The extension of the operand of a dereference,
          and of the base of a field access or an indexing:
          its temporary is extended when that of the expression would be."
  (extension-option-case ext
                         :some (change-extension ext.val :extending nil)
                         :none nil))

(define extension-of-part ((ext extension-optionp))
  :returns (sub-ext extension-optionp)
  :short "The extension of an expression whose value becomes a part
          of the value of an expression, or its value."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the operands of tuples, of arrays with a list of elements,
     of struct expressions, but not the base after @('..'), and of casts;
     the tail of a block, labeled or not;
     the branches of an @('if') and the bodies of the arms of a @('match');
     and, in rustc 1.100.0, the arguments of
     the constructors of tuple structs and of variants
     (see @(tsee extension-of-constructor-argument)).
     The operand of an array @('[e; n]')
     and the values of @('break')s are not among them."))
  (extension-option-case ext
                         :some (change-extension ext.val :extended nil)
                         :none nil))

(define extension-of-constructor-argument ((ext extension-optionp)
                                           (version versionp))
  :returns (sub-ext extension-optionp)
  :short "The extension of an argument of the constructor
          of a tuple struct or a variant."
  :long
  (xdoc::topstring
   (xdoc::p
    "In rustc 1.87.0, @('let x = Some(&f());') does not extend
     the temporary for @('f()'); in 1.100.0 it does."))
  (version-case version
                :1.87.0 nil
                :1.100.0 (extension-of-part ext)))

(define extension-temporary-scope ((ext extension-optionp) (scope natp))
  :returns (new-scope natp)
  :short "The scope of the temporary for an expression,
          given its extension and the scope for the other temporaries."
  (extension-option-case ext
                         :some (if (extension->extended ext.val)
                                   (extension->scope ext.val)
                                 (lnfix scope))
                         :none (lnfix scope)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Promotion.

(defxdoc+ promotion
  :parents (temporaries)
  :short "Temporaries for constants, which are never freed."
  :long
  (xdoc::topstring
   (xdoc::p
    "A reference to a constant, as in @('&1u8'), can be used forever:
     rustc accepts @('fn f(x: &u8) -> &u8 { &1u8 }').
     It promotes the constant to a static allocation ["
    (xdoc::ahref "https://doc.rust-lang.org/1.100.0/reference/destructors.html"
                 "Reference: Destructors, Constant promotion")
    "].
     The Reference does not say exactly when;
     our rules are those of rustc 1.87.0 and 1.100.0,
     which decides it on the MIR (@('promote_consts.rs')).")
   (xdoc::p
    "The value that is borrowed must come from one expression only,
     of those that control can reach,
     and that expression must be a constant:
     @('&if c { 1u8 } else { return; }') is promoted,
     and @('&if c { 1u8 } else { 2u8 }') is not.
     A constant is a literal, a unit struct or variant,
     or an operator, a constructor, a cast, a field access, or an indexing
     whose operands are constants;
     but for @('/') and @('%') the divisor must be a literal,
     and the dividend too if the divisor is @('-1'),
     and an index must be a literal.
     Calls, locals, and copies through a reference are not constants.
     The value of @('&&') or @('||') comes from two expressions,
     a constant and the right operand.
     A borrow of a field or of an element of a constant is promoted,
     whatever the index is.")
   (xdoc::p
    "A mutable borrow is promoted only if it is of an array of length 0.
     A binding by @('ref') is a borrow too.")
   (xdoc::p
    "Our rules promote every borrow that rustc promotes,
     so that no valid program reads a temporary that is gone.
     They promote a little more, since they do not use types:
     constants whose evaluation panics, as in @('&{ [1u8][5usize] }');
     and a borrow of a constant that has a mutable borrow in it,
     if that is of a part of a constant, as in @('&&mut { (1u8, 2u8).0 }'),
     or if it is copied by a block, as in @('&{ &mut [] }')."))
  :order-subtopics t
  :default-parent t)

; For the guards of the appends of sources and of breaks.

(defrulel true-listp-when-value-source-listp
  (implies (value-source-listp x)
           (true-listp x)))

(defrulel true-listp-when-break-source-listp
  (implies (break-source-listp x)
           (true-listp x)))

(define value-source-constant-p ((source value-sourcep))
  :returns (yes/no booleanp)
  :short "Check if the source of a value is a constant."
  (and (member-eq (value-source-kind source)
                  '(:literal :empty-array :constant-part :constant))
       t))

(define value-source-list-constant-p ((sources value-source-listp))
  :returns (yes/no booleanp)
  :short "Check if a value has one source, which is a constant."
  (and (consp sources)
       (endp (cdr sources))
       (value-source-constant-p (car sources))))

(define value-source-list-borrow-constant-p ((mut booleanp)
                                             (sources value-source-listp))
  :returns (yes/no booleanp)
  :short "Check if a borrow, whose operand has some sources, is a constant."
  :long
  (xdoc::topstring
   (xdoc::p
    "A mutable borrow must be of an array of length 0.
     A field or an element of a constant is taken to be one,
     since its type is not known here."))
  (if mut
      (or (equal (value-source-list-fix sources)
                 (list (value-source-empty-array)))
          (equal (value-source-list-fix sources)
                 (list (value-source-constant-part))))
    (or (value-source-list-constant-p sources)
        (equal (value-source-list-fix sources)
               (list (value-source-constant-place))))))

(define value-source-list-copies ((sources value-source-listp))
  :returns (new-sources value-source-listp)
  :short "The sources of a value that is copied from an expression
          with some sources, such as the tail of a block to the block."
  (b* (((when (endp sources)) nil)
       (source (value-source-fix (car sources))))
    (cons (if (value-source-case source :constant-place)
              (value-source-other)
            source)
          (value-source-list-copies (cdr sources)))))

(define value-source-list-operation ((completes booleanp) (constant booleanp))
  :returns (sources value-source-listp)
  :short "The sources of the value of an operation:
          none if the evaluation of its operands does not complete,
          and otherwise the operation itself."
  (cond ((not completes) nil)
        (constant (list (value-source-constant)))
        (t (list (value-source-other)))))

(define value-source-list-part ((completes booleanp) (constant booleanp))
  :returns (sources value-source-listp)
  :short "The sources of the value of a field access or an indexing,
          given whether the evaluation of its operands completes,
          and whether it is constant."
  (cond ((not completes) nil)
        (constant (list (value-source-constant-part)))
        (t (list (value-source-other)))))

(define value-sources-in-order ((sources1 value-source-listp)
                                (breaks1 break-source-listp)
                                (sources2 value-source-listp)
                                (breaks2 break-source-listp))
  :returns (mv (completes booleanp)
               (constants booleanp)
               (breaks break-source-listp))
  :short "Whether the evaluation of two operands, in order, completes,
          whether both are constants, and their @('break')s,
          given the sources and the @('break')s of each."
  (b* ((breaks1 (break-source-list-fix breaks1))
       ((unless (consp sources1)) (mv nil nil breaks1)))
    (mv (consp sources2)
        (and (value-source-list-constant-p sources1)
             (value-source-list-constant-p sources2))
        (append breaks1 (break-source-list-fix breaks2)))))

(define break-source-list-for ((label stringp) (sources value-source-listp))
  :returns (breaks break-source-listp)
  :short "The sources of the value of a @('break')."
  (if (endp sources)
      nil
    (cons (make-break-source :label label :source (car sources))
          (break-source-list-for label (cdr sources)))))

(define break-source-list-captured ((breaks break-source-listp)
                                    (labels string-listp))
  :returns (sources value-source-listp)
  :short "The sources of the values of the @('break')s
          with one of some labels."
  (b* (((when (endp breaks)) nil)
       ((break-source break) (car breaks))
       (rest (break-source-list-captured (cdr breaks) labels)))
    (if (member-equal break.label (str::string-list-fix labels))
        (cons break.source rest)
      rest)))

(define break-source-list-uncaptured ((breaks break-source-listp)
                                      (labels string-listp))
  :returns (others break-source-listp)
  :short "The @('break')s without one of some labels."
  (b* (((when (endp breaks)) nil)
       (break (break-source-fix (car breaks)))
       (rest (break-source-list-uncaptured (cdr breaks) labels)))
    (if (member-equal (break-source->label break) (str::string-list-fix labels))
        rest
      (cons break rest))))

(define loop-labels ((label rust$::lifetime-optionp))
  :returns (labels string-listp)
  :short "The labels of the @('break')s that leave a loop:
          its own, if it has one, and the empty string."
  (b* ((name (label-name label)))
    (if (equal name "")
        (list "")
      (list "" name))))

(define expression-literal-val ((expr rust$::expressionp))
  :returns (val? val-optionp)
  :short "The value of an expression that is a literal,
          or the negation of an integer literal, also with parentheses."
  :measure (rust$::expression-count expr)
  (rust$::expression-case
   expr
   :literal-expression (b* (((mv stop? val) (literal-val nil expr.literal)))
                         (and (not stop?) val))
   :negation-expression
   (b* ((sub (expression-without-groups expr.expression))
        ((unless (and (rust$::negation-operator-case expr.operator :neg)
                      (rust$::expression-case sub :literal-expression)))
         nil)
        ((mv stop? val)
         (literal-val t (rust$::literal-expression->literal sub))))
     (and (not stop?) val))
   :grouped-expression (expression-literal-val expr.expression)
   :otherwise nil)
  :prepwork
  ((define expression-without-groups ((expr rust$::expressionp))
     :returns (new-expr rust$::expressionp)
     :short "An expression without the parentheses around it."
     :measure (rust$::expression-count expr)
     (rust$::expression-case
      expr
      :grouped-expression (expression-without-groups expr.expression)
      :otherwise (rust$::expression-fix expr)))))

(define division-constant-p ((dividend rust$::expressionp)
                             (divisor rust$::expressionp))
  :returns (yes/no booleanp)
  :short "Check if a division of constants, or its remainder, is a constant:
          if the divisor is a literal other than 0,
          and, if it is -1, the dividend is a literal
          other than the least value of its type."
  (b* ((divisor? (expression-literal-val divisor))
       ((unless (and divisor?
                     (val-case divisor? :int)
                     (not (equal (val-int->value divisor?) 0))))
        nil)
       ((unless (equal (val-int->value divisor?) -1)) t)
       (dividend? (expression-literal-val dividend)))
    (and dividend?
         (val-case dividend? :int)
         (not (equal (val-int->value dividend?)
                     (integer-type-min (val-int->type dividend?)))))))

(define cast-of-literal-to-its-type-p ((expr rust$::expressionp)
                                       (type rust$::typep))
  :returns (yes/no booleanp)
  :short "Check if a cast is of an integer literal to the type that it has,
          as in @('0usize as usize')."
  (b* ((val? (expression-literal-val expr))
       (type (denoted-type type nil nil)))
    (and val?
         (val-case val? :int)
         (equal type (type-integer (val-int->type val?))))))

(define callee-kind ((function rust$::expressionp) (env typing-envp))
  :returns (kind symbolp)
  :short "What a call calls:
          a constructor of a tuple struct or a variant (@(':constructor')),
          a function that returns @('!') (@(':never')),
          or another function (@(':function'))."
  (b* (((unless (rust$::expression-case function :path-expression)) :function)
       (path (rust$::expression-path-expression->path function))
       ((unless (rust$::path-expression-case path :path-in-expression))
        :function)
       (names? (path-in-expression-names
                (rust$::path-expression-path-in-expression->path path)))
       ((unless names?) :function)
       ((when (path-names-case names? :variant)) :constructor)
       ((mv found sig) (env-function (path-names-name->name names?) env))
       ((unless found) :constructor))
    (if (type-case (function-signature->return-type sig) :never)
        :never
      :function)))

(defines expression-sources
  :short "The kinds of expressions that the value of an expression
          comes from."
  :long
  (xdoc::topstring
   (xdoc::p
    "The value of an @('if') comes from a branch,
     that of a loop from one of its @('break')s, and so on;
     that of an operation comes from the operation.
     The expressions that control cannot reach do not count,
     so an expression that never completes has no sources.
     An arm or a branch that no value selects does count.")
   (xdoc::p
    "The second result has the sources of the values
     of the @('break')s that leave the expression.
     A list of operands gives whether their evaluation completes,
     whether they are all constants, and their @('break')s.")
   (xdoc::p
    "The parts are in the order in which they are evaluated,
     since nothing is reached after a part that does not complete.
     The environment has the declarations of the items."))
  :flag-local nil
  :ruler-extenders :all

  (define expression-sources ((expr rust$::expressionp) (env typing-envp))
    :returns (mv (sources value-source-listp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::expression-count expr) 0)
    (rust$::expression-case
     expr
     :literal-expression (mv (list (value-source-literal)) nil)
     :path-expression
     (mv (list (if (equal (path-local-name expr.path) "")
                   (value-source-constant)
                 (value-source-other)))
         nil)
     :borrow-expression
     (b* (((mv sub breaks) (expression-sources expr.expression env)))
       (mv (value-source-list-operation
            (consp sub)
            (and (not expr.raw)
                 (value-source-list-borrow-constant-p expr.mut sub)))
           breaks))
     :dereference-expression
     (b* (((mv sub breaks) (expression-sources expr.expression env)))
       (mv (cond ((not (consp sub)) nil)
                 ((value-source-list-constant-p sub)
                  (list (value-source-constant-place)))
                 (t (list (value-source-other))))
           breaks))
     :negation-expression
     (b* (((mv sub breaks) (expression-sources expr.expression env)))
       (mv (if (expression-literal-val expr)
               (list (value-source-literal))
             (value-source-list-operation (consp sub)
                                          (value-source-list-constant-p sub)))
           breaks))
     :arithmetic-or-logical-expression
     (b* (((mv left left-breaks) (expression-sources expr.left env))
          ((mv right right-breaks) (expression-sources expr.right env))
          ((mv completes constants breaks)
           (value-sources-in-order left left-breaks right right-breaks)))
       (mv (value-source-list-operation
            completes
            (and constants
                 (or (not (member-eq
                           (rust$::arithmetic-or-logical-operator-kind
                            expr.operator)
                           '(:div :rem)))
                     (division-constant-p expr.left expr.right))))
           breaks))
     :comparison-expression
     (b* (((mv left left-breaks) (expression-sources expr.left env))
          ((mv right right-breaks) (expression-sources expr.right env))
          ((mv completes constants breaks)
           (value-sources-in-order left left-breaks right right-breaks)))
       (mv (value-source-list-operation completes constants) breaks))
     :lazy-boolean-expression
     (b* (((mv holds fails left-breaks) (condition-outcomes expr.left env))
          ((mv right right-breaks) (expression-sources expr.right env))
          ((mv decides continues)
           (if (rust$::lazy-boolean-operator-case expr.operator :and)
               (mv fails holds)
             (mv holds fails))))
       (mv (append (value-source-list-operation decides t)
                   (and continues (value-source-list-copies right)))
           (append left-breaks (and continues right-breaks))))
     :type-cast-expression
     (b* (((mv sub breaks) (expression-sources expr.expression env)))
       (mv (if (cast-of-literal-to-its-type-p expr.expression expr.type)
               (list (value-source-literal))
             (value-source-list-operation (consp sub)
                                          (value-source-list-constant-p sub)))
           breaks))
     :assignment-expression
     (b* (((mv left left-breaks) (expression-sources expr.left env))
          ((mv right right-breaks) (expression-sources expr.right env))
          ((mv completes & breaks)
           (value-sources-in-order right right-breaks left left-breaks)))
       (mv (value-source-list-operation completes t) breaks))
     :compound-assignment-expression
     (b* (((mv left left-breaks) (expression-sources expr.left env))
          ((mv right right-breaks) (expression-sources expr.right env))
          ((mv completes & breaks)
           (value-sources-in-order right right-breaks left left-breaks)))
       (mv (value-source-list-operation completes t) breaks))
     :grouped-expression (expression-sources expr.expression env)
     :array-expression
     (rust$::array-elements-option-case
      expr.elements
      :none (mv (list (value-source-empty-array)) nil)
      :some
      (b* ((elements expr.elements.val))
        (rust$::array-elements-case
         elements
         :list
         (b* (((mv completes constants breaks)
               (expression-list-sources elements.elements env)))
           (mv (value-source-list-operation completes constants) breaks))
         :repeat
         (b* (((mv sub breaks)
               (expression-sources elements.repeat-operand env))
              (length? (array-length-literal-value elements.length-operand)))
           (mv (if (and (consp sub)
                        length?
                        (equal (array-length-of-value length?) 0))
                   (list (value-source-empty-array))
                 (value-source-list-operation
                  (consp sub)
                  (value-source-list-constant-p sub)))
               breaks)))))
     :index-expression
     (b* (((mv base base-breaks) (expression-sources expr.expression env))
          ((unless (consp base)) (mv nil base-breaks))
          ((mv index index-breaks) (expression-sources expr.index env)))
       (mv (value-source-list-part
            (consp index)
            (and (value-source-list-constant-p base)
                 (equal index (list (value-source-literal)))))
           (append base-breaks index-breaks)))
     :tuple-expression
     (b* (((mv completes constants breaks)
           (expression-list-sources expr.elements env)))
       (mv (value-source-list-operation completes constants) breaks))
     :tuple-indexing-expression
     (b* (((mv sub breaks) (expression-sources expr.expression env)))
       (mv (value-source-list-part (consp sub)
                                   (value-source-list-constant-p sub))
           breaks))
     :struct-expr-struct
     (b* (((mv completes constants breaks)
           (struct-expr-field-list-sources expr.fields env))
          ((unless (and completes
                        (rust$::expression-option-case expr.base :some)))
           (mv (value-source-list-operation completes constants) breaks))
          ((mv base base-breaks)
           (expression-sources (rust$::expression-option-some->val expr.base)
                               env))
          ((mv & & item-fields) (path-in-expression-item expr.path env)))
       (mv (value-source-list-operation
            (consp base)
            (and constants
                 (or (equal (len expr.fields) (len (fields-keys item-fields)))
                     (value-source-list-constant-p base))))
           (append breaks base-breaks)))
     :call-expression
     (b* (((mv completes constants breaks)
           (expression-list-sources expr.arguments env))
          (kind (callee-kind expr.function env)))
       (mv (value-source-list-operation (and completes
                                             (not (eq kind :never)))
                                        (and constants
                                             (eq kind :constructor)))
           breaks))
     :field-expression
     (b* (((mv sub breaks) (expression-sources expr.expression env)))
       (mv (value-source-list-part (consp sub)
                                   (value-source-list-constant-p sub))
           breaks))
     :break-expression
     (b* ((label (label-name expr.label))
          ((mv sources breaks)
           (rust$::expression-option-case
            expr.expression
            :some (expression-sources expr.expression.val env)
            :none (mv (list (value-source-constant)) nil))))
       (mv nil
           (append breaks
                   (break-source-list-for label
                                          (value-source-list-copies sources)))))
     :return-expression
     (rust$::expression-option-case
      expr.expression
      :some (b* (((mv & breaks) (expression-sources expr.expression.val env)))
              (mv nil breaks))
      :none (mv nil nil))
     :continue-expression (mv nil nil)
     :block-expression (block-sources expr.block env)
     :infinite-loop-expression
     (b* (((mv & breaks) (block-sources expr.block env))
          (labels (loop-labels expr.label)))
       (mv (break-source-list-captured breaks labels)
           (break-source-list-uncaptured breaks labels)))
     :predicate-loop-expression
     (b* (((mv holds fails condition-breaks)
           (conditions-outcomes expr.conditions env))
          ((mv & block-breaks) (block-sources expr.block env))
          (breaks (append condition-breaks (and holds block-breaks)))
          (labels (loop-labels expr.label)))
       (mv (append (value-source-list-operation fails t)
                   (break-source-list-captured breaks labels))
           (break-source-list-uncaptured breaks labels)))
     :label-block-expression
     (b* (((mv sources breaks) (block-sources expr.block env))
          (labels (list (rust$::lifetime->name expr.label))))
       (mv (append sources (break-source-list-captured breaks labels))
           (break-source-list-uncaptured breaks labels)))
     :if-expression
     (b* (((mv holds fails condition-breaks)
           (conditions-outcomes expr.conditions env))
          ((mv then then-breaks) (block-sources expr.block env))
          ((mv else else-breaks)
           (rust$::expression-option-case
            expr.else
            :some (expression-sources expr.else.val env)
            :none (mv (list (value-source-constant)) nil))))
       (mv (append (and holds then) (and fails else))
           (append condition-breaks
                   (and holds then-breaks)
                   (and fails else-breaks))))
     :match-expression
     (b* (((mv scrutinee scrutinee-breaks)
           (expression-sources expr.scrutinee env))
          ((mv sources breaks) (match-arm-list-sources expr.arms env))
          ((unless (consp scrutinee)) (mv nil scrutinee-breaks)))
       (mv sources (append scrutinee-breaks breaks)))
     :otherwise (mv (list (value-source-other)) nil)))

  (define expression-list-sources ((exprs rust$::expression-listp)
                                   (env typing-envp))
    :returns (mv (completes booleanp)
                 (constants booleanp)
                 (breaks break-source-listp))
    :measure (two-nats-measure (rust$::expression-list-count exprs) 0)
    (b* (((when (endp exprs)) (mv t t nil))
         ((mv sources breaks) (expression-sources (car exprs) env))
         ((unless (consp sources)) (mv nil nil breaks))
         ((mv completes constants rest-breaks)
          (expression-list-sources (cdr exprs) env)))
      (mv completes
          (and constants (value-source-list-constant-p sources))
          (append breaks rest-breaks))))

  (define struct-expr-field-sources ((field rust$::struct-expr-fieldp)
                                     (env typing-envp))
    :returns (mv (sources value-source-listp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::struct-expr-field-count field) 0)
    (rust$::struct-expr-field-case
     field
     :shorthand (mv (list (value-source-other)) nil)
     :identifier (expression-sources field.expression env)
     :tuple-index (expression-sources field.expression env)))

  (define struct-expr-field-list-sources
    ((fields rust$::struct-expr-field-listp) (env typing-envp))
    :returns (mv (completes booleanp)
                 (constants booleanp)
                 (breaks break-source-listp))
    :measure (two-nats-measure (rust$::struct-expr-field-list-count fields) 0)
    (b* (((when (endp fields)) (mv t t nil))
         ((mv sources breaks) (struct-expr-field-sources (car fields) env))
         ((unless (consp sources)) (mv nil nil breaks))
         ((mv completes constants rest-breaks)
          (struct-expr-field-list-sources (cdr fields) env)))
      (mv completes
          (and constants (value-source-list-constant-p sources))
          (append breaks rest-breaks))))

  (define match-arm-sources ((arm rust$::match-armp) (env typing-envp))
    :returns (mv (sources value-source-listp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::match-arm-count arm) 0)
    (b* (((rust$::match-arm arm) arm)
         ((mv holds & guard-breaks)
          (rust$::conditions-option-case
           arm.guard
           :some (conditions-outcomes arm.guard.val env)
           :none (mv t nil nil)))
         ((mv sources breaks) (expression-sources arm.body env))
         ((unless holds) (mv nil guard-breaks)))
      (mv (value-source-list-copies sources)
          (append guard-breaks breaks))))

  (define match-arm-list-sources ((arms rust$::match-arm-listp)
                                  (env typing-envp))
    :returns (mv (sources value-source-listp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::match-arm-list-count arms) 0)
    (b* (((when (endp arms)) (mv nil nil))
         ((mv sources breaks) (match-arm-sources (car arms) env))
         ((mv rest-sources rest-breaks)
          (match-arm-list-sources (cdr arms) env)))
      (mv (append sources rest-sources)
          (append breaks rest-breaks))))

  (define condition-outcomes ((expr rust$::expressionp) (env typing-envp))
    :returns (mv (holds booleanp) (fails booleanp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::expression-count expr) 1)
    :short "Whether control can continue after a condition
            that holds, and after one that fails,
            and the @('break')s of the condition."
    :long
    (xdoc::topstring
     (xdoc::p
      "Within a condition, the operators @('&&'), @('||'), and @('!')
       are jumps in the MIR.
       So @('c && return') can fail, but it cannot hold.")
     (xdoc::p
      "The same is true of the left operand of @('&&') and @('||')
       where they are not in a condition."))
    (rust$::expression-case
     expr
     :lazy-boolean-expression
     (b* (((mv left-holds left-fails left-breaks)
           (condition-outcomes expr.left env))
          ((mv right-holds right-fails right-breaks)
           (condition-outcomes expr.right env)))
       (if (rust$::lazy-boolean-operator-case expr.operator :and)
           (mv (and left-holds right-holds)
               (or left-fails (and left-holds right-fails))
               (append left-breaks (and left-holds right-breaks)))
         (mv (or left-holds (and left-fails right-holds))
             (and left-fails right-fails)
             (append left-breaks (and left-fails right-breaks)))))
     :negation-expression
     (b* (((mv holds fails breaks) (condition-outcomes expr.expression env)))
       (mv fails holds breaks))
     :grouped-expression (condition-outcomes expr.expression env)
     :otherwise
     (b* (((mv sources breaks) (expression-sources expr env))
          (completes (consp sources)))
       (mv completes completes breaks))))

  (define conditions-outcomes ((conditions rust$::conditionsp)
                               (env typing-envp))
    :returns (mv (holds booleanp) (fails booleanp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::conditions-count conditions) 0)
    :short "The outcomes (see @(tsee condition-outcomes))
            of what follows @('if') or @('while').
            A pattern of a @('let') is taken to be able to fail."
    (rust$::conditions-case
     conditions
     :expression (condition-outcomes conditions.expression env)
     :let-chain
     (b* ((lets conditions.conditions)
          ((unless (and (consp lets)
                        (rust$::let-chain-condition-case (car lets) :let)))
           (mv t t nil))
          ((mv sources breaks)
           (expression-sources
            (rust$::let-chain-condition-let->scrutinee (car lets))
            env))
          (completes (consp sources)))
       (mv completes completes breaks))))

  (define block-sources ((block rust$::block-expressionp) (env typing-envp))
    :returns (mv (sources value-source-listp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::block-expression-count block) 0)
    (b* (((mv completes breaks)
          (statement-list-sources (block-statements block) env))
         (tail? (block-tail block))
         ((mv sources tail-breaks)
          (if tail?
              (expression-sources (rust$::expression-option-some->val tail?)
                                  env)
            (mv (list (value-source-constant)) nil)))
         ((unless completes) (mv nil breaks)))
      (mv (value-source-list-copies sources)
          (append breaks tail-breaks))))

  (define statement-list-sources ((stmts rust$::statement-listp)
                                  (env typing-envp))
    :returns (mv (completes booleanp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::statement-list-count stmts) 0)
    (b* (((when (endp stmts)) (mv t nil))
         ((mv completes breaks) (statement-sources (car stmts) env))
         ((unless completes) (mv nil breaks))
         ((mv completes rest-breaks)
          (statement-list-sources (cdr stmts) env)))
      (mv completes (append breaks rest-breaks))))

  (define statement-sources ((stmt rust$::statementp) (env typing-envp))
    :returns (mv (completes booleanp) (breaks break-source-listp))
    :measure (two-nats-measure (rust$::statement-count stmt) 0)
    (rust$::statement-case
     stmt
     :let-statement
     (rust$::expression-option-case
      stmt.expression
      :some (b* (((mv sources breaks)
                  (expression-sources stmt.expression.val env)))
              (mv (consp sources) breaks))
      :none (mv t nil))
     :expression-statement
     (b* (((mv sources breaks) (expression-sources stmt.expression env)))
       (mv (consp sources) breaks))
     :otherwise (mv t nil)))

  :verify-guards :after-returns

  ///

  (fty::deffixequiv-mutual expression-sources))

(define expression-projection-base ((expr rust$::expressionp))
  :returns (base rust$::expressionp)
  :short "The expression of whose value or place
          an expression accesses a field or an element, if it does,
          or else the expression, in both cases without parentheses."
  :measure (rust$::expression-count expr)
  (rust$::expression-case
   expr
   :grouped-expression (expression-projection-base expr.expression)
   :field-expression (expression-projection-base expr.expression)
   :tuple-indexing-expression (expression-projection-base expr.expression)
   :index-expression (expression-projection-base expr.expression)
   :otherwise (rust$::expression-fix expr)))

(define expression-constant-p ((expr rust$::expressionp) (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if the value of an expression comes from one constant."
  (b* (((mv sources &) (expression-sources expr env)))
    (value-source-list-constant-p sources)))

(define borrow-constant-p ((mut booleanp)
                           (operand rust$::expressionp)
                           (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if a borrow is a constant,
          so that the temporary for it in a borrow of it is promoted:
          that of @('&e') in @('&&e')."
  (b* (((mv sources &) (expression-sources operand env)))
    (value-source-list-borrow-constant-p mut sources)))

(define borrow-promoted-p ((mut booleanp)
                           (operand rust$::expressionp)
                           (val valp)
                           (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if the temporary for the operand of a borrow is promoted."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('val') is the value in the temporary,
     which is that of the operand,
     or of the expression of which the operand is a field or an element."))
  (b* ((base (expression-projection-base operand)))
    (and (expression-constant-p base env)
         (or (not mut)
             (and (equal base (expression-without-groups operand))
                  (equal (val-fix val) (val-array nil)))))))

(defines pattern-refs-p
  :short "Check if a pattern has a binding by @('ref') or by @('ref mut')
          to what it matches, or to a part of it."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('mut') says which, and with @('part')
     only the bindings to a part of it count.
     A binding under a pattern @('&') is to another place."))
  :flag-local nil

  (define pattern-refs-p ((pattern rust$::patternp)
                          (mut booleanp)
                          (part booleanp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-count pattern)
    (pattern-no-top-alt-list-refs-p (rust$::pattern->alternatives pattern)
                                    mut
                                    part))

  (define pattern-no-top-alt-list-refs-p
    ((patterns rust$::pattern-no-top-alt-listp) (mut booleanp) (part booleanp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-list-count patterns)
    (and (consp patterns)
         (or (pattern-no-top-alt-refs-p (car patterns) mut part)
             (pattern-no-top-alt-list-refs-p (cdr patterns) mut part))))

  (define pattern-no-top-alt-refs-p ((pattern rust$::pattern-no-top-altp)
                                     (mut booleanp)
                                     (part booleanp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-no-top-alt-count pattern)
    (rust$::pattern-no-top-alt-case
     pattern
     :identifier-pattern
     (or (and pattern.ref
              (iff pattern.mut mut)
              (not part))
         (rust$::pattern-no-top-alt-option-case
          pattern.subpattern
          :some (pattern-no-top-alt-refs-p pattern.subpattern.val mut part)
          :none nil))
     :struct-pattern (struct-pattern-field-list-refs-p pattern.fields mut)
     :tuple-struct-pattern (pattern-list-refs-p pattern.items mut)
     :tuple-pattern (pattern-list-refs-p pattern.items mut)
     :grouped-pattern (pattern-refs-p pattern.pattern mut part)
     :slice-pattern (pattern-list-refs-p pattern.items mut)
     :otherwise nil))

  (define pattern-list-refs-p ((patterns rust$::pattern-listp) (mut booleanp))
    :returns (yes/no booleanp)
    :measure (rust$::pattern-list-count patterns)
    (and (consp patterns)
         (or (pattern-refs-p (car patterns) mut nil)
             (pattern-list-refs-p (cdr patterns) mut))))

  (define struct-pattern-field-refs-p ((field rust$::struct-pattern-fieldp)
                                       (mut booleanp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-count field)
    (rust$::struct-pattern-field-case
     field
     :tuple-index (pattern-refs-p field.pattern mut nil)
     :identifier (pattern-refs-p field.pattern mut nil)
     :shorthand (and field.ref (iff field.mut mut))
     :tuple-index-shorthand (and field.ref (iff field.mut mut))))

  (define struct-pattern-field-list-refs-p
    ((fields rust$::struct-pattern-field-listp) (mut booleanp))
    :returns (yes/no booleanp)
    :measure (rust$::struct-pattern-field-list-count fields)
    (and (consp fields)
         (or (struct-pattern-field-refs-p (car fields) mut)
             (struct-pattern-field-list-refs-p (cdr fields) mut))))

  ///

  (fty::deffixequiv-mutual pattern-refs-p))

(define match-promoted-p ((patterns rust$::pattern-listp)
                          (scrutinee rust$::expressionp)
                          (val valp)
                          (env typing-envp))
  :returns (yes/no booleanp)
  :short "Check if the temporary for an expression
          that is matched with some patterns is promoted."
  :long
  (xdoc::topstring
   (xdoc::p
    "The patterns are those of the arms of a @('match'),
     or the pattern of a @('let').
     A constant is promoted if some pattern has a binding by @('ref'),
     but not if one has a binding by @('ref mut') to a part of the value,
     such as any part of it, or all of it,
     where the expression is a field or an element of the value.
     An array of length 0 is also promoted
     for a binding by @('ref mut') to the whole.
     @('val') is the value in the temporary,
     as for @(tsee borrow-promoted-p).")
   (xdoc::p
    "Where nothing is bound by reference,
     it does not matter if the temporary is promoted."))
  (b* ((base (expression-projection-base scrutinee))
       (whole (equal base (expression-without-groups scrutinee))))
    (and (expression-constant-p base env)
         (not (pattern-list-some-refs-p patterns t whole))
         (or (pattern-list-some-refs-p patterns nil nil)
             (and whole
                  (equal (val-fix val) (val-array nil))))))
  :prepwork
  ((define pattern-list-some-refs-p ((patterns rust$::pattern-listp)
                                     (mut booleanp)
                                     (part booleanp))
     :returns (yes/no booleanp)
     :short "Check if one of some patterns has a binding by reference
             (see @(tsee pattern-refs-p))."
     (and (consp patterns)
          (or (pattern-refs-p (car patterns) mut part)
              (pattern-list-some-refs-p (cdr patterns) mut part))))))
