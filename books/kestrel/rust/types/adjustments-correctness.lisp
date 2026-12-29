; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "adjusted-typing")

(local (include-book "kestrel/arithmetic-light/types" :dir :system))
(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

; A result that is not an error is a value of the ok type,
; and an option that is not nil is a value of its type.
(local (in-theory (enable typep-when-result-not-error
                          signaturesp-when-result-not-error
                          typep-when-type-optionp)))

; Counts are integers by rewrite rules,
; which comparisons and sums need as rationals and numbers.
(local (in-theory (enable acl2::rationalp-when-integerp fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ adjustments-correctness
  :parents (type-system)
  :short "The adjusted crate of a well-typed crate has adjusted typings."
  :long
  (xdoc::topstring
   (xdoc::p
    "If a crate has typings (see @(tsee crate-typing-p))
     and its patterns are valid (see @(tsee crate-patterns-p)),
     then the judgment of typing for adjusted crates
     (see @(see typing-of-adjusted-crates))
     relates the adjusted crate (see @(tsee crate-adjust))
     to the typings that @(tsee crate-adjusted-typings) computes."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Coercions.

(defrulel type-deref-chain-has-p-reflexive
  (type-deref-chain-has-p type type)
  :expand (type-deref-chain-has-p type type))

(defrulel type-deref-chain-has-p-transitive
  (implies (and (type-deref-chain-has-p type1 type2)
                (type-deref-chain-has-p type2 type3))
           (type-deref-chain-has-p type1 type3))
  :induct (type-deref-chain-has-p type1 type2)
  :enable type-deref-chain-has-p)

(defrule coercible-p-reflexive
  :short "A type coerces to itself."
  (coercible-p type type)
  :enable coercible-p)

(defrule coercible-p-transitive
  :short "Coercions compose."
  (implies (and (coercible-p type1 type2)
                (coercible-p type2 type3))
           (coercible-p type1 type3))
  :enable (coercible-p type-deref-chain-has-p))

(defrulel coercible-p-when-never
  (implies (equal (type-kind from) :never)
           (coercible-p from to))
  :enable coercible-p)

(defrulel coercible-p-to-never
  (implies (equal (type-kind to) :never)
           (equal (coercible-p from to)
                  (equal (type-kind from) :never)))
  :enable coercible-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Hints.

(defrulel type-with-hint-without-hint
  (equal (type-with-hint type nil)
         (type-fix type))
  :enable type-with-hint)

(defrulel type-kind-never-of-type-with-hint
  (equal (equal (type-kind (type-with-hint type hint)) :never)
         (equal (type-kind type) :never))
  :enable type-with-hint)

(defrulel coercible-p-of-type-with-hint
  (implies (coercible-p from type)
           (coercible-p from (type-with-hint type hint)))
  :enable type-with-hint)

(defrulel expression-adjusted-type-without-hint
  (equal (expression-adjusted-type expr typing nil)
         (node-typing->type typing))
  :expand (expression-adjusted-type expr typing nil))

(defrulel coercible-p-of-expression-adjusted-type-with-usable-hint
  (implies (coercible-p (node-typing->type typing) to)
           (coercible-p (expression-adjusted-type
                         expr
                         typing
                         (expression-usable-hint expr typing hint to))
                        to))
  :enable (expression-usable-hint usable-hint))

(defrulel coercible-p-of-type-with-usable-hint
  (implies (coercible-p type to)
           (coercible-p (type-with-hint type
                                        (usable-hint (type-with-hint type hint)
                                                     hint
                                                     to))
                        to))
  :enable usable-hint)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The typings of the dereferences that adjusting writes.

(defrulel adjusted-part-of-more-typings
  (and (equal (adjusted-part 0 (cons typing typings))
              (adjusted-typing-fix typing))
       (equal (adjusted-part 1 (cons typing typings))
              (adjusted-part 0 typings))
       (equal (adjusted-part 2 (cons typing typings))
              (adjusted-part 1 typings)))
  :enable adjusted-part)

(defrulel adjusted-expression-typing-p-of-fixes
  (and (equal (adjusted-expression-typing-p (rust$::expression-fix expr)
                                            typing
                                            env)
              (adjusted-expression-typing-p expr typing env))
       (equal (adjusted-expression-typing-p expr
                                            (adjusted-typing-fix typing)
                                            env)
              (adjusted-expression-typing-p expr typing env)))
  :expand ((:free (typing) (adjusted-expression-typing-p expr typing env))
           (adjusted-expression-typing-p (rust$::expression-fix expr)
                                         typing
                                         env)))

(defrulel adjusted-block-typing-p-of-fixes
  (and (equal (adjusted-block-typing-p (rust$::block-expression-fix block)
                                       typing
                                       env)
              (adjusted-block-typing-p block typing env))
       (equal (adjusted-block-typing-p block
                                       (adjusted-typing-fix typing)
                                       env)
              (adjusted-block-typing-p block typing env)))
  :expand ((:free (typing) (adjusted-block-typing-p block typing env))
           (adjusted-block-typing-p (rust$::block-expression-fix block)
                                    typing
                                    env)))

; A dereference and parentheses.

(defrulel adjusted-expression-typing-p-of-dereference
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (type-kind (adjusted-typing->type typing)) :reference)
                (equal type
                       (type-reference->type (adjusted-typing->type typing))))
           (adjusted-expression-typing-p
            (rust$::dereference-expression info attrs expr)
            (adjusted-typing type
                             (adjusted-typing-no-value-p typing)
                             (list typing))
            env))
  :enable adjusted-expression-diverges-p
  :expand (:free (typing)
                 (adjusted-expression-typing-p
                  (rust$::dereference-expression info attrs expr)
                  typing
                  env)))

(defrulel adjusted-expression-typing-p-of-expression-group
  (implies (adjusted-expression-typing-p expr typing env)
           (adjusted-expression-typing-p (expression-group expr)
                                         (adjusted-typing-wrap typing)
                                         env))
  :enable (expression-group
           adjusted-typing-wrap
           adjusted-expression-diverges-p)
  :expand (:free (info attrs typing)
                 (adjusted-expression-typing-p
                  (rust$::grouped-expression info attrs expr)
                  typing
                  env)))

(defrulel adjusted-typing->type-of-adjusted-typing-wrap
  (equal (adjusted-typing->type (adjusted-typing-wrap typing))
         (adjusted-typing->type typing))
  :enable adjusted-typing-wrap)

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-wrap
  (equal (adjusted-typing-no-value-p (adjusted-typing-wrap typing))
         (adjusted-typing-no-value-p typing))
  :enable (adjusted-typing-wrap adjusted-typing-no-value-p))

; The type after some dereferences, from the inside out,
; as they are written.

(local
 (define type-after-derefs ((count natp) (type typep))
   :returns (new-type typep)
   (b* (((when (zp count)) (type-fix type))
        (inner (type-after-derefs (1- count) type)))
     (type-case inner
                :reference inner.type
                :otherwise inner))
   :verify-guards :after-returns
   :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix)))))))

(defrulel type-after-derefs-of-reference
  (implies (and (equal (type-kind type) :reference)
                (posp count))
           (equal (type-after-derefs count type)
                  (type-after-derefs (1- count) (type-reference->type type))))
  :induct (type-after-derefs count type)
  :enable type-after-derefs)

(defrulel type-reference-depth-of-type-after-derefs
  (implies (and (natp count)
                (<= count (type-reference-depth type)))
           (equal (type-reference-depth (type-after-derefs count type))
                  (- (type-reference-depth type) count)))
  :induct (type-after-derefs count type)
  :enable (type-after-derefs type-reference-depth))

(defrulel type-kind-reference-of-type-after-derefs
  (implies (and (natp count)
                (< count (type-reference-depth type)))
           (equal (type-kind (type-after-derefs count type)) :reference))
  :use type-reference-depth-of-type-after-derefs
  :disable type-reference-depth-of-type-after-derefs
  :expand (type-reference-depth (type-after-derefs count type)))

(defrulel type-kind-of-type-after-all-derefs
  (not (equal (type-kind (type-after-derefs (type-reference-depth type) type))
              :reference))
  :use (:instance type-reference-depth-of-type-after-derefs
                  (count (type-reference-depth type)))
  :disable type-reference-depth-of-type-after-derefs
  :expand (type-reference-depth
           (type-after-derefs (type-reference-depth type) type)))

(defrulel type-deref-count-upper-bound
  (<= (type-deref-count type target)
      (type-reference-depth type))
  :rule-classes :linear
  :induct (type-deref-count type target)
  :enable (type-deref-count type-reference-depth))

(defrulel type-after-derefs-of-type-deref-count
  (implies (type-deref-chain-has-p type target)
           (equal (type-after-derefs (type-deref-count type target) type)
                  (type-fix target)))
  :induct (type-deref-count type target)
  :enable (type-deref-count type-deref-chain-has-p type-after-derefs))

; The dereferences of an expression.

(defrulel adjusted-typing->type-of-adjusted-typing-deref-loop
  (equal (adjusted-typing->type (adjusted-typing-deref-loop count typing))
         (type-after-derefs count (adjusted-typing->type typing)))
  :induct (adjusted-typing-deref-loop count typing)
  :enable (adjusted-typing-deref-loop type-after-derefs))

(defrulel adjusted-expression-typing-p-of-expression-deref-loop
  (implies (and (adjusted-expression-typing-p expr typing env)
                (natp count)
                (<= count
                    (type-reference-depth (adjusted-typing->type typing))))
           (adjusted-expression-typing-p
            (expression-deref-loop count expr)
            (adjusted-typing-deref-loop count typing)
            env))
  :induct (adjusted-typing-deref-loop count typing)
  :enable (expression-deref-loop adjusted-typing-deref-loop))

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-deref-loop
  (implies (adjusted-typing-no-value-p typing)
           (adjusted-typing-no-value-p
            (adjusted-typing-deref-loop count typing)))
  :induct (adjusted-typing-deref-loop count typing)
  :enable (adjusted-typing-deref-loop
           adjusted-typing-no-value-p
           type-after-derefs))

(defrulel adjusted-typing->type-of-adjusted-typing-deref
  (equal (adjusted-typing->type (adjusted-typing-deref count expr typing))
         (type-after-derefs count (adjusted-typing->type typing)))
  :enable adjusted-typing-deref)

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-deref
  (implies (adjusted-typing-no-value-p typing)
           (adjusted-typing-no-value-p
            (adjusted-typing-deref count expr typing)))
  :enable adjusted-typing-deref)

; The expression of the typing may differ, but not in its kind.

(defrulel adjusted-expression-typing-p-of-expression-deref
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (rust$::expression-kind expr0)
                       (rust$::expression-kind expr))
                (natp count)
                (<= count
                    (type-reference-depth (adjusted-typing->type typing))))
           (adjusted-expression-typing-p
            (expression-deref count expr)
            (adjusted-typing-deref count expr0 typing)
            env))
  :enable (expression-deref adjusted-typing-deref))

; The coercion of an expression.

(defrulel coercion-deref-count-when-coercible-p
  (implies (and (coercible-p from to)
                (not (equal (coercion-deref-count from to) 0)))
           (and (equal (type-kind to) :reference)
                (<= (coercion-deref-count from to)
                    (type-reference-depth from))
                (equal (type-after-derefs (coercion-deref-count from to) from)
                       (type-reference->type to))))
  :enable (coercion-deref-count coercible-p)
  :expand (type-reference-depth from))

(defrulel implicitly-coercible-p-of-adjusted-typing-coerce
  (implies (and (equal (adjusted-typing->type typing) (type-fix from))
                (coercible-p from to))
           (implicitly-coercible-p
            (adjusted-typing->type
             (adjusted-typing-coerce expr typing from to))
            to))
  :enable (implicitly-coercible-p adjusted-typing-coerce)
  :expand ((:free (type) (coercion-deref-count type to))
           (:free (type) (coercible-p type to))
           (:free (type) (type-deref-count type type))))

(defrulel adjusted-expression-typing-p-of-expression-coerce
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (rust$::expression-kind expr0)
                       (rust$::expression-kind expr))
                (equal (adjusted-typing->type typing) (type-fix from))
                (coercible-p from to))
           (adjusted-expression-typing-p
            (expression-coerce expr from to)
            (adjusted-typing-coerce expr0 typing from to)
            env))
  :enable (expression-coerce
           adjusted-typing-coerce
           adjusted-expression-diverges-p)
  :expand (:free (info attrs and-and raw mut expr typing)
                 (adjusted-expression-typing-p
                  (rust$::borrow-expression info attrs and-and raw mut expr)
                  typing
                  env)))

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-coerce
  (implies (adjusted-typing-no-value-p typing)
           (adjusted-typing-no-value-p
            (adjusted-typing-coerce expr typing from to)))
  :enable adjusted-typing-coerce
  :expand (:free (type diverges parts)
                 (adjusted-typing-no-value-p
                  (adjusted-typing type diverges parts))))

; An expression whose field or element is accessed.

(defrulel adjusted-expression-typing-p-of-expression-autoderef
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (rust$::expression-kind expr0)
                       (rust$::expression-kind expr))
                (equal (adjusted-typing->type typing) (type-fix type)))
           (adjusted-expression-typing-p
            (expression-autoderef expr type)
            (adjusted-typing-autoderef expr0 typing type)
            env))
  :enable (expression-autoderef adjusted-typing-autoderef))

(defrulel adjusted-typing->type-of-adjusted-typing-autoderef
  (implies (equal (adjusted-typing->type typing) (type-fix type))
           (equal (adjusted-typing->type
                   (adjusted-typing-autoderef expr typing type))
                  (type-after-derefs (type-reference-depth type) type)))
  :enable (adjusted-typing-autoderef type-after-derefs))

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-autoderef
  (implies (adjusted-typing-no-value-p typing)
           (adjusted-typing-no-value-p
            (adjusted-typing-autoderef expr typing type)))
  :enable adjusted-typing-autoderef)

(defrulel type-autoderef-field-of-type-after-derefs
  (equal (type-autoderef-field
          (type-after-derefs (type-reference-depth type) type)
          name
          env)
         (type-autoderef-field type name env))
  :induct (type-autoderef-field type name env)
  :enable ((:induction type-autoderef-field))
  :expand ((type-autoderef-field type name env)
           (type-reference-depth type)
           (type-after-derefs 0 type)))

(defrulel type-autoderef-tuple-index-of-type-after-derefs
  (equal (type-autoderef-tuple-index
          (type-after-derefs (type-reference-depth type) type)
          index
          env)
         (type-autoderef-tuple-index type index env))
  :induct (type-autoderef-tuple-index type index env)
  :enable ((:induction type-autoderef-tuple-index))
  :expand ((type-autoderef-tuple-index type index env)
           (type-reference-depth type)
           (type-after-derefs 0 type)))

(defrulel type-autoderef-array-of-type-after-derefs
  (equal (type-autoderef-array
          (type-after-derefs (type-reference-depth type) type))
         (type-autoderef-array type))
  :induct (type-autoderef-array type)
  :enable ((:induction type-autoderef-array))
  :expand ((type-autoderef-array type)
           (type-reference-depth type)
           (type-after-derefs 0 type)))

; A block as an expression, and an expression as a block.

(defrulel adjusted-expression-typing-p-of-block-as-expression
  (implies (adjusted-block-typing-p block typing env)
           (adjusted-expression-typing-p (block-as-expression block)
                                         (adjusted-typing-wrap typing)
                                         env))
  :enable (block-as-expression
           adjusted-typing-wrap
           adjusted-expression-diverges-p
           adjusted-typing-no-value-p)
  :expand (:free (info attrs typing)
                 (adjusted-expression-typing-p
                  (rust$::expression-block-expression info attrs block)
                  typing
                  env)))

(defrulel implicitly-coercible-p-reflexive
  (implicitly-coercible-p type type)
  :enable (implicitly-coercible-p coercion-deref-count)
  :expand (:free (type) (type-deref-count type type)))

(defrulel implicitly-coercible-p-when-no-dereference
  (implies (and (coercible-p from to)
                (equal (coercion-deref-count from to) 0))
           (implicitly-coercible-p from to))
  :enable implicitly-coercible-p)

(defrulel adjusted-block-typing-p-of-expression-as-block
  (implies (and (adjusted-expression-typing-p expr typing env)
                (typing-envp env))
           (adjusted-block-typing-p (expression-as-block expr)
                                    (adjusted-typing-wrap typing)
                                    env))
  :enable (expression-as-block
           adjusted-typing-wrap
           adjusted-typing-no-value-p
           block-tail
           block-statements
           statement-list-env
           rust$::expression-option-some->val)
  :expand ((:free (info attrs stmts expr typing)
                  (adjusted-block-typing-p
                   (rust$::block-expression info attrs stmts expr)
                   typing
                   env))
           (adjusted-statement-list-typing-p nil nil env)))

(defrulel expression-kind-of-block-as-expression
  (equal (rust$::expression-kind (block-as-expression block))
         :block-expression)
  :enable block-as-expression)

(defrulel adjusted-block-typing-p-of-block-coerce
  (implies (and (adjusted-block-typing-p block typing env)
                (equal (adjusted-typing->type typing) (type-fix from))
                (coercible-p from to)
                (typing-envp env))
           (adjusted-block-typing-p
            (block-coerce block from to)
            (adjusted-typing-block-coerce block0 typing from to)
            env))
  :enable (block-coerce adjusted-typing-block-coerce))

(defrulel implicitly-coercible-p-of-adjusted-typing-block-coerce
  (implies (and (equal (adjusted-typing->type typing) (type-fix from))
                (coercible-p from to))
           (implicitly-coercible-p
            (adjusted-typing->type
             (adjusted-typing-block-coerce block typing from to))
            to))
  :enable adjusted-typing-block-coerce)

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-block-coerce
  (implies (adjusted-typing-no-value-p typing)
           (adjusted-typing-no-value-p
            (adjusted-typing-block-coerce block typing from to)))
  :enable adjusted-typing-block-coerce)

(defrulel adjusted-expression-typing-p-of-else-coerce
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (rust$::expression-kind expr0)
                       (rust$::expression-kind expr))
                (equal (adjusted-typing->type typing) (type-fix from))
                (coercible-p from to)
                (typing-envp env))
           (adjusted-expression-typing-p
            (else-coerce expr from to)
            (adjusted-typing-else-coerce expr0 typing from to)
            env))
  :enable (else-coerce adjusted-typing-else-coerce))

(defrulel implicitly-coercible-p-of-adjusted-typing-else-coerce
  (implies (and (equal (adjusted-typing->type typing) (type-fix from))
                (coercible-p from to))
           (implicitly-coercible-p
            (adjusted-typing->type
             (adjusted-typing-else-coerce expr typing from to))
            to))
  :enable adjusted-typing-else-coerce)

(defrulel adjusted-typing-no-value-p-of-adjusted-typing-else-coerce
  (implies (adjusted-typing-no-value-p typing)
           (adjusted-typing-no-value-p
            (adjusted-typing-else-coerce expr typing from to)))
  :enable adjusted-typing-else-coerce)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Environments.

; The environment of the adjusted tree is that of the elaborated tree
; with other loops and labeled blocks,
; which have the types of the values of their breaks.

(local
 (define env-with-breakables ((breakables breakable-listp) (env typing-envp))
   :returns (new-env typing-envp)
   (change-typing-env env :breakables breakables)
   ///
   (defrule env-with-breakables-items
     (b* ((new-env (env-with-breakables breakables env)))
       (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
            (equal (typing-env->structs new-env) (typing-env->structs env))
            (equal (typing-env->enums new-env) (typing-env->enums env))
            (equal (typing-env->locals new-env) (typing-env->locals env))
            (equal (typing-env->return-type new-env)
                   (typing-env->return-type env))
            (equal (typing-env->breakables new-env)
                   (breakable-list-fix breakables)))))))

; The environment that adjusting gets has only the items
; and the return type of that of typing,
; and that of the judgment on patterns has only the items.

(local
 (define env-of-function ((env typing-envp))
   :returns (new-env typing-envp)
   (change-typing-env env :locals nil :breakables nil)
   ///
   (defrule env-of-function-items
     (b* ((new-env (env-of-function env)))
       (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
            (equal (typing-env->structs new-env) (typing-env->structs env))
            (equal (typing-env->enums new-env) (typing-env->enums env))
            (equal (typing-env->return-type new-env)
                   (typing-env->return-type env)))))))

(local
 (define env-of-crate ((env typing-envp))
   :returns (new-env typing-envp)
   (change-typing-env env
                      :locals nil
                      :return-type (type-unit)
                      :breakables nil)
   ///
   (defrule env-of-crate-items
     (b* ((new-env (env-of-crate env)))
       (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
            (equal (typing-env->structs new-env) (typing-env->structs env))
            (equal (typing-env->enums new-env) (typing-env->enums env)))))))

; What changes the locals and the loops in an environment.

(defrulel typing-env->beyond-r0-of-env-add-locals
  (equal (typing-env->beyond-r0 (env-add-locals locals env))
         (typing-env->beyond-r0 env))
  :induct (len locals)
  :enable (env-add-locals (:induction len)))

(defrulel typing-env->breakables-of-env-add-locals
  (equal (typing-env->breakables (env-add-locals locals env))
         (typing-env->breakables env))
  :induct (len locals)
  :enable (env-add-locals (:induction len)))

(defrulel env-with-breakables-of-env-add-locals
  (equal (env-add-locals locals (env-with-breakables breakables env))
         (env-with-breakables breakables (env-add-locals locals env)))
  :induct (len locals)
  :enable (env-add-locals env-with-breakables (:induction len)))

(defrulel env-of-function-of-env-add-locals
  (equal (env-of-function (env-add-locals locals env))
         (env-of-function env))
  :induct (len locals)
  :enable (env-add-locals env-of-function (:induction len)))

(defrulel env-of-crate-of-env-add-locals
  (equal (env-of-crate (env-add-locals locals env))
         (env-of-crate env))
  :induct (len locals)
  :enable (env-add-locals env-of-crate (:induction len)))

(defrulel env-of-function-of-env-enter-breakable
  (equal (env-of-function (env-enter-breakable label kind expected env))
         (env-of-function env))
  :enable (env-enter-breakable env-of-function))

(defrulel env-of-crate-of-env-enter-breakable
  (equal (env-of-crate (env-enter-breakable label kind expected env))
         (env-of-crate env))
  :enable (env-enter-breakable env-of-crate))

(defrulel typing-env->beyond-r0-of-env-enter-breakable
  (equal (typing-env->beyond-r0 (env-enter-breakable label kind expected env))
         (typing-env->beyond-r0 env))
  :enable env-enter-breakable)

(defrulel env-enter-breakable-of-env-with-breakables
  (equal (env-enter-breakable label
                              kind
                              expected
                              (env-with-breakables breakables env))
         (env-with-breakables (cons (make-breakable :label label
                                                    :kind kind
                                                    :expected expected)
                                    breakables)
                              env))
  :enable (env-enter-breakable env-with-breakables))

(defrulel env-with-breakables-of-env-enter-breakable
  (equal (env-with-breakables breakables
                              (env-enter-breakable label kind expected env))
         (env-with-breakables breakables env))
  :enable (env-enter-breakable env-with-breakables))

; What depends only on the items, or on the items and the locals.

(defrulel path-in-expression-item-of-envs
  (and (equal (path-in-expression-item path (env-with-breakables bs env))
              (path-in-expression-item path env))
       (equal (path-in-expression-item path (env-of-function env))
              (path-in-expression-item path env)))
  :enable (path-in-expression-item env-struct env-variant))

(defrulel call-signature-of-envs
  (and (equal (call-signature function (env-with-breakables bs env))
              (call-signature function env))
       (equal (call-signature function (env-of-function env))
              (call-signature function env)))
  :enable (call-signature env-function env-struct env-variant))

(defrulel path-expression-value-type-of-env-with-breakables
  (equal (path-expression-value-type path (env-with-breakables bs env))
         (path-expression-value-type path env))
  :enable (path-expression-value-type env-struct env-variant))

(defrulel type-autoderef-field-of-env-with-breakables
  (equal (type-autoderef-field type name (env-with-breakables bs env))
         (type-autoderef-field type name env))
  :induct (type-autoderef-field type name env)
  :enable (type-autoderef-field env-struct))

(defrulel type-autoderef-tuple-index-of-env-with-breakables
  (equal (type-autoderef-tuple-index type index (env-with-breakables bs env))
         (type-autoderef-tuple-index type index env))
  :induct (type-autoderef-tuple-index type index env)
  :enable (type-autoderef-tuple-index env-struct)
  :expand (:free (env) (type-autoderef-tuple-index type index env)))

(defrulel pattern-typing-p-of-env-with-breakables
  (equal (pattern-typing-p pattern type (env-with-breakables bs env))
         (pattern-typing-p pattern type env))
  :use (:instance pattern-typing-p-when-same-sigs
                  (env1 (env-with-breakables bs env))
                  (env2 env)))

(defrulel pattern-no-top-alt-typing-p-of-env-with-breakables
  (equal (pattern-no-top-alt-typing-p pattern
                                      type
                                      (env-with-breakables bs env))
         (pattern-no-top-alt-typing-p pattern type env))
  :use (:instance pattern-no-top-alt-typing-p-when-same-sigs
                  (env1 (env-with-breakables bs env))
                  (env2 env)))

(defrulel pattern-binding-types-of-env-with-breakables
  (equal (pattern-binding-types pattern type (env-with-breakables bs env))
         (pattern-binding-types pattern type env))
  :use (:instance pattern-binding-types-when-same-sigs
                  (env1 (env-with-breakables bs env))
                  (env2 env)))

(defrulel pattern-no-top-alt-binding-types-of-env-with-breakables
  (equal (pattern-no-top-alt-binding-types pattern
                                           type
                                           (env-with-breakables bs env))
         (pattern-no-top-alt-binding-types pattern type env))
  :use (:instance pattern-no-top-alt-binding-types-when-same-sigs
                  (env1 (env-with-breakables bs env))
                  (env2 env)))

(defrulel statement-list-env-of-env-with-breakables
  (equal (statement-list-env stmts (env-with-breakables bs env))
         (env-with-breakables bs (statement-list-env stmts env)))
  :induct (statement-list-env stmts env)
  :enable statement-list-env)

(defrulel adjusted-conditions-env-of-env-with-breakables
  (equal (adjusted-conditions-env conditions
                                  (node-typing->type typing)
                                  (env-with-breakables bs env))
         (env-with-breakables bs (conditions-env conditions typing env)))
  :enable (adjusted-conditions-env conditions-env))

(defrulel statement-list-env-items
  (b* ((new-env (statement-list-env stmts env)))
    (and (equal (env-of-function new-env) (env-of-function env))
         (equal (env-of-crate new-env) (env-of-crate env))
         (equal (typing-env->beyond-r0 new-env) (typing-env->beyond-r0 env))
         (equal (typing-env->breakables new-env)
                (typing-env->breakables env))))
  :induct (statement-list-env stmts env)
  :enable statement-list-env)

(defrulel conditions-env-items
  (b* ((new-env (conditions-env conditions typing env)))
    (and (equal (env-of-function new-env) (env-of-function env))
         (equal (env-of-crate new-env) (env-of-crate env))
         (equal (typing-env->beyond-r0 new-env) (typing-env->beyond-r0 env))
         (equal (typing-env->breakables new-env)
                (typing-env->breakables env))))
  :enable conditions-env)

(defrulel pattern-list-typing-p-of-env-with-breakables
  (equal (pattern-list-typing-p patterns type (env-with-breakables bs env))
         (pattern-list-typing-p patterns type env))
  :induct (len patterns)
  :enable (pattern-list-typing-p (:induction len)))

; Patterns that are exhaustive, wherever their place is,
; cover the type of a place that holds a valid value.

(defrulel patterns-cover-type-p-when-exhaustive
  (implies (and (pattern-list-typing-p patterns type env)
                (patterns-exhaustive-p patterns
                                       type
                                       valid
                                       (env-of-crate env))
                (booleanp valid))
           (patterns-cover-type-p patterns type (env-with-breakables bs env)))
  :use (:instance patterns-exhaustive-p-when-same-sigs
                  (valid t)
                  (env1 (env-of-crate env))
                  (env2 (env-with-breakables bs env)))
  :enable patterns-cover-type-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The common type of a coercion.

(local
 (define input-fits-type-p ((input coercion-inputp) (type typep))
   :returns (yes/no booleanp)
   :short "Check if an input of a coercion to a common type
           can be coerced to a type."
   (coercion-input-case input
                        :value (coercible-p input.type type)
                        :unit (equal (type-fix type) (type-unit)))))

(local
 (define input-list-fits-type-p ((inputs coercion-input-listp) (type typep))
   :returns (yes/no booleanp)
   (or (endp inputs)
       (and (input-fits-type-p (car inputs) type)
            (input-list-fits-type-p (cdr inputs) type)))
   :hooks ((:fix :hints (("Goal" :induct t))))
   ///
   (defrule input-list-fits-type-p-of-append
     (equal (input-list-fits-type-p (append inputs1 inputs2) type)
            (and (input-list-fits-type-p inputs1 type)
                 (input-list-fits-type-p inputs2 type)))
     :induct (len inputs1)
     :enable (append (:induction len)))))

(defrulel coercible-p-from-unit
  (implies (equal (type-fix from) (type-unit))
           (equal (coercible-p from to)
                  (equal (type-fix to) (type-unit))))
  :enable coercible-p)

(defrulel input-fits-type-p-when-coercible-p
  (implies (and (input-fits-type-p input type1)
                (coercible-p type1 type2))
           (input-fits-type-p input type2))
  :enable input-fits-type-p)

(defrulel input-fits-type-p-when-fits-never
  (implies (input-fits-type-p input (type-never))
           (input-fits-type-p input type)))

(defrulel input-list-fits-type-p-when-coercible-p
  (implies (and (input-list-fits-type-p inputs type1)
                (coercible-p type1 type2))
           (input-list-fits-type-p inputs type2))
  :induct (len inputs)
  :enable (input-list-fits-type-p (:induction len)))

; The common type so far is none while all inputs are of type !.

(defrulel coerce-many-input-fits
  (b* (((mv okp new-merged) (coerce-many-input merged expected input)))
    (implies okp
             (and (input-fits-type-p input
                                     (if new-merged new-merged (type-never)))
                  (implies (type-option-fix merged)
                           (and new-merged
                                (coercible-p (type-option-fix merged)
                                             new-merged))))))
  :enable (coerce-many-input input-fits-type-p lub-type))

(defrulel coerce-many-inputs-fit
  (b* (((mv okp new-merged) (coerce-many-inputs inputs merged expected))
       (type (if new-merged new-merged (type-never))))
    (implies okp
             (and (input-list-fits-type-p inputs type)
                  (implies (type-option-fix merged)
                           (coercible-p (type-option-fix merged) type)))))
  :induct (coerce-many-inputs inputs merged expected)
  :enable (coerce-many-inputs input-list-fits-type-p)
  :hints ('(:use (:instance coerce-many-input-fits (input (car inputs))))))

(defrulel coerce-many-fits
  (b* (((mv okp type) (coerce-many inputs expected)))
    (implies okp
             (input-list-fits-type-p inputs type)))
  :use (:instance coerce-many-inputs-fit (merged nil))
  :enable (coerce-many type-option-some->val))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The targets of breaks.

; The value of a break that leaves a tree is coerced to the type
; that its target has in both the targets of adjusting
; and the environment of the adjusted tree.

(local
 (define escape-fits-p ((escape escapep)
                        (targets break-target-listp)
                        (breakables breakable-listp))
   :returns (yes/no booleanp)
   (b* (((escape escape) escape)
        ((mv target-found target)
         (break-target-list-lookup escape.label targets))
        ((mv breakable-found breakable)
         (breakable-list-target escape.label breakables))
        (type (break-target->type target)))
     (and target-found
          breakable-found
          (equal (breakable->expected breakable) type)
          (input-fits-type-p escape.input type)))))

(local
 (define escape-list-fits-p ((escapes escape-listp)
                             (targets break-target-listp)
                             (breakables breakable-listp))
   :returns (yes/no booleanp)
   (or (endp escapes)
       (and (escape-fits-p (car escapes) targets breakables)
            (escape-list-fits-p (cdr escapes) targets breakables)))
   :hooks ((:fix :hints (("Goal" :induct t))))
   ///
   (defrule escape-list-fits-p-of-append
     (equal (escape-list-fits-p (append escapes1 escapes2) targets breakables)
            (and (escape-list-fits-p escapes1 targets breakables)
                 (escape-list-fits-p escapes2 targets breakables)))
     :induct (len escapes1)
     :enable (append (:induction len)))))

; In a loop: a break with its label, or without a label, leaves it.

(defrulel escape-fits-p-in-loop
  (implies (and (stringp label)
                (typep type)
                (not (equal (label-kind-kind kind) :block)))
           (equal (escape-fits-p escape
                                 (cons (break-target label kind hint type)
                                       targets)
                                 (cons (breakable label kind type) breakables))
                  (if (or (equal (escape->label escape) "")
                          (equal (escape->label escape) label))
                      (input-fits-type-p (escape->input escape) type)
                    (escape-fits-p escape targets breakables))))
  :enable escape-fits-p
  :expand ((:free (name target)
                  (break-target-list-lookup name (cons target targets)))
           (:free (name breakable)
                  (breakable-list-target name (cons breakable breakables)))))

(defrulel escape-list-fits-p-in-loop
  (implies (and (stringp label)
                (typep type)
                (not (equal (label-kind-kind kind) :block))
                (equal labels
                       (if (equal label "") (list "") (list "" label)))
                (escape-list-fits-p (escape-list-uncaptured escapes labels)
                                    targets
                                    breakables)
                (input-list-fits-type-p (escape-list-captured escapes labels)
                                        type))
           (escape-list-fits-p escapes
                               (cons (break-target label kind hint type)
                                     targets)
                               (cons (breakable label kind type) breakables)))
  :induct (len escapes)
  :enable (escape-list-fits-p
           escape-list-captured
           escape-list-uncaptured
           input-list-fits-type-p
           (:induction len)))

; In a labeled block: a break with its label leaves it.
; If there is none, the type of the breaks does not matter.

(defrulel escape-fits-p-in-labeled-block
  (implies (and (stringp label)
                (not (equal label ""))
                (typep type)
                (typep expected))
           (equal (escape-fits-p escape
                                 (cons (break-target label '(:block) hint type)
                                       targets)
                                 (cons (breakable label '(:block) expected)
                                       breakables))
                  (if (equal (escape->label escape) label)
                      (and (equal expected type)
                           (input-fits-type-p (escape->input escape) type))
                    (escape-fits-p escape targets breakables))))
  :enable escape-fits-p
  :expand ((:free (name target)
                  (break-target-list-lookup name (cons target targets)))
           (:free (name breakable)
                  (breakable-list-target name (cons breakable breakables)))))

(defrulel escape-list-fits-p-in-labeled-block
  (implies (and (stringp label)
                (not (equal label ""))
                (typep type)
                (typep expected)
                (escape-list-fits-p (escape-list-uncaptured escapes
                                                            (list label))
                                    targets
                                    breakables)
                (or (not (consp (escape-list-captured escapes (list label))))
                    (and (equal expected type)
                         (input-list-fits-type-p
                          (escape-list-captured escapes (list label))
                          type))))
           (escape-list-fits-p escapes
                               (cons (break-target label '(:block) hint type)
                                     targets)
                               (cons (breakable label '(:block) expected)
                                     breakables)))
  :induct (len escapes)
  :enable (escape-list-fits-p
           escape-list-captured
           escape-list-uncaptured
           input-list-fits-type-p
           (:induction len)))

(defrulel escape-list-uncaptured-without-labels
  (equal (escape-list-uncaptured escapes nil)
         (escape-list-fix escapes))
  :induct (escape-list-uncaptured escapes nil)
  :enable escape-list-uncaptured)

(defrulel escape-list-captured-without-labels
  (equal (escape-list-captured escapes nil) nil)
  :induct (escape-list-captured escapes nil)
  :enable escape-list-captured)

; The loops and labeled blocks around the elaborated tree
; and around the adjusted one have the same labels and kinds.

(local
 (define breakables-align-p ((breakables1 breakable-listp)
                             (breakables2 breakable-listp))
   :returns (yes/no booleanp)
   (if (endp breakables1)
       (endp breakables2)
     (and (consp breakables2)
          (equal (breakable->label (car breakables1))
                 (breakable->label (car breakables2)))
          (equal (breakable->kind (car breakables1))
                 (breakable->kind (car breakables2)))
          (breakables-align-p (cdr breakables1) (cdr breakables2))))
   :hooks ((:fix :hints (("Goal" :induct t))))
   ///
   (defrule breakables-align-p-of-cons
     (equal (breakables-align-p (cons breakable1 breakables1)
                                (cons breakable2 breakables2))
            (and (equal (breakable->label breakable1)
                        (breakable->label breakable2))
                 (equal (breakable->kind breakable1)
                        (breakable->kind breakable2))
                 (breakables-align-p breakables1 breakables2))))))

(defrulel breakable-list-target-when-breakables-align-p
  (implies (breakables-align-p breakables1 breakables2)
           (b* (((mv found1 target1)
                 (breakable-list-target label breakables1))
                ((mv found2 target2)
                 (breakable-list-target label breakables2)))
             (and (equal found1 found2)
                  (equal (breakable->kind target1)
                         (breakable->kind target2)))))
  :induct (breakables-align-p breakables1 breakables2)
  :enable (breakables-align-p breakable-list-target))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What adjusting keeps of a tree.

; The members of a clique suggest no induction:
; this is the one of the functions on lists of parts,
; with their typings and the types that they are coerced to.

(local
 (defun parts-induct (parts typings types)
   (declare (xargs :guard t))
   (if (atom parts)
       (list typings types)
     (parts-induct (cdr parts)
                   (and (consp typings) (cdr typings))
                   (and (consp types) (cdr types))))))

(defrulel expression-kind-of-expression-adjust
  (equal (rust$::expression-kind
          (expression-adjust expr typing hint targets env))
         (rust$::expression-kind expr))
  :expand (expression-adjust expr typing hint targets env))

(defrulel len-of-expression-list-adjust
  (equal (len (expression-list-adjust exprs typings types targets env))
         (len exprs))
  :induct (parts-induct exprs typings types)
  :expand (expression-list-adjust exprs typings types targets env))

(defrulel struct-expr-field-list-keys-of-struct-expr-field-list-adjust
  (equal (struct-expr-field-list-keys
          (struct-expr-field-list-adjust fields
                                         typings
                                         item-fields
                                         targets
                                         env))
         (struct-expr-field-list-keys fields))
  :induct (parts-induct fields typings nil)
  :enable (struct-expr-field-list-keys struct-expr-field-key)
  :expand ((struct-expr-field-list-adjust fields
                                          typings
                                          item-fields
                                          targets
                                          env)
           (:free (typing) (struct-expr-field-adjust (car fields)
                                                     typing
                                                     item-fields
                                                     targets
                                                     env))))

(defrulel match-arm-patterns-of-match-arm-adjust
  (b* ((new-arm (match-arm-adjust arm typing hint type targets env)))
    (and (equal (rust$::match-arm->pattern new-arm)
                (rust$::match-arm->pattern arm))
         (iff (rust$::match-arm->guard new-arm)
              (rust$::match-arm->guard arm))))
  :expand (match-arm-adjust arm typing hint type targets env))

(defrulel match-arm-list-unguarded-patterns-of-match-arm-list-adjust
  (equal (match-arm-list-unguarded-patterns
          (match-arm-list-adjust arms typings hint type targets env))
         (match-arm-list-unguarded-patterns arms))
  :induct (parts-induct arms typings nil)
  :enable match-arm-list-unguarded-patterns
  :expand (match-arm-list-adjust arms typings hint type targets env))

(defrulel adjusted-conditions-env-of-conditions-adjust
  (equal (adjusted-conditions-env (conditions-adjust conditions
                                                     typing
                                                     targets
                                                     env0)
                                  type
                                  env)
         (adjusted-conditions-env conditions type env))
  :enable adjusted-conditions-env
  :expand (conditions-adjust conditions typing targets env0))

; Statements.

(defrulel statement-of-statement-adjust
  (b* ((new-stmt (statement-adjust stmt typing targets env)))
    (and (equal (rust$::statement-kind new-stmt)
                (rust$::statement-kind stmt))
         (implies (equal (rust$::statement-kind stmt) :let-statement)
                  (and (equal (rust$::let-statement->type new-stmt)
                              (rust$::let-statement->type stmt))
                       (equal (rust$::let-statement->pattern new-stmt)
                              (rust$::let-statement->pattern stmt))))
         (implies (equal (rust$::statement-kind stmt) :expression-statement)
                  (equal (rust$::expression-statement->semicolon new-stmt)
                         (rust$::expression-statement->semicolon stmt)))))
  :expand (statement-adjust stmt typing targets env))

(defrulel statement-list-env-of-statement-list-adjust
  (equal (statement-list-env (statement-list-adjust stmts typings targets env0)
                             env)
         (statement-list-env stmts env))
  :induct (list (statement-list-env stmts env)
                (parts-induct stmts typings nil))
  :enable statement-list-env
  :expand (statement-list-adjust stmts typings targets env0))

; Statements without a trailing expression.

(defrulel statement-list-trailing-expression-of-statement-list-adjust
  (implies (not (statement-list-trailing-expression stmts))
           (not (statement-list-trailing-expression
                 (statement-list-adjust stmts typings targets env))))
  :induct (parts-induct stmts typings nil)
  :enable statement-list-trailing-expression
  :expand ((statement-list-adjust stmts typings targets env)
           (:free (typings)
                  (statement-list-adjust (cdr stmts) typings targets env))))

(defrulel statement-list-without-trailing-expression-when-none
  (implies (not (statement-list-trailing-expression stmts))
           (equal (statement-list-without-trailing-expression stmts)
                  (rust$::statement-list-fix stmts)))
  :induct (len stmts)
  :enable (statement-list-without-trailing-expression
           statement-list-trailing-expression
           (:induction len)))

; Statements whose trailing expression is replaced.

(defrulel statement-list-trailing-statement-with-trailing-expression
  (implies (statement-list-trailing-expression stmts)
           (b* ((new-stmts (statement-list-trailing-statement stmts expr)))
             (and (consp new-stmts)
                  (equal (statement-list-trailing-expression new-stmts)
                         (rust$::expression-fix expr))
                  (equal (statement-list-without-trailing-expression new-stmts)
                         nil))))
  :induct (len stmts)
  :enable (statement-list-trailing-expression
           statement-list-trailing-statement
           statement-list-without-trailing-expression
           (:induction len)))

(defrulel statement-list-append-not-empty
  (equal (consp (statement-list-append stmts1 stmts2))
         (or (consp stmts1)
             (consp stmts2)))
  :expand (statement-list-append stmts1 stmts2))

(defrulel statement-list-trailing-expression-of-statement-list-append
  (implies (consp stmts2)
           (equal (statement-list-trailing-expression
                   (statement-list-append stmts1 stmts2))
                  (statement-list-trailing-expression stmts2)))
  :induct (len stmts1)
  :enable (statement-list-trailing-expression
           statement-list-append
           (:induction len)))

(defrulel statement-list-without-trailing-expression-of-append
  (implies (consp stmts2)
           (equal (statement-list-without-trailing-expression
                   (statement-list-append stmts1 stmts2))
                  (statement-list-append
                   stmts1
                   (statement-list-without-trailing-expression stmts2))))
  :induct (len stmts1)
  :enable (statement-list-without-trailing-expression
           statement-list-append
           (:induction len)))

(defrulel statement-list-append-of-no-statements
  (equal (statement-list-append stmts nil)
         (rust$::statement-list-fix stmts))
  :induct (len stmts)
  :enable (statement-list-append (:induction len)))

; Blocks: the statements and the tail are adjusted.

(defrulel block-statements-of-block-adjust
  (equal (block-statements (block-adjust block typing hint targets env))
         (statement-list-adjust (block-statements block)
                                (node-typing-list-prefix
                                 (block-statements block)
                                 (node-typing->parts typing))
                                targets
                                env))
  :enable (block-statements block-tail)
  :expand (block-adjust block typing hint targets env))

(defrulel block-tail-of-block-adjust
  (b* ((tail (rust$::expression-option-some->val (block-tail block)))
       (tail-typing (part-0 (node-typing-list-suffix
                             (block-statements block)
                             (node-typing->parts typing))))
       (to (type-with-hint (node-typing->type typing) hint))
       (tail-hint (expression-usable-hint tail tail-typing hint to)))
    (equal (block-tail (block-adjust block typing hint targets env))
           (and (block-tail block)
                (expression-coerce (expression-adjust tail
                                                      tail-typing
                                                      tail-hint
                                                      targets
                                                      env)
                                   (expression-adjusted-type tail
                                                             tail-typing
                                                             tail-hint)
                                   to))))
  :enable (block-statements block-tail)
  :expand (block-adjust block typing hint targets env))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Typings.

(defrulel equal-of-node-typing-fix-and-node-typing
  (equal (equal (node-typing-fix typing)
                (node-typing type diverges escapes parts))
         (and (equal (node-typing->type typing) (type-fix type))
              (equal (node-typing->diverges typing) (acl2::bool-fix diverges))
              (equal (node-typing->escapes typing) (escape-list-fix escapes))
              (equal (node-typing->parts typing)
                     (node-typing-list-fix parts)))))

(defrulel adjusted-typing-no-value-p-of-adjusted-typing
  (equal (adjusted-typing-no-value-p (adjusted-typing type diverges parts))
         (or (acl2::bool-fix diverges)
             (equal (type-kind type) :never)))
  :enable adjusted-typing-no-value-p)

(defrulel adjusted-typing->type-of-expression-adjusted-typing
  (equal (adjusted-typing->type
          (expression-adjusted-typing expr typing hint targets env))
         (expression-adjusted-type expr typing hint))
  :expand (expression-adjusted-typing expr typing hint targets env))

(defrulel adjusted-typing->type-of-block-adjusted-typing
  (equal (adjusted-typing->type
          (block-adjusted-typing block typing hint targets env))
         (type-with-hint (node-typing->type typing) hint))
  :expand (block-adjusted-typing block typing hint targets env))

(defrulel adjusted-typing->type-of-conditions-adjusted-typing
  (implies (conditions-typing-p conditions typing env)
           (equal (adjusted-typing->type
                   (conditions-adjusted-typing conditions typing targets env0))
                  (node-typing->type typing)))
  :expand ((conditions-typing-p conditions typing env)
           (conditions-adjusted-typing conditions typing targets env0)))

; A constructor fixes its type, which type-fix-when-never turns into
; the constant (type-never) when the kind is :never;
; a type that is not fixed needs the same.

(defrulel equal-of-never-when-type-kind-never
  (implies (and (typep x)
                (equal (type-kind x) :never))
           (equal (equal x '(:never)) t))
  :use type-fix-when-never
  :disable type-fix-when-never)

(defrulel type-option-some->val-when-typep
  (implies (typep type)
           (equal (type-option-some->val type) type))
  :enable type-option-some->val)

; An expression with one or two parts.

(defrulel node-typing-list-any-diverges-of-one-part
  (implies (equal parts (list (part-0 parts)))
           (equal (node-typing-list-any-diverges parts)
                  (node-typing->diverges (part-0 parts))))
  :use (:instance node-typing-list-any-diverges
                  (typings (list (part-0 parts)))))

(defrulel node-typing-list-any-diverges-of-two-parts
  (implies (equal parts (list (part-0 parts) (part-1 parts)))
           (equal (node-typing-list-any-diverges parts)
                  (or (node-typing->diverges (part-0 parts))
                      (node-typing->diverges (part-1 parts)))))
  :use ((:instance node-typing-list-any-diverges
                   (typings (list (part-0 parts) (part-1 parts))))
        (:instance node-typing-list-any-diverges
                   (typings (list (part-1 parts))))))

; An expression that diverges as a place that is not read
; also diverges as one that is.

(defrulel expression-diverges-p-when-read
  (implies (and (expression-diverges-p expr read typing)
                (expression-typing-p expr typing env expected))
           (or (node-typing->diverges typing)
               (equal (type-kind (node-typing->type typing)) :never)))
  :rule-classes nil
  :induct (expression-diverges-p expr read typing)
  :enable (expression-diverges-p expression-place-form-p)
  :expand (:free (expected) (expression-typing-p expr typing env expected)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The claims of the induction.

; Each says of a tree with a typing, in an environment
; with other loops and labeled blocks for the adjusted tree:
; if the values of the breaks that leave the tree fit their targets,
; the adjusted tree has the typing that is computed,
; and does not have a value if the tree diverges.

(local
 (define context-fits-p ((escapes escape-listp)
                         (env typing-envp)
                         (targets break-target-listp)
                         (bs breakable-listp))
   :returns (yes/no booleanp)
   (and (not (typing-env->beyond-r0 env))
        (breakables-align-p bs (typing-env->breakables env))
        (escape-list-fits-p escapes targets bs))))

(local
 (define expression-claim-p ((expr rust$::expressionp)
                             (typing node-typingp)
                             (env typing-envp)
                             (expected type-optionp)
                             (hint type-optionp)
                             (targets break-target-listp)
                             (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typing (expression-adjusted-typing expr
                                                typing
                                                hint
                                                targets
                                                (env-of-function env))))
     (implies (and (expression-typing-p expr typing env expected)
                   (expression-patterns-p expr typing (env-of-crate env))
                   (context-fits-p (node-typing->escapes typing)
                                   env
                                   targets
                                   bs))
              (and (adjusted-expression-typing-p
                    (expression-adjust expr
                                       typing
                                       hint
                                       targets
                                       (env-of-function env))
                    new-typing
                    (env-with-breakables bs env))
                   (implies (node-typing->diverges typing)
                            (adjusted-typing-no-value-p new-typing)))))))

; The type of an if or of a match, whose branches or arms get a hint.

(defrulel expression-adjusted-type-of-construct
  (implies (or (equal (rust$::expression-kind expr) :if-expression)
               (equal (rust$::expression-kind expr) :match-expression))
           (equal (expression-adjusted-type expr typing hint)
                  (type-with-hint (node-typing->type typing) hint)))
  :expand (expression-adjusted-type expr typing hint))

; The lemma for a kind of expressions, from the claims of the parts.
; The form is that of the expressions of the kind,
; for which the judgment of typing for adjusted crates is expanded.
; A construct has the type that the last lemma gives,
; and the claims of its parts are used as rules.
; The lemma is local. The macro is not, since its calls are events of the book.

(defmacro def-expression-claim (kind form
                                     &key
                                     claims enable disable expand use
                                     construct)
  `(defrulel ,(acl2::packn-pos (list 'expression-claim-p-when-
                                     (symbol-name kind))
                               'expression-claim-p)
     (implies (and (equal (rust$::expression-kind expr) ,kind)
                   ,@claims)
              (expression-claim-p expr typing env expected hint targets bs))
     :enable (,@(and (not construct) '(expression-claim-p))
              context-fits-p
              adjusted-expression-diverges-p
              ,@enable)
     :expand ((expression-claim-p expr typing env expected hint targets bs)
              (expression-typing-p expr typing env expected)
              (expression-patterns-p expr typing (env-of-crate env))
              (expression-adjust expr
                                 typing
                                 hint
                                 targets
                                 (env-of-function env))
              (expression-adjusted-typing expr
                                          typing
                                          hint
                                          targets
                                          (env-of-function env))
              ,@(and (not construct)
                     '((expression-adjusted-type expr typing hint)))
              (:free (x1 x2 x3 x4 x5 x6 x7 typing env)
                     (adjusted-expression-typing-p ,form typing env))
              ,@expand)
     ,@(and disable `(:disable ,disable))
     ,@(and use `(:use ,use))))

(def-expression-claim :literal-expression expr)

(def-expression-claim :path-expression expr)

; An expression of type ! has no value, also when it is adjusted.

(defrulel type-kind-never-of-expression-adjusted-type
  (implies (expression-typing-p expr typing env expected)
           (equal (equal (type-kind (expression-adjusted-type expr
                                                              typing
                                                              hint))
                         :never)
                  (equal (type-kind (node-typing->type typing)) :never)))
  :induct (expression-adjusted-type expr typing hint)
  :enable expression-adjusted-type
  :expand (:free (expected) (expression-typing-p expr typing env expected)))

(defrulel adjusted-typing-no-value-p-when-never
  (implies (and (equal (type-kind (node-typing->type typing)) :never)
                (expression-typing-p expr typing env expected))
           (adjusted-typing-no-value-p
            (expression-adjusted-typing expr typing hint targets env0)))
  :expand (:free (typing) (adjusted-typing-no-value-p typing)))

; The claim of an operand, with its typing, expected type, and hint.

(local
 (defmacro operand-claim (accessor part &key expected hint)
   `(expression-claim-p (,accessor expr)
                        (,part (node-typing->parts typing))
                        env
                        ,expected
                        ,hint
                        targets
                        bs)))

(def-expression-claim :borrow-expression
  (rust$::borrow-expression x1 x2 x3 x4 x5 x6)
  :claims ((operand-claim rust$::borrow-expression->expression
                          part-0
                          :expected
                          (if (rust$::borrow-expression->and-and expr)
                              (expected-referent (expected-referent expected))
                            (expected-referent expected))
                          :hint
                          (if (rust$::borrow-expression->and-and expr)
                              (expected-referent (expected-referent hint))
                            (expected-referent hint))))
  :use (:instance expression-diverges-p-when-read
                  (expr (rust$::borrow-expression->expression expr))
                  (read nil)
                  (typing (part-0 (node-typing->parts typing)))
                  (expected
                   (if (rust$::borrow-expression->and-and expr)
                       (expected-referent (expected-referent expected))
                     (expected-referent expected)))))

(def-expression-claim :dereference-expression
  (rust$::dereference-expression x1 x2 x3)
  :claims ((operand-claim rust$::dereference-expression->expression part-0)))

(def-expression-claim :negation-expression
  (rust$::negation-expression x1 x2 x3 x4)
  :claims ((operand-claim rust$::negation-expression->expression
                          part-0
                          :expected expected)))

(def-expression-claim :arithmetic-or-logical-expression
  (rust$::arithmetic-or-logical-expression x1 x2 x3 x4 x5)
  :claims ((operand-claim rust$::arithmetic-or-logical-expression->left
                          part-0)
           (operand-claim rust$::arithmetic-or-logical-expression->right
                          part-1)))

(def-expression-claim :comparison-expression
  (rust$::comparison-expression x1 x2 x3 x4 x5)
  :claims ((operand-claim rust$::comparison-expression->left part-0)
           (operand-claim rust$::comparison-expression->right part-1)))

(defrulel implicitly-coercible-p-to-no-reference
  (implies (not (equal (type-kind to) :reference))
           (equal (implicitly-coercible-p from to)
                  (coercible-p from to)))
  :enable implicitly-coercible-p)

(def-expression-claim :lazy-boolean-expression
  (rust$::lazy-boolean-expression x1 x2 x3 x4 x5)
  :claims ((operand-claim rust$::lazy-boolean-expression->left
                          part-0
                          :expected (type-bool))
           (operand-claim rust$::lazy-boolean-expression->right
                          part-1
                          :expected (type-bool))))

(def-expression-claim :grouped-expression
  (rust$::grouped-expression x1 x2 x3)
  :claims ((operand-claim rust$::grouped-expression->expression
                          part-0
                          :expected expected
                          :hint hint))
  :enable (adjusted-typing-no-value-p))

; A cast is coerced if it is allowed as a coercion.

(defrulel coercible-p-when-implicitly-coercible-p
  (implies (implicitly-coercible-p from to)
           (coercible-p from to))
  :enable implicitly-coercible-p)

(defrulel expression-coerce-to-no-reference
  (implies (not (equal (type-kind to) :reference))
           (equal (expression-coerce expr from to)
                  (rust$::expression-fix expr)))
  :enable (expression-coerce coercion-deref-count))

(defrulel adjusted-typing-coerce-to-no-reference
  (implies (not (equal (type-kind to) :reference))
           (equal (adjusted-typing-coerce expr typing from to)
                  (adjusted-typing-fix typing)))
  :enable (adjusted-typing-coerce coercion-deref-count))

(defrulel cast-allowed-p-of-adjusted-type
  (implies (cast-allowed-p from to)
           (b* ((new-type (adjusted-typing->type
                           (adjusted-typing-coerce expr typing from to))))
             (implies (equal (adjusted-typing->type typing) (type-fix from))
                      (and (cast-allowed-p new-type to)
                           (implies (equal (type-kind new-type) :reference)
                                    (implicitly-coercible-p new-type to))))))
  :enable cast-allowed-p)

(defrulel adjusted-expression-typing-p-of-expression-coerce-for-cast
  (implies (and (adjusted-expression-typing-p expr typing env)
                (equal (rust$::expression-kind expr0)
                       (rust$::expression-kind expr))
                (equal (adjusted-typing->type typing) (type-fix from))
                (cast-allowed-p from to))
           (adjusted-expression-typing-p
            (expression-coerce expr from to)
            (adjusted-typing-coerce expr0 typing from to)
            env))
  :enable cast-allowed-p)

(defrulel cast-of-reference-is-to-reference
  (implies (and (cast-allowed-p from to)
                (equal (type-kind from) :reference))
           (and (coercible-p from to)
                (equal (type-kind to) :reference)))
  :rule-classes :forward-chaining
  :enable (cast-allowed-p coercible-p))

(def-expression-claim :type-cast-expression
  (rust$::type-cast-expression x1 x2 x3 x4)
  :claims ((operand-claim rust$::type-cast-expression->expression part-0)))

(def-expression-claim :assignment-expression
  (rust$::assignment-expression x1 x2 x3 x4)
  :claims ((operand-claim rust$::assignment-expression->left part-0)
           (operand-claim rust$::assignment-expression->right
                          part-1
                          :expected
                          (node-typing->type
                           (part-0 (node-typing->parts typing)))))
  :use (:instance expression-diverges-p-when-read
                  (expr (rust$::assignment-expression->left expr))
                  (read nil)
                  (typing (part-0 (node-typing->parts typing)))
                  (expected nil)))

(def-expression-claim :compound-assignment-expression
  (rust$::compound-assignment-expression x1 x2 x3 x4 x5)
  :claims ((operand-claim rust$::compound-assignment-expression->left part-0)
           (operand-claim rust$::compound-assignment-expression->right
                          part-1)))

; Fields and elements.

(defrulel type-array-after-all-derefs
  (implies (type-autoderef-array type)
           (b* ((new-type (type-after-derefs (type-reference-depth type)
                                             type)))
             (and (equal (type-kind new-type) :array)
                  (equal (type-array->type new-type)
                         (type-autoderef-array type)))))
  :use type-autoderef-array-of-type-after-derefs
  :disable type-autoderef-array-of-type-after-derefs
  :expand (type-autoderef-array
           (type-after-derefs (type-reference-depth type) type)))

(def-expression-claim :index-expression
  (rust$::index-expression x1 x2 x3 x4)
  :claims ((operand-claim rust$::index-expression->expression part-0)
           (operand-claim rust$::index-expression->index part-1)))

(def-expression-claim :tuple-indexing-expression
  (rust$::tuple-indexing-expression x1 x2 x3 x4)
  :claims ((operand-claim rust$::tuple-indexing-expression->expression
                          part-0)))

(def-expression-claim :field-expression
  (rust$::field-expression x1 x2 x3 x4)
  :claims ((operand-claim rust$::field-expression->expression part-0)))

; Jumps.

(def-expression-claim :continue-expression expr)

(defrulel expression-option-some->val-when-expressionp
  (implies (rust$::expressionp expr)
           (equal (rust$::expression-option-some->val expr) expr))
  :enable rust$::expression-option-some->val)

; A break is one of those that leave it.

(defrulel escape-fits-p-of-break
  (implies (and (equal (node-typing->escapes typing)
                       (append escapes (list (escape label input))))
                (escape-list-fits-p (node-typing->escapes typing) targets bs))
           (and (escape-list-fits-p escapes targets bs)
                (escape-fits-p (escape label input) targets bs)))
  :rule-classes nil
  :enable escape-list-fits-p)

(def-expression-claim :break-expression
  (rust$::break-expression x1 x2 x3 x4)
  :claims
  ((b* ((expr? (rust$::break-expression->expression expr))
        (value (rust$::expression-option-some->val expr?))
        (label (label-name (rust$::break-expression->label expr)))
        ((mv & breakable)
         (breakable-list-target label (typing-env->breakables env)))
        ((mv & target) (break-target-list-lookup label targets))
        (value-typing (part-0 (node-typing->parts typing))))
     (implies expr?
              (expression-claim-p value
                                  value-typing
                                  env
                                  (breakable->expected breakable)
                                  (expression-usable-hint
                                   value
                                   value-typing
                                   (break-target->hint target)
                                   (break-target->type target))
                                  targets
                                  bs))))
  :use ((:instance escape-fits-p-of-break
                   (escapes (node-typing->escapes
                             (part-0 (node-typing->parts typing))))
                   (label (label-name (rust$::break-expression->label expr)))
                   (input (coercion-input-value
                           (node-typing->type
                            (part-0 (node-typing->parts typing))))))
        (:instance escape-fits-p-of-break
                   (escapes nil)
                   (label (label-name (rust$::break-expression->label expr)))
                   (input (coercion-input-unit))))
  :enable (escape-fits-p input-fits-type-p))

(def-expression-claim :return-expression
  (rust$::return-expression x1 x2 x3)
  :claims
  ((b* ((expr? (rust$::return-expression->expression expr)))
     (implies expr?
              (expression-claim-p (rust$::expression-option-some->val expr?)
                                  (part-0 (node-typing->parts typing))
                                  env
                                  (typing-env->return-type env)
                                  nil
                                  targets
                                  bs)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lists of parts.

; The judgment of typing takes the first typing of a list as it is,
; and the other functions take it as a part.

(defrulel node-typing-of-first-part
  (implies (consp typings)
           (and (equal (node-typing->type (car typings))
                       (node-typing->type (part-0 typings)))
                (equal (node-typing->diverges (car typings))
                       (node-typing->diverges (part-0 typings)))
                (equal (node-typing->escapes (car typings))
                       (node-typing->escapes (part-0 typings)))))
  :enable part-0)

(defrulel expression-typing-p-of-node-typing-fix
  (equal (expression-typing-p expr (node-typing-fix typing) env expected)
         (expression-typing-p expr typing env expected))
  :expand (:free (typing) (expression-typing-p expr typing env expected)))

(defrulel expression-typing-p-of-first-part
  (implies (consp typings)
           (equal (expression-typing-p expr (car typings) env expected)
                  (expression-typing-p expr (part-0 typings) env expected)))
  :enable part-0)

(defrulel struct-expr-field-typing-p-of-first-part
  (implies (consp typings)
           (equal (struct-expr-field-typing-p field (car typings) env fields)
                  (struct-expr-field-typing-p field
                                              (part-0 typings)
                                              env
                                              fields)))
  :enable part-0
  :disable (expression-typing-p-of-first-part node-typing-of-first-part)
  :expand (:free (typing)
                 (struct-expr-field-typing-p field typing env fields)))

(defrulel match-arm-typing-p-of-first-part
  (implies (consp typings)
           (equal (match-arm-typing-p arm (car typings) env type expected)
                  (match-arm-typing-p arm (part-0 typings) env type expected)))
  :enable part-0
  :disable (expression-typing-p-of-first-part node-typing-of-first-part)
  :expand (:free (typing) (match-arm-typing-p arm typing env type expected)))

(defrulel statement-typing-p-of-first-part
  (implies (consp typings)
           (equal (statement-typing-p stmt (car typings) env)
                  (statement-typing-p stmt (part-0 typings) env)))
  :enable part-0
  :disable (expression-typing-p-of-first-part node-typing-of-first-part)
  :expand (:free (typing) (statement-typing-p stmt typing env)))

; The arguments of a call, and the elements of a tuple.

(local
 (define expression-list-claim-p ((exprs rust$::expression-listp)
                                  (typings node-typing-listp)
                                  (env typing-envp)
                                  (expecteds type-option-listp)
                                  (types type-listp)
                                  (targets break-target-listp)
                                  (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typings (expression-list-adjusted-typings exprs
                                                       typings
                                                       types
                                                       targets
                                                       (env-of-function env))))
     (implies (and (expression-list-typing-p exprs typings env expecteds)
                   (type-list-coercible-p (node-typing-list-types typings)
                                          types)
                   (expression-list-patterns-p exprs
                                               typings
                                               (env-of-crate env))
                   (context-fits-p (node-typing-list-escapes typings)
                                   env
                                   targets
                                   bs))
              (and (adjusted-expression-list-typing-p
                    (expression-list-adjust exprs
                                            typings
                                            types
                                            targets
                                            (env-of-function env))
                    new-typings
                    types
                    (env-with-breakables bs env))
                   (implies (node-typing-list-any-diverges typings)
                            (adjusted-typing-list-any-no-value-p
                             new-typings)))))))

(defrulel expression-list-claim-p-when-empty
  (implies (not (consp exprs))
           (expression-list-claim-p exprs
                                    typings
                                    env
                                    expecteds
                                    types
                                    targets
                                    bs))
  :enable (expression-list-claim-p
           node-typing-list-types
           type-list-coercible-p
           node-typing-list-any-diverges)
  :expand ((expression-list-typing-p exprs typings env expecteds)
           (expression-list-adjust exprs
                                   typings
                                   types
                                   targets
                                   (env-of-function env))
           (expression-list-adjusted-typings exprs
                                             typings
                                             types
                                             targets
                                             (env-of-function env))
           (adjusted-expression-list-typing-p nil
                                              nil
                                              types
                                              (env-with-breakables bs env))))

(defrulel expression-list-claim-p-when-not-empty
  (implies (and (consp exprs)
                (expression-claim-p (car exprs)
                                    (part-0 typings)
                                    env
                                    (and (consp expecteds) (car expecteds))
                                    nil
                                    targets
                                    bs)
                (expression-list-claim-p (cdr exprs)
                                         (and (consp typings) (cdr typings))
                                         env
                                         (and (consp expecteds)
                                              (cdr expecteds))
                                         (and (consp types) (cdr types))
                                         targets
                                         bs))
           (expression-list-claim-p exprs
                                    typings
                                    env
                                    expecteds
                                    types
                                    targets
                                    bs))
  :enable (expression-list-claim-p expression-claim-p context-fits-p)
  :expand ((expression-list-typing-p exprs typings env expecteds)
           (expression-list-patterns-p exprs typings (env-of-crate env))
           (node-typing-list-types typings)
           (node-typing-list-escapes typings)
           (node-typing-list-any-diverges typings)
           (:free (types1) (type-list-coercible-p types1 types))
           (expression-list-adjust exprs
                                   typings
                                   types
                                   targets
                                   (env-of-function env))
           (expression-list-adjusted-typings exprs
                                             typings
                                             types
                                             targets
                                             (env-of-function env))
           (:free (expr exprs typing typings)
                  (adjusted-expression-list-typing-p
                   (cons expr exprs)
                   (cons typing typings)
                   types
                   (env-with-breakables bs env)))
           (:free (typing typings)
                  (adjusted-typing-list-any-no-value-p
                   (cons typing typings)))))

; The elements of an array, coerced to one type.

(local
 (define array-element-list-claim-p ((exprs rust$::expression-listp)
                                     (typings node-typing-listp)
                                     (env typing-envp)
                                     (expected type-optionp)
                                     (hint type-optionp)
                                     (type typep)
                                     (targets break-target-listp)
                                     (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((types (type-copies exprs type))
        (new-typings (expression-list-adjusted-typings exprs
                                                       typings
                                                       types
                                                       targets
                                                       (env-of-function env))))
     (implies (and (array-element-list-typing-p exprs
                                                typings
                                                env
                                                expected
                                                hint)
                   (input-list-fits-type-p (node-typing-list-inputs typings)
                                           type)
                   (expression-list-patterns-p exprs
                                               typings
                                               (env-of-crate env))
                   (context-fits-p (node-typing-list-escapes typings)
                                   env
                                   targets
                                   bs))
              (and (adjusted-expression-list-typing-p
                    (expression-list-adjust exprs
                                            typings
                                            types
                                            targets
                                            (env-of-function env))
                    new-typings
                    types
                    (env-with-breakables bs env))
                   (implies (node-typing-list-any-diverges typings)
                            (adjusted-typing-list-any-no-value-p
                             new-typings)))))))

(defrulel array-element-list-claim-p-when-empty
  (implies (not (consp exprs))
           (array-element-list-claim-p exprs
                                       typings
                                       env
                                       expected
                                       hint
                                       type
                                       targets
                                       bs))
  :enable (array-element-list-claim-p
           type-copies
           node-typing-list-any-diverges)
  :expand ((:free (expected hint)
                  (array-element-list-typing-p exprs
                                               typings
                                               env
                                               expected
                                               hint))
           (expression-list-adjust exprs
                                   typings
                                   nil
                                   targets
                                   (env-of-function env))
           (expression-list-adjusted-typings exprs
                                             typings
                                             nil
                                             targets
                                             (env-of-function env))
           (adjusted-expression-list-typing-p nil
                                              nil
                                              nil
                                              (env-with-breakables bs env))))

(defrulel array-element-list-claim-p-when-not-empty
  (implies (and (consp exprs)
                (expression-claim-p (car exprs)
                                    (part-0 typings)
                                    env
                                    (type-option-case expected
                                                      :some expected
                                                      :none hint)
                                    nil
                                    targets
                                    bs)
                (array-element-list-claim-p
                 (cdr exprs)
                 (and (consp typings) (cdr typings))
                 env
                 expected
                 (type-option-case
                  hint
                  :some hint
                  :none (b* ((type1 (node-typing->type (part-0 typings))))
                          (if (type-case type1 :never) nil type1)))
                 type
                 targets
                 bs))
           (array-element-list-claim-p exprs
                                       typings
                                       env
                                       expected
                                       hint
                                       type
                                       targets
                                       bs))
  :enable (array-element-list-claim-p
           expression-claim-p
           context-fits-p
           input-list-fits-type-p
           input-fits-type-p)
  :expand ((:free (expected hint)
                  (array-element-list-typing-p exprs
                                               typings
                                               env
                                               expected
                                               hint))
           (expression-list-patterns-p exprs typings (env-of-crate env))
           (type-copies exprs type)
           (node-typing-list-inputs typings)
           (node-typing-list-escapes typings)
           (node-typing-list-any-diverges typings)
           (:free (types)
                  (expression-list-adjust exprs
                                          typings
                                          types
                                          targets
                                          (env-of-function env)))
           (:free (types)
                  (expression-list-adjusted-typings exprs
                                                    typings
                                                    types
                                                    targets
                                                    (env-of-function env)))
           (:free (expr exprs typing typings type types)
                  (adjusted-expression-list-typing-p
                   (cons expr exprs)
                   (cons typing typings)
                   (cons type types)
                   (env-with-breakables bs env)))
           (:free (typing typings)
                  (adjusted-typing-list-any-no-value-p
                   (cons typing typings)))))

; The fields of a struct expression.

(local
 (define struct-field-claim-p ((field rust$::struct-expr-fieldp)
                               (typing node-typingp)
                               (env typing-envp)
                               (item-fields fieldsp)
                               (targets break-target-listp)
                               (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typing (struct-expr-field-adjusted-typing field
                                                       typing
                                                       item-fields
                                                       targets
                                                       (env-of-function env))))
     (implies (and (struct-expr-field-typing-p field typing env item-fields)
                   (struct-expr-field-patterns-p field
                                                 typing
                                                 (env-of-crate env))
                   (context-fits-p (node-typing->escapes typing)
                                   env
                                   targets
                                   bs))
              (and (adjusted-struct-expr-field-typing-p
                    (struct-expr-field-adjust field
                                              typing
                                              item-fields
                                              targets
                                              (env-of-function env))
                    new-typing
                    item-fields
                    (env-with-breakables bs env))
                   (implies (node-typing->diverges typing)
                            (adjusted-typing-no-value-p new-typing)))))))

(defrulel path-expression-value-type-of-local-path-expression
  (b* ((expr (local-path-expression name)))
    (and (equal (rust$::expression-kind expr) :path-expression)
         (equal (path-expression-value-type
                 (rust$::expression-path-expression->path expr)
                 env)
                (typed-local-list-lookup (rust$::identifier->name name)
                                         (typing-env->locals env)))))
  :enable (local-path-expression
           path-expression-value-type
           path-in-expression-names
           path-expr-segments-plain-p
           path-expr-segment-list-idents
           path-ident-segment-list-names
           path-ident-segment-name))

(defrulel adjusted-expression-typing-p-of-local-path-expression
  (implies (and (equal type
                       (typed-local-list-lookup (rust$::identifier->name name)
                                                (typing-env->locals env)))
                (typep type))
           (adjusted-expression-typing-p (local-path-expression name)
                                         (adjusted-typing type nil nil)
                                         env))
  :expand (:free (typing)
                 (adjusted-expression-typing-p (local-path-expression name)
                                               typing
                                               env)))

(defrulel struct-expr-field-type-of-same-field
  (and (implies (equal (rust$::struct-expr-field-kind field) :shorthand)
                (equal (struct-expr-field-type
                        (rust$::struct-expr-field-identifier
                         info
                         attrs
                         (rust$::struct-expr-field-shorthand->name field)
                         expr)
                        fields)
                       (struct-expr-field-type field fields)))
       (implies (equal (rust$::struct-expr-field-kind field) :identifier)
                (equal (struct-expr-field-type
                        (rust$::struct-expr-field-identifier
                         info
                         attrs
                         (rust$::struct-expr-field-identifier->name field)
                         expr)
                        fields)
                       (struct-expr-field-type field fields)))
       (implies (equal (rust$::struct-expr-field-kind field) :tuple-index)
                (equal (struct-expr-field-type
                        (rust$::struct-expr-field-tuple-index
                         info
                         attrs
                         (rust$::struct-expr-field-tuple-index->index field)
                         expr)
                        fields)
                       (struct-expr-field-type field fields))))
  :enable struct-expr-field-type)

(defrulel expression-coerce-when-no-dereference
  (implies (equal (coercion-deref-count from to) 0)
           (equal (expression-coerce expr from to)
                  (rust$::expression-fix expr)))
  :enable expression-coerce)

(defrulel adjusted-typing-coerce-when-no-dereference
  (implies (equal (coercion-deref-count from to) 0)
           (equal (adjusted-typing-coerce expr typing from to)
                  (adjusted-typing-fix typing)))
  :enable adjusted-typing-coerce)

(defrulel implicitly-coercible-p-when-never
  (implies (equal (type-kind from) :never)
           (implicitly-coercible-p from to))
  :enable coercion-deref-count)

(defrulel struct-field-claim-p-when-parts
  (implies (and (implies (equal (rust$::struct-expr-field-kind field)
                                :identifier)
                         (expression-claim-p
                          (rust$::struct-expr-field-identifier->expression
                           field)
                          typing
                          env
                          (struct-expr-field-type field item-fields)
                          nil
                          targets
                          bs))
                (implies (equal (rust$::struct-expr-field-kind field)
                                :tuple-index)
                         (expression-claim-p
                          (rust$::struct-expr-field-tuple-index->expression
                           field)
                          typing
                          env
                          (struct-expr-field-type field item-fields)
                          nil
                          targets
                          bs)))
           (struct-field-claim-p field typing env item-fields targets bs))
  :enable (struct-field-claim-p expression-claim-p)
  :expand ((struct-expr-field-typing-p field typing env item-fields)
           (struct-expr-field-patterns-p field typing (env-of-crate env))
           (struct-expr-field-adjust field
                                     typing
                                     item-fields
                                     targets
                                     (env-of-function env))
           (struct-expr-field-adjusted-typing field
                                              typing
                                              item-fields
                                              targets
                                              (env-of-function env))
           (:free (typing) (adjusted-struct-expr-field-typing-p
                            (rust$::struct-expr-field-fix field)
                            typing
                            item-fields
                            (env-with-breakables bs env)))
           (:free (info attrs name expr typing)
                  (adjusted-struct-expr-field-typing-p
                   (rust$::struct-expr-field-identifier info attrs name expr)
                   typing
                   item-fields
                   (env-with-breakables bs env)))
           (:free (info attrs index expr typing)
                  (adjusted-struct-expr-field-typing-p
                   (rust$::struct-expr-field-tuple-index info attrs index expr)
                   typing
                   item-fields
                   (env-with-breakables bs env)))))

(local
 (define struct-field-list-claim-p ((fields rust$::struct-expr-field-listp)
                                    (typings node-typing-listp)
                                    (env typing-envp)
                                    (item-fields fieldsp)
                                    (targets break-target-listp)
                                    (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typings (struct-expr-field-list-adjusted-typings
                      fields
                      typings
                      item-fields
                      targets
                      (env-of-function env))))
     (implies (and (struct-expr-field-list-typing-p fields
                                                    typings
                                                    env
                                                    item-fields)
                   (struct-expr-field-list-patterns-p fields
                                                      typings
                                                      (env-of-crate env))
                   (context-fits-p (node-typing-list-escapes typings)
                                   env
                                   targets
                                   bs))
              (and (adjusted-struct-expr-field-list-typing-p
                    (struct-expr-field-list-adjust fields
                                                   typings
                                                   item-fields
                                                   targets
                                                   (env-of-function env))
                    new-typings
                    item-fields
                    (env-with-breakables bs env))
                   (implies (node-typing-list-any-diverges typings)
                            (adjusted-typing-list-any-no-value-p
                             new-typings)))))))

(defrulel struct-field-list-claim-p-when-parts
  (implies (implies (consp fields)
                    (and (struct-field-claim-p (car fields)
                                               (part-0 typings)
                                               env
                                               item-fields
                                               targets
                                               bs)
                         (struct-field-list-claim-p (cdr fields)
                                                    (and (consp typings)
                                                         (cdr typings))
                                                    env
                                                    item-fields
                                                    targets
                                                    bs)))
           (struct-field-list-claim-p fields
                                      typings
                                      env
                                      item-fields
                                      targets
                                      bs))
  :enable (struct-field-list-claim-p struct-field-claim-p context-fits-p)
  :expand ((struct-expr-field-list-typing-p fields typings env item-fields)
           (struct-expr-field-list-patterns-p fields
                                              typings
                                              (env-of-crate env))
           (node-typing-list-escapes typings)
           (node-typing-list-any-diverges typings)
           (struct-expr-field-list-adjust fields
                                          typings
                                          item-fields
                                          targets
                                          (env-of-function env))
           (struct-expr-field-list-adjusted-typings fields
                                                    typings
                                                    item-fields
                                                    targets
                                                    (env-of-function env))
           (adjusted-struct-expr-field-list-typing-p
            nil
            nil
            item-fields
            (env-with-breakables bs env))
           (:free (field fields typing typings)
                  (adjusted-struct-expr-field-list-typing-p
                   (cons field fields)
                   (cons typing typings)
                   item-fields
                   (env-with-breakables bs env)))
           (:free (typing typings)
                  (adjusted-typing-list-any-no-value-p
                   (cons typing typings)))))

; Conditions.

(local
 (define conditions-claim-p ((conditions rust$::conditionsp)
                             (typing node-typingp)
                             (env typing-envp)
                             (targets break-target-listp)
                             (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typing (conditions-adjusted-typing conditions
                                                typing
                                                targets
                                                (env-of-function env))))
     (implies (and (conditions-typing-p conditions typing env)
                   (conditions-patterns-p conditions typing (env-of-crate env))
                   (context-fits-p (node-typing->escapes typing)
                                   env
                                   targets
                                   bs))
              (and (adjusted-conditions-typing-p
                    (conditions-adjust conditions
                                       typing
                                       targets
                                       (env-of-function env))
                    new-typing
                    (env-with-breakables bs env))
                   (implies (conditions-diverge-p conditions typing)
                            (adjusted-typing-no-value-p new-typing)))))))

(defrulel conditions-claim-p-when-expression
  (implies (and (equal (rust$::conditions-kind conditions) :expression)
                (expression-claim-p
                 (rust$::conditions-expression->expression conditions)
                 typing
                 env
                 (type-bool)
                 nil
                 targets
                 bs))
           (conditions-claim-p conditions typing env targets bs))
  :enable (conditions-claim-p expression-claim-p conditions-diverge-p)
  :expand ((conditions-typing-p conditions typing env)
           (conditions-patterns-p conditions typing (env-of-crate env))
           (conditions-adjust conditions
                              typing
                              targets
                              (env-of-function env))
           (conditions-adjusted-typing conditions
                                       typing
                                       targets
                                       (env-of-function env))
           (:free (expr typing)
                  (adjusted-conditions-typing-p
                   (rust$::conditions-expression expr)
                   typing
                   (env-with-breakables bs env)))))

(defrulel conditions-claim-p-when-let
  (b* ((let-condition (car (rust$::conditions-let-chain->conditions
                            conditions)))
       (scrutinee (rust$::let-chain-condition-let->scrutinee let-condition)))
    (implies (and (equal (rust$::conditions-kind conditions) :let-chain)
                  (expression-claim-p scrutinee typing env nil nil targets bs))
             (conditions-claim-p conditions typing env targets bs)))
  :use (:instance expression-diverges-p-when-read
                  (expr (rust$::let-chain-condition-let->scrutinee
                         (car (rust$::conditions-let-chain->conditions
                               conditions))))
                  (read (pattern-reads-p
                         (rust$::let-chain-condition-let->pattern
                          (car (rust$::conditions-let-chain->conditions
                                conditions)))))
                  (expected nil))
  :enable (conditions-claim-p expression-claim-p conditions-diverge-p)
  :expand ((conditions-typing-p conditions typing env)
           (conditions-patterns-p conditions typing (env-of-crate env))
           (conditions-adjust conditions
                              typing
                              targets
                              (env-of-function env))
           (conditions-adjusted-typing conditions
                                       typing
                                       targets
                                       (env-of-function env))
           (:free (lets typing)
                  (adjusted-conditions-typing-p
                   (rust$::conditions-let-chain lets)
                   typing
                   (env-with-breakables bs env)))))

(defrulel conditions-claim-p-when-no-let
  (b* ((lets (rust$::conditions-let-chain->conditions conditions)))
    (implies (and (not (equal (rust$::conditions-kind conditions) :expression))
                  (or (not (consp lets))
                      (not (equal (rust$::let-chain-condition-kind (car lets))
                                  :let))))
             (conditions-claim-p conditions typing env targets bs)))
  :enable conditions-claim-p
  :expand (conditions-typing-p conditions typing env))

; The arms of a match.

(local
 (define match-arm-claim-p ((arm rust$::match-armp)
                            (typing node-typingp)
                            (env typing-envp)
                            (scrutinee-type typep)
                            (expected type-optionp)
                            (hint type-optionp)
                            (type typep)
                            (targets break-target-listp)
                            (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typing (match-arm-adjusted-typing arm
                                               typing
                                               hint
                                               type
                                               targets
                                               (env-of-function env))))
     (implies (and (match-arm-typing-p arm typing env scrutinee-type expected)
                   (match-arm-patterns-p arm typing (env-of-crate env))
                   (coercible-p (node-typing->type typing) type)
                   (context-fits-p (node-typing->escapes typing)
                                   env
                                   targets
                                   bs))
              (and (adjusted-match-arm-typing-p
                    (match-arm-adjust arm
                                      typing
                                      hint
                                      type
                                      targets
                                      (env-of-function env))
                    new-typing
                    scrutinee-type
                    type
                    (env-with-breakables bs env))
                   (implies (node-typing->diverges typing)
                            (adjusted-typing-no-value-p new-typing)))))))

(defrulel conditions-option-some->val-when-conditionsp
  (implies (rust$::conditionsp conditions)
           (equal (rust$::conditions-option-some->val conditions) conditions))
  :enable rust$::conditions-option-some->val)

(defrulel match-arm-claim-p-when-parts
  (b* (((rust$::match-arm arm) arm)
       (parts (node-typing->parts typing))
       (body-typing (if arm.guard (part-1 parts) (part-0 parts)))
       (env1 (env-add-locals (pattern-binding-types arm.pattern
                                                    scrutinee-type
                                                    env)
                             env)))
    (implies (and (implies arm.guard
                           (expression-claim-p
                            (rust$::conditions-expression->expression
                             (rust$::conditions-option-some->val arm.guard))
                            (part-0 parts)
                            env1
                            (type-bool)
                            nil
                            targets
                            bs))
                  (expression-claim-p arm.body
                                      body-typing
                                      env1
                                      expected
                                      (expression-usable-hint arm.body
                                                              body-typing
                                                              hint
                                                              type)
                                      targets
                                      bs))
             (match-arm-claim-p arm
                                typing
                                env
                                scrutinee-type
                                expected
                                hint
                                type
                                targets
                                bs)))
  :enable (match-arm-claim-p expression-claim-p context-fits-p)
  :expand ((match-arm-typing-p arm typing env scrutinee-type expected)
           (match-arm-patterns-p arm typing (env-of-crate env))
           (match-arm-adjust arm
                             typing
                             hint
                             type
                             targets
                             (env-of-function env))
           (match-arm-adjusted-typing arm
                                      typing
                                      hint
                                      type
                                      targets
                                      (env-of-function env))
           (:free (conditions typing)
                  (conditions-adjust conditions
                                     typing
                                     targets
                                     (env-of-function env)))
           (:free (conditions typing)
                  (conditions-adjusted-typing conditions
                                              typing
                                              targets
                                              (env-of-function env)))
           (:free (info attrs pattern guard body comma typing)
                  (adjusted-match-arm-typing-p
                   (rust$::match-arm info attrs pattern guard body comma)
                   typing
                   scrutinee-type
                   type
                   (env-with-breakables bs env)))))

(defrulel match-arm-claim-p-when-let-in-guard
  (implies (and (rust$::match-arm->guard arm)
                (not (equal (rust$::conditions-kind
                             (rust$::match-arm->guard arm))
                            :expression)))
           (match-arm-claim-p arm
                              typing
                              env
                              scrutinee-type
                              expected
                              hint
                              type
                              targets
                              bs))
  :enable match-arm-claim-p
  :expand (match-arm-typing-p arm typing env scrutinee-type expected))

(local
 (define match-arm-list-claim-p ((arms rust$::match-arm-listp)
                                 (typings node-typing-listp)
                                 (env typing-envp)
                                 (scrutinee-type typep)
                                 (expected type-optionp)
                                 (hint type-optionp)
                                 (type typep)
                                 (targets break-target-listp)
                                 (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typings (match-arm-list-adjusted-typings arms
                                                      typings
                                                      hint
                                                      type
                                                      targets
                                                      (env-of-function env))))
     (implies (and (match-arm-list-typing-p arms
                                            typings
                                            env
                                            scrutinee-type
                                            expected)
                   (match-arm-list-patterns-p arms typings (env-of-crate env))
                   (input-list-fits-type-p (node-typing-list-inputs typings)
                                           type)
                   (context-fits-p (node-typing-list-escapes typings)
                                   env
                                   targets
                                   bs))
              (and (adjusted-match-arm-list-typing-p
                    (match-arm-list-adjust arms
                                           typings
                                           hint
                                           type
                                           targets
                                           (env-of-function env))
                    new-typings
                    scrutinee-type
                    type
                    (env-with-breakables bs env))
                   (implies (node-typing-list-all-diverge typings)
                            (adjusted-typing-list-all-no-value-p
                             new-typings)))))))

(defrulel match-arm-list-claim-p-when-parts
  (implies (implies (consp arms)
                    (and (match-arm-claim-p (car arms)
                                            (part-0 typings)
                                            env
                                            scrutinee-type
                                            expected
                                            hint
                                            type
                                            targets
                                            bs)
                         (match-arm-list-claim-p (cdr arms)
                                                 (and (consp typings)
                                                      (cdr typings))
                                                 env
                                                 scrutinee-type
                                                 expected
                                                 hint
                                                 type
                                                 targets
                                                 bs)))
           (match-arm-list-claim-p arms
                                   typings
                                   env
                                   scrutinee-type
                                   expected
                                   hint
                                   type
                                   targets
                                   bs))
  :enable (match-arm-list-claim-p
           match-arm-claim-p
           context-fits-p
           input-list-fits-type-p
           input-fits-type-p)
  :expand ((match-arm-list-typing-p arms typings env scrutinee-type expected)
           (match-arm-list-patterns-p arms typings (env-of-crate env))
           (node-typing-list-inputs typings)
           (node-typing-list-escapes typings)
           (node-typing-list-all-diverge typings)
           (match-arm-list-adjust arms
                                  typings
                                  hint
                                  type
                                  targets
                                  (env-of-function env))
           (match-arm-list-adjusted-typings arms
                                            typings
                                            hint
                                            type
                                            targets
                                            (env-of-function env))
           (adjusted-match-arm-list-typing-p nil
                                             nil
                                             scrutinee-type
                                             type
                                             (env-with-breakables bs env))
           (:free (arm arms typing typings)
                  (adjusted-match-arm-list-typing-p
                   (cons arm arms)
                   (cons typing typings)
                   scrutinee-type
                   type
                   (env-with-breakables bs env)))
           (:free (typing typings)
                  (adjusted-typing-list-all-no-value-p
                   (cons typing typings)))))

; Statements.

(local
 (define statement-claim-p ((stmt rust$::statementp)
                            (typing node-typingp)
                            (env typing-envp)
                            (targets break-target-listp)
                            (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typing (statement-adjusted-typing stmt
                                               typing
                                               targets
                                               (env-of-function env))))
     (implies (and (statement-typing-p stmt typing env)
                   (statement-patterns-p stmt typing (env-of-crate env))
                   (context-fits-p (node-typing->escapes typing)
                                   env
                                   targets
                                   bs))
              (and (adjusted-statement-typing-p
                    (statement-adjust stmt
                                      typing
                                      targets
                                      (env-of-function env))
                    new-typing
                    (env-with-breakables bs env))
                   (implies (node-typing->diverges typing)
                            (adjusted-typing-no-value-p new-typing)))))))

(defrulel coercible-p-when-expression-coercible-p
  (implies (expression-coercible-p expr read from to)
           (coercible-p from to))
  :enable expression-coercible-p)

(defrulel statement-claim-p-when-let
  (b* ((init (rust$::expression-option-some->val
              (rust$::let-statement->expression stmt)))
       (type (denoted-type (rust$::type-option-some->val
                            (rust$::let-statement->type stmt))
                           (typing-env->structs env)
                           (typing-env->enums env)))
       (init-typing (part-0 (node-typing->parts typing))))
    (implies (and (equal (rust$::statement-kind stmt) :let-statement)
                  (expression-claim-p init
                                      init-typing
                                      env
                                      type
                                      nil
                                      targets
                                      bs))
             (statement-claim-p stmt typing env targets bs)))
  :use (:instance expression-diverges-p-when-read
                  (expr (rust$::expression-option-some->val
                         (rust$::let-statement->expression stmt)))
                  (read (pattern-no-top-alt-reads-p
                         (rust$::let-statement->pattern stmt)))
                  (typing (part-0 (node-typing->parts typing)))
                  (expected (denoted-type
                             (rust$::type-option-some->val
                              (rust$::let-statement->type stmt))
                             (typing-env->structs env)
                             (typing-env->enums env))))
  :enable (statement-claim-p expression-claim-p pattern-irrefutable-p)
  :expand ((statement-typing-p stmt typing env)
           (statement-patterns-p stmt typing (env-of-crate env))
           (statement-adjust stmt typing targets (env-of-function env))
           (statement-adjusted-typing stmt
                                      typing
                                      targets
                                      (env-of-function env))
           (:free (info attrs pattern type init else typing)
                  (adjusted-statement-typing-p
                   (rust$::let-statement info attrs pattern type init else)
                   typing
                   (env-with-breakables bs env)))))

(defrulel statement-claim-p-when-expression
  (implies (and (equal (rust$::statement-kind stmt) :expression-statement)
                (expression-claim-p
                 (rust$::expression-statement->expression stmt)
                 (part-0 (node-typing->parts typing))
                 env
                 (if (rust$::expression-statement->semicolon stmt)
                     nil
                   (type-unit))
                 nil
                 targets
                 bs))
           (statement-claim-p stmt typing env targets bs))
  :enable (statement-claim-p expression-claim-p)
  :expand ((statement-typing-p stmt typing env)
           (statement-patterns-p stmt typing (env-of-crate env))
           (statement-adjust stmt typing targets (env-of-function env))
           (statement-adjusted-typing stmt
                                      typing
                                      targets
                                      (env-of-function env))
           (:free (info expr semicolon typing)
                  (adjusted-statement-typing-p
                   (rust$::expression-statement info expr semicolon)
                   typing
                   (env-with-breakables bs env)))))

(defrulel statement-claim-p-when-let-without-initializer
  (implies (and (equal (rust$::statement-kind stmt) :let-statement)
                (not (rust$::let-statement->expression stmt)))
           (statement-claim-p stmt typing env targets bs))
  :enable statement-claim-p)

(defrulel statement-claim-p-when-empty-or-item
  (implies (and (not (equal (rust$::statement-kind stmt) :let-statement))
                (not (equal (rust$::statement-kind stmt)
                            :expression-statement)))
           (statement-claim-p stmt typing env targets bs))
  :enable statement-claim-p
  :expand ((statement-typing-p stmt typing env)
           (statement-adjust stmt typing targets (env-of-function env))
           (statement-adjusted-typing stmt
                                      typing
                                      targets
                                      (env-of-function env))
           (:free (typing) (adjusted-statement-typing-p
                            (rust$::statement-fix stmt)
                            typing
                            (env-with-breakables bs env)))))

(local
 (define statement-list-claim-p ((stmts rust$::statement-listp)
                                 (typings node-typing-listp)
                                 (env typing-envp)
                                 (targets break-target-listp)
                                 (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((new-typings (statement-list-adjusted-typings stmts
                                                      typings
                                                      targets
                                                      (env-of-function env))))
     (implies (and (statement-list-typing-p stmts typings env)
                   (statement-list-patterns-p stmts typings (env-of-crate env))
                   (context-fits-p (node-typing-list-escapes typings)
                                   env
                                   targets
                                   bs))
              (and (adjusted-statement-list-typing-p
                    (statement-list-adjust stmts
                                           typings
                                           targets
                                           (env-of-function env))
                    new-typings
                    (env-with-breakables bs env))
                   (implies (node-typing-list-any-diverges typings)
                            (adjusted-typing-list-any-no-value-p
                             new-typings)))))))

; The locals that an adjusted statement binds are those of the statement.

(defrulel statement-list-env-of-one-adjusted-statement
  (equal (statement-list-env
          (list (statement-adjust stmt typing targets env0))
          env)
         (statement-list-env (list stmt) env))
  :enable statement-list-env)

(defrulel statement-list-claim-p-when-parts
  (implies (implies (consp stmts)
                    (and (statement-claim-p (car stmts)
                                            (part-0 typings)
                                            env
                                            targets
                                            bs)
                         (statement-list-claim-p (cdr stmts)
                                                 (and (consp typings)
                                                      (cdr typings))
                                                 (statement-list-env
                                                  (list (car stmts))
                                                  env)
                                                 targets
                                                 bs)))
           (statement-list-claim-p stmts typings env targets bs))
  :enable (statement-list-claim-p statement-claim-p context-fits-p)
  :expand ((statement-list-typing-p stmts typings env)
           (statement-list-patterns-p stmts typings (env-of-crate env))
           (node-typing-list-escapes typings)
           (node-typing-list-any-diverges typings)
           (statement-list-adjust stmts typings targets (env-of-function env))
           (statement-list-adjusted-typings stmts
                                            typings
                                            targets
                                            (env-of-function env))
           (adjusted-statement-list-typing-p nil
                                             nil
                                             (env-with-breakables bs env))
           (:free (stmt stmts typing typings)
                  (adjusted-statement-list-typing-p
                   (cons stmt stmts)
                   (cons typing typings)
                   (env-with-breakables bs env)))
           (:free (typing typings)
                  (adjusted-typing-list-any-no-value-p
                   (cons typing typings)))))

; Blocks. The breaks here are those that leave the statements and the tail:
; the block of a labeled block does not have its own among its breaks.

(local
 (define block-claim-p ((block rust$::block-expressionp)
                        (typing node-typingp)
                        (env typing-envp)
                        (expected type-optionp)
                        (label stringp)
                        (hint type-optionp)
                        (targets break-target-listp)
                        (bs breakable-listp))
   :returns (yes/no booleanp)
   :hooks nil
   (b* ((parts (node-typing->parts typing))
        (new-typing (block-adjusted-typing block
                                           typing
                                           hint
                                           targets
                                           (env-of-function env))))
     (implies (and (block-expression-typing-p block typing env expected label)
                   (block-patterns-p block typing (env-of-crate env))
                   (context-fits-p (node-typing-list-escapes parts)
                                   env
                                   targets
                                   bs))
              (and (adjusted-block-typing-p
                    (block-adjust block
                                  typing
                                  hint
                                  targets
                                  (env-of-function env))
                    new-typing
                    (env-with-breakables bs env))
                   (implies (node-typing-list-any-diverges parts)
                            (adjusted-typing-no-value-p new-typing)))))))

; The parts of a block are those of its statements and of its tail.

(defrulel append-of-node-typing-list-prefix-and-suffix
  (equal (append (node-typing-list-prefix items typings)
                 (node-typing-list-suffix items typings))
         (node-typing-list-fix typings))
  :induct (node-typing-list-prefix items typings)
  :enable (node-typing-list-prefix node-typing-list-suffix))

(defrulel node-typing-list-escapes-of-append
  (equal (node-typing-list-escapes (append typings1 typings2))
         (append (node-typing-list-escapes typings1)
                 (node-typing-list-escapes typings2)))
  :induct (len typings1)
  :enable (node-typing-list-escapes (:induction len)))

(defrulel node-typing-list-any-diverges-of-append
  (equal (node-typing-list-any-diverges (append typings1 typings2))
         (or (node-typing-list-any-diverges typings1)
             (node-typing-list-any-diverges typings2)))
  :induct (len typings1)
  :enable (node-typing-list-any-diverges (:induction len)))

(defrulel parts-of-block
  (b* ((stmt-typings (node-typing-list-prefix stmts typings))
       (tail-typings (node-typing-list-suffix stmts typings)))
    (and (equal (escape-list-fits-p (node-typing-list-escapes typings)
                                    targets
                                    bs)
                (and (escape-list-fits-p
                      (node-typing-list-escapes stmt-typings)
                      targets
                      bs)
                     (escape-list-fits-p
                      (node-typing-list-escapes tail-typings)
                      targets
                      bs)))
         (equal (node-typing-list-any-diverges typings)
                (or (node-typing-list-any-diverges stmt-typings)
                    (node-typing-list-any-diverges tail-typings)))))
  :rule-classes nil
  :use ((:instance node-typing-list-escapes-of-append
                   (typings1 (node-typing-list-prefix stmts typings))
                   (typings2 (node-typing-list-suffix stmts typings)))
        (:instance node-typing-list-any-diverges-of-append
                   (typings1 (node-typing-list-prefix stmts typings))
                   (typings2 (node-typing-list-suffix stmts typings)))))

; The breaks of a labeled block, and its tail or the unit value,
; fit the type of the block.

(defrulel inputs-of-block-fit
  (b* ((stmts (block-statements block))
       (parts (node-typing->parts typing))
       (tail-typings (node-typing-list-suffix stmts parts))
       (labels (if (equal label "") nil (list label)))
       (type (node-typing->type typing)))
    (implies (and (block-expression-typing-p block typing env expected label)
                  (stringp label))
             (and (input-list-fits-type-p
                   (escape-list-captured (node-typing-list-escapes parts)
                                         labels)
                   type)
                  (implies (block-tail block)
                           (coercible-p (node-typing->type
                                         (part-0 tail-typings))
                                        type))
                  (implies (and (not (block-tail block))
                                (not (node-typing-list-any-diverges
                                      (node-typing-list-prefix stmts parts))))
                           (equal type (type-unit))))))
  :rule-classes nil
  :use (:instance
        coerce-many-fits
        (inputs
         (b* ((stmts (block-statements block))
              (parts (node-typing->parts typing))
              (tail-typings (node-typing-list-suffix stmts parts))
              (labels (if (equal label "") nil (list label))))
           (append (escape-list-captured (node-typing-list-escapes parts)
                                         labels)
                   (if (consp tail-typings)
                       (list (coercion-input-value
                              (node-typing->type (car tail-typings))))
                     (if (node-typing-list-any-diverges
                          (node-typing-list-prefix stmts parts))
                         nil
                       (list (coercion-input-unit))))))))
  :enable (input-list-fits-type-p input-fits-type-p)
  :expand (:free (label)
                 (block-expression-typing-p block typing env expected label)))

(defrulel type-with-hint-of-unit
  (implies (equal (type-fix type) (type-unit))
           (equal (type-with-hint type hint)
                  (type-unit)))
  :enable type-with-hint)

(defrulel block-claim-p-when-parts
  (b* ((stmts (block-statements block))
       (tail? (block-tail block))
       (tail (rust$::expression-option-some->val tail?))
       (parts (node-typing->parts typing))
       (tail-typing (part-0 (node-typing-list-suffix stmts parts)))
       (to (type-with-hint (node-typing->type typing) hint)))
    (implies (and (stringp label)
                  (statement-list-claim-p stmts
                                          (node-typing-list-prefix stmts parts)
                                          env
                                          targets
                                          bs)
                  (implies tail?
                           (expression-claim-p tail
                                               tail-typing
                                               (statement-list-env stmts env)
                                               expected
                                               (expression-usable-hint
                                                tail tail-typing hint to)
                                               targets
                                               bs)))
             (block-claim-p block typing env expected label hint targets bs)))
  :use (inputs-of-block-fit
        (:instance parts-of-block
                   (stmts (block-statements block))
                   (typings (node-typing->parts typing))))
  :enable (block-claim-p
           statement-list-claim-p
           expression-claim-p
           context-fits-p)
  :expand ((:free (label)
                  (block-expression-typing-p block typing env expected label))
           (block-patterns-p block typing (env-of-crate env))
           (block-adjusted-typing block
                                  typing
                                  hint
                                  targets
                                  (env-of-function env))
           (:free (new-typing) (adjusted-block-typing-p
                                (block-adjust block
                                              typing
                                              hint
                                              targets
                                              (env-of-function env))
                                new-typing
                                (env-with-breakables bs env)))
           (:free (stmts typings) (node-typing-list-escapes
                                   (node-typing-list-suffix stmts typings)))
           (:free (stmts typings) (node-typing-list-any-diverges
                                   (node-typing-list-suffix stmts typings)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions with blocks.

; The breaks and the divergence of a block that has no label
; are those of its parts.

(defrulel parts-of-block-without-label
  (implies (block-expression-typing-p block typing env expected "")
           (b* ((parts (node-typing->parts typing)))
             (and (equal (escape-list-fits-p (node-typing-list-escapes parts)
                                             targets
                                             bs)
                         (escape-list-fits-p (node-typing->escapes typing)
                                             targets
                                             bs))
                  (equal (node-typing-list-any-diverges parts)
                         (node-typing->diverges typing)))))
  :expand (block-expression-typing-p block typing env expected ""))

(defrulel adjusted-typing-no-value-p-of-block-when-never
  (implies (equal (type-kind (node-typing->type typing)) :never)
           (adjusted-typing-no-value-p
            (block-adjusted-typing block typing hint targets env)))
  :expand (:free (typing) (adjusted-typing-no-value-p typing)))

(def-expression-claim :block-expression
  (rust$::expression-block-expression x1 x2 x3)
  :claims ((block-claim-p (rust$::expression-block-expression->block expr)
                          (part-0 (node-typing->parts typing))
                          env
                          expected
                          ""
                          hint
                          targets
                          bs))
  :enable (block-claim-p))

(defrulel type-with-hint-when-never
  (implies (equal (type-kind type) :never)
           (equal (type-with-hint type hint)
                  (type-never))))

(defrulel typing-env->breakables-of-env-enter-breakable
  (equal (typing-env->breakables (env-enter-breakable label kind expected env))
         (cons (make-breakable :label label :kind kind :expected expected)
               (typing-env->breakables env)))
  :enable env-enter-breakable)

; The breaks that leave a labeled block are those of its parts
; that do not have its label,
; and it does not diverge as a block if a break has its label.

(defrulel parts-of-block-with-label
  (b* ((parts-escapes (node-typing-list-escapes (node-typing->parts typing)))
       (labels (list label)))
    (implies (and (block-expression-typing-p block typing env expected label)
                  (stringp label)
                  (not (equal label "")))
             (and (equal (node-typing->escapes typing)
                         (escape-list-uncaptured parts-escapes labels))
                  (implies (node-typing->diverges typing)
                           (and (not (consp (escape-list-captured parts-escapes
                                                                  labels)))
                                (node-typing-list-any-diverges
                                 (node-typing->parts typing)))))))
  :rule-classes nil
  :expand (block-expression-typing-p block typing env expected label))

(def-expression-claim :label-block-expression
  (rust$::label-block-expression x1 x2 x3 x4)
  :claims
  ((b* ((label (rust$::lifetime->name
                (rust$::label-block-expression->label expr)))
        (body-typing (part-0 (node-typing->parts typing)))
        (new-type (type-with-hint (node-typing->type typing) hint)))
     (block-claim-p (rust$::label-block-expression->block expr)
                    body-typing
                    (env-enter-breakable label (label-kind-block) expected env)
                    expected
                    label
                    hint
                    (break-target-list-enter
                     label
                     (label-kind-block)
                     (change-node-typing body-typing
                                         :escapes
                                         (node-typing-list-escapes
                                          (node-typing->parts body-typing)))
                     hint
                     new-type
                     targets)
                    (cons (make-breakable
                           :label label
                           :kind (label-kind-block)
                           :expected (if (node-typing->diverges typing)
                                         (type-never)
                                       new-type))
                          bs))))
  :use ((:instance inputs-of-block-fit
                   (block (rust$::label-block-expression->block expr))
                   (typing (part-0 (node-typing->parts typing)))
                   (env (env-enter-breakable
                         (rust$::lifetime->name
                          (rust$::label-block-expression->label expr))
                         (label-kind-block)
                         expected
                         env))
                   (label (rust$::lifetime->name
                           (rust$::label-block-expression->label expr))))
        (:instance parts-of-block-with-label
                   (block (rust$::label-block-expression->block expr))
                   (typing (part-0 (node-typing->parts typing)))
                   (env (env-enter-breakable
                         (rust$::lifetime->name
                          (rust$::label-block-expression->label expr))
                         (label-kind-block)
                         expected
                         env))
                   (label (rust$::lifetime->name
                           (rust$::label-block-expression->label expr)))))
  :enable (block-claim-p break-target-list-enter))

; The rules on loops are about the constructors of their targets,
; also when all the components are constants.

(local (in-theory (disable (:e breakable) (:e break-target))))

(def-expression-claim :infinite-loop-expression
  (rust$::infinite-loop-expression x1 x2 x3 x4)
  :claims
  ((b* ((label (label-name (rust$::infinite-loop-expression->label expr)))
        (body-typing (part-0 (node-typing->parts typing)))
        (new-type (type-with-hint (node-typing->type typing) hint)))
     (block-claim-p (rust$::infinite-loop-expression->block expr)
                    body-typing
                    (env-enter-breakable label (label-kind-loop) expected env)
                    (type-unit)
                    ""
                    nil
                    (break-target-list-enter label
                                             (label-kind-loop)
                                             body-typing
                                             hint
                                             new-type
                                             targets)
                    (cons (make-breakable :label label
                                          :kind (label-kind-loop)
                                          :expected new-type)
                          bs))))
  :use (:instance coerce-many-fits
                  (inputs
                   (b* ((label (label-name
                                (rust$::infinite-loop-expression->label
                                 expr))))
                     (escape-list-captured
                      (node-typing->escapes
                       (part-0 (node-typing->parts typing)))
                      (if (equal label "") (list "") (list "" label))))))
  :enable (block-claim-p break-target-list-enter))

; A break of a while has no value.

(local
 (define escape-fits-whiles-p ((escape escapep) (breakables breakable-listp))
   :returns (yes/no booleanp)
   (b* (((mv found target)
         (breakable-list-target (escape->label escape) breakables)))
     (or (not found)
         (not (label-kind-case (breakable->kind target) :while))
         (coercion-input-case (escape->input escape) :unit)))))

(local
 (define escape-list-fits-whiles-p ((escapes escape-listp)
                                    (breakables breakable-listp))
   :returns (yes/no booleanp)
   (or (endp escapes)
       (and (escape-fits-whiles-p (car escapes) breakables)
            (escape-list-fits-whiles-p (cdr escapes) breakables)))
   :hooks ((:fix :hints (("Goal" :induct t))))
   ///
   (defrule escape-list-fits-whiles-p-of-no-escapes
     (escape-list-fits-whiles-p nil breakables))
   (defrule escape-list-fits-whiles-p-of-one-escape
     (equal (escape-list-fits-whiles-p (list escape) breakables)
            (escape-fits-whiles-p escape breakables)))
   (defrule escape-list-fits-whiles-p-of-append
     (equal (escape-list-fits-whiles-p (append escapes1 escapes2) breakables)
            (and (escape-list-fits-whiles-p escapes1 breakables)
                 (escape-list-fits-whiles-p escapes2 breakables)))
     :induct (len escapes1)
     :enable (append (:induction len)))))

(defrulel escape-list-fits-whiles-p-outside-loop
  (implies (and (escape-list-fits-whiles-p
                 escapes
                 (cons (breakable label kind expected) breakables))
                (stringp label)
                (not (equal (label-kind-kind kind) :block))
                (equal labels
                       (if (equal label "") (list "") (list "" label))))
           (escape-list-fits-whiles-p (escape-list-uncaptured escapes labels)
                                      breakables))
  :induct (len escapes)
  :enable (escape-list-fits-whiles-p
           escape-fits-whiles-p
           escape-list-uncaptured
           (:induction len))
  :expand (:free (name breakable)
                 (breakable-list-target name (cons breakable breakables))))

(defrulel escape-list-fits-whiles-p-outside-labeled-block
  (implies (and (escape-list-fits-whiles-p
                 escapes
                 (cons (breakable label '(:block) expected) breakables))
                (stringp label)
                (not (equal label "")))
           (escape-list-fits-whiles-p (escape-list-uncaptured escapes
                                                              (list label))
                                      breakables))
  :induct (len escapes)
  :enable (escape-list-fits-whiles-p
           escape-fits-whiles-p
           escape-list-uncaptured
           (:induction len))
  :expand (:free (name breakable)
                 (breakable-list-target name (cons breakable breakables))))

(defrulel breaks-of-while-fit-unit
  (implies (and (escape-list-fits-whiles-p
                 escapes
                 (cons (breakable label '(:while) expected) breakables))
                (stringp label)
                (equal labels
                       (if (equal label "") (list "") (list "" label))))
           (input-list-fits-type-p (escape-list-captured escapes labels)
                                   (type-unit)))
  :induct (len escapes)
  :enable (escape-list-fits-whiles-p
           escape-fits-whiles-p
           escape-list-captured
           input-list-fits-type-p
           input-fits-type-p
           (:induction len))
  :expand (:free (name breakable)
                 (breakable-list-target name (cons breakable breakables))))

(defrulel escapes-of-block-parts-fit-whiles
  (b* ((stmt-typings (node-typing-list-prefix stmts typings))
       (tail-typings (node-typing-list-suffix stmts typings)))
    (equal (escape-list-fits-whiles-p (node-typing-list-escapes typings)
                                      breakables)
           (and (escape-list-fits-whiles-p
                 (node-typing-list-escapes stmt-typings)
                 breakables)
                (escape-list-fits-whiles-p
                 (node-typing-list-escapes tail-typings)
                 breakables))))
  :rule-classes nil
  :use (:instance node-typing-list-escapes-of-append
                  (typings1 (node-typing-list-prefix stmts typings))
                  (typings2 (node-typing-list-suffix stmts typings))))

(defrulel node-typing-list-escapes-of-one-typing
  (implies (equal (len typings) 1)
           (equal (node-typing-list-escapes typings)
                  (node-typing->escapes (part-0 typings))))
  :enable node-typing-list-escapes
  :expand (node-typing-list-escapes (cdr typings)))

(defrulel escapes-of-parts-of-block-without-label-fit-whiles
  (implies (block-expression-typing-p block typing env expected "")
           (equal (escape-list-fits-whiles-p
                   (node-typing-list-escapes (node-typing->parts typing))
                   breakables)
                  (escape-list-fits-whiles-p (node-typing->escapes typing)
                                             breakables)))
  :expand (block-expression-typing-p block typing env expected ""))

(defrulel escapes-of-block-with-label-fit-whiles
  (implies (and (block-expression-typing-p block
                                           typing
                                           (env-enter-breakable label
                                                                '(:block)
                                                                expected
                                                                env)
                                           expected
                                           label)
                (stringp label)
                (not (equal label ""))
                (escape-list-fits-whiles-p
                 (node-typing-list-escapes (node-typing->parts typing))
                 (cons (breakable label '(:block) expected) breakables)))
           (escape-list-fits-whiles-p (node-typing->escapes typing)
                                      breakables))
  :use (:instance parts-of-block-with-label
                  (env (env-enter-breakable label '(:block) expected env))))

(local
 (defthm-expression-typing-flag
   (defthm escapes-of-expression-fit-whiles
     (implies (expression-typing-p expr typing env expected)
              (escape-list-fits-whiles-p (node-typing->escapes typing)
                                         (typing-env->breakables env)))
     :flag expression-typing-p)
   (defthm escapes-of-expression-list-fit-whiles
     (implies (expression-list-typing-p exprs typings env expecteds)
              (escape-list-fits-whiles-p (node-typing-list-escapes typings)
                                         (typing-env->breakables env)))
     :flag expression-list-typing-p)
   (defthm escapes-of-array-element-list-fit-whiles
     (implies (array-element-list-typing-p exprs typings env expected hint)
              (escape-list-fits-whiles-p (node-typing-list-escapes typings)
                                         (typing-env->breakables env)))
     :flag array-element-list-typing-p)
   (defthm escapes-of-struct-expr-field-fit-whiles
     (implies (struct-expr-field-typing-p field typing env fields)
              (escape-list-fits-whiles-p (node-typing->escapes typing)
                                         (typing-env->breakables env)))
     :flag struct-expr-field-typing-p)
   (defthm escapes-of-struct-expr-field-list-fit-whiles
     (implies (struct-expr-field-list-typing-p fields typings env item-fields)
              (escape-list-fits-whiles-p (node-typing-list-escapes typings)
                                         (typing-env->breakables env)))
     :flag struct-expr-field-list-typing-p)
   (defthm escapes-of-match-arm-fit-whiles
     (implies (match-arm-typing-p arm typing env scrutinee-type expected)
              (escape-list-fits-whiles-p (node-typing->escapes typing)
                                         (typing-env->breakables env)))
     :flag match-arm-typing-p)
   (defthm escapes-of-match-arm-list-fit-whiles
     (implies (match-arm-list-typing-p arms
                                       typings
                                       env
                                       scrutinee-type
                                       expected)
              (escape-list-fits-whiles-p (node-typing-list-escapes typings)
                                         (typing-env->breakables env)))
     :flag match-arm-list-typing-p)
   (defthm escapes-of-conditions-fit-whiles
     (implies (conditions-typing-p conditions typing env)
              (escape-list-fits-whiles-p (node-typing->escapes typing)
                                         (typing-env->breakables env)))
     :flag conditions-typing-p)
   (defthm escapes-of-block-fit-whiles
     (implies (block-expression-typing-p block typing env expected label)
              (escape-list-fits-whiles-p (node-typing-list-escapes
                                          (node-typing->parts typing))
                                         (typing-env->breakables env)))
     :flag block-expression-typing-p)
   (defthm escapes-of-statement-list-fit-whiles
     (implies (statement-list-typing-p stmts typings env)
              (escape-list-fits-whiles-p (node-typing-list-escapes typings)
                                         (typing-env->breakables env)))
     :flag statement-list-typing-p)
   (defthm escapes-of-statement-fit-whiles
     (implies (statement-typing-p stmt typing env)
              (escape-list-fits-whiles-p (node-typing->escapes typing)
                                         (typing-env->breakables env)))
     :flag statement-typing-p)
   :hints (("Goal"
            :in-theory (enable node-typing-list-escapes)
            :expand ((expression-typing-p expr typing env expected)
                     (expression-list-typing-p exprs typings env expecteds)
                     (:free (expected hint)
                            (array-element-list-typing-p exprs
                                                         typings
                                                         env
                                                         expected
                                                         hint))
                     (struct-expr-field-typing-p field typing env fields)
                     (struct-expr-field-list-typing-p fields
                                                      typings
                                                      env
                                                      item-fields)
                     (match-arm-typing-p arm
                                         typing
                                         env
                                         scrutinee-type
                                         expected)
                     (match-arm-list-typing-p arms
                                              typings
                                              env
                                              scrutinee-type
                                              expected)
                     (conditions-typing-p conditions typing env)
                     (block-expression-typing-p block
                                                typing
                                                env
                                                expected
                                                label)
                     (statement-list-typing-p stmts typings env)
                     (statement-typing-p stmt typing env)))
           ; Only a struct expression with a base, a break, and a while remain.
           (and stable-under-simplificationp
                (acl2::occur-lst '(acl2::flag-is 'expression-typing-p) clause)
                '(:in-theory
                  (enable escape-fits-whiles-p)
                  :use
                  ((:instance
                   escapes-of-block-parts-fit-whiles
                   (stmts (rust$::struct-expr-struct->fields expr))
                   (typings (node-typing->parts typing))
                   (breakables (typing-env->breakables env)))
                  (:instance
                   escape-list-fits-whiles-p-of-append
                   (escapes1 (node-typing->escapes
                              (part-0 (node-typing->parts typing))))
                   (escapes2 (list
                              (make-escape
                               :label (label-name
                                       (rust$::break-expression->label expr))
                               :input (coercion-input-value
                                       (node-typing->type
                                        (part-0
                                         (node-typing->parts typing)))))))
                   (breakables (typing-env->breakables env)))
                  (:instance
                   escape-list-fits-whiles-p-outside-loop
                   (escapes (append (node-typing->escapes
                                     (part-0 (node-typing->parts typing)))
                                    (node-typing->escapes
                                     (part-1 (node-typing->parts typing)))))
                   (label (label-name
                           (rust$::predicate-loop-expression->label expr)))
                   (labels
                     (b* ((label
                           (label-name
                            (rust$::predicate-loop-expression->label expr))))
                       (if (equal label "") (list "") (list "" label))))
                   (kind '(:while))
                   (expected nil)
                   (breakables (typing-env->breakables env))))))
           (and (acl2::occur-lst '(acl2::flag-is 'block-expression-typing-p)
                                 clause)
                '(:use (:instance escapes-of-block-parts-fit-whiles
                                  (stmts (block-statements block))
                                  (typings (node-typing->parts typing))
                                  (breakables
                                   (typing-env->breakables env))))))))

(defrulel escape-list-uncaptured-of-append
  (equal (escape-list-uncaptured (append escapes1 escapes2) labels)
         (append (escape-list-uncaptured escapes1 labels)
                 (escape-list-uncaptured escapes2 labels)))
  :induct (len escapes1)
  :enable (escape-list-uncaptured (:induction len)))

; So the breaks of the condition and of the block of a while
; fit their targets if those that leave the while do.

(defrulel breaks-in-while-fit
  (b* ((labels (if (equal label "") (list "") (list "" label)))
       (env1 (env-enter-breakable label '(:while) nil env))
       (env2 (conditions-env conditions typing0 env1))
       (escapes0 (node-typing->escapes typing0))
       (escapes1 (node-typing->escapes typing1))
       (new-targets (cons (break-target label '(:while) hint (type-unit))
                          targets))
       (new-bs (cons (breakable label '(:while) (type-unit)) bs)))
    (implies (and (stringp label)
                  (conditions-typing-p conditions typing0 env1)
                  (block-expression-typing-p block
                                             typing1
                                             env2
                                             (type-unit)
                                             "")
                  (escape-list-fits-p (escape-list-uncaptured
                                       (append escapes0 escapes1)
                                       labels)
                                      targets
                                      bs))
             (and (escape-list-fits-p escapes0 new-targets new-bs)
                  (escape-list-fits-p escapes1 new-targets new-bs))))
  :rule-classes nil
  :use ((:instance escapes-of-conditions-fit-whiles
                   (typing typing0)
                   (env (env-enter-breakable label '(:while) nil env)))
        (:instance escapes-of-block-fit-whiles
                   (typing typing1)
                   (env (conditions-env
                         conditions
                         typing0
                         (env-enter-breakable label '(:while) nil env)))
                   (expected (type-unit))
                   (label ""))
        (:instance breaks-of-while-fit-unit
                   (escapes (node-typing->escapes typing0))
                   (labels
                     (if (equal label "") (list "") (list "" label)))
                   (expected nil)
                   (breakables (typing-env->breakables env)))
        (:instance breaks-of-while-fit-unit
                   (escapes (node-typing->escapes typing1))
                   (labels
                     (if (equal label "") (list "") (list "" label)))
                   (expected nil)
                   (breakables (typing-env->breakables env)))))

; The locals that a while let binds, and the while, in either order.

(defrulel env-add-locals-of-env-enter-breakable
  (equal (env-add-locals locals
                         (env-enter-breakable label kind expected env))
         (env-enter-breakable label
                              kind
                              expected
                              (env-add-locals locals env)))
  :induct (len locals)
  :enable (env-add-locals env-enter-breakable (:induction len)))

(defrulel conditions-env-of-env-enter-breakable
  (equal (conditions-env conditions
                         typing
                         (env-enter-breakable label kind expected env))
         (env-enter-breakable label
                              kind
                              expected
                              (conditions-env conditions typing env)))
  :use (:instance pattern-binding-types-when-same-sigs
                  (pattern (rust$::let-chain-condition-let->pattern
                            (car (rust$::conditions-let-chain->conditions
                                  conditions))))
                  (type (node-typing->type typing))
                  (env1 (env-enter-breakable label kind expected env))
                  (env2 env))
  :enable conditions-env
  :prep-lemmas
  ((defrule typing-env->sigs-of-env-enter-breakable
     (equal (typing-env->sigs (env-enter-breakable label kind expected env))
            (typing-env->sigs env))
     :enable env-enter-breakable)))

(def-expression-claim :predicate-loop-expression
  (rust$::predicate-loop-expression x1 x2 x3 x4 x5)
  :claims
  ((b* ((label (label-name (rust$::predicate-loop-expression->label expr)))
        (conditions (rust$::predicate-loop-expression->conditions expr))
        (block (rust$::predicate-loop-expression->block expr))
        (typing0 (part-0 (node-typing->parts typing)))
        (typing1 (part-1 (node-typing->parts typing)))
        (env1 (env-enter-breakable label (label-kind-while) nil env))
        (new-targets (break-target-list-enter label
                                              (label-kind-while)
                                              typing1
                                              nil
                                              (node-typing->type typing)
                                              targets))
        (new-bs (cons (make-breakable :label label
                                      :kind (label-kind-while)
                                      :expected (type-unit))
                      bs)))
     (and (conditions-claim-p conditions typing0 env1 new-targets new-bs)
          (block-claim-p block
                         typing1
                         (conditions-env conditions typing0 env1)
                         (type-unit)
                         ""
                         nil
                         new-targets
                         new-bs))))
  :use (:instance breaks-in-while-fit
                  (label (label-name
                          (rust$::predicate-loop-expression->label expr)))
                  (conditions (rust$::predicate-loop-expression->conditions
                               expr))
                  (block (rust$::predicate-loop-expression->block expr))
                  (typing0 (part-0 (node-typing->parts typing)))
                  (typing1 (part-1 (node-typing->parts typing)))
                  (hint (coercion-input-list-hint
                         (escape-list-captured
                          (node-typing->escapes
                           (part-1 (node-typing->parts typing)))
                          (b* ((label
                                (label-name
                                 (rust$::predicate-loop-expression->label
                                  expr))))
                            (if (equal label "")
                                (list "")
                              (list "" label)))))))
  :enable (conditions-claim-p block-claim-p break-target-list-enter))

(defrulel parts-of-if
  (b* ((parts (node-typing->parts typing))
       (typing0 (part-0 parts))
       (typing1 (part-1 parts))
       (typing2 (part-0 (cddr parts)))
       (type (node-typing->type typing)))
    (implies (and (equal (rust$::expression-kind expr) :if-expression)
                  (expression-typing-p expr typing env expected)
                  (escape-list-fits-p (node-typing->escapes typing)
                                      targets
                                      bs))
             (and (escape-list-fits-p (node-typing->escapes typing0)
                                      targets
                                      bs)
                  (escape-list-fits-p (node-typing->escapes typing1)
                                      targets
                                      bs)
                  (coercible-p (node-typing->type typing1) type)
                  (if (rust$::if-expression->else expr)
                      (and (escape-list-fits-p (node-typing->escapes typing2)
                                               targets
                                               bs)
                           (coercible-p (node-typing->type typing2) type))
                    (equal type (type-unit))))))
  :rule-classes nil
  :use ((:instance coerce-many-fits
                   (inputs
                    (list (coercion-input-value
                           (node-typing->type
                            (part-1 (node-typing->parts typing))))
                          (coercion-input-value
                           (node-typing->type
                            (part-0 (cddr (node-typing->parts typing))))))))
        (:instance coerce-many-fits
                   (inputs
                    (list (coercion-input-value
                           (node-typing->type
                            (part-1 (node-typing->parts typing))))
                          (coercion-input-unit)))))
  :enable input-fits-type-p
  :expand ((expression-typing-p expr typing env expected)
           (:free (input inputs type)
                  (input-list-fits-type-p (cons input inputs) type))))

(defrulel use-of-expression-claim-p
  (implies (and (expression-claim-p expr typing env expected hint targets bs)
                (expression-typing-p expr typing env expected)
                (expression-patterns-p expr typing (env-of-crate env))
                (context-fits-p (node-typing->escapes typing) env targets bs))
           (b* ((env0 (env-of-function env))
                (new-typing
                 (expression-adjusted-typing expr typing hint targets env0)))
             (and (adjusted-expression-typing-p
                   (expression-adjust expr typing hint targets env0)
                   new-typing
                   (env-with-breakables bs env))
                  (implies (node-typing->diverges typing)
                           (adjusted-typing-no-value-p new-typing)))))
  :enable expression-claim-p)

; The environment of the block of an if has more locals.

(defrulel use-of-block-claim-p
  (implies (and (block-claim-p block typing env expected "" hint targets bs)
                (block-expression-typing-p block typing env expected "")
                (block-patterns-p block typing (env-of-crate env))
                (context-fits-p (node-typing->escapes typing) env targets bs)
                (equal env0 (env-of-function env)))
           (b* ((new-typing
                 (block-adjusted-typing block typing hint targets env0)))
             (and (adjusted-block-typing-p
                   (block-adjust block typing hint targets env0)
                   new-typing
                   (env-with-breakables bs env))
                  (implies (node-typing->diverges typing)
                           (adjusted-typing-no-value-p new-typing)))))
  :enable (block-claim-p context-fits-p))

(defrulel use-of-conditions-claim-p
  (implies (and (conditions-claim-p conditions typing env targets bs)
                (conditions-typing-p conditions typing env)
                (conditions-patterns-p conditions typing (env-of-crate env))
                (context-fits-p (node-typing->escapes typing) env targets bs))
           (b* ((env0 (env-of-function env))
                (new-typing
                 (conditions-adjusted-typing conditions typing targets env0)))
             (and (adjusted-conditions-typing-p
                   (conditions-adjust conditions typing targets env0)
                   new-typing
                   (env-with-breakables bs env))
                  (implies (conditions-diverge-p conditions typing)
                           (adjusted-typing-no-value-p new-typing)))))
  :enable conditions-claim-p)

(def-expression-claim :if-expression
  (rust$::if-expression x1 x2 x3 x4 x5)
  :claims
  ((b* ((conditions (rust$::if-expression->conditions expr))
        (else? (rust$::if-expression->else expr))
        (else (rust$::expression-option-some->val else?))
        (parts (node-typing->parts typing))
        (typing0 (part-0 parts))
        (typing1 (part-1 parts))
        (typing2 (part-0 (cddr parts)))
        (new-type (type-with-hint (node-typing->type typing) hint)))
     (and (conditions-claim-p conditions typing0 env targets bs)
          (block-claim-p (rust$::if-expression->block expr)
                         typing1
                         (conditions-env conditions typing0 env)
                         expected
                         ""
                         (usable-hint (type-with-hint (node-typing->type
                                                       typing1)
                                                      hint)
                                      hint
                                      new-type)
                         targets
                         bs)
          (implies else?
                   (expression-claim-p else
                                       typing2
                                       env
                                       expected
                                       (expression-usable-hint else
                                                               typing2
                                                               hint
                                                               new-type)
                                       targets
                                       bs)))))
  :use parts-of-if
  :disable implicitly-coercible-p-to-no-reference
  :construct t)

(def-expression-claim :match-expression
  (rust$::match-expression x1 x2 x3 x4 x5)
  :claims
  ((b* ((arms (rust$::match-expression->arms expr))
        (parts (node-typing->parts typing)))
     (and (operand-claim rust$::match-expression->scrutinee part-0)
          (match-arm-list-claim-p arms
                                  (cdr parts)
                                  env
                                  (node-typing->type (part-0 parts))
                                  expected
                                  hint
                                  (type-with-hint (node-typing->type typing)
                                                  hint)
                                  targets
                                  bs))))
  :use ((:instance coerce-many-fits
                   (inputs (node-typing-list-inputs
                            (cdr (node-typing->parts typing)))))
        (:instance expression-diverges-p-when-read
                   (expr (rust$::match-expression->scrutinee expr))
                   (read (match-arm-list-reads-p
                          (rust$::match-expression->arms expr)))
                   (typing (part-0 (node-typing->parts typing)))
                   (expected nil)))
  :enable (match-arm-list-claim-p)
  :construct t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions with lists of parts.

(defrulel type-list-coercible-p-of-tuple-element-types
  (b* (((mv okp new-types) (tuple-element-types types expecteds)))
    (implies okp
             (type-list-coercible-p types new-types)))
  :induct (tuple-element-types types expecteds)
  :enable (tuple-element-types type-list-coercible-p))

(def-expression-claim :tuple-expression
  (rust$::tuple-expression x1 x2 x3 x4)
  :claims
  ((b* ((elements (rust$::tuple-expression->elements expr))
        (type (node-typing->type typing)))
     (expression-list-claim-p elements
                              (node-typing->parts typing)
                              env
                              (expected-tuple-elements expected elements)
                              (type-case type
                                         :tuple type.elements
                                         :otherwise nil)
                              targets
                              bs)))
  :enable (expression-list-claim-p))

(def-expression-claim :call-expression
  (rust$::call-expression x1 x2 x3 x4 x5)
  :claims
  ((b* (((mv & params &)
         (call-signature (rust$::call-expression->function expr) env)))
     (expression-list-claim-p (rust$::call-expression->arguments expr)
                              (node-typing->parts typing)
                              env
                              (type-list-options params)
                              params
                              targets
                              bs)))
  :enable (expression-list-claim-p))

(defrulel array-elements-option-some->val-when-array-elementsp
  (implies (rust$::array-elementsp elements)
           (equal (rust$::array-elements-option-some->val elements) elements))
  :enable rust$::array-elements-option-some->val)

(defrulel type-copies-of-expression-list-adjust
  (equal (type-copies (expression-list-adjust exprs typings types targets env)
                      type)
         (type-copies exprs type))
  :induct (parts-induct exprs typings types)
  :enable type-copies
  :expand (expression-list-adjust exprs typings types targets env))

(def-expression-claim :array-expression
  (rust$::array-expression x1 x2 x3)
  :claims
  ((b* ((elements? (rust$::array-expression->elements expr))
        (elements (rust$::array-elements-option-some->val elements?))
        (type (node-typing->type typing))
        (elem (type-case type :array type.type :otherwise type))
        (elem-expected (expected-array-element expected)))
     (and (implies (and elements?
                        (equal (rust$::array-elements-kind elements) :list))
                   (array-element-list-claim-p
                    (rust$::array-elements-list->elements elements)
                    (node-typing->parts typing)
                    env
                    elem-expected
                    nil
                    elem
                    targets
                    bs))
          (implies (and elements?
                        (equal (rust$::array-elements-kind elements) :repeat))
                   (expression-claim-p
                    (rust$::array-elements-repeat->repeat-operand elements)
                    (part-0 (node-typing->parts typing))
                    env
                    elem-expected
                    nil
                    targets
                    bs)))))
  :enable (array-element-list-claim-p coercible-to-option-p)
  ; An empty array stays as it is, and the parts of a repeat are one.
  :expand ((:free (typing env)
                  (adjusted-expression-typing-p expr typing env))
           (:free (typing)
                  (adjusted-typing-list-any-no-value-p (list typing)))))

(defrulel node-typing-list-any-diverges-of-one-typing
  (implies (equal (len typings) 1)
           (equal (node-typing-list-any-diverges typings)
                  (node-typing->diverges (part-0 typings))))
  :enable node-typing-list-any-diverges
  :expand (node-typing-list-any-diverges (cdr typings)))

(def-expression-claim :struct-expr-struct
  (rust$::struct-expr-struct x1 x2 x3 x4 x5 x6 x7)
  :claims
  ((b* ((fields (rust$::struct-expr-struct->fields expr))
        (base? (rust$::struct-expr-struct->base expr))
        ((mv & item-type item-fields)
         (path-in-expression-item (rust$::struct-expr-struct->path expr) env))
        (parts (node-typing->parts typing)))
     (and (struct-field-list-claim-p fields
                                     (node-typing-list-prefix fields parts)
                                     env
                                     item-fields
                                     targets
                                     bs)
          (implies base?
                   (expression-claim-p
                    (rust$::expression-option-some->val base?)
                    (part-0 (node-typing-list-suffix fields parts))
                    env
                    item-type
                    nil
                    targets
                    bs)))))
  :use (:instance parts-of-block
                  (stmts (rust$::struct-expr-struct->fields expr))
                  (typings (node-typing->parts typing)))
  :enable (struct-field-list-claim-p))

; An expression of another kind has no parts,
; or the judgment of typing rejects it.

(defrulel expression-claim-p-when-other-kind
  (implies (not (member-equal (rust$::expression-kind expr)
                              '(:borrow-expression
                                :dereference-expression
                                :negation-expression
                                :arithmetic-or-logical-expression
                                :comparison-expression
                                :lazy-boolean-expression
                                :type-cast-expression
                                :assignment-expression
                                :compound-assignment-expression
                                :grouped-expression
                                :array-expression
                                :index-expression
                                :tuple-expression
                                :tuple-indexing-expression
                                :struct-expr-struct
                                :call-expression
                                :field-expression
                                :break-expression
                                :return-expression
                                :block-expression
                                :infinite-loop-expression
                                :predicate-loop-expression
                                :label-block-expression
                                :if-expression
                                :match-expression)))
           (expression-claim-p expr typing env expected hint targets bs))
  :use expression-claim-p
  :expand (expression-typing-p expr typing env expected))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The induction.

; Its scheme has the parameters of the claims,
; and calls each function on the parts that the lemmas have claims of.

(local
 (defines adjusting-induct
   :flag-local nil
   :verify-guards nil
   :ruler-extenders :all
   :hints (("Goal"
            :in-theory
            (disable expression-option-some->val-when-expressionp
                     conditions-option-some->val-when-conditionsp
                     array-elements-option-some->val-when-array-elementsp)))

   (define expression-induct ((expr rust$::expressionp)
                              (typing node-typingp)
                              (env typing-envp)
                              (expected type-optionp)
                              (hint type-optionp)
                              (targets break-target-listp)
                              (bs breakable-listp))
     :measure (rust$::expression-count expr)
     (b* ((parts (node-typing->parts typing))
          (p0 (part-0 parts))
          (p1 (part-1 parts))
          (type (node-typing->type typing))
          (new-type (type-with-hint type hint)))
       (rust$::expression-case
        expr
        :borrow-expression
        (expression-induct expr.expression
                           p0
                           env
                           (if expr.and-and
                               (expected-referent (expected-referent expected))
                             (expected-referent expected))
                           (if expr.and-and
                               (expected-referent (expected-referent hint))
                             (expected-referent hint))
                           targets
                           bs)
        :dereference-expression
        (expression-induct expr.expression p0 env nil nil targets bs)
        :negation-expression
        (expression-induct expr.expression p0 env expected nil targets bs)
        :arithmetic-or-logical-expression
        (list (expression-induct expr.left p0 env nil nil targets bs)
              (expression-induct expr.right p1 env nil nil targets bs))
        :comparison-expression
        (list (expression-induct expr.left p0 env nil nil targets bs)
              (expression-induct expr.right p1 env nil nil targets bs))
        :lazy-boolean-expression
        (list (expression-induct expr.left p0 env (type-bool) nil targets bs)
              (expression-induct expr.right p1 env (type-bool) nil targets bs))
        :type-cast-expression
        (expression-induct expr.expression p0 env nil nil targets bs)
        :assignment-expression
        (list (expression-induct expr.left p0 env nil nil targets bs)
              (expression-induct expr.right
                                 p1
                                 env
                                 (node-typing->type p0)
                                 nil
                                 targets
                                 bs))
        :compound-assignment-expression
        (list (expression-induct expr.left p0 env nil nil targets bs)
              (expression-induct expr.right p1 env nil nil targets bs))
        :grouped-expression
        (expression-induct expr.expression p0 env expected hint targets bs)
        :array-expression
        (rust$::array-elements-option-case
         expr.elements
         :none nil
         :some
         (b* ((elements expr.elements.val)
              (elem (type-case type :array type.type :otherwise type))
              (elem-expected (expected-array-element expected)))
           (rust$::array-elements-case
            elements
            :list (array-element-list-induct elements.elements
                                             parts
                                             env
                                             elem-expected
                                             nil
                                             elem
                                             targets
                                             bs)
            :repeat (expression-induct elements.repeat-operand
                                       p0
                                       env
                                       elem-expected
                                       nil
                                       targets
                                       bs))))
        :index-expression
        (list (expression-induct expr.expression p0 env nil nil targets bs)
              (expression-induct expr.index p1 env nil nil targets bs))
        :tuple-expression
        (expression-list-induct expr.elements
                                parts
                                env
                                (expected-tuple-elements expected
                                                         expr.elements)
                                (type-case type
                                           :tuple type.elements
                                           :otherwise nil)
                                targets
                                bs)
        :tuple-indexing-expression
        (expression-induct expr.expression p0 env nil nil targets bs)
        :struct-expr-struct
        (b* (((mv & item-type item-fields)
              (path-in-expression-item expr.path env)))
          (list (struct-field-list-induct
                 expr.fields
                 (node-typing-list-prefix expr.fields parts)
                 env
                 item-fields
                 targets
                 bs)
                (rust$::expression-option-case
                 expr.base
                 :some (expression-induct
                        expr.base.val
                        (part-0 (node-typing-list-suffix expr.fields parts))
                        env
                        item-type
                        nil
                        targets
                        bs)
                 :none nil)))
        :call-expression
        (b* (((mv & params &) (call-signature expr.function env)))
          (expression-list-induct expr.arguments
                                  parts
                                  env
                                  (type-list-options params)
                                  params
                                  targets
                                  bs))
        :field-expression
        (expression-induct expr.expression p0 env nil nil targets bs)
        :break-expression
        (b* ((label (label-name expr.label))
             ((mv & breakable)
              (breakable-list-target label (typing-env->breakables env)))
             ((mv & target) (break-target-list-lookup label targets)))
          (rust$::expression-option-case
           expr.expression
           :some (expression-induct expr.expression.val
                                    p0
                                    env
                                    (breakable->expected breakable)
                                    (expression-usable-hint
                                     expr.expression.val
                                     p0
                                     (break-target->hint target)
                                     (break-target->type target))
                                    targets
                                    bs)
           :none nil))
        :return-expression
        (rust$::expression-option-case
         expr.expression
         :some (expression-induct expr.expression.val
                                  p0
                                  env
                                  (typing-env->return-type env)
                                  nil
                                  targets
                                  bs)
         :none nil)
        :block-expression
        (block-induct expr.block p0 env expected "" hint targets bs)
        :infinite-loop-expression
        (b* ((label (label-name expr.label)))
          (block-induct expr.block
                        p0
                        (env-enter-breakable label
                                             (label-kind-loop)
                                             expected
                                             env)
                        (type-unit)
                        ""
                        nil
                        (break-target-list-enter label
                                                 (label-kind-loop)
                                                 p0
                                                 hint
                                                 new-type
                                                 targets)
                        (cons (make-breakable :label label
                                              :kind (label-kind-loop)
                                              :expected new-type)
                              bs)))
        :predicate-loop-expression
        (b* ((label (label-name expr.label))
             (env1 (env-enter-breakable label (label-kind-while) nil env))
             (new-targets (break-target-list-enter label
                                                   (label-kind-while)
                                                   p1
                                                   nil
                                                   type
                                                   targets))
             (new-bs (cons (make-breakable :label label
                                           :kind (label-kind-while)
                                           :expected (type-unit))
                           bs)))
          (list (conditions-induct expr.conditions p0 env1 new-targets new-bs)
                (block-induct expr.block
                              p1
                              (conditions-env expr.conditions p0 env1)
                              (type-unit)
                              ""
                              nil
                              new-targets
                              new-bs)))
        :label-block-expression
        (b* ((label (rust$::lifetime->name expr.label)))
          (block-induct expr.block
                        p0
                        (env-enter-breakable label
                                             (label-kind-block)
                                             expected
                                             env)
                        expected
                        label
                        hint
                        (break-target-list-enter
                         label
                         (label-kind-block)
                         (change-node-typing p0
                                             :escapes
                                             (node-typing-list-escapes
                                              (node-typing->parts p0)))
                         hint
                         new-type
                         targets)
                        (cons (make-breakable
                               :label label
                               :kind (label-kind-block)
                               :expected (if (node-typing->diverges typing)
                                             (type-never)
                                           new-type))
                              bs)))
        :if-expression
        (b* ((p2 (part-0 (cddr parts))))
          (list (conditions-induct expr.conditions p0 env targets bs)
                (block-induct expr.block
                              p1
                              (conditions-env expr.conditions p0 env)
                              expected
                              ""
                              (usable-hint (type-with-hint
                                            (node-typing->type p1)
                                            hint)
                                           hint
                                           new-type)
                              targets
                              bs)
                (rust$::expression-option-case
                 expr.else
                 :some (expression-induct expr.else.val
                                          p2
                                          env
                                          expected
                                          (expression-usable-hint expr.else.val
                                                                  p2
                                                                  hint
                                                                  new-type)
                                          targets
                                          bs)
                 :none nil)))
        :match-expression
        (list (expression-induct expr.scrutinee p0 env nil nil targets bs)
              (match-arm-list-induct expr.arms
                                     (cdr parts)
                                     env
                                     (node-typing->type p0)
                                     expected
                                     hint
                                     new-type
                                     targets
                                     bs))
        :otherwise nil)))

   (define expression-list-induct ((exprs rust$::expression-listp)
                                   (typings node-typing-listp)
                                   (env typing-envp)
                                   (expecteds type-option-listp)
                                   (types type-listp)
                                   (targets break-target-listp)
                                   (bs breakable-listp))
     :measure (rust$::expression-list-count exprs)
     (if (endp exprs)
         nil
       (list (expression-induct (car exprs)
                                (part-0 typings)
                                env
                                (and (consp expecteds) (car expecteds))
                                nil
                                targets
                                bs)
             (expression-list-induct (cdr exprs)
                                     (and (consp typings) (cdr typings))
                                     env
                                     (and (consp expecteds) (cdr expecteds))
                                     (and (consp types) (cdr types))
                                     targets
                                     bs))))

   (define array-element-list-induct ((exprs rust$::expression-listp)
                                      (typings node-typing-listp)
                                      (env typing-envp)
                                      (expected type-optionp)
                                      (hint type-optionp)
                                      (type typep)
                                      (targets break-target-listp)
                                      (bs breakable-listp))
     :measure (rust$::expression-list-count exprs)
     (if (endp exprs)
         nil
       (list (expression-induct (car exprs)
                                (part-0 typings)
                                env
                                (type-option-case expected
                                                  :some expected
                                                  :none hint)
                                nil
                                targets
                                bs)
             (array-element-list-induct
              (cdr exprs)
              (and (consp typings) (cdr typings))
              env
              expected
              (type-option-case
               hint
               :some hint
               :none (b* ((type1 (node-typing->type (part-0 typings))))
                       (if (type-case type1 :never) nil type1)))
              type
              targets
              bs))))

   (define struct-field-induct ((field rust$::struct-expr-fieldp)
                                (typing node-typingp)
                                (env typing-envp)
                                (item-fields fieldsp)
                                (targets break-target-listp)
                                (bs breakable-listp))
     :measure (rust$::struct-expr-field-count field)
     (b* ((expected (struct-expr-field-type field item-fields)))
       (rust$::struct-expr-field-case
        field
        :shorthand nil
        :identifier (expression-induct field.expression
                                       typing
                                       env
                                       expected
                                       nil
                                       targets
                                       bs)
        :tuple-index (expression-induct field.expression
                                        typing
                                        env
                                        expected
                                        nil
                                        targets
                                        bs))))

   (define struct-field-list-induct ((fields rust$::struct-expr-field-listp)
                                     (typings node-typing-listp)
                                     (env typing-envp)
                                     (item-fields fieldsp)
                                     (targets break-target-listp)
                                     (bs breakable-listp))
     :measure (rust$::struct-expr-field-list-count fields)
     (if (endp fields)
         nil
       (list (struct-field-induct (car fields)
                                  (part-0 typings)
                                  env
                                  item-fields
                                  targets
                                  bs)
             (struct-field-list-induct (cdr fields)
                                       (and (consp typings) (cdr typings))
                                       env
                                       item-fields
                                       targets
                                       bs))))

   (define match-arm-induct ((arm rust$::match-armp)
                             (typing node-typingp)
                             (env typing-envp)
                             (scrutinee-type typep)
                             (expected type-optionp)
                             (hint type-optionp)
                             (type typep)
                             (targets break-target-listp)
                             (bs breakable-listp))
     :measure (rust$::match-arm-count arm)
     (b* (((rust$::match-arm arm) arm)
          (parts (node-typing->parts typing))
          (env1 (env-add-locals (pattern-binding-types arm.pattern
                                                       scrutinee-type
                                                       env)
                                env)))
       (rust$::conditions-option-case
        arm.guard
        :some
        (rust$::conditions-case
         arm.guard.val
         :expression
         (list (expression-induct arm.guard.val.expression
                                  (part-0 parts)
                                  env1
                                  (type-bool)
                                  nil
                                  targets
                                  bs)
               (expression-induct arm.body
                                  (part-1 parts)
                                  env1
                                  expected
                                  (expression-usable-hint arm.body
                                                          (part-1 parts)
                                                          hint
                                                          type)
                                  targets
                                  bs))
         :let-chain nil)
        :none
        (expression-induct arm.body
                           (part-0 parts)
                           env1
                           expected
                           (expression-usable-hint arm.body
                                                   (part-0 parts)
                                                   hint
                                                   type)
                           targets
                           bs))))

   (define match-arm-list-induct ((arms rust$::match-arm-listp)
                                  (typings node-typing-listp)
                                  (env typing-envp)
                                  (scrutinee-type typep)
                                  (expected type-optionp)
                                  (hint type-optionp)
                                  (type typep)
                                  (targets break-target-listp)
                                  (bs breakable-listp))
     :measure (rust$::match-arm-list-count arms)
     (if (endp arms)
         nil
       (list (match-arm-induct (car arms)
                               (part-0 typings)
                               env
                               scrutinee-type
                               expected
                               hint
                               type
                               targets
                               bs)
             (match-arm-list-induct (cdr arms)
                                    (and (consp typings) (cdr typings))
                                    env
                                    scrutinee-type
                                    expected
                                    hint
                                    type
                                    targets
                                    bs))))

   (define conditions-induct ((conditions rust$::conditionsp)
                              (typing node-typingp)
                              (env typing-envp)
                              (targets break-target-listp)
                              (bs breakable-listp))
     :measure (rust$::conditions-count conditions)
     (rust$::conditions-case
      conditions
      :expression (expression-induct conditions.expression
                                     typing
                                     env
                                     (type-bool)
                                     nil
                                     targets
                                     bs)
      :let-chain
      (b* ((lets conditions.conditions)
           ((unless (and (consp lets)
                         (rust$::let-chain-condition-case (car lets) :let)))
            nil))
        (expression-induct (rust$::let-chain-condition-let->scrutinee
                            (car lets))
                           typing
                           env
                           nil
                           nil
                           targets
                           bs))))

   (define block-induct ((block rust$::block-expressionp)
                         (typing node-typingp)
                         (env typing-envp)
                         (expected type-optionp)
                         (label stringp)
                         (hint type-optionp)
                         (targets break-target-listp)
                         (bs breakable-listp))
     :measure (rust$::block-expression-count block)
     (b* ((stmts (block-statements block))
          (tail? (block-tail block))
          (parts (node-typing->parts typing))
          (tail-typing (part-0 (node-typing-list-suffix stmts parts)))
          (to (type-with-hint (node-typing->type typing) hint)))
       (list label
             (statement-list-induct stmts
                                    (node-typing-list-prefix stmts parts)
                                    env
                                    targets
                                    bs)
             (rust$::expression-option-case
              tail?
              :some (expression-induct tail?.val
                                       tail-typing
                                       (statement-list-env stmts env)
                                       expected
                                       (expression-usable-hint tail?.val
                                                               tail-typing
                                                               hint
                                                               to)
                                       targets
                                       bs)
              :none nil))))

   (define statement-list-induct ((stmts rust$::statement-listp)
                                  (typings node-typing-listp)
                                  (env typing-envp)
                                  (targets break-target-listp)
                                  (bs breakable-listp))
     :measure (rust$::statement-list-count stmts)
     (if (endp stmts)
         nil
       (list (statement-induct (car stmts)
                               (part-0 typings)
                               env
                               targets
                               bs)
             (statement-list-induct (cdr stmts)
                                    (and (consp typings) (cdr typings))
                                    (statement-list-env (list (car stmts)) env)
                                    targets
                                    bs))))

   (define statement-induct ((stmt rust$::statementp)
                             (typing node-typingp)
                             (env typing-envp)
                             (targets break-target-listp)
                             (bs breakable-listp))
     :measure (rust$::statement-count stmt)
     (b* ((p0 (part-0 (node-typing->parts typing))))
       (rust$::statement-case
        stmt
        :let-statement
        (rust$::expression-option-case
         stmt.expression
         :some (expression-induct stmt.expression.val
                                  p0
                                  env
                                  (denoted-type
                                   (rust$::type-option-some->val stmt.type)
                                   (typing-env->structs env)
                                   (typing-env->enums env))
                                  nil
                                  targets
                                  bs)
         :none nil)
        :expression-statement
        (expression-induct stmt.expression
                           p0
                           env
                           (if stmt.semicolon nil (type-unit))
                           nil
                           targets
                           bs)
        :otherwise nil)))))

(local
 (defthm-adjusting-induct-flag
   (defthm expression-claim-p-holds
     (expression-claim-p expr typing env expected hint targets bs)
     :flag expression-induct)
   (defthm expression-list-claim-p-holds
     (expression-list-claim-p exprs typings env expecteds types targets bs)
     :flag expression-list-induct)
   (defthm array-element-list-claim-p-holds
     (array-element-list-claim-p exprs
                                 typings
                                 env
                                 expected
                                 hint
                                 type
                                 targets
                                 bs)
     :flag array-element-list-induct)
   (defthm struct-field-claim-p-holds
     (struct-field-claim-p field typing env item-fields targets bs)
     :flag struct-field-induct)
   (defthm struct-field-list-claim-p-holds
     (struct-field-list-claim-p fields typings env item-fields targets bs)
     :flag struct-field-list-induct)
   (defthm match-arm-claim-p-holds
     (match-arm-claim-p arm
                        typing
                        env
                        scrutinee-type
                        expected
                        hint
                        type
                        targets
                        bs)
     :flag match-arm-induct)
   (defthm match-arm-list-claim-p-holds
     (match-arm-list-claim-p arms
                             typings
                             env
                             scrutinee-type
                             expected
                             hint
                             type
                             targets
                             bs)
     :flag match-arm-list-induct)
   (defthm conditions-claim-p-holds
     (conditions-claim-p conditions typing env targets bs)
     :flag conditions-induct)
   (defthm block-claim-p-holds
     (implies (stringp label)
              (block-claim-p block
                             typing
                             env
                             expected
                             label
                             hint
                             targets
                             bs))
     :flag block-induct)
   (defthm statement-list-claim-p-holds
     (statement-list-claim-p stmts typings env targets bs)
     :flag statement-list-induct)
   (defthm statement-claim-p-holds
     (statement-claim-p stmt typing env targets bs)
     :flag statement-induct)
   :hints (("Goal" :in-theory (enable member-equal)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Functions.

; The body of a function is checked with the return type.
; Its type is the return type, or one that the return type coerces to;
; and it coerces to the return type, so it is the return type or !.

(defrulel type-reference-depth-when-deref-chain-has-p
  (implies (and (type-deref-chain-has-p type1 type2)
                (not (equal (type-fix type1) (type-fix type2))))
           (< (type-reference-depth type2)
              (type-reference-depth type1)))
  :rule-classes nil
  :induct (type-deref-chain-has-p type1 type2)
  :enable (type-deref-chain-has-p type-reference-depth))

(defrulel type-deref-count-when-both-deref-chains
  (implies (and (type-deref-chain-has-p type1 type2)
                (type-deref-chain-has-p type2 type1))
           (equal (type-deref-count type1 type2) 0))
  :use (type-reference-depth-when-deref-chain-has-p
        (:instance type-reference-depth-when-deref-chain-has-p
                   (type1 type2)
                   (type2 type1)))
  :expand (type-deref-count type1 type2))

(defrulel coercible-p-antisymmetric
  (implies (and (coercible-p from to)
                (coercible-p to from))
           (implicitly-coercible-p from to))
  :enable (coercible-p coercion-deref-count))

(defrulel coerce-many-inputs-with-expected-type
  (b* (((mv okp new-merged) (coerce-many-inputs inputs merged expected)))
    (implies (and okp
                  (type-option-fix expected)
                  (implies (type-option-fix merged)
                           (coercible-p (type-option-fix expected)
                                        (type-option-fix merged)))
                  new-merged)
             (coercible-p (type-option-fix expected) new-merged)))
  :induct (coerce-many-inputs inputs merged expected)
  :enable (coerce-many-inputs coerce-many-input lub-type))

(defrulel implicitly-coercible-p-of-coerce-many-with-expected-type
  (b* (((mv okp type) (coerce-many inputs expected)))
    (implies (and okp
                  (typep expected)
                  (coercible-p type expected))
             (implicitly-coercible-p type expected)))
  :use (:instance coerce-many-inputs-with-expected-type (merged nil))
  :enable coerce-many)

(defrulel implicitly-coercible-p-of-function-body
  (implies (and (block-expression-typing-p body typing env return-type "")
                (typep return-type)
                (coercible-p (node-typing->type typing) return-type))
           (implicitly-coercible-p (node-typing->type typing) return-type))
  :expand (block-expression-typing-p body typing env return-type ""))

; The environment of a crate, and that of the body of a function.

(local
 (define items-env-p ((env typing-envp))
   :returns (yes/no booleanp)
   (and (equal (env-of-crate env) (typing-env-fix env))
        (not (typing-env->beyond-r0 env)))
   ///
   (defrule items-env-p-of-crate-env
     (items-env-p (crate-env crate sigs nil))
     :enable (env-of-crate crate-env))))

(defrulel env-of-crate-of-function-param-list-env
  (b* (((mv & new-env) (function-param-list-env params env)))
    (and (equal (env-of-crate new-env) (env-of-crate env))
         (equal (typing-env->beyond-r0 new-env)
                (typing-env->beyond-r0 env))))
  :induct (function-param-list-env params env)
  :enable function-param-list-env)

(defrulel function-param-list-env-items
  (b* (((mv & new-env) (function-param-list-env params env)))
    (and (equal (typing-env->sigs new-env) (typing-env->sigs env))
         (equal (typing-env->structs new-env) (typing-env->structs env))
         (equal (typing-env->enums new-env) (typing-env->enums env))))
  :use (env-of-crate-items
        (:instance env-of-crate-items
                   (env (mv-nth 1 (function-param-list-env params env))))))

(local
 (define env-of-body ((params rust$::function-param-listp)
                      (return-type typep)
                      (env typing-envp))
   :returns (new-env typing-envp)
   (b* (((mv & new-env) (function-param-list-env params env)))
     (change-typing-env new-env :return-type return-type :breakables nil))
   ///
   (defrule env-of-body-items
     (b* ((new-env (env-of-body params return-type env)))
       (and (equal (typing-env->beyond-r0 new-env)
                   (typing-env->beyond-r0 env))
            (equal (typing-env->breakables new-env) nil))))
   (defrule env-of-crate-of-env-of-body
     (implies (items-env-p env)
              (equal (env-of-crate (env-of-body params return-type env))
                     (typing-env-fix env)))
     :enable (items-env-p env-of-crate))
   (defrule env-of-function-of-env-of-body
     (implies (items-env-p env)
              (equal (env-of-function (env-of-body params return-type env))
                     (change-typing-env env :return-type return-type)))
     :use env-of-crate-items
     :enable (items-env-p env-of-crate env-of-function))))

(defrulel env-with-no-breakables
  (implies (not (typing-env->breakables env))
           (equal (env-with-breakables nil env)
                  (typing-env-fix env)))
  :enable env-with-breakables)

(defrulel block-expression-typing-p-of-node-typing-fix
  (equal (block-expression-typing-p block
                                    (node-typing-fix typing)
                                    env
                                    expected
                                    label)
         (block-expression-typing-p block typing env expected label))
  :expand (:free (typing)
                 (block-expression-typing-p block typing env expected label)))

; The body of a function, in its environment.

(defrulel adjusted-block-typing-p-of-function-body
  (b* ((env0 (env-of-function env)))
    (implies (and (block-expression-typing-p body typing env return-type "")
                  (block-patterns-p body typing (env-of-crate env))
                  (not (typing-env->beyond-r0 env))
                  (not (typing-env->breakables env))
                  (not (node-typing->escapes typing))
                  (typing-envp env))
             (adjusted-block-typing-p
              (block-adjust body typing nil nil env0)
              (block-adjusted-typing body typing nil nil env0)
              env)))
  :use (:instance use-of-block-claim-p
                  (block body)
                  (expected return-type)
                  (hint nil)
                  (targets nil)
                  (bs nil)
                  (env0 (env-of-function env)))
  :enable context-fits-p)

(defrulel adjusted-block-typing-p-in-env-of-body
  (b* ((env1 (env-of-body params return-type env))
       (env0 (change-typing-env env :return-type return-type)))
    (implies (and (block-expression-typing-p body typing env1 return-type "")
                  (block-patterns-p body typing env)
                  (not (node-typing->escapes typing))
                  (items-env-p env)
                  (typing-envp env))
             (adjusted-block-typing-p
              (block-adjust body typing nil nil env0)
              (block-adjusted-typing body typing nil nil env0)
              env1)))
  :use (:instance adjusted-block-typing-p-of-function-body
                  (env (env-of-body params return-type env)))
  :enable items-env-p)

; A function.

(defrulel block-expression-option-some->val-when-block-expressionp
  (implies (rust$::block-expressionp block)
           (equal (rust$::block-expression-option-some->val block) block))
  :enable rust$::block-expression-option-some->val)

(defrulel adjusted-function-typing-p-of-adjusted-function
  (b* ((return-type (denoted-return-type (rust$::function->return-type item)
                                         (typing-env->structs env)
                                         (typing-env->enums env)))
       (env0 (change-typing-env env :return-type return-type)))
    (implies (and (equal (rust$::item-kind item) :function)
                  (equal body
                         (rust$::block-expression-option-some->val
                          (rust$::function->body item)))
                  (function-typing-p item typing env)
                  (function-patterns-p item typing env)
                  (items-env-p env)
                  (typing-envp env))
             (adjusted-function-typing-p
              (rust$::change-function item
                                      :body (block-adjust body
                                                          typing
                                                          nil
                                                          nil
                                                          env0))
              (block-adjusted-typing body typing nil nil env0)
              env)))
  :use (:instance adjusted-block-typing-p-in-env-of-body
                  (params (rust$::function->parameters item))
                  (return-type (denoted-return-type
                                (rust$::function->return-type item)
                                (typing-env->structs env)
                                (typing-env->enums env)))
                  (body (rust$::block-expression-option-some->val
                         (rust$::function->body item))))
  :enable (adjusted-function-typing-p
           function-typing-p
           function-patterns-p
           env-of-body))

; The items.

(defrulel function-parts-when-function-typing-p
  (implies (function-typing-p item typing env)
           (and (rust$::function->body item)
                (not (fty::reserrp
                      (denoted-return-type (rust$::function->return-type item)
                                           (typing-env->structs env)
                                           (typing-env->enums env))))))
  :enable function-typing-p)

(defrulel function-typing-p-of-node-typing-fix
  (equal (function-typing-p item (node-typing-fix typing) env)
         (function-typing-p item typing env))
  :enable function-typing-p)

(defrulel function-typing-p-of-first-typing
  (implies (consp typings)
           (equal (function-typing-p item (car typings) env)
                  (function-typing-p item (part-0 typings) env)))
  :enable part-0)

(defrulel adjusted-item-list-typing-p-of-adjusted-items
  (implies (and (item-list-typing-p items typings env)
                (item-list-patterns-p items typings env)
                (items-env-p env)
                (typing-envp env))
           (adjusted-item-list-typing-p
            (item-list-adjust items typings env)
            (item-list-adjusted-typings items typings env)
            env))
  :induct (item-list-typing-p items typings env)
  :enable (item-list-typing-p
           item-typing-p
           item-list-patterns-p
           item-list-adjust
           item-list-adjusted-typings
           adjusted-item-list-typing-p))

; Adjusting changes only the bodies of the functions,
; and so neither the signatures nor the environment of the crate.

(defrulel item-function-signature-of-another-body
  (implies (equal (rust$::item-kind item) :function)
           (equal (item-function-signature
                   (rust$::change-function item :body body)
                   structs
                   enums)
                  (item-function-signature item structs enums)))
  :enable (item-function-signature item-span))

(defrulel item-list-struct-names-of-item-list-adjust
  (equal (item-list-struct-names (item-list-adjust items typings env))
         (item-list-struct-names items))
  :induct (item-list-adjust items typings env)
  :enable (item-list-struct-names item-list-adjust))

(defrulel item-list-enum-names-of-item-list-adjust
  (equal (item-list-enum-names (item-list-adjust items typings env))
         (item-list-enum-names items))
  :induct (item-list-adjust items typings env)
  :enable (item-list-enum-names item-list-adjust))

(defrulel item-list-signatures-of-item-list-adjust
  (equal (item-list-signatures (item-list-adjust items typings env)
                               structs
                               enums)
         (item-list-signatures items structs enums))
  :induct (item-list-adjust items typings env)
  :enable (item-list-signatures item-list-adjust))

(defrule crate-signatures-of-crate-adjust
  :short "Adjusting a crate keeps its signatures."
  (equal (crate-signatures (crate-adjust crate typings))
         (crate-signatures crate))
  :enable (crate-signatures crate-adjust))

(defrule crate-env-of-crate-adjust
  :short "Adjusting a crate keeps the environment of its items."
  (equal (crate-env (crate-adjust crate typings) sigs beyond-r0)
         (crate-env crate sigs beyond-r0))
  :enable (crate-env crate-adjust))

(defrulel crate->items-of-crate-adjust
  (b* ((sigs (crate-signatures crate)))
    (implies (not (fty::reserrp sigs))
             (equal (rust$::crate->items (crate-adjust crate typings))
                    (item-list-adjust (rust$::crate->items crate)
                                      typings
                                      (crate-env crate sigs nil)))))
  :enable crate-adjust)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule adjusted-crate-typing-p-of-crate-adjust
  :short "The adjusted crate of a crate with typings and valid patterns
          has the typings that are computed for it."
  (implies (and (crate-typing-p crate typings)
                (crate-patterns-p crate typings))
           (adjusted-crate-typing-p (crate-adjust crate typings)
                                    (crate-adjusted-typings crate typings)))
  :enable (adjusted-crate-typing-p
           crate-typing-p
           crate-typing-mode-p
           crate-patterns-p
           crate-adjusted-typings))
