; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "resolver")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ resolver-correctness
  :parents (name-resolution)
  :short "The correctness of the resolver."
  :long
  (xdoc::topstring
   (xdoc::p
    "The resolver is sound and complete for the judgment of
     @(see resolution):
     when it returns a crate, the judgment relates the crate to it;
     and when the judgment relates a crate to a crate,
     the resolver returns that crate.
     So the judgment relates each crate to at most one crate."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The resolver puts a value where the syntax has an option of it,
; such as a resolved subpattern after @.
; An option that is not nil is its value:
; its fix and its value are both the fix of its base fixtype.

(defrulel pattern-no-top-alt-option-some->val-when-nonnil
  (implies x
           (equal (rust$::pattern-no-top-alt-option-some->val x)
                  (rust$::pattern-no-top-alt-fix x)))
  :enable rust$::pattern-no-top-alt-option-some->val)

(defrulel pattern-no-top-alt-option-fix-when-nonnil
  (implies x
           (equal (rust$::pattern-no-top-alt-option-fix x)
                  (rust$::pattern-no-top-alt-fix x)))
  :enable rust$::pattern-no-top-alt-option-fix)

(defrulel expression-option-some->val-when-nonnil
  (implies x
           (equal (rust$::expression-option-some->val x)
                  (rust$::expression-fix x)))
  :enable rust$::expression-option-some->val)

(defrulel expression-option-fix-when-nonnil
  (implies x
           (equal (rust$::expression-option-fix x)
                  (rust$::expression-fix x)))
  :enable rust$::expression-option-fix)

(defrulel array-elements-option-some->val-when-nonnil
  (implies x
           (equal (rust$::array-elements-option-some->val x)
                  (rust$::array-elements-fix x)))
  :enable rust$::array-elements-option-some->val)

(defrulel array-elements-option-fix-when-nonnil
  (implies x
           (equal (rust$::array-elements-option-fix x)
                  (rust$::array-elements-fix x)))
  :enable rust$::array-elements-option-fix)

(defrulel block-expression-option-some->val-when-nonnil
  (implies x
           (equal (rust$::block-expression-option-some->val x)
                  (rust$::block-expression-fix x)))
  :enable rust$::block-expression-option-some->val)

(defrulel block-expression-option-fix-when-nonnil
  (implies x
           (equal (rust$::block-expression-option-fix x)
                  (rust$::block-expression-fix x)))
  :enable rust$::block-expression-option-fix)

(defrulel conditions-option-some->val-when-nonnil
  (implies x
           (equal (rust$::conditions-option-some->val x)
                  (rust$::conditions-fix x)))
  :enable rust$::conditions-option-some->val)

(defrulel conditions-option-fix-when-nonnil
  (implies x
           (equal (rust$::conditions-option-fix x)
                  (rust$::conditions-fix x)))
  :enable rust$::conditions-option-fix)

(defrulel enum-item-fields-option-some->val-when-nonnil
  (implies x
           (equal (rust$::enum-item-fields-option-some->val x)
                  (rust$::enum-item-fields-fix x)))
  :enable rust$::enum-item-fields-option-some->val)

(defrulel enum-item-fields-option-fix-when-nonnil
  (implies x
           (equal (rust$::enum-item-fields-option-fix x)
                  (rust$::enum-item-fields-fix x)))
  :enable rust$::enum-item-fields-option-fix)

(defrulel type-option-some->val-when-nonnil
  (implies x
           (equal (rust$::type-option-some->val x)
                  (rust$::type-fix x)))
  :enable rust$::type-option-some->val)

(defrulel type-option-fix-when-nonnil
  (implies x
           (equal (rust$::type-option-fix x)
                  (rust$::type-fix x)))
  :enable rust$::type-option-fix)

; The values that the resolver puts in options are conses,
; so the options are not empty.

(defrulel consp-of-resolve-expression
  (consp (mv-nth 1 (resolve-expression expr scope)))
  :rule-classes :type-prescription
  :disable return-type-of-resolve-expression.new-expr
  :use return-type-of-resolve-expression.new-expr)

(defrulel consp-of-resolve-array-elements
  (consp (mv-nth 1 (resolve-array-elements elements scope)))
  :rule-classes :type-prescription
  :disable return-type-of-resolve-array-elements.new-elements
  :use return-type-of-resolve-array-elements.new-elements)

(defrulel consp-of-resolve-block-expression
  (consp (mv-nth 1 (resolve-block-expression block scope)))
  :rule-classes :type-prescription
  :disable return-type-of-resolve-block-expression.new-block
  :use return-type-of-resolve-block-expression.new-block)

(defrulel consp-of-resolve-type
  (consp (mv-nth 1 (resolve-type type scope)))
  :rule-classes :type-prescription
  :disable return-type-of-resolve-type.new-type
  :use return-type-of-resolve-type.new-type)

(defrulel consp-of-resolve-pattern-no-top-alt
  (consp (mv-nth 1 (resolve-pattern-no-top-alt pattern scope)))
  :rule-classes :type-prescription
  :disable return-type-of-resolve-pattern-no-top-alt.new-pattern
  :use return-type-of-resolve-pattern-no-top-alt.new-pattern)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paths.

(defruled resolve-value-path-sound
  (b* (((mv erp new-path) (resolve-value-path path callee scope)))
    (implies (not erp)
             (value-path-resolution-p path new-path callee scope)))
  :enable (resolve-value-path value-path-resolution-p))

(defruled resolve-value-path-complete
  (implies (value-path-resolution-p path new-path callee scope)
           (equal (resolve-value-path path callee scope)
                  (mv nil (rust$::path-in-expression-fix new-path))))
  :enable (resolve-value-path value-path-resolution-p))

(defruled resolve-path-expression-sound
  (b* (((mv erp new) (resolve-path-expression expr callee scope)))
    (implies (and (rust$::expression-case expr :path-expression)
                  (not erp))
             (path-expression-resolution-p expr new callee scope)))
  :enable (resolve-path-expression
           path-expression-resolution-p
           resolve-value-path-sound))

(defruled resolve-path-expression-complete
  (implies (and (rust$::expression-case expr :path-expression)
                (path-expression-resolution-p expr new callee scope))
           (equal (resolve-path-expression expr callee scope)
                  (mv nil (rust$::expression-fix new))))
  :enable (resolve-path-expression
           path-expression-resolution-p
           resolve-value-path-complete))

(defruled resolve-struct-path-sound
  (b* (((mv erp new-path) (resolve-struct-path path scope)))
    (implies (not erp)
             (struct-path-resolution-p path new-path scope)))
  :enable (resolve-struct-path struct-path-resolution-p))

(defruled resolve-struct-path-complete
  (implies (struct-path-resolution-p path new-path scope)
           (equal (resolve-struct-path path scope)
                  (mv nil (rust$::path-in-expression-fix new-path))))
  :enable (resolve-struct-path struct-path-resolution-p))

(defruled resolve-tuple-struct-path-sound
  (b* (((mv erp new-path) (resolve-tuple-struct-path path scope)))
    (implies (not erp)
             (tuple-struct-path-resolution-p path new-path scope)))
  :enable (resolve-tuple-struct-path tuple-struct-path-resolution-p))

(defruled resolve-tuple-struct-path-complete
  (implies (tuple-struct-path-resolution-p path new-path scope)
           (equal (resolve-tuple-struct-path path scope)
                  (mv nil (rust$::path-in-expression-fix new-path))))
  :enable (resolve-tuple-struct-path tuple-struct-path-resolution-p))

(defruled resolve-unit-path-sound
  (b* (((mv erp new-path) (resolve-unit-path path scope)))
    (implies (not erp)
             (unit-path-resolution-p path new-path scope)))
  :enable (resolve-unit-path unit-path-resolution-p))

(defruled resolve-unit-path-complete
  (implies (unit-path-resolution-p path new-path scope)
           (equal (resolve-unit-path path scope)
                  (mv nil (rust$::path-in-expression-fix new-path))))
  :enable (resolve-unit-path unit-path-resolution-p))

(defruled resolve-type-path-sound
  (b* (((mv erp new-path) (resolve-type-path path scope)))
    (implies (not erp)
             (type-path-resolution-p path new-path scope)))
  :enable (resolve-type-path type-path-resolution-p))

(defruled resolve-type-path-complete
  (implies (type-path-resolution-p path new-path scope)
           (equal (resolve-type-path path scope)
                  (mv nil (rust$::type-path-fix new-path))))
  :enable (resolve-type-path type-path-resolution-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(defthm-resolve-patterns-flag
  (defthm resolve-pattern-sound
    (b* (((mv erp new) (resolve-pattern pattern scope)))
      (implies (not erp)
               (pattern-resolution-p pattern new scope)))
    :flag resolve-pattern)
  (defthm resolve-pattern-no-top-alt-sound
    (b* (((mv erp new) (resolve-pattern-no-top-alt pattern scope)))
      (implies (not erp)
               (pattern-no-top-alt-resolution-p pattern new scope)))
    :flag resolve-pattern-no-top-alt)
  (defthm resolve-pattern-no-top-alt-list-sound
    (b* (((mv erp new) (resolve-pattern-no-top-alt-list patterns scope)))
      (implies (not erp)
               (pattern-no-top-alt-list-resolution-p patterns new scope)))
    :flag resolve-pattern-no-top-alt-list)
  (defthm resolve-pattern-list-sound
    (b* (((mv erp new) (resolve-pattern-list patterns scope)))
      (implies (not erp)
               (pattern-list-resolution-p patterns new scope)))
    :flag resolve-pattern-list)
  (defthm resolve-struct-pattern-field-sound
    (b* (((mv erp new) (resolve-struct-pattern-field field scope)))
      (implies (not erp)
               (struct-pattern-field-resolution-p field new scope)))
    :flag resolve-struct-pattern-field)
  (defthm resolve-struct-pattern-field-list-sound
    (b* (((mv erp new) (resolve-struct-pattern-field-list fields scope)))
      (implies (not erp)
               (struct-pattern-field-list-resolution-p fields new scope)))
    :flag resolve-struct-pattern-field-list)
  :hints (("Goal" :in-theory (enable resolve-pattern
                                     resolve-pattern-no-top-alt
                                     resolve-pattern-no-top-alt-list
                                     resolve-pattern-list
                                     resolve-struct-pattern-field
                                     resolve-struct-pattern-field-list
                                     pattern-resolution-p
                                     pattern-no-top-alt-resolution-p
                                     pattern-no-top-alt-list-resolution-p
                                     pattern-list-resolution-p
                                     struct-pattern-field-resolution-p
                                     struct-pattern-field-list-resolution-p
                                     resolve-struct-path-sound
                                     resolve-tuple-struct-path-sound
                                     resolve-unit-path-sound))))

(defthm-pattern-resolution-flag
  (defthm resolve-pattern-complete
    (implies (pattern-resolution-p pattern new scope)
             (equal (resolve-pattern pattern scope)
                    (mv nil (rust$::pattern-fix new))))
    :flag pattern-resolution-p)
  (defthm resolve-pattern-no-top-alt-complete
    (implies (pattern-no-top-alt-resolution-p pattern new scope)
             (equal (resolve-pattern-no-top-alt pattern scope)
                    (mv nil (rust$::pattern-no-top-alt-fix new))))
    :flag pattern-no-top-alt-resolution-p)
  (defthm resolve-pattern-no-top-alt-list-complete
    (implies (pattern-no-top-alt-list-resolution-p patterns new scope)
             (equal (resolve-pattern-no-top-alt-list patterns scope)
                    (mv nil (rust$::pattern-no-top-alt-list-fix new))))
    :flag pattern-no-top-alt-list-resolution-p)
  (defthm resolve-pattern-list-complete
    (implies (pattern-list-resolution-p patterns new scope)
             (equal (resolve-pattern-list patterns scope)
                    (mv nil (rust$::pattern-list-fix new))))
    :flag pattern-list-resolution-p)
  (defthm resolve-struct-pattern-field-complete
    (implies (struct-pattern-field-resolution-p field new scope)
             (equal (resolve-struct-pattern-field field scope)
                    (mv nil (rust$::struct-pattern-field-fix new))))
    :flag struct-pattern-field-resolution-p)
  (defthm resolve-struct-pattern-field-list-complete
    (implies (struct-pattern-field-list-resolution-p fields new scope)
             (equal (resolve-struct-pattern-field-list fields scope)
                    (mv nil (rust$::struct-pattern-field-list-fix new))))
    :flag struct-pattern-field-list-resolution-p)
  :hints (("Goal" :in-theory (enable resolve-pattern
                                     resolve-pattern-no-top-alt
                                     resolve-pattern-no-top-alt-list
                                     resolve-pattern-list
                                     resolve-struct-pattern-field
                                     resolve-struct-pattern-field-list
                                     pattern-resolution-p
                                     pattern-no-top-alt-resolution-p
                                     pattern-no-top-alt-list-resolution-p
                                     pattern-list-resolution-p
                                     struct-pattern-field-resolution-p
                                     struct-pattern-field-list-resolution-p
                                     resolve-struct-path-complete
                                     resolve-tuple-struct-path-complete
                                     resolve-unit-path-complete))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Types.

(defthm-resolve-types-flag
  (defthm resolve-type-sound
    (b* (((mv erp new) (resolve-type type scope)))
      (implies (not erp)
               (type-resolution-p type new scope)))
    :flag resolve-type)
  (defthm resolve-type-list-sound
    (b* (((mv erp new) (resolve-type-list types scope)))
      (implies (not erp)
               (type-list-resolution-p types new scope)))
    :flag resolve-type-list)
  :hints (("Goal" :in-theory (enable resolve-type
                                     resolve-type-list
                                     type-resolution-p
                                     type-list-resolution-p
                                     resolve-type-path-sound))))

(defthm-type-resolution-flag
  (defthm resolve-type-complete
    (implies (type-resolution-p type new scope)
             (equal (resolve-type type scope)
                    (mv nil (rust$::type-fix new))))
    :flag type-resolution-p)
  (defthm resolve-type-list-complete
    (implies (type-list-resolution-p types new scope)
             (equal (resolve-type-list types scope)
                    (mv nil (rust$::type-list-fix new))))
    :flag type-list-resolution-p)
  :hints (("Goal" :in-theory (enable resolve-type
                                     resolve-type-list
                                     type-resolution-p
                                     type-list-resolution-p
                                     resolve-type-path-complete))))

(defrule resolve-type-option-sound
  (b* (((mv erp new) (resolve-type-option type? scope)))
    (implies (not erp)
             (type-option-resolution-p type? new scope)))
  :enable (resolve-type-option type-option-resolution-p))

(defrule resolve-type-option-complete
  (implies (type-option-resolution-p type? new scope)
           (equal (resolve-type-option type? scope)
                  (mv nil (rust$::type-option-fix new))))
  :enable (resolve-type-option type-option-resolution-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defthm-resolve-expressions-flag
  (defthm resolve-expression-sound
    (b* (((mv erp new) (resolve-expression expr scope)))
      (implies (not erp)
               (expression-resolution-p expr new scope)))
    :flag resolve-expression)
  (defthm resolve-expression-list-sound
    (b* (((mv erp new) (resolve-expression-list exprs scope)))
      (implies (not erp)
               (expression-list-resolution-p exprs new scope)))
    :flag resolve-expression-list)
  (defthm resolve-array-elements-sound
    (b* (((mv erp new) (resolve-array-elements elements scope)))
      (implies (not erp)
               (array-elements-resolution-p elements new scope)))
    :flag resolve-array-elements)
  (defthm resolve-struct-expr-field-sound
    (b* (((mv erp new) (resolve-struct-expr-field field scope)))
      (implies (not erp)
               (struct-expr-field-resolution-p field new scope)))
    :flag resolve-struct-expr-field)
  (defthm resolve-struct-expr-field-list-sound
    (b* (((mv erp new) (resolve-struct-expr-field-list fields scope)))
      (implies (not erp)
               (struct-expr-field-list-resolution-p fields new scope)))
    :flag resolve-struct-expr-field-list)
  (defthm resolve-match-arm-sound
    (b* (((mv erp new) (resolve-match-arm arm scope)))
      (implies (not erp)
               (match-arm-resolution-p arm new scope)))
    :flag resolve-match-arm)
  (defthm resolve-match-arm-list-sound
    (b* (((mv erp new) (resolve-match-arm-list arms scope)))
      (implies (not erp)
               (match-arm-list-resolution-p arms new scope)))
    :flag resolve-match-arm-list)
  (defthm resolve-conditions-sound
    (b* (((mv erp new) (resolve-conditions conditions scope)))
      (implies (not erp)
               (conditions-resolution-p conditions new scope)))
    :flag resolve-conditions)
  (defthm resolve-block-expression-sound
    (b* (((mv erp new) (resolve-block-expression block scope)))
      (implies (not erp)
               (block-expression-resolution-p block new scope)))
    :flag resolve-block-expression)
  (defthm resolve-statement-list-sound
    (b* (((mv erp new) (resolve-statement-list stmts scope)))
      (implies (not erp)
               (statement-list-resolution-p stmts new scope)))
    :flag resolve-statement-list)
  :hints (("Goal" :in-theory (enable resolve-expression
                                     resolve-expression-list
                                     resolve-array-elements
                                     resolve-struct-expr-field
                                     resolve-struct-expr-field-list
                                     resolve-match-arm
                                     resolve-match-arm-list
                                     resolve-conditions
                                     resolve-block-expression
                                     resolve-statement-list
                                     expression-resolution-p
                                     expression-list-resolution-p
                                     array-elements-resolution-p
                                     struct-expr-field-resolution-p
                                     struct-expr-field-list-resolution-p
                                     match-arm-resolution-p
                                     match-arm-list-resolution-p
                                     conditions-resolution-p
                                     block-expression-resolution-p
                                     statement-list-resolution-p
                                     resolve-path-expression-sound
                                     resolve-struct-path-sound))))

(defthm-expression-resolution-flag
  (defthm resolve-expression-complete
    (implies (expression-resolution-p expr new scope)
             (equal (resolve-expression expr scope)
                    (mv nil (rust$::expression-fix new))))
    :flag expression-resolution-p)
  (defthm resolve-expression-list-complete
    (implies (expression-list-resolution-p exprs new scope)
             (equal (resolve-expression-list exprs scope)
                    (mv nil (rust$::expression-list-fix new))))
    :flag expression-list-resolution-p)
  (defthm resolve-array-elements-complete
    (implies (array-elements-resolution-p elements new scope)
             (equal (resolve-array-elements elements scope)
                    (mv nil (rust$::array-elements-fix new))))
    :flag array-elements-resolution-p)
  (defthm resolve-struct-expr-field-complete
    (implies (struct-expr-field-resolution-p field new scope)
             (equal (resolve-struct-expr-field field scope)
                    (mv nil (rust$::struct-expr-field-fix new))))
    :flag struct-expr-field-resolution-p)
  (defthm resolve-struct-expr-field-list-complete
    (implies (struct-expr-field-list-resolution-p fields new scope)
             (equal (resolve-struct-expr-field-list fields scope)
                    (mv nil (rust$::struct-expr-field-list-fix new))))
    :flag struct-expr-field-list-resolution-p)
  (defthm resolve-match-arm-complete
    (implies (match-arm-resolution-p arm new scope)
             (equal (resolve-match-arm arm scope)
                    (mv nil (rust$::match-arm-fix new))))
    :flag match-arm-resolution-p)
  (defthm resolve-match-arm-list-complete
    (implies (match-arm-list-resolution-p arms new scope)
             (equal (resolve-match-arm-list arms scope)
                    (mv nil (rust$::match-arm-list-fix new))))
    :flag match-arm-list-resolution-p)
  (defthm resolve-conditions-complete
    (implies (conditions-resolution-p conditions new scope)
             (equal (resolve-conditions conditions scope)
                    (mv nil (rust$::conditions-fix new))))
    :flag conditions-resolution-p)
  (defthm resolve-block-expression-complete
    (implies (block-expression-resolution-p block new scope)
             (equal (resolve-block-expression block scope)
                    (mv nil (rust$::block-expression-fix new))))
    :flag block-expression-resolution-p)
  (defthm resolve-statement-list-complete
    (implies (statement-list-resolution-p stmts new scope)
             (equal (resolve-statement-list stmts scope)
                    (mv nil (rust$::statement-list-fix new))))
    :flag statement-list-resolution-p)
  :hints (("Goal" :in-theory (enable resolve-expression
                                     resolve-expression-list
                                     resolve-array-elements
                                     resolve-struct-expr-field
                                     resolve-struct-expr-field-list
                                     resolve-match-arm
                                     resolve-match-arm-list
                                     resolve-conditions
                                     resolve-block-expression
                                     resolve-statement-list
                                     expression-resolution-p
                                     expression-list-resolution-p
                                     array-elements-resolution-p
                                     struct-expr-field-resolution-p
                                     struct-expr-field-list-resolution-p
                                     match-arm-resolution-p
                                     match-arm-list-resolution-p
                                     conditions-resolution-p
                                     block-expression-resolution-p
                                     statement-list-resolution-p
                                     resolve-path-expression-complete
                                     resolve-struct-path-complete))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items.

(defrule resolve-function-param-list-sound
  (b* (((mv erp new) (resolve-function-param-list params scope)))
    (implies (not erp)
             (function-param-list-resolution-p params new scope)))
  :induct (resolve-function-param-list params scope)
  :enable (resolve-function-param-list function-param-list-resolution-p))

(defrule resolve-function-param-list-complete
  (implies (function-param-list-resolution-p params new scope)
           (equal (resolve-function-param-list params scope)
                  (mv nil (rust$::function-param-list-fix new))))
  :induct (function-param-list-resolution-p params new scope)
  :enable (resolve-function-param-list function-param-list-resolution-p))

(defrule resolve-struct-field-list-sound
  (b* (((mv erp new) (resolve-struct-field-list fields variant scope)))
    (implies (not erp)
             (struct-field-list-resolution-p fields new variant scope)))
  :induct (resolve-struct-field-list fields variant scope)
  :enable (resolve-struct-field-list struct-field-list-resolution-p))

(defrule resolve-struct-field-list-complete
  (implies (struct-field-list-resolution-p fields new variant scope)
           (equal (resolve-struct-field-list fields variant scope)
                  (mv nil (rust$::struct-field-list-fix new))))
  :induct (struct-field-list-resolution-p fields new variant scope)
  :enable (resolve-struct-field-list struct-field-list-resolution-p))

(defrule resolve-tuple-field-list-sound
  (b* (((mv erp new) (resolve-tuple-field-list fields variant scope)))
    (implies (not erp)
             (tuple-field-list-resolution-p fields new variant scope)))
  :induct (resolve-tuple-field-list fields variant scope)
  :enable (resolve-tuple-field-list tuple-field-list-resolution-p))

(defrule resolve-tuple-field-list-complete
  (implies (tuple-field-list-resolution-p fields new variant scope)
           (equal (resolve-tuple-field-list fields variant scope)
                  (mv nil (rust$::tuple-field-list-fix new))))
  :induct (tuple-field-list-resolution-p fields new variant scope)
  :enable (resolve-tuple-field-list tuple-field-list-resolution-p))

(defrule resolve-enum-item-sound
  (b* (((mv erp new) (resolve-enum-item eitem scope)))
    (implies (not erp)
             (enum-item-resolution-p eitem new scope)))
  :enable (resolve-enum-item enum-item-resolution-p))

(defrule resolve-enum-item-complete
  (implies (enum-item-resolution-p eitem new scope)
           (equal (resolve-enum-item eitem scope)
                  (mv nil (rust$::enum-item-fix new))))
  :enable (resolve-enum-item enum-item-resolution-p))

(defrule resolve-enum-item-list-sound
  (b* (((mv erp new) (resolve-enum-item-list eitems scope)))
    (implies (not erp)
             (enum-item-list-resolution-p eitems new scope)))
  :induct (resolve-enum-item-list eitems scope)
  :enable (resolve-enum-item-list enum-item-list-resolution-p))

(defrule resolve-enum-item-list-complete
  (implies (enum-item-list-resolution-p eitems new scope)
           (equal (resolve-enum-item-list eitems scope)
                  (mv nil (rust$::enum-item-list-fix new))))
  :induct (enum-item-list-resolution-p eitems new scope)
  :enable (resolve-enum-item-list enum-item-list-resolution-p))

(defrule resolve-item-sound
  (b* (((mv erp new) (resolve-item item scope)))
    (implies (not erp)
             (item-resolution-p item new scope)))
  :enable (resolve-item item-resolution-p))

(defrule resolve-item-complete
  (implies (item-resolution-p item new scope)
           (equal (resolve-item item scope)
                  (mv nil (rust$::item-fix new))))
  :enable (resolve-item item-resolution-p))

(defrule resolve-item-list-sound
  (b* (((mv erp new) (resolve-item-list items scope)))
    (implies (not erp)
             (item-list-resolution-p items new scope)))
  :induct (resolve-item-list items scope)
  :enable (resolve-item-list item-list-resolution-p))

(defrule resolve-item-list-complete
  (implies (item-list-resolution-p items new scope)
           (equal (resolve-item-list items scope)
                  (mv nil (rust$::item-list-fix new))))
  :induct (item-list-resolution-p items new scope)
  :enable (resolve-item-list item-list-resolution-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(defrule resolve-crate-mode-sound
  (b* (((mv erp new) (resolve-crate-mode crate beyond-r0)))
    (implies (not erp)
             (crate-resolution-mode-p crate new beyond-r0)))
  :enable (resolve-crate-mode crate-resolution-mode-p))

(defrule resolve-crate-mode-complete
  (implies (crate-resolution-mode-p crate new beyond-r0)
           (equal (resolve-crate-mode crate beyond-r0)
                  (mv nil (rust$::crate-fix new))))
  :enable (resolve-crate-mode crate-resolution-mode-p))

(defrule resolve-crate-sound
  :short "The resolver is sound:
          the judgment relates a crate to the crate that it returns."
  (b* (((mv erp new) (resolve-crate crate)))
    (implies (not erp)
             (crate-resolution-p crate new)))
  :enable (resolve-crate crate-resolution-p))

(defrule resolve-crate-complete
  :short "The resolver is complete:
          when the judgment relates a crate to a crate,
          the resolver returns that crate."
  (implies (crate-resolution-p crate new)
           (equal (resolve-crate crate)
                  (mv nil (rust$::crate-fix new))))
  :enable (resolve-crate crate-resolution-p))

(defrule resolve-crate-when-crate-names-beyond-r0-p
  :short "The resolver reports a crate whose names are beyond R0
          as outside R0."
  (implies (crate-names-beyond-r0-p crate)
           (equal (car (mv-nth 0 (resolve-crate crate))) :outside-r0))
  :enable (crate-names-beyond-r0-p resolve-crate crate-resolves-p)
  :use ((:instance crate-resolves-p-suff
                   (new (mv-nth 1 (resolve-crate-mode crate nil)))
                   (beyond-r0 nil))
        (:instance resolve-crate-mode-complete
                   (new (crate-resolves-p-witness crate t))
                   (beyond-r0 t))))

(defruled crate-names-beyond-r0-p-alt-def
  :short "The names of a crate are beyond R0
          exactly when the resolver resolves it
          with the rules for the names beyond R0
          and not without them."
  (equal (crate-names-beyond-r0-p crate)
         (and (not (mv-nth 0 (resolve-crate-mode crate t)))
              (mv-nth 0 (resolve-crate-mode crate nil))
              t))
  :enable (crate-names-beyond-r0-p crate-resolves-p)
  :use ((:instance crate-resolves-p-suff
                   (new (mv-nth 1 (resolve-crate-mode crate t)))
                   (beyond-r0 t))
        (:instance crate-resolves-p-suff
                   (new (mv-nth 1 (resolve-crate-mode crate nil)))
                   (beyond-r0 nil))
        (:instance resolve-crate-mode-complete
                   (new (crate-resolves-p-witness crate t))
                   (beyond-r0 t))
        (:instance resolve-crate-mode-complete
                   (new (crate-resolves-p-witness crate nil))
                   (beyond-r0 nil))))

(defrule not-crate-resolves-p-when-resolve-crate-invalid
  :short "The resolver reports a crate as invalid
          only if it does not resolve
          even with the rules for the names beyond R0."
  (implies (equal (car (mv-nth 0 (resolve-crate crate))) :invalid)
           (not (crate-resolves-p crate t)))
  :enable (crate-resolves-p resolve-crate)
  :use (:instance resolve-crate-mode-complete
                  (new (crate-resolves-p-witness crate t))
                  (beyond-r0 t)))

(defrule crate-resolution-unique
  :short "The judgment relates a crate to at most one crate."
  (implies (and (crate-resolution-p crate new1)
                (crate-resolution-p crate new2))
           (equal (rust$::crate-fix new1)
                  (rust$::crate-fix new2)))
  :rule-classes nil
  :use ((:instance resolve-crate-complete (new new1))
        (:instance resolve-crate-complete (new new2))))
