; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "inference")

(local (include-book "kestrel/lists-light/len" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ inference-correctness
  :parents (type-system)
  :short "The correctness of inference."
  :long
  (xdoc::topstring
   (xdoc::p
    "Inference is sound and complete for the judgment of inference
     (see @(tsee crate-inference-p)):
     when it returns the typings of a crate,
     in a version and an edition,
     the judgment relates the crate to them;
     and when the judgment relates a crate to typings,
     inference returns them.
     So the judgment relates each crate,
     in a version and an edition,
     to at most one list of typings."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel true-listp-when-inode-typing-listp
  (implies (inode-typing-listp x)
           (true-listp x)))

; The fields of a typing made by make-ityping.

(defrulel inode-typing-accessors-of-make-ityping
  (and (equal (inode-typing->type (make-ityping type diverges parts after))
              (istate-resolve type after))
       (equal (inode-typing->diverges
               (make-ityping type diverges parts after))
              (acl2::bool-fix diverges))
       (equal (inode-typing->parts (make-ityping type diverges parts after))
              (inode-typing-list-fix parts))
       (equal (inode-typing->after (make-ityping type diverges parts after))
              (istate-fix after)))
  :enable make-ityping)

; The typings of the parts of a block or of a struct expression
; are split after as many as its statements or fields.

(defrulel inode-typing-list-prefix-of-append
  (implies (equal (len a) (len items))
           (equal (inode-typing-list-prefix items (append a b))
                  (inode-typing-list-fix a)))
  :induct (inode-typing-list-prefix items a)
  :enable inode-typing-list-prefix)

(defrulel inode-typing-list-suffix-of-append
  (implies (equal (len a) (len items))
           (equal (inode-typing-list-suffix items (append a b))
                  (inode-typing-list-fix b)))
  :induct (inode-typing-list-prefix items a)
  :enable (inode-typing-list-prefix inode-typing-list-suffix))

(defrulel inode-typing-list-prefix-when-same-len
  (implies (equal (len typings) (len items))
           (equal (inode-typing-list-prefix items typings)
                  (inode-typing-list-fix typings)))
  :induct (inode-typing-list-prefix items typings)
  :enable inode-typing-list-prefix)

; The patterns of a match have one typing each.

(defrulel len-of-match-patterns-infer
  (implies (mv-nth 0 (match-patterns-infer arms scrutinee-type env ist))
           (equal (len (mv-nth 1 (match-patterns-infer arms
                                                       scrutinee-type
                                                       env
                                                       ist)))
                  (len arms)))
  :induct (match-patterns-infer arms scrutinee-type env ist)
  :enable (match-patterns-infer fix))

; The patterns of the parameters of a function have one typing each.

(defrulel len-of-function-param-list-infer
  (implies (mv-nth 0 (function-param-list-infer params env ist))
           (equal (len (mv-nth 1 (function-param-list-infer params env ist)))
                  (len params)))
  :induct (function-param-list-infer params env ist)
  :enable (function-param-list-infer fix))

; The parts of the typing of a block are those of its statements and tail.

(defrulel inode-typing->parts-of-block-finish
  (implies (mv-nth 0 (block-finish stmt-typings
                                   tail-typings
                                   labeled
                                   coerce
                                   ist))
           (equal (inode-typing->parts (mv-nth 1 (block-finish stmt-typings
                                                                tail-typings
                                                                labeled
                                                                coerce
                                                                ist)))
                  (append (inode-typing-list-fix stmt-typings)
                          (inode-typing-list-fix tail-typings))))
  :enable block-finish)

; The members of a clique suggest no induction.

(local
 (defun statement-list-inference-induct (stmts typings env ist)
   (declare (xargs :guard (and (rust$::statement-listp stmts)
                               (inode-typing-listp typings)
                               (ienvp env)
                               (istatep ist))))
   (if (or (endp stmts) (endp typings))
       (list typings env ist)
     (mv-let (okp env1)
       (statement-inference (car stmts)
                            (inode-typing-fix (car typings))
                            env
                            ist)
       (declare (ignore okp))
       (statement-list-inference-induct
        (cdr stmts)
        (cdr typings)
        env1
        (inode-typing->after (inode-typing-fix (car typings))))))))

(defrulel len-when-statement-list-inference
  (implies (mv-nth 0 (statement-list-inference stmts typings env ist))
           (equal (len typings) (len stmts)))
  :induct (statement-list-inference-induct stmts typings env ist)
  :enable statement-list-inference)

(local
 (defun struct-expr-field-list-inference-induct (fields
                                                 typings
                                                 env
                                                 item-fields
                                                 ist)
   (declare (xargs :guard (and (rust$::struct-expr-field-listp fields)
                               (inode-typing-listp typings)
                               (ienvp env)
                               (fieldsp item-fields)
                               (istatep ist))))
   (if (or (endp fields) (endp typings))
       (list typings env item-fields ist)
     (mv-let (okp ist1)
       (struct-expr-field-inference (car fields)
                                    (car typings)
                                    env
                                    item-fields
                                    ist)
       (declare (ignore okp))
       (struct-expr-field-list-inference-induct (cdr fields)
                                                (cdr typings)
                                                env
                                                item-fields
                                                ist1)))))

(defrulel len-when-struct-expr-field-list-inference
  (implies (mv-nth 0 (struct-expr-field-list-inference fields
                                                       typings
                                                       env
                                                       item-fields
                                                       ist))
           (equal (len typings) (len fields)))
  :induct (struct-expr-field-list-inference-induct fields
                                                   typings
                                                   env
                                                   item-fields
                                                   ist)
  :enable struct-expr-field-list-inference)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defthm-infer-expressions-flag
  (defthm infer-expression-sound
    (b* (((mv erp typing) (infer-expression expr env expected ist)))
      (implies (not erp)
               (expression-inference-p expr typing env expected ist)))
    :flag infer-expression)
  (defthm infer-arguments-sound
    (b* (((mv erp typings new-ist) (infer-arguments exprs env params ist))
         ((mv okp ist1)
          (argument-list-inference exprs typings env params ist)))
      (implies (not erp)
               (and okp
                    (equal ist1 new-ist))))
    :flag infer-arguments)
  (defthm infer-tuple-elements-sound
    (b* (((mv erp typings types new-ist)
          (infer-tuple-elements exprs env fields version ist))
         ((mv okp types1 ist1)
          (tuple-element-list-inference exprs
                                        typings
                                        env
                                        fields
                                        version
                                        ist)))
      (implies (not erp)
               (and okp
                    (equal types1 types)
                    (equal ist1 new-ist))))
    :flag infer-tuple-elements)
  (defthm infer-array-elements-sound
    (b* (((mv erp typings new-coerce new-ist)
          (infer-array-elements exprs env target coerce ist))
         ((mv okp coerce1 ist1)
          (array-element-list-inference exprs
                                        typings
                                        env
                                        target
                                        coerce
                                        ist)))
      (implies (not erp)
               (and okp
                    (equal coerce1 new-coerce)
                    (equal ist1 new-ist))))
    :flag infer-array-elements)
  (defthm infer-struct-expr-field-sound
    (b* (((mv erp typing new-ist)
          (infer-struct-expr-field field env item-fields span ist))
         ((mv okp ist1)
          (struct-expr-field-inference field typing env item-fields ist)))
      (implies (not erp)
               (and okp
                    (equal ist1 new-ist))))
    :flag infer-struct-expr-field)
  (defthm infer-struct-expr-fields-sound
    (b* (((mv erp typings new-ist)
          (infer-struct-expr-fields fields env item-fields span ist))
         ((mv okp ist1)
          (struct-expr-field-list-inference fields
                                            typings
                                            env
                                            item-fields
                                            ist)))
      (implies (not erp)
               (and okp
                    (equal ist1 new-ist))))
    :flag infer-struct-expr-fields)
  (defthm infer-match-arm-sound
    (b* (((mv erp typing new-coerce new-ist)
          (infer-match-arm arm env expected coerce span ist))
         ((mv okp coerce1 ist1)
          (match-arm-inference arm typing env expected coerce ist)))
      (implies (not erp)
               (and okp
                    (equal coerce1 new-coerce)
                    (equal ist1 new-ist))))
    :flag infer-match-arm)
  (defthm infer-match-arms-sound
    (b* (((mv erp typings new-coerce new-ist)
          (infer-match-arms arms localss env expected coerce span ist))
         ((mv okp coerce1 ist1)
          (match-arm-list-inference arms
                                    localss
                                    typings
                                    env
                                    expected
                                    coerce
                                    ist)))
      (implies (not erp)
               (and okp
                    (equal coerce1 new-coerce)
                    (equal ist1 new-ist))))
    :flag infer-match-arms)
  (defthm infer-conditions-sound
    (b* (((mv erp typing new-env) (infer-conditions conditions env span ist))
         ((mv okp env1) (conditions-inference conditions typing env ist)))
      (implies (not erp)
               (and okp
                    (equal env1 new-env))))
    :flag infer-conditions)
  (defthm infer-block-sound
    (b* (((mv erp typing) (infer-block block env expected label ist)))
      (implies (not erp)
               (block-inference-p block typing env expected label ist)))
    :flag infer-block)
  (defthm infer-statement-list-sound
    (b* (((mv erp typings new-env new-ist)
          (infer-statement-list stmts env ist))
         ((mv okp env1 ist1) (statement-list-inference stmts typings env ist)))
      (implies (not erp)
               (and okp
                    (equal env1 new-env)
                    (equal ist1 new-ist))))
    :flag infer-statement-list)
  (defthm infer-statement-sound
    (b* (((mv erp typing new-env) (infer-statement stmt env ist))
         ((mv okp env1) (statement-inference stmt typing env ist)))
      (implies (not erp)
               (and okp
                    (equal env1 new-env))))
    :flag infer-statement)
  :hints (("Goal" :in-theory (enable infer-expression
                                     infer-arguments
                                     infer-tuple-elements
                                     infer-array-elements
                                     infer-struct-expr-field
                                     infer-struct-expr-fields
                                     infer-match-arm
                                     infer-match-arms
                                     infer-conditions
                                     infer-block
                                     infer-statement-list
                                     infer-statement
                                     infer-block-finish
                                     expression-inference-p
                                     argument-list-inference
                                     tuple-element-list-inference
                                     array-element-list-inference
                                     struct-expr-field-inference
                                     struct-expr-field-list-inference
                                     match-arm-inference
                                     match-arm-list-inference
                                     conditions-inference
                                     block-inference-p
                                     statement-list-inference
                                     statement-inference
                                     inode-typing-list-first))
          (and stable-under-simplificationp
               '(:expand ((:free (typing)
                           (block-inference-p block
                                              typing
                                              env
                                              expected
                                              label
                                              ist))
                          (infer-expression expr env expected ist))))))

; The span that inference is given goes only into its errors.
; The judgment has no span, so its induction keeps the span of inference
; as it is, while inference passes the span of the construct;
; these rules turn both into nil.

(local
 (defthm-infer-expressions-flag
   (defthm infer-struct-expr-field-span-to-nil
     (implies (syntaxp (not (equal span ''nil)))
              (b* (((mv erp typing new-ist)
                    (infer-struct-expr-field field env item-fields span ist))
                   ((mv erp0 typing0 new-ist0)
                    (infer-struct-expr-field field env item-fields nil ist)))
                (and (iff erp erp0)
                     (equal typing typing0)
                     (equal new-ist new-ist0))))
     :flag infer-struct-expr-field)
   (defthm infer-struct-expr-fields-span-to-nil
     (implies (syntaxp (not (equal span ''nil)))
              (b* (((mv erp typings new-ist)
                    (infer-struct-expr-fields fields env item-fields span ist))
                   ((mv erp0 typings0 new-ist0)
                    (infer-struct-expr-fields fields env item-fields nil ist)))
                (and (iff erp erp0)
                     (equal typings typings0)
                     (equal new-ist new-ist0))))
     :flag infer-struct-expr-fields)
   (defthm infer-match-arm-span-to-nil
     (implies (syntaxp (not (equal span ''nil)))
              (b* (((mv erp typing new-coerce new-ist)
                    (infer-match-arm arm env expected coerce span ist))
                   ((mv erp0 typing0 new-coerce0 new-ist0)
                    (infer-match-arm arm env expected coerce nil ist)))
                (and (iff erp erp0)
                     (equal typing typing0)
                     (equal new-coerce new-coerce0)
                     (equal new-ist new-ist0))))
     :flag infer-match-arm)
   (defthm infer-match-arms-span-to-nil
     (implies (syntaxp (not (equal span ''nil)))
              (b* (((mv erp typings new-coerce new-ist)
                    (infer-match-arms arms
                                      localss
                                      env
                                      expected
                                      coerce
                                      span
                                      ist))
                   ((mv erp0 typings0 new-coerce0 new-ist0)
                    (infer-match-arms arms
                                      localss
                                      env
                                      expected
                                      coerce
                                      nil
                                      ist)))
                (and (iff erp erp0)
                     (equal typings typings0)
                     (equal new-coerce new-coerce0)
                     (equal new-ist new-ist0))))
     :flag infer-match-arms)
   (defthm infer-conditions-span-to-nil
     (implies (syntaxp (not (equal span ''nil)))
              (b* (((mv erp typing new-env)
                    (infer-conditions conditions env span ist))
                   ((mv erp0 typing0 new-env0)
                    (infer-conditions conditions env nil ist)))
                (and (iff erp erp0)
                     (equal typing typing0)
                     (equal new-env new-env0))))
     :flag infer-conditions)
   :skip-others t
   :hints (("Goal" :in-theory (enable infer-struct-expr-field
                                      infer-struct-expr-fields
                                      infer-match-arm
                                      infer-match-arms
                                      infer-conditions)))))

; Completeness is stated with mv-nth, not as an equality with (mv nil ...):
; as a hypothesis of an induction step, an equality between two calls
; is used to replace the larger term by the smaller,
; which would replace (mv nil ...) by the call of inference.
; What a judgment returns besides its truth is equated, as in soundness,
; to what inference returns, so that neither rewrites back to the other.

(defthm-expression-inference-flag
  (defthm infer-expression-complete
    (implies (expression-inference-p expr typing env expected ist)
             (b* (((mv erp typing1) (infer-expression expr env expected ist)))
               (and (not erp)
                    (equal typing1 (inode-typing-fix typing)))))
    :flag expression-inference-p)
  (defthm infer-arguments-complete
    (b* (((mv okp ist1)
          (argument-list-inference exprs typings env params ist))
         ((mv erp typings2 ist2) (infer-arguments exprs env params ist)))
      (implies okp
               (and (not erp)
                    (equal typings2 (inode-typing-list-fix typings))
                    (equal ist1 ist2))))
    :flag argument-list-inference)
  (defthm infer-tuple-elements-complete
    (b* (((mv okp types1 ist1)
          (tuple-element-list-inference exprs
                                        typings
                                        env
                                        fields
                                        version
                                        ist))
         ((mv erp typings2 types2 ist2)
          (infer-tuple-elements exprs env fields version ist)))
      (implies okp
               (and (not erp)
                    (equal typings2 (inode-typing-list-fix typings))
                    (equal types1 types2)
                    (equal ist1 ist2))))
    :flag tuple-element-list-inference)
  (defthm infer-array-elements-complete
    (b* (((mv okp coerce1 ist1)
          (array-element-list-inference exprs
                                        typings
                                        env
                                        target
                                        coerce
                                        ist))
         ((mv erp typings2 coerce2 ist2)
          (infer-array-elements exprs env target coerce ist)))
      (implies okp
               (and (not erp)
                    (equal typings2 (inode-typing-list-fix typings))
                    (equal coerce1 coerce2)
                    (equal ist1 ist2))))
    :flag array-element-list-inference)
  (defthm infer-struct-expr-field-complete
    (b* (((mv okp ist1)
          (struct-expr-field-inference field typing env item-fields ist))
         ((mv erp typing2 ist2)
          (infer-struct-expr-field field env item-fields span ist)))
      (implies okp
               (and (not erp)
                    (equal typing2 (inode-typing-fix typing))
                    (equal ist1 ist2))))
    :flag struct-expr-field-inference)
  (defthm infer-struct-expr-fields-complete
    (b* (((mv okp ist1)
          (struct-expr-field-list-inference fields
                                            typings
                                            env
                                            item-fields
                                            ist))
         ((mv erp typings2 ist2)
          (infer-struct-expr-fields fields env item-fields span ist)))
      (implies okp
               (and (not erp)
                    (equal typings2 (inode-typing-list-fix typings))
                    (equal ist1 ist2))))
    :flag struct-expr-field-list-inference)
  (defthm infer-match-arm-complete
    (b* (((mv okp coerce1 ist1)
          (match-arm-inference arm typing env expected coerce ist))
         ((mv erp typing2 coerce2 ist2)
          (infer-match-arm arm env expected coerce span ist)))
      (implies okp
               (and (not erp)
                    (equal typing2 (inode-typing-fix typing))
                    (equal coerce1 coerce2)
                    (equal ist1 ist2))))
    :flag match-arm-inference)
  (defthm infer-match-arms-complete
    (b* (((mv okp coerce1 ist1)
          (match-arm-list-inference arms
                                    localss
                                    typings
                                    env
                                    expected
                                    coerce
                                    ist))
         ((mv erp typings2 coerce2 ist2)
          (infer-match-arms arms localss env expected coerce span ist)))
      (implies okp
               (and (not erp)
                    (equal typings2 (inode-typing-list-fix typings))
                    (equal coerce1 coerce2)
                    (equal ist1 ist2))))
    :flag match-arm-list-inference)
  (defthm infer-conditions-complete
    (b* (((mv okp env1) (conditions-inference conditions typing env ist))
         ((mv erp typing2 env2) (infer-conditions conditions env span ist)))
      (implies okp
               (and (not erp)
                    (equal typing2 (inode-typing-fix typing))
                    (equal env1 env2))))
    :flag conditions-inference)
  (defthm infer-block-complete
    (implies (block-inference-p block typing env expected label ist)
             (b* (((mv erp typing1)
                   (infer-block block env expected label ist)))
               (and (not erp)
                    (equal typing1 (inode-typing-fix typing)))))
    :flag block-inference-p)
  (defthm infer-statement-list-complete
    (b* (((mv okp env1 ist1)
          (statement-list-inference stmts typings env ist))
         ((mv erp typings2 env2 ist2) (infer-statement-list stmts env ist)))
      (implies okp
               (and (not erp)
                    (equal typings2 (inode-typing-list-fix typings))
                    (equal env1 env2)
                    (equal ist1 ist2))))
    :flag statement-list-inference)
  (defthm infer-statement-complete
    (b* (((mv okp env1) (statement-inference stmt typing env ist))
         ((mv erp typing2 env2) (infer-statement stmt env ist)))
      (implies okp
               (and (not erp)
                    (equal typing2 (inode-typing-fix typing))
                    (equal env1 env2))))
    :flag statement-inference)
  :hints (("Goal" :in-theory (enable infer-expression
                                     infer-arguments
                                     infer-tuple-elements
                                     infer-array-elements
                                     infer-struct-expr-field
                                     infer-struct-expr-fields
                                     infer-match-arm
                                     infer-match-arms
                                     infer-conditions
                                     infer-block
                                     infer-statement-list
                                     infer-statement
                                     infer-block-finish
                                     expression-inference-p
                                     argument-list-inference
                                     tuple-element-list-inference
                                     array-element-list-inference
                                     struct-expr-field-inference
                                     struct-expr-field-list-inference
                                     match-arm-inference
                                     match-arm-list-inference
                                     conditions-inference
                                     block-inference-p
                                     statement-list-inference
                                     statement-inference
                                     inode-typing-list-first))
          (and stable-under-simplificationp
               '(:expand ((expression-inference-p expr
                                                  typing
                                                  env
                                                  expected
                                                  ist)
                          (infer-expression expr env expected ist))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items.

(defrule infer-function-sound
  (b* (((mv erp typing) (infer-function item env)))
    (implies (not erp)
             (function-inference-p item typing env)))
  :enable (infer-function function-inference-p inode-typing-list-first))

(defrule infer-function-complete
  (implies (function-inference-p item typing env)
           (b* (((mv erp typing1) (infer-function item env)))
             (and (not erp)
                  (equal typing1 (inode-typing-fix typing)))))
  :enable (infer-function function-inference-p inode-typing-list-first))

(defrule infer-item-sound
  (b* (((mv erp typing) (infer-item item env)))
    (implies (not erp)
             (item-inference-p item typing env)))
  :enable (infer-item item-inference-p))

(defrule infer-item-complete
  (implies (item-inference-p item typing env)
           (b* (((mv erp typing1) (infer-item item env)))
             (and (not erp)
                  (equal typing1 (inode-typing-fix typing)))))
  :enable (infer-item item-inference-p))

(defrule infer-item-list-sound
  (b* (((mv erp typings) (infer-item-list items env)))
    (implies (not erp)
             (item-list-inference-p items typings env)))
  :induct (infer-item-list items env)
  :enable (infer-item-list item-list-inference-p))

(defrule infer-item-list-complete
  (implies (item-list-inference-p items typings env)
           (b* (((mv erp typings1) (infer-item-list items env)))
             (and (not erp)
                  (equal typings1 (inode-typing-list-fix typings)))))
  :induct (item-list-inference-p items typings env)
  :enable (infer-item-list item-list-inference-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(defrule infer-crate-sound
  :short "Inference is sound:
          the judgment of inference relates a crate
          to the typings that inference returns."
  (b* (((mv erp typings) (infer-crate crate version edition)))
    (implies (not erp)
             (crate-inference-p crate version edition typings)))
  :enable (infer-crate crate-inference-p))

(defrule infer-crate-complete
  :short "Inference is complete:
          when the judgment of inference relates a crate to typings,
          inference returns them."
  (implies (crate-inference-p crate version edition typings)
           (equal (infer-crate crate version edition)
                  (mv nil (inode-typing-list-fix typings))))
  :enable (infer-crate crate-inference-p))

(defrule crate-inference-unique
  :short "The judgment of inference relates a crate,
          in a version and an edition,
          to at most one list of typings."
  (implies (and (crate-inference-p crate version edition typings1)
                (crate-inference-p crate version edition typings2))
           (equal (inode-typing-list-fix typings1)
                  (inode-typing-list-fix typings2)))
  :rule-classes nil
  :use ((:instance infer-crate-complete (typings typings1))
        (:instance infer-crate-complete (typings typings2))))
