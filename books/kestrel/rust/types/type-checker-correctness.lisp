; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "type-checker")

(local (include-book "kestrel/lists-light/len" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ type-checker-correctness
  :parents (type-system)
  :short "The correctness of the type checker."
  :long
  (xdoc::topstring
   (xdoc::p
    "The type checker is sound and complete for the judgment of
     @(see typing): when it returns typings of a crate,
     the judgment relates the crate to them;
     and when the judgment relates a crate to typings,
     the checker returns them.
     So the judgment relates each crate to at most one list of typings."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The typings of the parts of a block or of a struct expression
; are split after as many as its statements or fields.

(defrulel node-typing-list-prefix-of-append
  (implies (equal (len a) (len items))
           (equal (node-typing-list-prefix items (append a b))
                  (node-typing-list-fix a)))
  :induct (node-typing-list-prefix items a)
  :enable node-typing-list-prefix)

(defrulel node-typing-list-suffix-of-append
  (implies (equal (len a) (len items))
           (equal (node-typing-list-suffix items (append a b))
                  (node-typing-list-fix b)))
  :induct (node-typing-list-prefix items a)
  :enable (node-typing-list-prefix node-typing-list-suffix))

(defrulel node-typing-list-suffix-when-same-len
  (implies (equal (len typings) (len items))
           (equal (node-typing-list-suffix items typings)
                  nil))
  :induct (node-typing-list-prefix items typings)
  :enable (node-typing-list-prefix node-typing-list-suffix))

(defrulel node-typing-list-prefix-when-not-consp-of-suffix
  (implies (not (consp (node-typing-list-suffix items typings)))
           (equal (node-typing-list-prefix items typings)
                  (node-typing-list-fix typings)))
  :induct (node-typing-list-prefix items typings)
  :enable (node-typing-list-prefix node-typing-list-suffix))

(defrulel list-of-car-when-len-1
  (implies (and (node-typing-listp typings)
                (equal (len typings) 1))
           (equal (list (car typings)) typings)))

(defrulel append-of-node-typing-list-prefix-and-suffix
  (equal (append (node-typing-list-prefix items typings)
                 (node-typing-list-suffix items typings))
         (node-typing-list-fix typings))
  :induct (node-typing-list-prefix items typings)
  :enable (node-typing-list-prefix node-typing-list-suffix))

; The members of a clique suggest no induction.

(local
 (defun statement-list-typing-induct (stmts typings env)
   (declare (xargs :guard (and (rust$::statement-listp stmts)
                               (node-typing-listp typings)
                               (typing-envp env))))
   (if (endp stmts)
       (list typings env)
     (statement-list-typing-induct (cdr stmts)
                                   (cdr typings)
                                   (statement-list-env (list (car stmts))
                                                       env)))))

(defrulel len-when-statement-list-typing-p
  (implies (statement-list-typing-p stmts typings env)
           (equal (len typings) (len stmts)))
  :induct (statement-list-typing-induct stmts typings env)
  :enable statement-list-typing-p)

(defrulel len-when-struct-expr-field-list-typing-p
  (implies (struct-expr-field-list-typing-p fields typings env item-fields)
           (equal (len typings) (len fields)))
  :induct (node-typing-list-prefix fields typings)
  :enable (struct-expr-field-list-typing-p node-typing-list-prefix))

; A constructor fixes its type, which type-fix-when-never turns into
; the constant (type-never) when the kind is :never;
; a type that is not fixed needs the same.

(defrulel equal-of-never-when-type-kind-never
  (implies (and (typep x)
                (equal (type-kind x) :never))
           (equal (equal x '(:never)) t))
  :use type-fix-when-never
  :disable type-fix-when-never)

; A block without a label captures no break.

(defrulel escape-list-captured-of-nil-labels
  (equal (escape-list-captured escapes nil) nil)
  :induct (escape-list-captured escapes nil)
  :enable escape-list-captured)

(defrulel escape-list-uncaptured-of-nil-labels
  (equal (escape-list-uncaptured escapes nil)
         (escape-list-fix escapes))
  :induct (escape-list-uncaptured escapes nil)
  :enable escape-list-uncaptured)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Expressions, blocks, and statements.

(defthm-check-expressions-flag
  (defthm check-expression-sound
    (b* (((mv erp typing) (check-expression expr env expected)))
      (implies (not erp)
               (expression-typing-p expr typing env expected)))
    :flag check-expression)
  (defthm check-expression-list-sound
    (b* (((mv erp typings) (check-expression-list exprs env expecteds)))
      (implies (not erp)
               (expression-list-typing-p exprs typings env expecteds)))
    :flag check-expression-list)
  (defthm check-array-element-list-sound
    (b* (((mv erp typings) (check-array-element-list exprs
                                                      env
                                                      expected
                                                      hint)))
      (implies (not erp)
               (array-element-list-typing-p exprs
                                            typings
                                            env
                                            expected
                                            hint)))
    :flag check-array-element-list)
  (defthm check-struct-expr-field-sound
    (b* (((mv erp typing) (check-struct-expr-field field env fields)))
      (implies (not erp)
               (struct-expr-field-typing-p field typing env fields)))
    :flag check-struct-expr-field)
  (defthm check-struct-expr-field-list-sound
    (b* (((mv erp typings) (check-struct-expr-field-list fields
                                                          env
                                                          item-fields)))
      (implies (not erp)
               (struct-expr-field-list-typing-p fields
                                                typings
                                                env
                                                item-fields)))
    :flag check-struct-expr-field-list)
  (defthm check-match-arm-sound
    (b* (((mv erp typing) (check-match-arm arm env scrutinee-type expected)))
      (implies (not erp)
               (match-arm-typing-p arm typing env scrutinee-type expected)))
    :flag check-match-arm)
  (defthm check-match-arm-list-sound
    (b* (((mv erp typings) (check-match-arm-list arms
                                                  env
                                                  scrutinee-type
                                                  expected)))
      (implies (not erp)
               (match-arm-list-typing-p arms
                                        typings
                                        env
                                        scrutinee-type
                                        expected)))
    :flag check-match-arm-list)
  (defthm check-conditions-sound
    (b* (((mv erp typing) (check-conditions conditions env)))
      (implies (not erp)
               (conditions-typing-p conditions typing env)))
    :flag check-conditions)
  (defthm check-block-expression-sound
    (b* (((mv erp typing) (check-block-expression block env expected label)))
      (implies (not erp)
               (block-expression-typing-p block typing env expected label)))
    :flag check-block-expression)
  (defthm check-statement-list-sound
    (b* (((mv erp typings) (check-statement-list stmts env)))
      (implies (not erp)
               (statement-list-typing-p stmts typings env)))
    :flag check-statement-list)
  (defthm check-statement-sound
    (b* (((mv erp typing) (check-statement stmt env)))
      (implies (not erp)
               (statement-typing-p stmt typing env)))
    :flag check-statement)
  :hints (("Goal" :in-theory (enable check-expression
                                     check-expression-list
                                     check-array-element-list
                                     check-struct-expr-field
                                     check-struct-expr-field-list
                                     check-match-arm
                                     check-match-arm-list
                                     check-conditions
                                     check-block-expression
                                     check-statement-list
                                     check-statement
                                     block-typing-finish
                                     node-typing-list-snoc
                                     expression-typing-p
                                     expression-list-typing-p
                                     array-element-list-typing-p
                                     struct-expr-field-typing-p
                                     struct-expr-field-list-typing-p
                                     match-arm-typing-p
                                     match-arm-list-typing-p
                                     conditions-typing-p
                                     block-expression-typing-p
                                     statement-list-typing-p
                                     statement-typing-p
                                     part-0
                                     part-1))
          (and stable-under-simplificationp
               '(:expand ((:free (typing)
                           (block-expression-typing-p block
                                                      typing
                                                      env
                                                      expected
                                                      label))
                          (check-expression expr env expected))))))

; Completeness is stated with mv-nth, not as an equality with (mv nil ...):
; as a hypothesis of an induction step, an equality between two calls
; is used to replace the larger term by the smaller,
; which would replace (mv nil ...) by the call of the checker.

(defthm-expression-typing-flag
  (defthm check-expression-complete
    (implies (expression-typing-p expr typing env expected)
             (b* (((mv erp typing1) (check-expression expr env expected)))
               (and (not erp)
                    (equal typing1 (node-typing-fix typing)))))
    :flag expression-typing-p)
  (defthm check-expression-list-complete
    (implies (expression-list-typing-p exprs typings env expecteds)
             (b* (((mv erp typings1)
                   (check-expression-list exprs env expecteds)))
               (and (not erp)
                    (equal typings1 (node-typing-list-fix typings)))))
    :flag expression-list-typing-p)
  (defthm check-array-element-list-complete
    (implies (array-element-list-typing-p exprs typings env expected hint)
             (b* (((mv erp typings1)
                   (check-array-element-list exprs env expected hint)))
               (and (not erp)
                    (equal typings1 (node-typing-list-fix typings)))))
    :flag array-element-list-typing-p)
  (defthm check-struct-expr-field-complete
    (implies (struct-expr-field-typing-p field typing env fields)
             (b* (((mv erp typing1) (check-struct-expr-field field env fields)))
               (and (not erp)
                    (equal typing1 (node-typing-fix typing)))))
    :flag struct-expr-field-typing-p)
  (defthm check-struct-expr-field-list-complete
    (implies (struct-expr-field-list-typing-p fields typings env item-fields)
             (b* (((mv erp typings1)
                   (check-struct-expr-field-list fields env item-fields)))
               (and (not erp)
                    (equal typings1 (node-typing-list-fix typings)))))
    :flag struct-expr-field-list-typing-p)
  (defthm check-match-arm-complete
    (implies (match-arm-typing-p arm typing env scrutinee-type expected)
             (b* (((mv erp typing1)
                   (check-match-arm arm env scrutinee-type expected)))
               (and (not erp)
                    (equal typing1 (node-typing-fix typing)))))
    :flag match-arm-typing-p)
  (defthm check-match-arm-list-complete
    (implies (match-arm-list-typing-p arms
                                      typings
                                      env
                                      scrutinee-type
                                      expected)
             (b* (((mv erp typings1)
                   (check-match-arm-list arms env scrutinee-type expected)))
               (and (not erp)
                    (equal typings1 (node-typing-list-fix typings)))))
    :flag match-arm-list-typing-p)
  (defthm check-conditions-complete
    (implies (conditions-typing-p conditions typing env)
             (b* (((mv erp typing1) (check-conditions conditions env)))
               (and (not erp)
                    (equal typing1 (node-typing-fix typing)))))
    :flag conditions-typing-p)
  (defthm check-block-expression-complete
    (implies (block-expression-typing-p block typing env expected label)
             (b* (((mv erp typing1)
                   (check-block-expression block env expected label)))
               (and (not erp)
                    (equal typing1 (node-typing-fix typing)))))
    :flag block-expression-typing-p)
  (defthm check-statement-list-complete
    (implies (statement-list-typing-p stmts typings env)
             (b* (((mv erp typings1) (check-statement-list stmts env)))
               (and (not erp)
                    (equal typings1 (node-typing-list-fix typings)))))
    :flag statement-list-typing-p)
  (defthm check-statement-complete
    (implies (statement-typing-p stmt typing env)
             (b* (((mv erp typing1) (check-statement stmt env)))
               (and (not erp)
                    (equal typing1 (node-typing-fix typing)))))
    :flag statement-typing-p)
  :hints (("Goal" :in-theory (enable check-expression
                                     check-expression-list
                                     check-array-element-list
                                     check-struct-expr-field
                                     check-struct-expr-field-list
                                     check-match-arm
                                     check-match-arm-list
                                     check-conditions
                                     check-block-expression
                                     check-statement-list
                                     check-statement
                                     block-typing-finish
                                     node-typing-list-snoc
                                     expression-typing-p
                                     expression-list-typing-p
                                     array-element-list-typing-p
                                     struct-expr-field-typing-p
                                     struct-expr-field-list-typing-p
                                     match-arm-typing-p
                                     match-arm-list-typing-p
                                     conditions-typing-p
                                     block-expression-typing-p
                                     statement-list-typing-p
                                     statement-typing-p
                                     part-0
                                     part-1))
          (and stable-under-simplificationp
               '(:expand ((expression-typing-p expr typing env expected))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Items.

(defrule check-function-sound
  (b* (((mv erp typing) (check-function item env)))
    (implies (not erp)
             (function-typing-p item typing env)))
  :enable (check-function function-typing-p))

(defrule check-function-complete
  (implies (function-typing-p item typing env)
           (b* (((mv erp typing1) (check-function item env)))
             (and (not erp)
                  (equal typing1 (node-typing-fix typing)))))
  :enable (check-function function-typing-p))

(defrule check-item-sound
  (b* (((mv erp typing) (check-item item env)))
    (implies (not erp)
             (item-typing-p item typing env)))
  :enable (check-item item-typing-p))

(defrule check-item-complete
  (implies (item-typing-p item typing env)
           (b* (((mv erp typing1) (check-item item env)))
             (and (not erp)
                  (equal typing1 (node-typing-fix typing)))))
  :enable (check-item item-typing-p))

(defrule check-item-list-sound
  (b* (((mv erp typings) (check-item-list items env)))
    (implies (not erp)
             (item-list-typing-p items typings env)))
  :induct (check-item-list items env)
  :enable (check-item-list item-list-typing-p))

(defrule check-item-list-complete
  (implies (item-list-typing-p items typings env)
           (b* (((mv erp typings1) (check-item-list items env)))
             (and (not erp)
                  (equal typings1 (node-typing-list-fix typings)))))
  :induct (item-list-typing-p items typings env)
  :enable (check-item-list item-list-typing-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(defrule check-crate-mode-sound
  (b* (((mv erp typings) (check-crate-mode crate beyond-r0)))
    (implies (not erp)
             (crate-typing-mode-p crate typings beyond-r0)))
  :enable (check-crate-mode crate-typing-mode-p))

(defrule check-crate-mode-complete
  (implies (crate-typing-mode-p crate typings beyond-r0)
           (equal (check-crate-mode crate beyond-r0)
                  (mv nil (node-typing-list-fix typings))))
  :enable (check-crate-mode crate-typing-mode-p))

(defrule check-crate-sound
  :short "The type checker is sound:
          the judgment relates a crate to the typings that it returns."
  (b* (((mv erp typings) (check-crate crate)))
    (implies (not erp)
             (crate-typing-p crate typings)))
  :enable (check-crate crate-typing-p))

(defrule check-crate-complete
  :short "The type checker is complete:
          when the judgment relates a crate to typings,
          the type checker returns them."
  (implies (crate-typing-p crate typings)
           (equal (check-crate crate)
                  (mv nil (node-typing-list-fix typings))))
  :enable (check-crate crate-typing-p))

(defruled crate-operations-beyond-r0-p-alt-def
  :short "The operations of a crate are beyond R0
          exactly when the type checker checks it
          with the rules for the operations beyond R0
          and not without them."
  (equal (crate-operations-beyond-r0-p crate)
         (and (not (mv-nth 0 (check-crate-mode crate t)))
              (mv-nth 0 (check-crate-mode crate nil))
              t))
  :enable (crate-operations-beyond-r0-p crate-types-p)
  :use ((:instance crate-types-p-suff
                   (typings (mv-nth 1 (check-crate-mode crate t)))
                   (beyond-r0 t))
        (:instance crate-types-p-suff
                   (typings (mv-nth 1 (check-crate-mode crate nil)))
                   (beyond-r0 nil))
        (:instance check-crate-mode-complete
                   (typings (crate-types-p-witness crate t))
                   (beyond-r0 t))
        (:instance check-crate-mode-complete
                   (typings (crate-types-p-witness crate nil))
                   (beyond-r0 nil))))

(defrule check-crate-when-crate-operations-beyond-r0-p
  :short "The type checker reports a crate whose operations are beyond R0
          as outside R0."
  (implies (crate-operations-beyond-r0-p crate)
           (equal (car (mv-nth 0 (check-crate crate))) :outside-r0))
  :enable (crate-operations-beyond-r0-p-alt-def check-crate))

(defrule not-crate-types-p-when-check-crate-invalid
  :short "The type checker reports a crate as invalid
          only if it has no typings
          even with the rules for the operations beyond R0."
  (implies (equal (car (mv-nth 0 (check-crate crate))) :invalid)
           (not (crate-types-p crate t)))
  :enable (crate-types-p check-crate)
  :use (:instance check-crate-mode-complete
                  (typings (crate-types-p-witness crate t))
                  (beyond-r0 t)))

(defrule crate-typing-unique
  :short "The judgment relates a crate to at most one list of typings."
  (implies (and (crate-typing-p crate typings1)
                (crate-typing-p crate typings2))
           (equal (node-typing-list-fix typings1)
                  (node-typing-list-fix typings2)))
  :rule-classes nil
  :use ((:instance check-crate-complete (typings typings1))
        (:instance check-crate-complete (typings typings2))))
